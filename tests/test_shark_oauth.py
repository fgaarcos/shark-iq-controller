"""Test Shark OAuth bookkeeping without contacting Shark or a robot."""
import os
import tempfile
import unittest
from contextlib import ExitStack
from unittest.mock import Mock, patch
from urllib.parse import parse_qs, urlencode, urlsplit

_tmp = tempfile.TemporaryDirectory()
os.environ["SHARK_DATA_DIR"] = _tmp.name
os.environ["SHARK_SKIP_AUTOLOAD"] = "1"
os.environ["SHARK_DISABLE_SCHEDULER"] = "1"

import shark_web as web


class OAuthTests(unittest.TestCase):
    RETURN = "com.sharkninja.shark://login.example.test/callback"
    START = "https://login.example.test"

    def setUp(self):
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        for name, value in {"AUTH0_REDIRECT_URI":self.RETURN, "AUTH0_URL":self.START,
                            "AUTH0_CLIENT_ID":"fake", "AUTH0_SCOPES":"openid",
                            "_state":dict(web._state, login_in_progress=False),
                            "_oauth_attempts":{}}.items():
            self.stack.enter_context(patch.object(web, name, value, create=True))
        self.thread = self.stack.enter_context(patch.object(web.threading, "Thread", autospec=True))
        self.client = web.app.test_client()

    def begin(self, c=None):
        r=(c or self.client).get("/auth/launch")
        self.assertEqual(r.status_code, 302)
        self.assertEqual(r.headers["Cache-Control"],"no-store")
        p=parse_qs(urlsplit(r.location).query)
        return p["state"][0], p["code_challenge"][0]

    def complete(self, state, client=None, uri=None, code="fake-code"):
        return (client or self.client).post("/auth/browser-code",
            json={"redirect_url":(uri or self.RETURN)+"?"+urlencode({"state":state,"code":code})})

    def test_parallel_tabs_keep_the_first_verifier(self):
        first,k1=self.begin(); second,k2=self.begin()
        self.assertNotEqual(first,second); self.assertNotEqual(k1,k2)
        self.assertEqual(self.complete(first).status_code,200)
        self.assertNotIn(first,web._oauth_attempts)
        self.assertIn(second,web._oauth_attempts)

    def test_other_browser_cannot_consume_this_return(self):
        state,_=self.begin()
        self.assertEqual(self.complete(state,web.app.test_client()).status_code,400)
        self.assertIn(state,web._oauth_attempts)
        self.thread.assert_not_called()

    def test_bad_or_unknown_callback_does_not_poison_active_attempt(self):
        state,_=self.begin()
        self.assertEqual(self.complete(state,uri=self.START+"/login").status_code,400)
        self.assertEqual(self.complete("unknown").status_code,400)
        self.assertFalse(web._state["login_in_progress"])
        self.assertEqual(self.complete(state).status_code,200)

    def test_expiry_and_replay_are_rejected(self):
        state,_=self.begin()
        with patch.object(web.time,"monotonic",return_value=web.time.monotonic()+601):
            self.assertEqual(self.complete(state).status_code,400)
        second,_=self.begin()
        self.assertEqual(self.complete(second).status_code,200)
        web._state["login_in_progress"]=False
        self.assertEqual(self.complete(second).status_code,400)
        self.thread.assert_called_once()

    def test_callback_missing_state_does_not_set_pending(self):
        self.begin()
        self.assertEqual(self.client.get("/auth/callback?code=fake").status_code,400)
        self.assertFalse(web._state["login_in_progress"])

    def test_cloud_login_uses_same_tab_and_has_an_explicit_return_form(self):
        import re
        with patch.object(web, "CLOUD", "railway"):
            initial = self.client.get("/login")
            start_page = initial.get_data(as_text=True)
            self.assertEqual(initial.status_code, 200)
            self.assertRegex(start_page, r'<a href="/login\?paso=retorno"[^>]*>\s*🔐 Iniciar sesión con Shark')
            self.assertNotIn('id="redirectUrlInp"', start_page)
            resume_page = self.client.get("/login?paso=retorno").get_data(as_text=True)
            link = re.search(r'<a href="/auth/launch"[^>]*>', resume_page)
            self.assertIsNotNone(link)
            self.assertNotIn('target=', link[0])
            self.assertIn('Conectar con la dirección de retorno', resume_page)
        state, _ = self.begin()
        self.assertEqual(self.complete(state).status_code, 200)

    def test_provider_error_offers_panel_without_reflecting_provider_text(self):
        r = self.client.get("/auth/callback?error=denied&error_description=SIMULATED_MESSAGE")
        self.assertEqual(r.status_code, 400)
        body = r.get_data(as_text=True)
        self.assertIn("Volver al panel", body)
        self.assertNotIn("SIMULATED_MESSAGE", body)
