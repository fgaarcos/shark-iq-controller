"""Regression tests exercising Flask routes without credentials or hardware."""
import os
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

_tmp = tempfile.TemporaryDirectory()
os.environ["SHARK_DATA_DIR"] = _tmp.name
os.environ["SHARK_SKIP_AUTOLOAD"] = "1"
os.environ["SHARK_DISABLE_SCHEDULER"] = "1"

import shark_web as web


class FakeVacuum:
    name = "Simulated"
    operating_mode = "RETURN"

    def __init__(self):
        self._dev = SimpleNamespace(_floor_id="ground")
        self.props = {}
        self.failed = False

    async def async_update(self):
        if self.failed:
            raise TimeoutError("simulated")

    def get_property_value(self, key):
        return self.props.get(key)


class PanelTests(unittest.TestCase):
    def setUp(self):
        self.vacuum = FakeVacuum()
        self.state = dict(web._state, authed=True, vacuum=self.vacuum, api=object(),
                          status_observed_at=None, status_stale=True, carpet_rooms=set())
        self.client = web.app.test_client()
        self.mock_state = patch.object(web, "_state", self.state)
        self.mock_state.start()
        self.addCleanup(self.mock_state.stop)
        monitor = patch.object(web, "_sync_active_mission")
        monitor.start()
        self.addCleanup(monitor.stop)
        self.map_result = (b"map image", {"id-k": "Cocina", "id-d": "Comedor"}, {})

        async def get_map(*_):
            if isinstance(self.map_result, Exception):
                raise self.map_result
            return self.map_result

        current_map = patch.object(web, "_fetch_map", get_map)
        current_map.start()
        self.addCleanup(current_map.stop)
        self.dispatch = Mock(return_value="dry")
        mover = patch.object(web, "_dispatch_room_cleaning", self.dispatch)
        mover.start()
        self.addCleanup(mover.stop)
        history = patch.object(web, "_create_cleaning_mission", return_value="simulated")
        history.start()
        self.addCleanup(history.stop)

    def test_timeout_keeps_last_reading_but_marks_it_stale(self):
        fresh = self.client.post("/api/refresh").get_json()
        self.assertFalse(fresh["stale"])
        self.assertEqual(fresh["mode"], "RETURN")
        self.vacuum.failed = True
        stale = self.client.post("/api/refresh").get_json()
        self.assertTrue(stale["stale"])
        self.assertEqual(stale["observed_at"], fresh["observed_at"])
        self.assertIsNone(stale["docked"])

    def test_docking_and_charging_come_from_fresh_properties(self):
        self.vacuum.props.update(GET_DockedStatus=True, GET_Charging_Status=False)
        fresh = self.client.post("/api/refresh").get_json()
        self.assertTrue(fresh["docked"])
        self.assertFalse(fresh["charging"])

    def send_clean(self, room_ids, revision):
        return self.client.post("/api/clean-rooms",
                                json={"rooms": room_ids, "map_revision": revision}).get_json()

    def test_only_selected_current_room_and_duplicate_input_is_normalized(self):
        m = self.client.post("/api/map").get_json()
        self.assertTrue(self.send_clean(["id-k", "id-k"], m["revision"])["ok"])
        self.dispatch.assert_called_once_with(["id-k"])

    def test_stale_map_with_renamed_room_blocks_the_whole_order(self):
        m = self.client.post("/api/map").get_json()
        self.map_result = (b"map image", {"id-k": "Lavadero", "id-d": "Comedor"}, {})
        self.assertFalse(self.send_clean(["id-k"], m["revision"])["ok"])
        self.dispatch.assert_not_called()

    def test_missing_room_and_unavailable_map_fail_closed(self):
        m = self.client.post("/api/map").get_json()
        self.assertFalse(self.send_clean(["id-k", "unknown"], m["revision"])["ok"])
        self.assertFalse(self.send_clean(["id-k"], None)["ok"])
        self.map_result = TimeoutError("simulated")
        self.assertFalse(self.send_clean(["id-k"], m["revision"])["ok"])
        self.dispatch.assert_not_called()

    def test_map_refresh_clears_old_carpet_metadata(self):
        self.state["carpet_rooms"] = {"previous-carpet"}
        m = self.client.post("/api/map").get_json()
        self.assertEqual(m["carpet_rooms"], [])

    def test_scheduled_room_dispatch_cannot_use_old_room_id(self):
        with self.assertRaises(ValueError):
            web._execute_room_cleaning(["missing"])
        self.dispatch.assert_not_called()
