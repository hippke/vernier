# SPDX-License-Identifier: GPL-3.0-or-later
"""Integration: `vernier plan` / `vernier calibrate` delegate their whole argument list to
vernier.planner.cli_plan / vernier.prices.cli_calibrate; no subcommand is a stub."""
from vernier import cli


def test_delegation(monkeypatch):
    seen = {}
    for cmd, (mod, fn) in cli.DELEGATED.items():
        m = __import__(f"vernier.{mod}", fromlist=[fn])
        monkeypatch.setattr(m, fn, lambda argv, cmd=cmd: seen.setdefault(cmd, argv) and 0, raising=False)
    assert cli.main(["plan", "--budget", "1e16", "-h"]) == 0
    assert cli.main(["calibrate", "--quick"]) == 0
    assert seen == {"plan": ["--budget", "1e16", "-h"], "calibrate": ["--quick"]}


def test_no_stub_subcommands(capsys):
    """Every listed subcommand is implemented (release audit M6): help lists them, none says 'not implemented'."""
    import pytest
    with pytest.raises(SystemExit):
        cli.main(["-h"])
    out = capsys.readouterr().out
    for cmd in ("certify", "lean-emit", "plan", "run", "validate"):
        assert cmd in out
    assert "not implemented" not in out
    from vernier import api
    assert not hasattr(api, "test")


def test_handler_none_means_ok(monkeypatch):
    import vernier.prices as pr
    monkeypatch.setattr(pr, "cli_calibrate", lambda argv: None, raising=False)
    assert cli.main(["calibrate"]) == 0
