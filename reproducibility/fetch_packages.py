"""Fetch the locked commits without downloading the full Mathlib Git history."""
import json
from pathlib import Path
from subprocess import run


def git(directory, *args):
    run(["git", "-C", directory, *args], check=True)


for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    if package["type"] != "git":
        raise ValueError(f"Unsupported dependency in manifest: {package['name']}")
    directory = Path(".lake/packages") / package["name"]
    directory.mkdir(parents=True, exist_ok=True)
    if not (directory / ".git").exists():
        git(directory, "init", "--quiet")
    git(directory, "config", "remote.origin.url", package["url"])
    git(directory, "fetch", "--depth=1", "origin", package["rev"])
    git(directory, "checkout", "--detach", "FETCH_HEAD")
