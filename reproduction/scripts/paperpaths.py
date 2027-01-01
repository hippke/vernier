# SPDX-License-Identifier: GPL-3.0-or-later
"""Paths shared by the paper scripts.

VERNIER_PAPER_DATA  input data root (default: ../data next to this scripts/ folder)
VERNIER_PAPER_UL    upper-limit tables and refits (default: ul/ next to the data root)
VERNIER_PAPER_OUT   output folder for figures and tables (default: ../figures next to this scripts/ folder)
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.abspath(os.environ.get("VERNIER_PAPER_DATA", os.path.join(HERE, "..", "data")))
UL = os.path.abspath(os.environ.get("VERNIER_PAPER_UL", os.path.join(os.path.dirname(DATA), "ul")))
OUT = os.path.abspath(os.environ.get("VERNIER_PAPER_OUT", os.path.join(HERE, "..", "figures")))
os.makedirs(OUT, exist_ok=True)


def data(*parts):
    return os.path.join(DATA, *parts)


def ul(*parts):
    return os.path.join(UL, *parts)


def out(name):
    return os.path.join(OUT, name)
