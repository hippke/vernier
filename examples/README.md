# Examples and tutorials

| | |
|---|---|
| [`quickstart.ipynb`](quickstart.ipynb) | Jupyter notebook: synthetic SFTs, target, planning and certification, checkpointed run, sensitivity, signal injection and recovery, design atlas. Runs in well under a minute on one CPU core. |
| [`sun2019_dual_harmonic.ipynb`](sun2019_dual_harmonic.ipynb) | Jupyter notebook reproducing Figs. 3–4 of Sun, Melatos & Lasky (2019): dual-harmonic spin-wandering tracking ($f_\star$, $2f_\star$, and both) with Vernier's `MAXPLUS_TRACK`. Loads saved Monte Carlo results by default (`examples/sun2019/data/`); runs in under a minute on one CPU core. |
| [`sun2019/`](sun2019) | helper modules (`injector.py`, `tracker.py`), Monte Carlo driver (`run_mc.py`), and saved data for `sun2019_dual_harmonic.ipynb` |
| [`quickstart.py`](quickstart.py) | the same steps as a plain Python script |
| [`real_data.py`](real_data.py) | directed search template for public LIGO O4a SFTs (Vela Jr.) with line masks, per-band checkpointing and optional injection upper limits |
| [`plans/`](plans) | an example plan file (`vernier-plan/1`) |

Run the notebooks from a built clone (`make && pip install -e .`, see [Installation](../docs/installation.md)), e.g. with
`jupyter lab examples/quickstart.ipynb`.
