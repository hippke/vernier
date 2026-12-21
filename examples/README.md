# Examples and tutorials

| | |
|---|---|
| [`quickstart.ipynb`](quickstart.ipynb) | Jupyter notebook: synthetic SFTs, target, planning and certification, checkpointed run, sensitivity, signal injection and recovery, design atlas. Runs in well under a minute on one CPU core. |
| [`quickstart.py`](quickstart.py) | the same steps as a plain Python script |
| [`real_data.py`](real_data.py) | directed search template for public LIGO O4a SFTs (Vela Jr.) with line masks, per-band checkpointing and optional injection upper limits |
| [`plans/`](plans) | an example plan file (`vernier-plan/1`) |

Run the notebooks from a built clone (`make && pip install -e .`, see [Installation](../docs/installation.md)), e.g. with
`jupyter lab examples/quickstart.ipynb`.
