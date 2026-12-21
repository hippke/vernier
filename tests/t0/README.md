# Tier 0

`python -m vernier.accept test t0 [OUTPUTS.npz] [--prev P.npz] [--md table.md]` prints the Tier-0 pass/fail
comparison table against external LAL reference outputs. Without an outputs file it checks LAL's self-check outputs
(`lal_selfcheck.npz`).

- `plans/t0_{fstat_seg,coh_span,segcomb}_{C,V}.plan.json`: one-stage coherent plans whose bank matches the LAL
  reference grid and whose selector keeps every template. `t0_engine_outputs` runs them on the Tier-0 data
  (`t0_data_desc`) and maps candidates onto the grid (`candidates_on_grid`).
- Set `VERNIER_T0_DIR` to the directory containing the external Tier-0 data set and `VERNIER_T0_ENGINE=1` to enable
  the full engine check; tests marked `external_data` skip cleanly when the data set is absent.
