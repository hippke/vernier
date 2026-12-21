![Logo](https://raw.githubusercontent.com/hippke/vernier/main/docs/logo.png)

# vernier

[![License: GPL v3](https://img.shields.io/badge/License-GPLv3-blue.svg)](LICENSE)
[![arXiv](https://img.shields.io/badge/arXiv-in%20preparation-lightgrey.svg)](#citing)

**A unified, certified search engine for continuous gravitational waves.**

`vernier` searches for continuous gravitational waves from spinning neutron stars. All of its search designs belong to
one family: a ladder of stages that sum the coherent $\mathcal{F}$-statistics of a number of segments, so that
coherent, semicoherent and intermediate searches differ only in that number. One code base covers budgets from about
$10^8$ to $10^{25}$ operations, from a few CPU-seconds to the largest distributed searches.

- A **planner** chooses the ladder for a given compute budget (or depth target) and parameter box.
- A **certifier** bounds the false-alarm probability, the detection probability and the expected cost in interval
  arithmetic before any data are read; the fields of the certificate are the hypotheses of a machine-checked Lean
  theorem.
- An **executor** runs the plan, refuses a plan that does not match its certificate, and counts its cost in elementary
  operations.

Known searches such as StackSlide, Weave and Viterbi tracking are members of the same family; a step tolerance per
stage admits frequency wandering.

## The name

A [vernier scale](https://en.wikipedia.org/wiki/Vernier_scale), named after Pierre Vernier (1631), refines a coarse
reading into a fine one: a sliding scale with ten divisions in the space of nine reads the main scale to a tenth of its
step, at the one tick where the two line up. `vernier` refines its search in the same way, step by step, as its ladders
climb from coarse short Fourier transforms to coherent $\mathcal{F}$-statistics over the full span of the data. The name
also stands for calibration and certified precision: every plan comes with a proven bound on how deep it reaches. The
logo shows a circular vernier around a pulsar, with the coinciding tick in gold.

## Install

*Placeholder.* The code is being prepared for its first public release; installation instructions will follow.

```bash
pip install vernier   # not yet available
```

## Contributing

All my repositories embrace collaboration between humans and AI. Contributions are welcome, whether they are written by
you, by an AI assistant, or by both together, and they will be handled promptly. Please open an
[issue](https://github.com/hippke/vernier/issues) or a pull request.

## Citing

*Placeholder.* Please cite the accompanying paper, Hippke et al. (in preparation), *Vernier: A Unified, Certified Search
Engine Across the Continuous Gravitational-Wave Frontier*. A BibTeX entry will be added once it is on arXiv.

License: GPL-3.0-or-later.
