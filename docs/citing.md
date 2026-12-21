# Citing Vernier

If you use `vernier` in your research, please cite the accompanying paper:

- Hippke, M. (in preparation), *Vernier: A Unified, Certified Search Engine Across the Continuous Gravitational-Wave
  Frontier*.

A BibTeX entry and arXiv identifier will be added here once the paper is posted on arXiv.

```bibtex
% Placeholder — will be updated with arXiv identifier and journal reference upon release.
@MISC{HippkeVernier,
  author = {{Hippke}, Michael},
  title  = "{Vernier: A Unified, Certified Search Engine Across the Continuous Gravitational-Wave Frontier}",
  year   = {2026},
  note   = {in preparation; code at \url{https://github.com/hippke/vernier}}
}
```

## Foundational methods and references

Vernier builds on and unifies several foundational continuous-wave and signal-processing methods:

- **$\mathcal{F}$-statistic**: Jaranowski, P., Królak, A., & Schutz, B. F. 1998, Phys. Rev. D, 58, 063001.
- **Semicoherent parameter-space metrics and StackSlide optimisation**: Brady, P. R. & Creighton, T. 2000, Phys. Rev.
  D, 61, 082001; Prix, R. & Shaltev, M. 2012, Phys. Rev. D, 85, 084010.
- **Sensitivity depth**: Behnke, B., Papa, M. A., & Prix, R. 2015, Phys. Rev. D, 91, 064007; Dreissigacker, C., Prix,
  R., & Wette, K. 2018, Phys. Rev. D, 98, 084058.
- **Fast dispersion-measure transform (FDMT)**: Zackay, B. & Ofek, E. O. 2017, ApJ, 835, 11.
- **Semicoherent lattice search (Weave)**: Wette, K., Walsh, S., Prix, R., & Papa, M. A. 2018, Phys. Rev. D, 97,
  123016.
- **Hidden Markov model / Viterbi tracking**: Suvorova, S., Sun, L., Melatos, A., Moran, W., & Evans, R. J. 2016, Phys.
  Rev. D, 93, 123009; Sun, L., Melatos, A., Suvorova, S., Moran, W., & Evans, R. J. 2018, Phys. Rev. D, 97, 043013.
- **Continuous-wave search review**: Wette, K. 2023, Astroparticle Physics, 153, 102880; Riles, K. 2023, Living Reviews
  in Relativity, 26, 3.
- **Machine-checked proofs**: Lean 4 and Mathlib (The mathlib Community 2020, CPP 2020).

## The name

The engine is named after the [vernier scale](https://en.wikipedia.org/wiki/Vernier_scale) (Pierre Vernier, 1631),
which refines a coarse reading into a fine one step by step — just as Vernier's ladders refine coarse short Fourier
transforms into long coherent $\mathcal{F}$-statistics — and stands for calibration and certified precision.

## Licence

Vernier is distributed under the GNU General Public License v3.0 or later (`GPL-3.0-or-later`; see
[LICENSE](../LICENSE)). External dependencies retain their own licences: FFTW3f is linked as a system library under
`GPL-2.0-or-later`, and the optional Lean 4 dependencies (Lean 4, Mathlib, and Tau Ceti) are licensed under
`Apache-2.0` (see [Installation](installation.md#third-party-dependencies-and-licences) and
[Lean 4 proofs](lean.md#dependencies-and-licences)).
