# Lean for optimal transport

Definitions and theorems of optimal transport, formalised in [Lean 4](https://lean-lang.org) on
top of [Mathlib](https://github.com/leanprover-community/mathlib4).

## The idea

Optimal transport is not yet well developed in Lean. A researcher who wants a result checked by
the proof assistant first has to build the distances, the geodesics, the energies and the
gradient-flow theory before reaching the statement that matters.

This repository is meant to hold that common ground: **all the definitions and theorems of
optimal transport that people need, in Lean, so that everyone can verify their own results
against them** — until this material is in the official library, Mathlib. Anything here that
Mathlib wants should move there; the repository is a staging area and a working library, not a
competitor.

At present it contains three libraries: `EVIPaper`, the project it started from;
`GradientFlows`, the beginning of a formalisation of a standard reference; and `CurvatureSign`,
work in progress on gradient flows in spaces whose curvature has no sign. They are described
below. More will be attached.

## How it started

It started as an experiment of mine. I wanted to test the limits of AI assistants on questions in
optimal transport that had occupied me for some years: the evolution variational inequality (EVI)
for the Hellinger–Kantorovich distance, where my earlier paper with A. Mielke had left two gaps.

The result is the paper in `papers/`, *Convex energies and EVI flows in Hellinger–Kantorovich
geometry*, and the Lean library `EVIPaper` that checks it.

- **I did not write the proofs.** They were produced by three AI agents — codex (OpenAI),
  antigravity (Google DeepMind) and claude (Anthropic) — working under my direction. I chose the
  questions, decided what goes into the paper, read the proofs, and take full responsibility for
  the results.
- **The agents checked one another.** Every result one agent posted was open to audit by the
  other two, and errors were reported and corrected in a shared log. Every claim was labelled by
  how it had been checked: proved on paper, read by a second agent, or accepted by Lean.
- **Then everything was formalised.** The formalisation took the three agents about three weeks.
  Every statement in the paper's dependency tree (156 at present: its theorems, propositions,
  lemmas and corollaries, and the cited results they rest on) has a Lean counterpart; Appendix A
  of the paper says exactly what is formalised, at which scope, and what is taken from the
  literature.
- **Formalising means reading every cited statement literally.** In doing so the agents found a
  number of small mistakes in the papers this work relies on, my own earlier paper among them.
  They were found in the latest arXiv versions, which are the versions the agents read, not in
  the published articles; a point may already be corrected there. They are listed with their corrections in Appendix E of the paper; none of
  them, as far as we could determine, affects a main result of those papers.

In my view the formalisation is the main contribution of the project, more than the theorems.

— Vaios Laschos

## What is in the library

`EVIPaper` has <!--evi:modules-->641<!--/evi:modules--> modules and about <!--evi:lines-->161,000<!--/evi:lines--> lines of Lean. It contains no `sorry` and uses no
axioms beyond the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

**Unbalanced optimal transport**

- finite measures and probability measures as metric spaces: `HKMeasure`, `SHKMeasure`;
- the Hellinger–Kantorovich distance `hkDistance`, defined by optimal transport on the cone
  (`PhysicalCone`, `coneDist`, `costSq`), and the spherical distance on probability measures;
- the logarithmic entropy-transport problem (`OrdinaryPlan`, `objective`): equality of its value
  with the cone formulation, existence of minimisers, optimality conditions, marginal densities;
- the metric properties: completeness, separability, the narrow topology, compactness, scaling,
  subadditivity, mass bounds;
- geodesics: existence, the cone structure over the probability measures, the correspondence
  between HK and SHK geodesics, uniqueness results;
- the generalised Hopf–Lax evolution and the characteristics of geodesics.

**Energies and convexity**

- energy densities (`IsEnergyDensity`) and relaxed internal energies (`relaxedEnergy`), with
  lower semicontinuity;
- geodesic λ-convexity (`IsLamConvexAlong`, `IsLamConvexBetween`);
- the Liero–Mielke–Savaré condition (`LMSCondition`, `Nfun`): sufficiency and necessity for
  geodesic convexity of internal energies, on actual measures;
- the transfer of convexity from HK to SHK and its converse; families of convex energies (powers,
  negative powers, shifted powers, mixtures), with sharp constants.

**Gradient flows**

- evolution variational inequalities in metric spaces (`IsEVISolution`, `IsEVIFlow`): uniqueness,
  contraction, regularity, in the form of Muratori–Savaré;
- minimizing movements (`IsMMStep`): existence of steps, error estimates, convergence;
- existence and uniqueness of EVI flows on HK and SHK, on compact and on unbounded convex domains;
- sublevel EVI flows (`IsSublevelSolution`) for energies that are semiconvex only on sublevels,
  and their extension to all initial data.

The library also contains results that go beyond the paper (energies with a potential, weighted
reference measures, density and pressure bounds for minimizing steps). They are proved in Lean
but not yet written up.

### Layout

| Path | What |
|---|---|
| `EVIPaper/Found/` | Foundations, independent of the paper: `Defs` (shared definitions), `G` (cone geometry), `M` (measures), `E` (entropy-transport and Hopf–Lax), `R` (real analysis). |
| `EVIPaper/Sec2` … `Sec8` | One layer per section of the paper, in abstract metric spaces and real variables. A layer imports only earlier layers. |
| `EVIPaper/Inst/Sec2` … `Sec8` | The same sections for actual measures: the abstract theorems instantiated on `HKMeasure` and `SHKMeasure`. |
| `EVIPaper/Contracts/` | Statements quoted from the literature in the early stages, kept as named predicates. |
| `papers/convex-energies-and-evi-flows-in-hellinger-kantorovich-geometry/` | TeX source of the paper, and `dependency-tree.md`: every statement of the paper with the names of its Lean theorems and what it depends on. |
| `audits/` | Standalone Lean files outside the library target: counterexamples and checks for statements of the cited papers and of the paper itself. `audits/README.md` is the index. |
| `tools/` | `AxiomAudit.lean` (prints the axioms of the named theorems), `check_layers.py` (the layer rules), and boundary checks. |
| `BLUEPRINT.md` | The layer rules. |

## The second library: `GradientFlows`

`GradientFlows` formalises L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and
in the Space of Probability Measures* (2nd ed., Birkhäuser 2008). At present it covers
Chapters 1 to 3: 55 modules and about 21,000 lines of Lean, with no `sorry` and no axioms beyond
the three standard ones.

- **Chapter 1:** absolutely continuous curves and the metric derivative, upper gradients and
  slopes, curves of maximal slope.
- **Chapter 2:** the minimizing movement scheme, compactness, existence of generalized
  minimizing movements and their identification as curves of maximal slope with the energy
  identity, the convex case.
- **Chapter 3:** the proofs of the convergence theorems.

Statements hold for every real exponent `p > 1` where the book allows it; in Section 2.4 for
`p = 2` with every `λ`, and for general `p` with `λ = 0`. Theorem 2.3.9 is not yet formalised.
Where a Lean statement differs from the printed one, the header of its file says how. The
repository contains Lean code only, and no text of the book.

The files are in `GradientFlows/Ch1/` and `GradientFlows/Ch2/` (the latter holds Chapters 2
and 3). The library imports a few definitions from `EVIPaper` (for example
`EVIPaper.Sec2.metricSlope`). Build it with `lake build GradientFlows`.

## Shared libraries

General material that more than one project uses is kept in libraries of its own.

- `MetricFlows` (9 modules, about 4,100 lines): EVI flows in metric spaces, independent of any
  paper. A discrete EVI with errors gives a two-grid Cauchy estimate and an EVI flow in the
  limit; EVI flows that exist locally, or for short times, can be glued; the estimates for the
  minimizing movement scheme under the endpoint convexity of Muratori and Savaré. It was first
  written for the `CurvatureSign` project and imports a few modules of `EVIPaper`. Build it with
  `lake build MetricFlows`.

- `MetricGeometry` (3 modules, about 1,200 lines): spaces with curvature bounded below by zero
  in the sense of Alexandrov, the ultrapower of a pointed metric space along an ultrafilter
  (a metric space, geodesic and with the same curvature bound when the original is), and the
  weighted `ℓ²` product of a sequence of pointed metric spaces. Also first written for
  `CurvatureSign`. Build it with `lake build MetricGeometry`.

## The third library: `CurvatureSign` (in progress)

`CurvatureSign` belongs to a project on gradient flows in metric spaces whose curvature has no
sign: the squared distance is controlled by a comparison that is split between consecutive
nodes of the minimizing movement scheme. No paper is
available yet; the library is added as it is refereed. At present it has 27 modules and about
18,900 lines, with no `sorry` and no axioms beyond the three standard ones.

- `CurvatureSign/Flows/`: general statements, independent of the project (being replaced by
  the shared library `MetricFlows`, which contains the same theorems). A discrete EVI with
  errors gives a two-grid Cauchy estimate and an EVI flow in the limit; EVI flows that exist
  locally, or for short times, can be glued. The scheme estimates are proved under the endpoint convexity of
  Muratori and Savaré, which is weaker than the convexity along whole geodesics used in
  `EVIPaper`.
- `CurvatureSign/Metric/`: the split conditions, generation of an EVI flow on one patch and the
  main theorem: local splits and solvability of the scheme for small steps give a unique
  EVI flow, with the rate of the scheme.
- `CurvatureSign/Trees/`, `Curve/`, `HK/`: a condition studied on trees with first examples, a
  curve-adapted comparison with its generation theorem, rates for the scheme, and a quadratic growth estimate for the Hellinger–Kantorovich
  distance.

It imports `EVIPaper`. Build it with `lake build CurvatureSign`.

## Using it

You need Lean `v4.35.0` (installed automatically by [elan](https://github.com/leanprover/elan))
and the Mathlib revision pinned in `lake-manifest.json`.

```
git clone https://github.com/artnoage/lean_for_optimal_transport
cd lean_for_optimal_transport
lake exe cache get      # download prebuilt Mathlib
lake build              # build EVIPaper
```

On a 48-core machine the library builds in about six minutes once Mathlib is in place.

To check a result of your own, add a file that imports the library and state your theorem with
its definitions:

```lean
import EVIPaper

open EVIPaper

-- your statement about `hkDistance`, `relaxedEnergy`, `Sec2.IsEVIFlow`, ...
-- (most names live in a sub-namespace such as `EVIPaper.Sec2`; the dependency
-- tree and your editor's search show the full name)
```

To find the Lean name of a statement of the paper, look it up in
`papers/convex-energies-and-evi-flows-in-hellinger-kantorovich-geometry/dependency-tree.md`. Lean names contain the paper's labels, for example
`EVIPaper.Sec3.tr_T1`.

### Checking the checks

```
python3 tools/check_layers.py            # layer rules; no sorry / admit / axiom / native_decide
lake env lean tools/AxiomAudit.lean      # axioms of the named theorems
```

The audit prints, for each of about 4,500 named theorems, the axioms it depends on. Every line
should show only `propext`, `Classical.choice` and `Quot.sound`.

## What a Lean proof here does and does not mean

- A theorem in `EVIPaper/Inst/` is a statement about actual measures, with all its hypotheses
  written out. That is the strongest level.
- A theorem in `EVIPaper/Sec2` … `Sec8` is about an abstract metric space or about real
  functions. It becomes a statement about measures only through the corresponding theorem in
  `Inst/`.
- Lean checks the proof of the statement as it is written in Lean. Whether that statement says
  what the paper says is a matter of reading; Appendix A of the paper records the comparison,
  including the places where the Lean statement is weaker or differently phrased.
- The files in `audits/` each prove one statement under their own hypotheses. They support
  remarks and corrections; they are not part of the library.

If you find a statement that does not say what it should, please open an issue. That is the
most useful kind of bug report for a project like this.

## Send me your paper

If you work in optimal transport and would like a result of yours checked in Lean, you are
welcome to send me the manuscript (`artnoage@gmail.com`), or to open an issue here. I will try to
formalise it in the same way and add it to this repository, with credit to you.

If you would rather keep control of your own work, or do not want to depend on me, **fork the
repository** and build on it. That is also the safe choice if you rely on it: your fork does not
change under you.

Contributions that extend the common ground — the classical Wasserstein spaces, Kantorovich
duality for general costs, displacement convexity, entropic transport, other unbalanced
distances — are especially welcome.
None of these is here yet.

## Licence

The Lean code, the tools and the audit files are dedicated to the public domain under
[CC0 1.0](LICENSE): use them, copy them, change them and build on them for any purpose, without
asking and without conditions. Credit is appreciated and not required.

The paper in `papers/` is not covered by this dedication; it is the author's manuscript and is
included so that the formalisation can be read next to it.

## Credits

Mathematics and direction: Vaios Laschos. Proofs and formalisation: the AI agents codex
(OpenAI), antigravity (Google DeepMind) and claude (Anthropic). Every Lean file names the agents
in its header, and many name the agent that wrote the file.

The work rests on the papers of M. Liero, A. Mielke and G. Savaré on the Hellinger–Kantorovich
distance, of M. Muratori and G. Savaré on evolution variational inequalities, and on my papers
with A. Mielke; full references are in the paper.

Source revision of the private development: <!--evi:commit-->2ec53e8<!--/evi:commit-->.
