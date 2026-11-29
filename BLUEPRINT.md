# Layer rules of the Lean development

The library `EVIPaper` follows the paper section by section. These are the rules that
`tools/check_layers.py` enforces. (Introductory project notes removed from the public copy.)

## Foundation migration — codex, 2026-11-17

The approved X1 architecture places reusable geometry and scalar definitions
below the paper sections. Original public namespaces and declarations remain;
the eight old section modules re-export their migrated contents. The scalar LMS
definitions live in `Found/Defs/Energy`; its two literature implication predicates
live in `Contracts/LMS`. Abstract `MetricCone` and `HKSpace` remain parameterized
structures: no instance for concrete measures is asserted by moving them.

## Layout

```
./
  lakefile.toml, lean-toolchain
  EVIPaper.lean                      (imports everything)
  EVIPaper/Found/Defs/*.lean         shared concrete and scalar definitions
  EVIPaper/Found/{G,M,T,E,S,R,C}/    proved foundations (explicit parameters allowed)
  EVIPaper/Contracts/*.lean          temporary literature predicates
  EVIPaper/Inst/SecN/*.lean          concrete assembly, when available
  EVIPaper/Sec2/*.lean               Section 2  preliminaries
  EVIPaper/Sec3/*.lean               Section 3  cone to sphere
  EVIPaper/Sec4/*.lean               Section 4  new convex energies
  EVIPaper/Sec5/*.lean               Section 5  compact domains
  EVIPaper/Sec6/*.lean               Section 6  HK, unbounded
  EVIPaper/Sec7/*.lean               Section 7  SHK, unbounded
  EVIPaper/Sec8/*.lean               Section 8  sublevel EVI
  tools/check_layers.py              fails if SecN imports SecM with M > N,
                                     or anything other than Mathlib/EVIPaper
```

## Rules

1. **Layering (codex, X1).** Mathlib is allowed everywhere except the root
   aggregator. `Found/Defs` imports only `Found/Defs`; other `Found` modules
   import only `Found`. `Contracts` imports `Found` and `Contracts`. `SecN`
   imports `Found`, `Contracts`, and `SecM` for `M ≤ N`. `Inst/SecN` imports
   `Found`, `SecM` for `M ≤ N`, and `Inst/SecM` for `M < N`. Thus foundations
   cannot import literature contracts or paper sections, and assembly cannot
   import contracts directly. Every project import must exist; all import
   cycles (including same-layer cycles) are rejected. The root imports every
   module explicitly. `tools/check_layers.py` enforces these rules after builds.
2. **Reuse, do not restate.** A notion is defined once, in a shared foundation or in the section where
   the paper introduces it (e.g. geodesic convexity in Sec2), and later
   sections use that definition. A later section may not re-prove or
   re-define an earlier statement under another name.
3. **No axioms, no `sorry`.** Unproved properties of HK and SHK, optimal
   entropy-transport and EVI flows of specific functionals enter through
   **interfaces**: `structure`s or type-class-like
   hypotheses whose fields are exactly the properties the paper quotes from
   the literature (Section 2), stated once in the existing section layer or
   in `Contracts`. Concrete definitions live in `Found/Defs`; proved
   foundations never import these literature contracts. Theorems of later
   sections take such an interface as a hypothesis. This is not an axiom:
   nothing is asserted to exist. The project's working notes (not part of this repository) lists every interface field with
   the citation it stands for.
4. **Names.** The Lean name of a paper statement contains its label, e.g.
   `EVIPaper.Sec3.tr_planar`, `EVIPaper.Sec3.tr_T1`.
5. **Honesty.** The project's working notes (not part of this repository) say for each labelled statement of the paper
   whether it is (P) proved in Lean from Mathlib and earlier sections,
   (I) proved relative to a named interface, (S) only a scalar/planar core is
   proved (say which), or (N) not formalised.
6. **Audit.** For each section: `lake build`, `#print axioms` on the main
   theorems (only `propext`, `Classical.choice`, `Quot.sound`), layer check.

## Section plan (what each layer should contain)

| Sec | Definitions introduced | Statements to prove | Interface (quoted, not proved) |
|---|---|---|---|
| 2 | geodesic; λ-convex along a geodesic; strong / weak / sublevel convexity (`prelim:convexity`); metric cone over a base with the cone identity (`prelim:cone`); the function `N_{λ,E}` (`prelim:eq-N`); EVI solution (`prelim:EVI`), exponential form; MM scheme | `prelim:rem-convexity`(i) (endpoint inequality on all geodesics ⇒ convexity of the function; restrictions of geodesics); rays of a cone are geodesics; `prelim:normalise` (cosine formula) from the cone identity; `N_{λ,E}=N_{0,E-λc/2}` | `HKSpace`: scaling identity, mass identity, subadditivity, lower bound; LMS criterion as an implication; Muratori–Savaré statements |
| 3 | radial derivative on a cone | `tr:planar`; `tr:T1` on an abstract cone (sector isometry from the cone identity); `tr:global` given the radial bound; `tr:powers` (scalar part and transfer); scalar parts of `tr:geo-unique`, `tr:necessary`, `tr:rigidity` | uniqueness of far-support geodesics at measure level |
| 4 | the quantities A, R, Q, F_λ; kernel; mixtures | `ex:reduced`, `ex:Cd`, `ex:d2`, `ex:Kd`, `ex:dilation`, `ex:mixture`, `ex:kernel`, `ex:bernstein` (relative to the LMS interface), `ex:shifted`, `ex:counter`, `ex:d1` | — |
| 5 | discrete Euler quantities, error function, admissible geodesics, hypothesis (G_κ) | `cp:euler`, `cp:error`, `cp:approxEVI`, `cp:abstract` in an abstract metric space; `cp:ex-error` | density bounds, semiconcavity on density-bounded sets, recovery (measure level) |
| 6 | — | `hk:comparison` (abstract metric space); scalar inequalities of `hk:growth`, `hk:tight`, `hk:minimiser` | transport–growth pair, truncation |
| 7 | — | scalar/first-order parts of `shk:growth`, `shk:minimiser`; `shk:cauchy` from `hk:comparison` | as Sec 6 |
| 8 | hypothesis (SL), sublevel EVI solution | `sub:restrict`, `sub:abstract`, `sub:mm` relative to Sec 5; scalar parts of `sub:resolvent`, `sub:growth` | as Sec 5–7 |

Port proofs from an earlier development by codex wherever they exist, rewritten to
use the definitions of the earlier layers.
