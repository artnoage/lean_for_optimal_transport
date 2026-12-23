# Splitting the squared distance: Lean 4 proofs

The gradient flow of a $\lambda$-convex energy $\varphi$ makes sense in every complete geodesic space, through an evolution variational inequality ($\mathrm{EVI}_\lambda$). One tries to construct it with the implicit Euler scheme: from $a$, go to a minimizer of $\varphi+d(a,\cdot)^2/2\tau$. This is known to work if half the squared distance to every point is $1$-convex along geodesics (nonpositive curvature), and also if the squared distance is semiconcave and an angle condition holds. The two conditions are opposite, and many spaces satisfy neither.

This branch proves seven theorems from the paper *Splitting the squared distance: EVI gradient flows beyond one-sided curvature* ([arXiv:2612.09936](https://arxiv.org/abs/2612.09936)). The idea: write the half squared distance to an observer $w$ as $A_w+G_w$, with $A_w$ semiconvex and $G_w$ semiconcave. Test $A_w$ where a step of the scheme arrives and $G_w$ where the next step departs. The sum telescopes along the scheme.

## The theorems

"Energy" means proper, lower semicontinuous and weakly geodesically $\lambda$-convex, for any real $\lambda$. "Flow" means the unique $\mathrm{EVI}_\lambda$ flow on the closure of the domain. The scheme converges to it, with an error of order $\sqrt\tau$ if the initial slope is finite.

| Lean name (namespace `SquaredDistance`) | Paper | Statement |
| --- | --- | --- |
| `spatial_split` | Theorem 2.1 | On a complete geodesic space, a split into Lipschitz functions with constants that do not depend on $w$, together with one angle inequality, gives the flow. Both are required only near each point of finite energy. |
| `graph_cone` | Theorem 5.1, with the split of Theorem 4.1 | Every energy on the cone over a finite connected metric graph has a flow. If the girth is larger than $\pi$ and the initial slope is finite, the exact scheme has an error of order $\tau$: for all times if $\lambda\ge0$, and on bounded time intervals for small $\tau$ if $\lambda<0$. The constants are explicit, are proportional to the slope, and do not depend on the graph. |
| `complex_flow` | Theorem 6.3 | Every energy on a finite connected Euclidean complex of dimension at most two has a flow. |
| `complex_transport_flow` | Theorem 6.3 | The same on the quadratic Wasserstein space over such a complex. |
| `hellinger_kantorovich` | Proposition 6.2 | The same on the Hellinger–Kantorovich space over a nonempty compact convex set in $\mathbb R^d$ of diameter less than $\pi/2$, including the zero measure. |
| `hyperbolic_transport` | Theorem 8.5 | On the quadratic Wasserstein space over the hyperbolic plane, a finite continuous energy that is $\lambda$-convex along one geodesic for each pair is $\lambda$-convex along the interpolation of every coupling, with the cost of the coupling in the quadratic term, and has a flow. |
| `affine_energy` | Proposition 8.9 | In a smooth strictly convex normed plane that is not Euclidean, the scheme of every nonzero linear energy converges, but no absolutely continuous curve satisfies an $\mathrm{EVI}_\lambda$ on any time interval, and on no ball is there a split that also satisfies the angle inequality of Theorem 2.1 with $\lambda\le0$. |

[`Challenge.lean`](Challenge.lean) has all definitions and the exact statements. It imports only Mathlib. [`Solution.lean`](Solution.lean) proves the same statements from the library [`CurvatureSign`](CurvatureSign).

## What was known

| Part | Status |
| --- | --- |
| The two classical cases, $A_w=d(\cdot,w)^2/2$ and $A_w=0$ | Known: [Mayer](https://doi.org/10.4310/CAG.1998.v6.n2.a1), Jost, and [Ambrosio, Gigli and Savaré](https://doi.org/10.1007/b137080) for nonpositive curvature; [Savaré](https://doi.org/10.1016/j.crma.2007.06.018), [Muratori and Savaré](https://arxiv.org/abs/1810.03939) and [Laschos and Mielke](https://arxiv.org/abs/2207.09815) for curvature bounded below. |
| Uniqueness and contraction of EVI flows, relaxed schemes, the rate $\sqrt\tau$ for a given flow | Known: Muratori and Savaré. Proved again here. |
| Flows of locally Lipschitz energies that are convex on every geodesic, on graph cones and complexes | Follows from the gradient curves of [Lytchak](https://doi.org/10.1090/S1061-0022-06-00916-2). The theorems here allow lower semicontinuous energies with infinite values. |
| Graph cones of girth at least $2\pi$, with first-order error | Known: these cones have nonpositive curvature. The new range of the rate is $\pi<g<2\pi$. |
| Writing a squared distance as a convex plus a concave function | [Rataj and Zajíček](https://arxiv.org/abs/0902.1414) do this on convex surfaces, in a chart. |
| Hellinger–Kantorovich flows of internal energies over compact convex sets | Known: Laschos and Mielke. `hellinger_kantorovich` treats all energies for diameter less than $\pi/2$, and allows the zero measure as initial point if it is in the closure of the domain. |
| Norms that admit EVI flows are Euclidean | Known in other forms: [von Renesse and Tölle](https://doi.org/10.1016/j.jmaa.2011.06.080), under a hypothesis on the velocities of the curves; [Ohta and Sturm](https://arxiv.org/abs/1009.2312) for the heat flow. Here one nonzero linear energy is enough, in dimension two, if the norm is strictly convex and differentiable away from zero. |

The other parts are results of the paper. This branch makes no further claim of priority.

## Differences from the paper

* The statements use the integrated form of the $\mathrm{EVI}$. The paper uses the pointwise form. For these energies the two are equivalent (Muratori and Savaré, Theorem 3.3). `affine_energy` uses the pointwise form.
* The Hellinger–Kantorovich distance is defined by plans on the cone. The library proves that this agrees with the entropy-transport problem ([Liero, Mielke and Savaré](https://doi.org/10.1007/s00222-017-0759-8)).
* Proposition 6.2 also gives a formula for the split. Theorem 8.5 also gives the joint comparison of Ambrosio, Gigli and Savaré and allows steps of varying size. Proposition 8.9 also says that the angle inequality fails on two consecutive exact steps. These parts are not among the seven statements. In place of the last one, `affine_energy` shows that, if the norm is not Euclidean, no ball has a split with the angle inequality of Theorem 2.1 and $\lambda\le0$.
* The library proves further main results of the paper that are not among the seven statements: the finite-chain comparison (Theorem 2.3), the failure of the classical tests on the soap-film cone (Theorem 4.1), comparison curves that are not geodesics (Theorem 7.3), and the failure of the split near Dirac masses over the hyperbolic plane (Theorem 8.2).
* Not formalized at all: the surface of mixed curvature (Theorem 7.5) and the statements about it (Theorem 7.6(4), Proposition 8.6), and the examples on hyperbolic half-planes.

## Check it

Lean 4.35.0 and Mathlib v4.35.0 are pinned. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
echo 'import Solution
#print axioms SquaredDistance.spatial_split' > /tmp/ax.lean && lake env lean /tmp/ax.lean
```

The only `sorry`s are the seven in `Challenge.lean`. The proofs depend on `propext`, `Classical.choice` and `Quot.sound`.

## About this branch

The branch contains only the 555 library modules that the seven theorems need, from `CurvatureSign` (175), `EVIPaper` (268), `GradientFlows` (105) and `MetricFlows` (7). They are unchanged. The [`main`](https://github.com/artnoage/lean_for_optimal_transport) branch has the whole library and says what else is formalized.

## How it was made

Author: Vaios Laschos. The problem, the approach and the direction are his. The proofs were worked out with AI assistants under his direction: Claude (Anthropic), Codex (OpenAI) and Gemini (Google). The assistants formalized the results, checked one another, and helped with the text and the figures of the paper. The author takes responsibility for the results. No independent human expert has reviewed the formalization. The licence is [CC0 1.0](LICENSE).
