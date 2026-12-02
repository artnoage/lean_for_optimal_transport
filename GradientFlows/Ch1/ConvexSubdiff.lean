module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch1.Slopes
public import GradientFlows.Ch1.GlobalSlopeUpperGradient

/-!
# AGS Chapter 1.4: Fréchet subdifferential, minimal section, and Proposition 1.4.4

Formalises `AGS-1.4.0` ((1.4.7)–(1.4.9)) and `AGS-1.4.4` (Proposition 1.4.4, (1.4.16)–(1.4.19))
for functionals `φ : B → (-∞, +∞]` on a real normed/Banach space `B`.

## Main definitions
* `frechetSubdiff φ v` : the Fréchet subdifferential `∂φ(v) ⊆ StrongDual ℝ B` (AGS (1.4.7)).
* `subdiffNorm φ v` : `inf {‖ξ‖_* : ξ ∈ ∂φ(v)}` in `[0, +∞]`, equal to `⊤` outside `D(∂φ)`.
* `minimalSection φ v` : the set `∂°φ(v)` of elements of minimal dual norm in `∂φ(v)`.

## Main theorems
* `mem_frechetSubdiff_iff` : `ε`–`δ` characterization of `ξ ∈ ∂φ(v)` for `NeverBot φ`.
* `convex_frechetSubdiff`, `isClosed_frechetSubdiff` : `∂φ(v)` is convex and strongly closed.
* `metricSlope_le_norm_of_mem_frechetSubdiff`, `metricSlope_le_subdiffNorm` :
  `|∂φ|(v) ≤ ‖∂°φ(v)‖_*` (AGS (1.4.9)).
* `mem_frechetSubdiff_iff_convex` : for convex `φ`, Fréchet = convex subdifferential
  (AGS Proposition 1.4.4, (1.4.16)).
* `isClosed_frechetSubdiff_weakDual` : for convex `φ`, `∂φ(v)` is weak*-closed (AGS (1.4.8)).
* `frechetSubdiff_graph_seqClosed` : for convex lsc `φ` on a Banach space, the graph of `∂φ` is
  sequentially strong–weak* closed with energy convergence `φ(v_n) → φ(v)` (AGS (1.4.17)).
* `metricSlope_eq_globalSlope_of_convex` : for convex `φ`, `|∂φ|(v) = l_φ(v)` (AGS (1.4.19)).
* `exists_mem_frechetSubdiff_norm_le_globalSlope`, `metricSlope_eq_subdiffNorm_of_convex`,
  `nonempty_minimalSection_of_convex` : via geometric Hahn–Banach,
  `|∂φ|(v) = min {‖ξ‖_* : ξ ∈ ∂φ(v)} = ‖∂°φ(v)‖_* = l_φ(v)` (AGS (1.4.18)–(1.4.19)).

## Representation notes
* Convexity of `φ : B → (-∞, +∞]` is stated directly via Mathlib's
  `ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)`, which under `NeverBot φ` is equivalent to
  convexity of the epigraph `{(x, r) : φ x ≤ r}`.
* `[CompleteSpace B]` and `LowerSemicontinuous φ` are assumed only where needed
  (`frechetSubdiff_graph_seqClosed`, via Banach–Steinhaus); (1.4.16), (1.4.18), and (1.4.19)
  hold on any real normed space without completeness or lower semicontinuity.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2

section NormedSpace

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-! ### `AGS-1.4.0`: Fréchet subdifferential and minimal section ((1.4.7)–(1.4.9)) -/

/-- **AGS (1.4.7), Fréchet subdifferential.**
`ξ ∈ ∂φ(v)` iff `v ∈ dom φ` and
`liminf_{w → v, w ≠ v} (φ(w) - (φ(v) + ⟨ξ, w - v⟩)) / ‖w - v‖ ≥ 0`. -/
def frechetSubdiff (φ : B → EReal) (v : B) : Set (StrongDual ℝ B) :=
  {ξ | v ∈ dom φ ∧
    0 ≤ Filter.liminf
      (fun w => (φ w - (φ v + (ξ (w - v) : EReal))) / ((‖w - v‖ : ℝ) : EReal))
      (𝓝[≠] v)}

/-- The infimal dual norm `inf {‖ξ‖_* : ξ ∈ ∂φ(v)}` in `[0, +∞]`, extended by `+∞` when
`∂φ(v) = ∅` (AGS p. 34). -/
noncomputable def subdiffNorm (φ : B → EReal) (v : B) : EReal :=
  ⨅ ξ ∈ frechetSubdiff φ v, ((‖ξ‖ : ℝ) : EReal)

/-- **AGS p. 33, minimal section `∂°φ(v)`.** The elements of minimal dual norm in `∂φ(v)`. -/
def minimalSection (φ : B → EReal) (v : B) : Set (StrongDual ℝ B) :=
  {ξ ∈ frechetSubdiff φ v | ∀ η ∈ frechetSubdiff φ v, ‖ξ‖ ≤ ‖η‖}

theorem mem_dom_of_mem_frechetSubdiff {φ : B → EReal} {v : B} {ξ : StrongDual ℝ B}
    (hξ : ξ ∈ frechetSubdiff φ v) : v ∈ dom φ :=
  hξ.1

theorem subdiffNorm_nonneg (φ : B → EReal) (v : B) : 0 ≤ subdiffNorm φ v :=
  le_iInf fun _ => le_iInf fun _ => EReal.coe_nonneg.2 (norm_nonneg _)

theorem subdiffNorm_le_of_mem {φ : B → EReal} {v : B} {ξ : StrongDual ℝ B}
    (hξ : ξ ∈ frechetSubdiff φ v) : subdiffNorm φ v ≤ ((‖ξ‖ : ℝ) : EReal) :=
  iInf₂_le ξ hξ

theorem subdiffNorm_eq_top_of_empty {φ : B → EReal} {v : B} (h : frechetSubdiff φ v = ∅) :
    subdiffNorm φ v = ⊤ := by
  simp [subdiffNorm, h]

theorem norm_eq_subdiffNorm_of_mem_minimalSection {φ : B → EReal} {v : B} {ξ : StrongDual ℝ B}
    (hξ : ξ ∈ minimalSection φ v) : ((‖ξ‖ : ℝ) : EReal) = subdiffNorm φ v := by
  refine le_antisymm ?_ (subdiffNorm_le_of_mem hξ.1)
  exact le_iInf fun η => le_iInf fun hη => EReal.coe_le_coe_iff.2 (hξ.2 η hη)

private theorem ereal_top_div_coe_pos {d : ℝ} (hd : 0 < d) :
    (⊤ : EReal) / (d : EReal) = ⊤ := by
  change (⊤ : EReal) * ((d : EReal))⁻¹ = ⊤
  have hpos : (0 : EReal) < ((d : EReal))⁻¹ := by
    rw [← EReal.coe_inv]
    exact EReal.coe_pos.2 (inv_pos.2 hd)
  exact EReal.top_mul_of_pos hpos

private theorem ereal_coe_max (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

/-- Equivalent `ε`–`δ` characterization of the Fréchet subdifferential (for `NeverBot φ`):
`ξ ∈ ∂φ(v)` iff `v ∈ dom φ` and for every `ε > 0`, eventually near `v`,
`φ(v) + ⟨ξ, w - v⟩ - ε ‖w - v‖ ≤ φ(w)`. -/
theorem mem_frechetSubdiff_iff {φ : B → EReal} (hnb : NeverBot φ) {v : B}
    {ξ : StrongDual ℝ B} :
    ξ ∈ frechetSubdiff φ v ↔
      v ∈ dom φ ∧ ∀ ε : ℝ, 0 < ε →
        ∀ᶠ w in 𝓝 v, (((φ v).toReal + ξ (w - v) - ε * ‖w - v‖ : ℝ) : EReal) ≤ φ w := by
  constructor
  · rintro ⟨hv, hlim⟩
    refine ⟨hv, fun ε hε => ?_⟩
    have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
    have hlt : ((-ε : ℝ) : EReal) < 0 := EReal.coe_lt_coe_iff.2 (neg_lt_zero.2 hε)
    rw [Filter.le_liminf_iff] at hlim
    have hev := hlim ((-ε : ℝ) : EReal) hlt
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw
    by_cases hwv : w = v
    · subst hwv
      simp only [sub_self, map_zero, add_zero, norm_zero, mul_zero, sub_zero]
      exact le_of_eq hv_eq.symm
    · have hnorm : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
      have hw' := hw hwv
      by_cases hwdom : w ∈ dom φ
      · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
        rw [hv_eq, hw_eq, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_div,
          EReal.coe_lt_coe_iff] at hw'
        have h1 := (lt_div_iff₀ hnorm).1 hw'
        rw [hw_eq, EReal.coe_le_coe_iff]
        linarith
      · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
        rw [hwtop]
        exact le_top
  · rintro ⟨hv, hε⟩
    refine ⟨hv, ?_⟩
    have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
    rw [Filter.le_liminf_iff]
    intro y hy
    by_cases hybot : y = ⊥
    · subst hybot
      refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hw => ?_)
      have hnorm : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
      by_cases hwdom : w ∈ dom φ
      · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
        rw [hv_eq, hw_eq, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_div]
        exact EReal.bot_lt_coe _
      · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
        rw [hv_eq, hwtop, ← EReal.coe_add, EReal.top_sub_coe, ereal_top_div_coe_pos hnorm]
        exact bot_lt_top
    · have hytop : y ≠ ⊤ := ne_of_lt (hy.trans (EReal.coe_lt_top 0))
      set r : ℝ := y.toReal
      have hy_eq : y = (r : EReal) := (EReal.coe_toReal hytop hybot).symm
      have hrneg : r < 0 := by
        rw [hy_eq] at hy
        exact EReal.coe_lt_coe_iff.1 hy
      set ε : ℝ := -r / 2 with hε_def
      have hεpos : 0 < ε := by linarith [hε_def]
      have hev := hε ε hεpos
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hev] with w hw hwv
      have hnorm : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
      by_cases hwdom : w ∈ dom φ
      · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
        rw [hw_eq, EReal.coe_le_coe_iff] at hw
        rw [hy_eq, hv_eq, hw_eq, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_div,
          EReal.coe_lt_coe_iff, lt_div_iff₀ hnorm]
        have : r < -ε := by linarith [hε_def]
        nlinarith
      · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
        rw [hy_eq, hv_eq, hwtop, ← EReal.coe_add, EReal.top_sub_coe, ereal_top_div_coe_pos hnorm]
        exact EReal.coe_lt_top r

/-- **AGS p. 33:** `∂φ(v)` is convex. -/
theorem convex_frechetSubdiff {φ : B → EReal} (hnb : NeverBot φ) (v : B) :
    Convex ℝ (frechetSubdiff φ v) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  rw [mem_frechetSubdiff_iff hnb] at hξ₁ hξ₂ ⊢
  refine ⟨hξ₁.1, fun ε hε => ?_⟩
  filter_upwards [hξ₁.2 ε hε, hξ₂.2 ε hε] with w hw₁ hw₂
  by_cases hwdom : w ∈ dom φ
  · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
    rw [hw_eq, EReal.coe_le_coe_iff] at hw₁ hw₂ ⊢
    change (φ v).toReal + (a * ξ₁ (w - v) + b * ξ₂ (w - v)) - ε * ‖w - v‖ ≤ (φ w).toReal
    have h1 := mul_le_mul_of_nonneg_left hw₁ ha
    have h2 := mul_le_mul_of_nonneg_left hw₂ hb
    have h3 : (a + b) * (φ v).toReal = (φ v).toReal := by rw [hab, one_mul]
    have h4 : (a + b) * (φ w).toReal = (φ w).toReal := by rw [hab, one_mul]
    have h5 : (a + b) * (ε * ‖w - v‖) = ε * ‖w - v‖ := by rw [hab, one_mul]
    linarith
  · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
    rw [hwtop]
    exact le_top

/-- **AGS p. 33:** `∂φ(v)` is strongly closed in `StrongDual ℝ B`. -/
theorem isClosed_frechetSubdiff {φ : B → EReal} (hnb : NeverBot φ) (v : B) :
    IsClosed (frechetSubdiff φ v) := by
  rw [← isSeqClosed_iff_isClosed]
  intro ξn ξ hmem htend
  have hv : v ∈ dom φ := (hmem 0).1
  rw [mem_frechetSubdiff_iff hnb]
  refine ⟨hv, fun ε hε => ?_⟩
  have hnorm : ∀ᶠ n in atTop, ‖ξn n - ξ‖ < ε / 2 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 htend).eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨n, hn⟩ := hnorm.exists
  have hmem_n := ((mem_frechetSubdiff_iff hnb).1 (hmem n)).2 (ε / 2) (half_pos hε)
  filter_upwards [hmem_n] with w hw
  by_cases hwdom : w ∈ dom φ
  · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
    rw [hw_eq, EReal.coe_le_coe_iff] at hw ⊢
    have hdiff : ξ (w - v) - ξn n (w - v) ≤ ‖ξn n - ξ‖ * ‖w - v‖ := by
      have h1 : |((ξn n - ξ) (w - v))| ≤ ‖ξn n - ξ‖ * ‖w - v‖ :=
        (ξn n - ξ).le_opNorm (w - v)
      have h2 := neg_le_of_abs_le h1
      change -(‖ξn n - ξ‖ * ‖w - v‖) ≤ ξn n (w - v) - ξ (w - v) at h2
      linarith
    have hmul : ‖ξn n - ξ‖ * ‖w - v‖ ≤ (ε / 2) * ‖w - v‖ :=
      mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
    linarith
  · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
    rw [hwtop]
    exact le_top

/-- **AGS (1.4.9) (per-subgradient form):** for every `ξ ∈ ∂φ(v)`, `|∂φ|(v) ≤ ‖ξ‖_*`. -/
theorem metricSlope_le_norm_of_mem_frechetSubdiff {φ : B → EReal} (hnb : NeverBot φ) {v : B}
    {ξ : StrongDual ℝ B} (hξ : ξ ∈ frechetSubdiff φ v) :
    metricSlope φ v ≤ ((‖ξ‖ : ℝ) : EReal) := by
  obtain ⟨hv, hε⟩ := (mem_frechetSubdiff_iff hnb).1 hξ
  have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
  rw [metricSlope_eq_of_mem_dom hv]
  refine max_le (EReal.coe_nonneg.2 (norm_nonneg ξ)) ?_
  rw [Filter.limsup_le_iff]
  intro b hb
  by_cases hbtop : b = ⊤
  · subst hbtop
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun w hwv => ?_
    by_cases hwdom : w ∈ dom φ
    · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
      rw [hv_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div]
      exact EReal.coe_lt_top _
    · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
      have hsub : φ v - φ w = ⊥ := by rw [hv_eq, hwtop]; rfl
      rw [hsub, max_eq_right bot_le, EReal.zero_div]
      exact EReal.coe_lt_top 0
  · have hbbot : b ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hb)
    set r : ℝ := b.toReal
    have hb_eq : b = (r : EReal) := (EReal.coe_toReal hbtop hbbot).symm
    have hlt : ‖ξ‖ < r := by
      rw [hb_eq, EReal.coe_lt_coe_iff] at hb
      exact hb
    set ε : ℝ := (r - ‖ξ‖) / 2 with hε_def
    have hεpos : 0 < ε := half_pos (sub_pos.2 hlt)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hε ε hεpos] with w hw hwv
    have hnorm : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
    have hdist : dist v w = ‖w - v‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdist, hb_eq]
    by_cases hwdom : w ∈ dom φ
    · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
      rw [hw_eq, EReal.coe_le_coe_iff] at hw
      have hξ_bd : -(ξ (w - v)) ≤ ‖ξ‖ * ‖w - v‖ := by
        have := neg_le_of_abs_le (ξ.le_opNorm (w - v))
        linarith
      have hsub : (φ v).toReal - (φ w).toReal ≤ (‖ξ‖ + ε) * ‖w - v‖ := by linarith
      have hmax : max ((φ v).toReal - (φ w).toReal) 0 ≤ (‖ξ‖ + ε) * ‖w - v‖ :=
        max_le hsub (mul_nonneg (by positivity) (norm_nonneg _))
      have hdiv : max ((φ v).toReal - (φ w).toReal) 0 / ‖w - v‖ < r := by
        rw [div_lt_iff₀ hnorm]
        have : ‖ξ‖ + ε < r := by linarith [hε_def]
        nlinarith
      rw [hv_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div,
        EReal.coe_lt_coe_iff]
      exact hdiv
    · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
      have hsub : φ v - φ w = ⊥ := by rw [hv_eq, hwtop]; rfl
      rw [hsub, max_eq_right bot_le, EReal.zero_div]
      exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_lt (norm_nonneg ξ) hlt)

/-- **AGS (1.4.9):** `|∂φ|(v) ≤ ‖∂°φ(v)‖_*` for every `v ∈ B`. -/
theorem metricSlope_le_subdiffNorm {φ : B → EReal} (hnb : NeverBot φ) (v : B) :
    metricSlope φ v ≤ subdiffNorm φ v :=
  le_iInf fun _ => le_iInf fun hξ => metricSlope_le_norm_of_mem_frechetSubdiff hnb hξ

/-! ### `AGS-1.4.4`: Proposition 1.4.4 — Slope and subdifferential of convex functions -/

/-- **AGS Proposition 1.4.4, (1.4.16):** for a convex functional `φ : B → (-∞, +∞]` and
`v ∈ dom φ`, the Fréchet subdifferential coincides with the convex subdifferential. -/
theorem mem_frechetSubdiff_iff_convex {φ : B → EReal} (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) {v : B} (hv : v ∈ dom φ)
    {ξ : StrongDual ℝ B} :
    ξ ∈ frechetSubdiff φ v ↔ ∀ w : B, φ v + (ξ (w - v) : EReal) ≤ φ w := by
  have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
  constructor
  · intro hξ w
    by_cases hwdom : w ∈ dom φ
    · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
      rw [hv_eq, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      by_cases hwv : w = v
      · subst hwv; simp
      · obtain ⟨-, hε⟩ := (mem_frechetSubdiff_iff hnb).1 hξ
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        have hnorm : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
        set ε : ℝ := δ / ‖w - v‖
        have hεpos : 0 < ε := div_pos hδ hnorm
        have htend : Tendsto (fun t : ℝ => (1 - t) • v + t • w) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
          have hcont : Continuous (fun t : ℝ => (1 - t) • v + t • w) :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            (((φ v).toReal + ξ (((1 - t) • v + t • w) - v) -
              ε * ‖((1 - t) • v + t • w) - v‖ : ℝ) : EReal) ≤ φ ((1 - t) • v + t • w) :=
          htend.eventually (hε ε hεpos)
        have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
          Ioo_mem_nhdsGT zero_lt_one
        obtain ⟨t, ht1, ht0, htlt1⟩ := (hev1.and hev2).exists
        have h1mt : 0 ≤ 1 - t := by linarith
        have hwt_dom : (1 - t) • v + t • w ∈ dom φ :=
          hconv.1 hv hwdom h1mt ht0.le (by ring)
        have hwt_eq : φ ((1 - t) • v + t • w) = ((φ ((1 - t) • v + t • w)).toReal : EReal) :=
          (EReal.coe_toReal hwt_dom.ne (hnb _)).symm
        rw [hwt_eq, EReal.coe_le_coe_iff] at ht1
        have hdiff_eq : ((1 - t) • v + t • w) - v = t • (w - v) := by
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [hdiff_eq, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht0.le] at ht1
        have hcv := hconv.2 hv hwdom h1mt ht0.le (by ring)
        simp only [smul_eq_mul] at hcv
        have hcomb : (φ v).toReal + t * ξ (w - v) - ε * (t * ‖w - v‖) ≤
            (1 - t) * (φ v).toReal + t * (φ w).toReal := ht1.trans hcv
        have hε_mul : ε * ‖w - v‖ = δ := div_mul_cancel₀ δ hnorm.ne'
        have hlin : t * ((φ v).toReal + ξ (w - v)) ≤ t * ((φ w).toReal + δ) := by
          nlinarith
        exact le_of_mul_le_mul_left hlin ht0
    · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
      rw [hwtop]
      exact le_top
  · intro hall
    rw [mem_frechetSubdiff_iff hnb]
    refine ⟨hv, fun ε hε => Eventually.of_forall fun w => ?_⟩
    refine le_trans ?_ (hall w)
    conv_rhs => rw [hv_eq]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have : 0 ≤ ε * ‖w - v‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith

/-- **AGS (1.4.8) for convex functionals:** for a convex functional `φ : B → (-∞, +∞]`,
`∂φ(v)` is weak*-closed in `WeakDual ℝ B`. -/
theorem isClosed_frechetSubdiff_weakDual {φ : B → EReal} (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) (v : B) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹' frechetSubdiff φ v) := by
  by_cases hv : v ∈ dom φ
  · have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹' frechetSubdiff φ v =
        ⋂ w ∈ dom φ, {ξ : WeakDual ℝ B | (φ v).toReal + ξ (w - v) ≤ (φ w).toReal} := by
      ext ξ
      simp only [mem_preimage, mem_iInter, mem_ofPred_eq]
      rw [mem_frechetSubdiff_iff_convex hnb hconv hv]
      have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      constructor
      · intro h w hw
        have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
        have := h w
        rw [hv_eq, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
        exact this
      · intro h w
        by_cases hw : w ∈ dom φ
        · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
          rw [hv_eq, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
          exact h w hw
        · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hw
          rw [hwtop]
          exact le_top
    rw [heq]
    refine isClosed_biInter fun w _ => ?_
    exact isClosed_le (continuous_const.add (WeakDual.eval_continuous (w - v))) continuous_const
  · have hemp : frechetSubdiff φ v = ∅ := by
      ext ξ
      simp only [mem_empty_iff_false, iff_false]
      exact fun h => hv h.1
    rw [hemp, preimage_empty]
    exact isClosed_empty

/-- **AGS Proposition 1.4.4, (1.4.19):** for a convex functional `φ : B → (-∞, +∞]`,
the local and global slopes coincide everywhere: `|∂φ|(v) = l_φ(v)`. -/
theorem metricSlope_eq_globalSlope_of_convex {φ : B → EReal} (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) (v : B) :
    metricSlope φ v = globalSlope φ v := by
  refine le_antisymm (metricSlope_le_globalSlope φ v) ?_
  by_cases hv : v ∈ dom φ
  · rw [globalSlope_le_iff hv]
    intro w
    by_cases hwv : w = v
    · rw [hwv, slopeQuotient_self]
      exact metricSlope_nonneg φ v
    have hdist : 0 < dist v w := dist_pos.2 (Ne.symm hwv)
    rw [slopeQuotient_eq_of_ne hwv]
    by_cases hwdom : w ∈ dom φ
    · have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hwdom.ne (hnb w)).symm
      set q : ℝ := max ((φ v).toReal - (φ w).toReal) 0 / dist v w with hq_def
      have hq_eq : max (φ v - φ w) 0 / ((dist v w : ℝ) : EReal) = (q : EReal) := by
        rw [hv_eq, hw_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div]
      rw [hq_eq, metricSlope_eq_of_mem_dom hv]
      refine le_trans ?_ (le_max_right _ _)
      refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, hvV, hVU⟩ := hU
      have hcont : Continuous (fun t : ℝ => (1 - t) • v + t • w) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hVmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 - t) • v + t • w ∈ V := by
        have htend : Tendsto (fun t : ℝ => (1 - t) • v + t • w) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
          simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        exact htend.eventually (hVopen.mem_nhds hvV)
      obtain ⟨t, htV, ht0, htlt1⟩ := (hVmem.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      set wt : B := (1 - t) • v + t • w
      have hwt_ne : wt ≠ v := by
        intro heq
        have hdiff : wt - v = t • (w - v) := by
          show (1 - t) • v + t • w - v = t • (w - v)
          rw [sub_smul, one_smul, smul_sub]
          abel
        have h0' : t • (w - v) = 0 := by rw [← hdiff, heq, sub_self]
        rcases smul_eq_zero.1 h0' with rfl | hsub0
        · exact lt_irrefl _ ht0
        · exact hwv (sub_eq_zero.1 hsub0)
      refine ⟨wt, hVU ⟨htV, hwt_ne⟩, ?_⟩
      have h1mt : 0 ≤ 1 - t := by linarith
      have hwt_dom : wt ∈ dom φ := hconv.1 hv hwdom h1mt ht0.le (by ring)
      have hwt_eq : φ wt = ((φ wt).toReal : EReal) := (EReal.coe_toReal hwt_dom.ne (hnb wt)).symm
      have hcv := hconv.2 hv hwdom h1mt ht0.le (by ring)
      simp only [smul_eq_mul] at hcv
      have hsub_le : t * ((φ v).toReal - (φ w).toReal) ≤ (φ v).toReal - (φ wt).toReal := by
        linarith
      have hdist_wt : dist v wt = t * dist v w := by
        rw [dist_eq_norm, dist_eq_norm]
        have : v - wt = t • (v - w) := by
          show v - ((1 - t) • v + t • w) = t • (v - w)
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [this, norm_smul, Real.norm_of_nonneg ht0.le]
      rw [hv_eq, hwt_eq, ← EReal.coe_sub, ← EReal.coe_zero, ← ereal_coe_max, ← EReal.coe_div,
        EReal.coe_le_coe_iff, hq_def, hdist_wt]
      rw [div_le_div_iff₀ hdist (mul_pos ht0 hdist)]
      have hmax_mul : max ((φ v).toReal - (φ w).toReal) 0 * (t * dist v w) =
          max (t * ((φ v).toReal - (φ w).toReal)) 0 * dist v w := by
        rcases le_total ((φ v).toReal - (φ w).toReal) 0 with h | h
        · have h' : t * ((φ v).toReal - (φ w).toReal) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le h
          simp [max_eq_right h, max_eq_right h']
        · have h' : 0 ≤ t * ((φ v).toReal - (φ w).toReal) := mul_nonneg ht0.le h
          rw [max_eq_left h, max_eq_left h']
          ring
      rw [hmax_mul]
      exact mul_le_mul_of_nonneg_right (max_le_max_right 0 hsub_le) hdist.le
    · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hwdom
      have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      have hsub : φ v - φ w = ⊥ := by rw [hv_eq, hwtop]; rfl
      rw [hsub, max_eq_right bot_le, EReal.zero_div]
      exact metricSlope_nonneg φ v
  · rw [globalSlope_of_not_mem_dom φ hv, metricSlope_of_not_mem_dom φ hv]

/-- **AGS Proposition 1.4.4 (Hahn–Banach core, p. 36):** if `φ : B → (-∞, +∞]` is convex and
`l_φ(v) < ∞`, there exists `ξ ∈ ∂φ(v)` with `‖ξ‖_* ≤ l_φ(v)`. -/
theorem exists_mem_frechetSubdiff_norm_le_globalSlope {φ : B → EReal} (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) {v : B}
    (hfin : globalSlope φ v < ⊤) :
    ∃ ξ ∈ frechetSubdiff φ v, ‖ξ‖ ≤ (globalSlope φ v).toReal := by
  have hv : v ∈ dom φ := mem_dom_of_globalSlope_lt_top hfin
  set L : ℝ := (globalSlope φ v).toReal with hL_def
  have hL_nonneg : 0 ≤ L := EReal.toReal_nonneg (globalSlope_nonneg φ v)
  let S : Set (B × ℝ) := {p | p.2 < -L * ‖p.1‖}
  let T : Set (B × ℝ) := {p | v + p.1 ∈ dom φ ∧ (φ (v + p.1)).toReal - (φ v).toReal ≤ p.2}
  have hS_open : IsOpen S :=
    isOpen_lt continuous_snd (continuous_const.mul continuous_fst.norm)
  have hS_conv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    show a * p.2 + b * q.2 < -L * ‖a • p.1 + b • q.1‖
    have htri : ‖a • p.1 + b • q.1‖ ≤ a * ‖p.1‖ + b * ‖q.1‖ := by
      calc ‖a • p.1 + b • q.1‖ ≤ ‖a • p.1‖ + ‖b • q.1‖ := norm_add_le _ _
        _ = a * ‖p.1‖ + b * ‖q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hneg : -L * (a * ‖p.1‖ + b * ‖q.1‖) ≤ -L * ‖a • p.1 + b • q.1‖ := by nlinarith
    have hstrict : a * p.2 + b * q.2 < a * (-L * ‖p.1‖) + b * (-L * ‖q.1‖) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa [S] using hq
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa [S] using hp
        · exact add_lt_add (mul_lt_mul_of_pos_left hp ha') (mul_lt_mul_of_pos_left hq hb')
    linarith
  have hT_conv : Convex ℝ T := by
    intro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
    have hsum : v + (a • p.1 + b • q.1) = a • (v + p.1) + b • (v + q.1) := by
      calc v + (a • p.1 + b • q.1)
          = (a + b) • v + (a • p.1 + b • q.1) := by rw [hab, one_smul]
        _ = a • (v + p.1) + b • (v + q.1) := by rw [add_smul, smul_add, smul_add]; abel
    refine ⟨hsum ▸ hconv.1 hp1 hq1 ha hb hab, ?_⟩
    have hcv := hconv.2 hp1 hq1 ha hb hab
    simp only [smul_eq_mul] at hcv
    show (φ (v + (a • p.1 + b • q.1))).toReal - (φ v).toReal ≤ a * p.2 + b * q.2
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left hp2 ha
    have h2 := mul_le_mul_of_nonneg_left hq2 hb
    have h3 : (a + b) * (φ v).toReal = (φ v).toReal := by rw [hab, one_mul]
    linarith
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro p hpS ⟨hpT1, hpT2⟩
    change p.2 < -L * ‖p.1‖ at hpS
    have hbd := toReal_sub_le_globalSlope_mul_dist hnb hfin hpT1
    have hdist : dist v (v + p.1) = ‖p.1‖ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    rw [hdist, ← hL_def] at hbd
    linarith
  obtain ⟨f, u, hS_lt, hT_ge⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  have h0T : (0 : B × ℝ) ∈ T := by simp [T, hv]
  have hu_le : u ≤ 0 := by
    have := hT_ge 0 h0T
    simpa using this
  have hβ_pos : 0 < f (0, 1) := by
    by_contra hle
    push Not at hle
    have hneg1 : ((0 : B), (-1 : ℝ)) ∈ S := by simp [S]
    have hlt := hS_lt (0, -1) hneg1
    have hval : f (0, -1) = -f (0, 1) := by
      have : ((0 : B), (-1 : ℝ)) = -((0 : B), (1 : ℝ)) := by ext <;> simp
      rw [this, map_neg]
    rw [hval] at hlt
    have h0S_u : u ≤ 0 := hu_le
    -- For every t > 0, (0, -t) ∈ S gives -t * f (0, 1) < u ≤ 0
    have hpos : ∀ t : ℝ, 0 < t → -t * f (0, 1) < u := by
      intro t ht
      have htS : ((0 : B), (-t : ℝ)) ∈ S := by simp [S, ht]
      have := hS_lt (0, -t) htS
      have hscale : ((0 : B), (-t : ℝ)) = (-t) • ((0 : B), (1 : ℝ)) := by ext <;> simp
      rw [hscale, map_smul, smul_eq_mul] at this
      exact this
    linarith [hpos 1 one_pos]
  have hu_eq : u = 0 := by
    refine le_antisymm hu_le ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ht : 0 < ε / f (0, 1) := div_pos hε hβ_pos
    have hmem : ((0 : B), -(ε / f (0, 1))) ∈ S := by simp [S, ht]
    have hlt := hS_lt (0, -(ε / f (0, 1))) hmem
    have hscale : ((0 : B), -(ε / f (0, 1))) = (-(ε / f (0, 1))) • ((0 : B), (1 : ℝ)) := by
      ext <;> simp
    rw [hscale, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ ε hβ_pos.ne'] at hlt
    linarith
  set β : ℝ := f (0, 1) with hβ_def
  set η : StrongDual ℝ B := f.comp (ContinuousLinearMap.inl ℝ B ℝ)
  set ξ : StrongDual ℝ B := (-β⁻¹) • η
  have hf_decomp : ∀ (w : B) (r : ℝ), f (w, r) = η w + β * r := by
    intro w r
    have : (w, r) = ContinuousLinearMap.inl ℝ B ℝ w + r • ((0 : B), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
    simp [η, hβ_def, mul_comm]
  have hξ_mem : ξ ∈ frechetSubdiff φ v := by
    rw [mem_frechetSubdiff_iff_convex hnb hconv hv]
    intro w
    by_cases hw : w ∈ dom φ
    · have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
      have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
      rw [hv_eq, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hmemT : (w - v, (φ w).toReal - (φ v).toReal) ∈ T := by
        simp [T, hw]
      have hge := hT_ge _ hmemT
      rw [hu_eq, hf_decomp] at hge
      have hξ_eval : ξ (w - v) = -β⁻¹ * η (w - v) := rfl
      rw [hξ_eval]
      have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hβ_pos.le)
      have hinv : β⁻¹ * (β * ((φ w).toReal - (φ v).toReal)) = (φ w).toReal - (φ v).toReal := by
        field_simp [hβ_pos.ne']
      linarith
    · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hw
      rw [hwtop]
      exact le_top
  refine ⟨ξ, hξ_mem, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound ξ hL_nonneg fun w => ?_
  have hle_pos : ∀ z : B, ξ z ≤ L * ‖z‖ := by
    intro z
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmemS : (-z, -L * ‖z‖ - ε) ∈ S := by
      show -L * ‖z‖ - ε < -L * ‖-z‖
      rw [norm_neg]
      linarith
    have hlt := hS_lt _ hmemS
    rw [hu_eq, hf_decomp, map_neg] at hlt
    have hmul : β⁻¹ * (-η z + β * (-L * ‖z‖ - ε)) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.2 hβ_pos) hlt
    have hξz : ξ z = -β⁻¹ * η z := rfl
    have hcancel : β⁻¹ * (β * (-L * ‖z‖ - ε)) = -L * ‖z‖ - ε := by
      field_simp [hβ_pos.ne']
    rw [mul_add, hcancel] at hmul
    linarith
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, hle_pos w⟩
  have := hle_pos (-w)
  rw [map_neg, norm_neg] at this
  linarith

/-- **AGS Proposition 1.4.4, (1.4.18):** for a convex functional `φ : B → (-∞, +∞]`,
`|∂φ|(v) = inf {‖ξ‖_* : ξ ∈ ∂φ(v)} = ‖∂°φ(v)‖_*` for every `v ∈ B`. -/
theorem metricSlope_eq_subdiffNorm_of_convex {φ : B → EReal} (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) (v : B) :
    metricSlope φ v = subdiffNorm φ v := by
  refine le_antisymm (metricSlope_le_subdiffNorm hnb v) ?_
  rw [metricSlope_eq_globalSlope_of_convex hnb hconv v]
  by_cases hfin : globalSlope φ v < ⊤
  · obtain ⟨ξ, hξ, hnorm⟩ := exists_mem_frechetSubdiff_norm_le_globalSlope hnb hconv hfin
    refine (subdiffNorm_le_of_mem hξ).trans ?_
    have hgl_ne_bot : globalSlope φ v ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (globalSlope_nonneg φ v))
    rw [← EReal.coe_toReal hfin.ne hgl_ne_bot, EReal.coe_le_coe_iff]
    exact hnorm
  · have htop : globalSlope φ v = ⊤ := by rwa [not_lt, top_le_iff] at hfin
    rw [htop]
    exact le_top

/-- **AGS Proposition 1.4.4, attainment of the minimum in (1.4.18):** for a convex functional
`φ : B → (-∞, +∞]`, whenever `|∂φ|(v) < ∞` the minimal section `∂°φ(v)` is nonempty, i.e.,
`min {‖ξ‖_* : ξ ∈ ∂φ(v)}` is attained and equals `|∂φ|(v)`. -/
theorem nonempty_minimalSection_of_convex {φ : B → EReal} (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) {v : B}
    (hfin : metricSlope φ v < ⊤) :
    (minimalSection φ v).Nonempty := by
  rw [metricSlope_eq_globalSlope_of_convex hnb hconv v] at hfin
  obtain ⟨ξ, hξ, hnorm⟩ := exists_mem_frechetSubdiff_norm_le_globalSlope hnb hconv hfin
  refine ⟨ξ, hξ, fun η hη => ?_⟩
  have hle := metricSlope_le_norm_of_mem_frechetSubdiff hnb hη
  rw [metricSlope_eq_globalSlope_of_convex hnb hconv v] at hle
  have hgl_ne_bot : globalSlope φ v ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (globalSlope_nonneg φ v))
  rw [← EReal.coe_toReal hfin.ne hgl_ne_bot, EReal.coe_le_coe_iff] at hle
  exact hnorm.trans hle

end NormedSpace

section BanachSpace

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- **AGS Proposition 1.4.4, (1.4.17):** for a convex lower semicontinuous functional
`φ : B → (-∞, +∞]` on a Banach space `B`, the graph of `∂φ` is sequentially strong–weak*
closed, and energies converge along strongly–weakly* convergent sequences in the graph. -/
theorem frechetSubdiff_graph_seqClosed {φ : B → EReal} (hnb : NeverBot φ)
    (hlsc : LowerSemicontinuous φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal))
    {vn : ℕ → B} {v : B} {ξn : ℕ → StrongDual ℝ B} {ξ : StrongDual ℝ B}
    (hmem : ∀ n, ξn n ∈ frechetSubdiff φ (vn n))
    (hvn : Tendsto vn atTop (𝓝 v))
    (hξn : ∀ x : B, Tendsto (fun n => ξn n x) atTop (𝓝 (ξ x))) :
    ξ ∈ frechetSubdiff φ v ∧ Tendsto (fun n => φ (vn n)) atTop (𝓝 (φ v)) := by
  -- Step 1: Uniform norm bound on `ξn` by Banach–Steinhaus
  have hbd : ∃ C : ℝ, ∀ n, ‖ξn n‖ ≤ C := by
    refine banach_steinhaus fun x => ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hξn x)) 1 one_pos
    refine ⟨max (‖ξ x‖ + 1) (∑ k ∈ Finset.range N, ‖ξn k x‖), fun n => ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.single_le_sum (fun k _ => norm_nonneg (ξn k x))
        (Finset.mem_range.2 hn)) (le_max_right _ _)
    · push Not at hn
      have hdist := hN n hn
      rw [Real.dist_eq] at hdist
      have h1 : ‖ξn n x‖ ≤ ‖ξ x‖ + 1 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have := abs_sub_abs_le_abs_sub (ξn n x) (ξ x)
        linarith
      exact h1.trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hbd
  have hC_nonneg : 0 ≤ C := (norm_nonneg (ξn 0)).trans (hC 0)
  -- Step 2: Pairing convergence `ξn n (w - vn n) → ξ (w - v)` for every `w : B`
  have hpair : ∀ w : B, Tendsto (fun n => ξn n (w - vn n)) atTop (𝓝 (ξ (w - v))) := by
    intro w
    have hsplit : ∀ n, ξn n (w - vn n) = ξn n (w - v) + ξn n (v - vn n) := fun n => by
      rw [← map_add, sub_add_sub_cancel]
    simp_rw [hsplit]
    have h2 : Tendsto (fun n => ξn n (v - vn n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => (ξn n).le_opNorm (v - vn n) |>.trans
          (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) ?_
      have hv0 : Tendsto (fun n => ‖v - vn n‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.1 hvn
      simpa using hv0.const_mul C
    simpa using (hξn (w - v)).add h2
  -- Step 3: For every `w ∈ dom φ`, `φ v + ξ (w - v) ≤ φ w`
  have hsub_all : ∀ w ∈ dom φ, φ v ≤ (((φ w).toReal - ξ (w - v) : ℝ) : EReal) := by
    intro w hw
    have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
    have hineq : ∀ n, φ (vn n) ≤ (((φ w).toReal - ξn n (w - vn n) : ℝ) : EReal) := by
      intro n
      have hvn_dom : vn n ∈ dom φ := (hmem n).1
      have hvn_eq : φ (vn n) = ((φ (vn n)).toReal : EReal) :=
        (EReal.coe_toReal hvn_dom.ne (hnb (vn n))).symm
      have h1 := (mem_frechetSubdiff_iff_convex hnb hconv hvn_dom).1 (hmem n) w
      rw [hvn_eq, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [hvn_eq, EReal.coe_le_coe_iff]
      linarith
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hgt
    rw [EReal.coe_lt_coe_iff] at hM1
    have hupper : ∀ᶠ n in atTop,
        (((φ w).toReal - ξn n (w - vn n) : ℝ) : EReal) ≤ (M : EReal) := by
      have ht : Tendsto (fun n => (φ w).toReal - ξn n (w - vn n)) atTop
          (𝓝 ((φ w).toReal - ξ (w - v))) := tendsto_const_nhds.sub (hpair w)
      filter_upwards [ht.eventually (Iio_mem_nhds hM1)] with n hn
      exact EReal.coe_le_coe_iff.2 hn.le
    have hlsc_ev : ∀ᶠ n in atTop, (M : EReal) < φ (vn n) :=
      hvn.eventually (hlsc v (M : EReal) hM2)
    obtain ⟨n, h1, h2⟩ := (hlsc_ev.and hupper).exists
    exact not_le.2 h1 ((hineq n).trans h2)
  -- Step 4: `v ∈ dom φ` (apply Step 3 at `w = vn 0 ∈ dom φ`)
  have hv : v ∈ dom φ := by
    have h0 := hsub_all (vn 0) (hmem 0).1
    exact lt_of_le_of_lt h0 (EReal.coe_lt_top _)
  have hv_eq : φ v = ((φ v).toReal : EReal) := (EReal.coe_toReal hv.ne (hnb v)).symm
  -- Step 5: `ξ ∈ ∂φ(v)` by (1.4.16)
  have hξ : ξ ∈ frechetSubdiff φ v := by
    rw [mem_frechetSubdiff_iff_convex hnb hconv hv]
    intro w
    by_cases hw : w ∈ dom φ
    · have hw_eq : φ w = ((φ w).toReal : EReal) := (EReal.coe_toReal hw.ne (hnb w)).symm
      have h1 := hsub_all w hw
      rw [hv_eq, EReal.coe_le_coe_iff] at h1
      rw [hv_eq, hw_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    · have hwtop : φ w = ⊤ := by rwa [mem_dom, not_lt, top_le_iff] at hw
      rw [hwtop]
      exact le_top
  -- Step 6: Energy convergence `φ (vn n) → φ v`
  have hconv_val : Tendsto (fun n => (φ (vn n)).toReal) atTop (𝓝 (φ v).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hMpos : 0 < C + ‖ξ‖ + 1 := by linarith [norm_nonneg ξ]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hvn) (ε / (C + ‖ξ‖ + 1)) (div_pos hε hMpos)
    refine ⟨N, fun n hn => ?_⟩
    have hvn_dom : vn n ∈ dom φ := (hmem n).1
    have hvn_eq : φ (vn n) = ((φ (vn n)).toReal : EReal) :=
      (EReal.coe_toReal hvn_dom.ne (hnb (vn n))).symm
    have h1 := (mem_frechetSubdiff_iff_convex hnb hconv hv).1 hξ (vn n)
    rw [hv_eq, hvn_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have h2 := (mem_frechetSubdiff_iff_convex hnb hconv hvn_dom).1 (hmem n) v
    rw [hvn_eq, hv_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    have hξ_bd : |ξ (vn n - v)| ≤ ‖ξ‖ * ‖vn n - v‖ := ξ.le_opNorm (vn n - v)
    have hξn_bd : |ξn n (v - vn n)| ≤ C * ‖vn n - v‖ := by
      calc |ξn n (v - vn n)| ≤ ‖ξn n‖ * ‖v - vn n‖ := (ξn n).le_opNorm _
        _ = ‖ξn n‖ * ‖vn n - v‖ := by rw [norm_sub_rev]
        _ ≤ C * ‖vn n - v‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
    have habs : |(φ (vn n)).toReal - (φ v).toReal| ≤ (C + ‖ξ‖) * ‖vn n - v‖ := by
      rw [abs_le]
      have hξ1 := neg_le_of_abs_le hξ_bd
      have hξn1 := neg_le_of_abs_le hξn_bd
      have hnn1 : 0 ≤ C * ‖vn n - v‖ := mul_nonneg hC_nonneg (norm_nonneg _)
      have hnn2 : 0 ≤ ‖ξ‖ * ‖vn n - v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      constructor <;> linarith
    have hdist : ‖vn n - v‖ < ε / (C + ‖ξ‖ + 1) := by
      simpa [dist_eq_norm] using hN n hn
    rw [Real.dist_eq]
    calc |(φ (vn n)).toReal - (φ v).toReal|
        ≤ (C + ‖ξ‖) * ‖vn n - v‖ := habs
      _ ≤ (C + ‖ξ‖ + 1) * ‖vn n - v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + ‖ξ‖ + 1) * (ε / (C + ‖ξ‖ + 1)) :=
        mul_lt_mul_of_pos_left hdist hMpos
      _ = ε := mul_div_cancel₀ ε hMpos.ne'
  refine ⟨hξ, ?_⟩
  have hfun_eq : (fun n => φ (vn n)) = (fun n => ((φ (vn n)).toReal : EReal)) := by
    funext n
    exact (EReal.coe_toReal (hmem n).1.ne (hnb (vn n))).symm
  rw [hfun_eq, hv_eq, EReal.tendsto_coe]
  exact hconv_val

end BanachSpace

section StrongUpperGradient

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **AGS Proposition 1.4.4, strong upper gradient:** for a convex lower semicontinuous
functional `φ : B → (-∞, +∞]` on any real normed space, the local metric slope `|∂φ|` is a
strong upper gradient of `φ` (combining (1.4.19) `|∂φ| = l_φ` with Theorem 1.2.5). -/
theorem isStrongUpperGradient_metricSlope_of_convex {φ : B → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) :
    IsStrongUpperGradient φ (fun x => (metricSlope φ x).toENNReal) := by
  have heq : (fun x => (metricSlope φ x).toENNReal) = (fun x => (globalSlope φ x).toENNReal) := by
    ext x
    rw [metricSlope_eq_globalSlope_of_convex hnb hconv x]
  rw [heq]
  exact isStrongUpperGradient_globalSlope hlsc hnb

/-- **AGS Proposition 1.4.4, strong upper gradient for `‖∂°φ‖_*`:** for a convex lower
semicontinuous functional `φ : B → (-∞, +∞]` on any real normed space, `x ↦ ‖∂°φ(x)‖_*` is a
strong upper gradient of `φ` (combining (1.4.18) `|∂φ| = ‖∂°φ‖_*` with the previous theorem). -/
theorem isStrongUpperGradient_subdiffNorm_of_convex {φ : B → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : ConvexOn ℝ (dom φ) (fun x => (φ x).toReal)) :
    IsStrongUpperGradient φ (fun x => (subdiffNorm φ x).toENNReal) := by
  have heq : (fun x => (subdiffNorm φ x).toENNReal) = (fun x => (metricSlope φ x).toENNReal) := by
    ext x
    rw [metricSlope_eq_subdiffNorm_of_convex hnb hconv x]
  rw [heq]
  exact isStrongUpperGradient_metricSlope_of_convex hlsc hnb hconv

end StrongUpperGradient

end GradientFlows
