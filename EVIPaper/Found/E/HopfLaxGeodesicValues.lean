module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geodesic
public import EVIPaper.Found.E.HopfLaxContactOrder
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-! codex. Equality in the dual bound on a constant-speed geodesic and concentration
of an interior measure where its forward and backward Hopf–Lax profiles agree. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

/-- If the endpoint difference attains the quadratic dual bound, every time increment of
the same potential along a constant-speed geodesic attains its own bound. -/
theorem Sec2.IsGeodesic.dual_increment_eq {Y : Type*} [PseudoMetricSpace Y] {γ : ℝ → Y}
    (hγ : Sec2.IsGeodesic γ) (V : ℝ → ℝ)
    (hle : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      V t - V s ≤ dist (γ s) (γ t) ^ 2 / (2 * (t - s)))
    (hends : V 1 - V 0 = dist (γ 0) (γ 1) ^ 2 / 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    V t - V s = dist (γ s) (γ t) ^ 2 / (2 * (t - s)) := by
  let c := dist (γ 0) (γ 1) ^ 2 / 2
  have hcost {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      dist (γ a) (γ b) ^ 2 / (2 * (b - a)) = (b - a) * c := by
    rw [hγ.dist_sq ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩]
    dsimp [c]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  have hupper {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      V b - V a ≤ (b - a) * c := by
    rcases hab.eq_or_lt with rfl | hab
    · simp
    · exact (hle a b ha hab hb).trans_eq (hcost ha hab hb)
  have hvalue (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : V a - V 0 = a * c := by
    have hleft := hupper (a := 0) (b := a) le_rfl ha.1 ha.2
    have hright := hupper (a := a) (b := 1) ha.1 ha.2 le_rfl
    change V 1 - V 0 = c at hends
    rw [sub_zero] at hleft
    rw [sub_mul, one_mul] at hright
    linarith
  rw [hcost hs hst ht, sub_mul]
  linarith only [hvalue s ⟨hs, hst.le.trans ht⟩, hvalue t ⟨hs.trans hst.le, ht⟩]

/-- Equality of the two integrals forces every support point into the closed contact
set. In the interior the backward potential is bounded above by the forward one. -/
theorem support_subset_hopfLaxContactSet_of_integral_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x)
    (hv : ∀ x, v x ≤ ((1 / 2 : ℝ) : EReal)) (hpair : v ≤ forwardHopfLax 1 u)
    (hF : Integrable (fun x ↦ (forwardHopfLax t u x).toReal) μ)
    (hB : Integrable (fun x ↦ (backwardHopfLax (1 - t) v x).toReal) μ)
    (heq : (∫ x, (forwardHopfLax t u x).toReal ∂μ) =
      ∫ x, (backwardHopfLax (1 - t) v x).toReal ∂μ) :
    μ.support ⊆ hopfLaxContactSet t u v := by
  apply Measure.support_subset_of_isClosed (isClosed_hopfLaxContactSet ht ht' hu hv)
  have hnonneg (x : E) : 0 ≤ (forwardHopfLax t u x).toReal -
      (backwardHopfLax (1 - t) v x).toReal := by
    exact sub_nonneg.mpr (EReal.toReal_le_toReal
      (backwardHopfLax_le_forwardHopfLax ⟨ht.le, ht'.le⟩ hu hpair x)
      (backwardHopfLax_ne_top_and_ne_bot ht ht' hv x).2
      (forwardHopfLax_ne_top_and_ne_bot ht ht' hu x).1)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) (hF.sub hB)).mp
    (by rw [integral_sub hF hB, heq, sub_self])
  filter_upwards [hzero] with x hx
  exact (mem_hopfLaxContactSet_iff_toReal ht ht' hu hv x).mpr (sub_eq_zero.mp hx).symm

end EVIPaper
