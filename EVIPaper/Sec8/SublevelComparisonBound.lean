module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.Main
import Mathlib.Tactic

/-! codex. A common energy cap gives the same compact-domain comparison constant for all
initial data in that cap. -/

@[expose] public section
namespace EVIPaper.Sec8

open Set Sec2 Sec6

/-- Quantitative form of the comparison in (sub:eq-cauchy), with a prescribed common
energy cap and a prescribed tail coefficient. The coefficients can be shared by many data. -/
theorem SubExhaustion.compare_at_level {X : Type*} [MetricSpace X] {φ : X → EReal} {lamc : ℝ → ℝ}
    (E : SubExhaustion φ lamc) (hlsc : LowerSemicontinuous φ) {R R' T t C₁ ω : ℝ} {x : X}
    (hR : E.Rmin ≤ R) (hRR : R ≤ R') (hR1 : 1 ≤ R) (hx : x ∈ E.XR R)
    (hω : 0 ≤ ω) (hlevel : φ x ≤ (ω : EReal)) (hC₁ : 0 ≤ C₁) (hhalf : C₁ / R ≤ 1 / 2)
    (htail : ∀ s ∈ Icc 0 T, E.tail R (E.S R' s x) ≤ C₁ / R) (ht : t ∈ Icc 0 T) :
    dist (E.S R t x) (E.S R' t x) ≤
      Real.sqrt (compConst T (lamc ((1 + E.Kt / 2) * ω)) |E.δ| (E.Kt * ω) * (5 * C₁ + ω)) *
        R ^ (-(1 / 6) : ℝ) := by
  let c := (1 + E.Kt / 2) * ω
  have hKt := E.Kt_nonneg
  have hxc : φ x ≤ (c : EReal) := hlevel.trans (EReal.coe_le_coe_iff.mpr (by dsimp [c]; nlinarith))
  have hxd := sublevel_subset_dom φ ω hlevel
  have hxR : x ∈ E.XR R ∩ dom φ := ⟨hx, hxd⟩
  have hxR' : x ∈ E.XR R' ∩ dom φ := ⟨E.mono R R' hRR hx, hxd⟩
  have hR' := hR.trans hRR
  have hRpos := zero_lt_one.trans_le hR1
  have hen {r : ℝ} (hr : E.Rmin ≤ r) (hrx : x ∈ E.XR r ∩ dom φ) (s : ℝ) (hs : 0 ≤ s) :
      0 ≤ (φ (E.S r s x)).toReal ∧ (φ (E.S r s x)).toReal ≤ ω :=
    ⟨E.toReal_nonneg _, toReal_le_of_le_coe E.neverBot ((E.traj_mem hr hrx hs).2.trans hlevel)⟩
  refine hk_comparison_rate (φ := φ) (u := fun r ↦ E.S R r x) (v := fun r ↦ E.S R' r x)
    (P := E.P R) (c₀ := 0) (lam := lamc c) hω hR1 hC₁ (mul_nonneg hKt hω)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · exact (E.traj_zero hR hxR).trans (E.traj_zero hR' hxR').symm
  · intro s hs; simpa only [zero_add] using hen hR hxR s hs.1
  · intro s hs; simpa only [zero_add] using hen hR' hxR' s hs.1
  · exact fun s r hs hsr _ ↦ E.traj_energy_mono hR' hxR' hlsc hs hsr
  · exact fun s hs ↦ (E.dist_P_le hR _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htail s hs)) (abs_nonneg _))
  · intro s hs
    have hd := ((E.traj_mem hR' hxR' hs.1).2.trans_lt hxd : E.S R' s x ∈ dom φ)
    have hp := (E.P_energy hR hd ((htail s hs).trans hhalf)).2
    obtain ⟨he₀, hcap⟩ := hen hR' hxR' s hs.1
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (htail s hs) hKt) hcap he₀
      (mul_nonneg hKt (div_nonneg hC₁ hRpos.le))
    nlinarith only [hp, hmul]
  · intro s r hs hsr hrT
    have htail' := (htail s ⟨hs, hsr.le.trans hrT⟩).trans hhalf
    have hd := ((E.traj_mem hR' hxR' hs).2.trans_lt hxd : E.S R' s x ∈ dom φ)
    have hp := E.P_energy hR hd htail'
    have hval : φ (E.P R (E.S R' s x)) ≤ (c : EReal) := by
      rw [← coe_toReal_of_mem_dom E.neverBot hp.1]
      refine EReal.coe_le_coe_iff.mpr (hp.2.trans ?_)
      obtain ⟨he₀, hcap⟩ := hen hR' hxR' s hs
      exact mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left htail' hKt]) hcap he₀ (by positivity)
    exact E.traj_expEVI hR hxR hlsc hxc (E.P_mem R hR _) hval hs hsr
  · intro s r hs hsr _
    have hm := E.traj_mem hR hxR (hs.trans hsr.le)
    exact E.traj_expEVI hR' hxR' hlsc hxc (E.mono R R' hRR hm.1) (hm.2.trans hxc) hs hsr

end EVIPaper.Sec8
