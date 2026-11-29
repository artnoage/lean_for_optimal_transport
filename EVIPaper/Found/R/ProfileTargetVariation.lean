module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.DensityBoundEnergy
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Target variations for the HK density comparison with a potential

These scalar statements treat occupied target sites, new diagonal mass at a
vacant target, and equal marginal labels on an interval of affine energy.
The occupied-site result assumes minimization of the scalar target objective.
Author: codex.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Filter InformationTheory Real Set Topology EVIPaper.Sec2

/-- The target entropy derivative for fixed plan density, including zero plan density. -/
theorem targetEntropy_hasDerivAt {j r : ℝ} (hj : 0 ≤ j) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ s * klFun (j / s)) (1 - j / r) r := by
  rcases hj.eq_or_lt with heq | hjpos
  · subst j
    simpa [klFun_zero] using hasDerivAt_id' r
  have hratio := (hasDerivAt_const r j).div (hasDerivAt_id r) hr.ne'
  have h := (hasDerivAt_id r).mul ((hasDerivAt_klFun (div_pos hjpos hr).ne').comp r hratio)
  convert! h using 1
  simp only [Function.comp_apply, klFun_apply, id_eq]
  field_simp
  ring

/-- A differentiable scalar cost at a minimizer of its sum with a convex
energy gives a supporting slope on the entire nonnegative half-line. -/
theorem energySubgradient_of_smooth_cost_min {E G : ℝ → ℝ} {r dG : ℝ}
    (hE : ConvexOn ℝ (Ici 0) E) (hr : 0 ≤ r) (hG : HasDerivAt G dG r)
    (hmin : IsMinOn (fun s ↦ E s + G s) (Ici 0) r) :
    IsEnergySubgradient E r (-dG) := by
  intro y hy
  let s := fun t : ℝ ↦ r + t * (y - r)
  have hs : HasDerivAt s (y - r) 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const (y-r)).const_add r
  have hGs : HasDerivAt (fun t ↦ G (s t)) (dG * (y-r)) 0 :=
    (show HasDerivAt G dG (s 0) by simpa [s] using hG).comp 0 hs
  have hlim := hGs.tendsto_slope_zero_right
  have hb : E r - E y ≤ dG * (y-r) := by
    apply ge_of_tendsto hlim
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht1
    have htpos : 0 < t := ht
    have hone : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hseg : (1-t)*r + t*y = s t := by dsimp [s]; ring
    have hsnn : 0 ≤ s t := hseg ▸ add_nonneg (mul_nonneg hone hr) (mul_nonneg htpos.le hy)
    have hc := hE.2 hr hy hone htpos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hseg] at hc
    have hm := isMinOn_iff.mp hmin (s t) hsnn
    change E r + G r ≤ E (s t) + G (s t) at hm
    simp only [zero_add, smul_eq_mul, show s 0 = r by simp [s]]
    rw [← div_eq_inv_mul, le_div_iff₀ htpos]
    nlinarith only [hc, hm]
  linarith

/-- At a positive scalar target minimizer the occupied marginal label
`j / r` determines a supporting slope even at a corner of the energy. -/
theorem occupiedTarget_energySubgradient {E : ℝ → ℝ} {τ j r V : ℝ}
    (hE : ConvexOn ℝ (Ici 0) E) (hτ : 0 < τ) (hj : 0 ≤ j) (hr : 0 < r)
    (hmin : IsMinOn (fun s ↦ E s + (V*s + (s * klFun (j/s))/(2*τ))) (Ici 0) r) :
    IsEnergySubgradient E r ((j/r - 1)/(2*τ) - V) := by
  have hd := ((hasDerivAt_id' r).const_mul V).add ((targetEntropy_hasDerivAt hj hr).div_const (2*τ))
  have he := energySubgradient_of_smooth_cost_min hE hr.le hd hmin
  convert! he using 1
  field_simp [hτ.ne']
  ring

/-- The vacuum entropy variation has minimum `1-1/u`, attained at `z=1/u`. -/
theorem vacuum_diagonal_entropy_min {u : ℝ} (hu : 0 < u) :
    IsMinOn (fun z ↦ z * log u + klFun z) (Ici 0) u⁻¹ ∧
      u⁻¹ * log u + klFun u⁻¹ = 1 - u⁻¹ := by
  have identity (z : ℝ) (hz : 0 ≤ z) :
      z * log u + klFun z = 1 - u⁻¹ + klFun (z*u)/u := by
    rcases hz.eq_or_lt with heq | hzpos
    · subst z
      simp [klFun_zero, div_eq_mul_inv]
    rw [klFun_apply, klFun_apply, log_mul hzpos.ne' hu.ne']
    field_simp
    ring
  have heq := identity u⁻¹ (inv_nonneg.mpr hu.le)
  rw [inv_mul_cancel₀ hu.ne', klFun_one, zero_div, add_zero] at heq
  refine ⟨isMinOn_iff.mpr (fun z hz ↦ ?_), heq⟩
  rw [heq, identity z hz]
  exact le_add_of_nonneg_right (div_nonneg (klFun_nonneg (mul_nonneg hz hu.le)) hu.le)

/-- Testing the diagonal first variation bounds the reciprocal source factor
at a vacant target with finite energy slope. -/
theorem vacuum_target_factor_le {u τ d : ℝ} (hu : 0 < u) (hτ : 0 < τ)
    (hvariation : ∀ z > 0, 0 ≤ (z * log u + klFun z)/(2*τ) + d) :
    u⁻¹ ≤ 1 + 2*τ*d := by
  have h := hvariation u⁻¹ (inv_pos.mpr hu)
  rw [(vacuum_diagonal_entropy_min hu).2] at h
  have hden : 0 < 2*τ := by positivity
  have hdiv : -d ≤ (1-u⁻¹)/(2*τ) := by linarith
  have hprod := (le_div_iff₀ hden).mp hdiv
  linarith

/-- A constant chemical potential at the profile gives weak factor bounds on
both strict density regions. They allow equality of factors on affine pieces. -/
theorem profile_factor_bounds_of_subgradients {E : ℝ → ℝ} {s b V K τ v : ℝ}
    (hτ : 0 < τ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hprofile : IsEnergySubgradient E b (K-V))
    (htarget : IsEnergySubgradient E s ((v-1)/(2*τ)-V)) :
    (s < b → v ≤ 1 + 2*τ*K) ∧ (b < s → 1 + 2*τ*K ≤ v) := by
  have h₁ := hprofile s hs
  have h₂ := htarget b hb
  have hprod : (v-(1+2*τ*K))*(b-s) ≤ 0 := by
    have he : (((v-1)/(2*τ)-V) - (K-V))*(b-s) ≤ 0 := by nlinarith only [h₁,h₂]
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*τ by positivity) he
    calc
      _ = (2*τ)*((((v-1)/(2*τ)-V) - (K-V))*(b-s)) := by field_simp; ring
      _ ≤ 0 := h
  exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_left hprod (sub_pos.mpr h)),
    fun h ↦ sub_nonneg.mp (nonneg_of_mul_nonpos_left hprod (sub_neg.mpr h))⟩

/-- Across a positive contact edge, target factors decrease. Equality forces
the edge onto the diagonal if cost saturation characterizes that diagonal. -/
theorem profile_contact_order {X : Type*} {x y : X} {v : X → ℝ} {u : ℝ}
    (hu : 0 < u) (hdiag : 1 ≤ u * v x) (hcontact : u * v y ≤ 1)
    (hsat : u * v y = 1 → x = y) :
    v y ≤ v x ∧ (v y = v x → x = y) := by
  constructor
  · by_contra! h
    exact (not_lt_of_ge (hcontact.trans hdiag)) (mul_lt_mul_of_pos_left h hu)
  · intro he
    exact hsat (le_antisymm hcontact (he ▸ hdiag))

/-- A lower comparison set is forward invariant. At the threshold it may
include only the points selected by an arbitrary predicate. -/
theorem profile_contact_lower_set {X : Type*} {x y : X} {v : X → ℝ} {P : X → Prop} {u k : ℝ}
    (hu : 0 < u) (hk : 0 < k) (hdiag : 1 ≤ u * v x) (hcontact : u * v y ≤ 1)
    (hsat : u * v y = 1 → x = y) (hx : v x < k ∨ (v x = k ∧ P x)) :
    1/k ≤ u ∧ (v y < k ∨ (v y = k ∧ P y)) := by
  obtain ⟨hord, heq⟩ := profile_contact_order hu hdiag hcontact hsat
  have hvx : v x ≤ k := hx.elim le_of_lt (fun h ↦ h.1.le)
  refine ⟨(div_le_iff₀ hk).mpr (hdiag.trans (mul_le_mul_of_nonneg_left hvx hu.le)), ?_⟩
  rcases (hord.trans hvx).lt_or_eq with hlt | hy
  · exact Or.inl hlt
  · have hxy := heq (hord.antisymm (hy ▸ hvx))
    simpa only [hxy] using hx

/-- An upper comparison set is backward invariant, with the same freedom
at the threshold and the reciprocal source-factor cap on incoming edges. -/
theorem profile_contact_upper_set {X : Type*} {x y : X} {v : X → ℝ} {P : X → Prop} {u k : ℝ}
    (hu : 0 < u) (hk : 0 < k) (hdiag : 1 ≤ u * v x) (hcontact : u * v y ≤ 1)
    (hsat : u * v y = 1 → x = y) (hy : k < v y ∨ (v y = k ∧ P y)) :
    u ≤ 1/k ∧ (k < v x ∨ (v x = k ∧ P x)) := by
  obtain ⟨hord, heq⟩ := profile_contact_order hu hdiag hcontact hsat
  have hvy : k ≤ v y := hy.elim le_of_lt (fun h ↦ h.1.ge)
  refine ⟨(le_div_iff₀ hk).mpr ((mul_le_mul_of_nonneg_left hvy hu.le).trans hcontact), ?_⟩
  rcases (hvy.trans hord).lt_or_eq with hlt | hx
  · exact Or.inl hlt
  · have hxy := heq (hord.antisymm (hx ▸ hvy))
    simpa only [hxy] using hy

end EVIPaper.LogEntropyTransport
