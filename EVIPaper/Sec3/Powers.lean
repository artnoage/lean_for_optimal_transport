module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec3.Planar
public import EVIPaper.Sec3.Transfer

/-!
# Sections 3.3–3.4: power functionals (`tr:powers`, `tr:negpowers`), abstract cores

Paper: `sec-transfer.tex`, Theorem `tr:powers` and Proposition `tr:negpowers`.

Both statements are consequences of Theorem `tr:T1` and of three properties of the energy
that the paper obtains at the level of measures.  Here these properties are hypotheses on a
functional `φ` on an abstract `MetricCone` with base diameter `≤ π/2`; the conclusions are
proved from them.

`tr_powers` (positive powers, degree `p ≥ 0` in the mass):

* `φ ≥ 0`, lower semicontinuous, strongly geodesically `0`-convex on the cone
  (for `𝓔 = ∫ Σ αᵢ ρ^{pᵢ}` this is \cite[Cor. 7.3]{LMS23} and Lemma `prelim:lsc`);
* dilation: `φ(m μ) ≤ m^p φ(μ)` for `m ≥ 1` (from `E(az) ≤ a^p E(z)`, `a ≥ 1`), written
  with `scale (√m ρ) ν = m · scale ρ ν`;
* radial derivative: `D_r φ(ν) ≤ 2p φ(ν)`.

Conclusions for a base geodesic `ν` whose endpoint energies are `≤ c`:
(i) `φ(ν t) ≤ 2^p c`; (ii) `φ` is `(-2p 2^p c)`-convex along `ν`
(`-2p 2^p c = -p 2^{p+1} c`, the constant `λ_c` of the paper).

`tr_negpowers` (negative powers, degree `q ≥ 0`): `φ ≤ 0` and finite on the sphere, strongly
geodesically `0`-convex on the cone, `D_r φ(ν) ≤ 2q φ(ν)`.  Conclusions for a base geodesic
`ν`: `φ(ν t) ≤ max {φ(ν 0), φ(ν 1)}` and `φ` is `λ`-convex along `ν` with
`λ = -2q max {φ(ν 0), φ(ν 1)} ≥ 0`.

The concrete results are `tr_powers_subdomain_all_dims` in `Inst/Sec8/PowerEnergy.lean` and
`tr_negpowers_on_measures` in `Inst/Sec4/NegativePowerEnergy.lean`. The exponent classification
`tr_eq_qrange` is proved in `Sec4/NegativePowers.lean`. References checked by codex.
-/

@[expose] public section

namespace EVIPaper.Sec3

open Set Filter Topology
open EVIPaper.Sec2

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- **Theorem `tr:powers`, abstract core.** -/
theorem tr_powers (K : MetricCone P C) (hP : BaseDiamLeHalfPi P) {φ : C → EReal} {p : ℝ}
    (hp : 0 ≤ p) (hlsc : LowerSemicontinuous φ) (hnonneg : ∀ z : C, 0 ≤ φ z)
    (hconv : StronglyGeodesicallyConvex φ 0)
    (hdil : ∀ ν : P, ∀ ρ m : ℝ, 0 < ρ → 1 ≤ m → K.scale ρ ν ∈ dom φ →
      φ (K.scale (√m * ρ) ν) ≤ ((m ^ p * (φ (K.scale ρ ν)).toReal : ℝ) : EReal))
    (hDr : ∀ ν : P, K.scale 1 ν ∈ dom φ →
      radialDeriv K φ ν ≤ ((2 * p * (φ (K.scale 1 ν)).toReal : ℝ) : EReal))
    {ν : ℝ → P} (hν : IsGeodesic ν) {c : ℝ}
    (h0 : φ (K.scale 1 (ν 0)) ≤ (c : EReal)) (h1 : φ (K.scale 1 (ν 1)) ≤ (c : EReal)) :
    (∀ t ∈ Icc (0 : ℝ) 1, φ (K.scale 1 (ν t)) ≤ ((2 ^ p * c : ℝ) : EReal)) ∧
      IsLamConvexAlong (fun ν' : P => φ (K.scale 1 ν')) (-(2 * p * 2 ^ p * c)) ν := by
  have hpi := Real.pi_pos
  have hbot : NeverBot φ := fun z =>
    (lt_of_lt_of_le (by exact_mod_cast EReal.bot_lt_coe 0) (hnonneg z)).ne'
  have hc0 : 0 ≤ c := EReal.coe_nonneg.1 ((hnonneg _).trans h0)
  have hd0 : K.scale 1 (ν 0) ∈ dom φ := lt_of_le_of_lt h0 (EReal.coe_lt_top _)
  have hd1 : K.scale 1 (ν 1) ∈ dom φ := lt_of_le_of_lt h1 (EReal.coe_lt_top _)
  have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow one_le_two hp
  have hreal : ∀ {z : C}, φ z ≤ (c : EReal) → 0 ≤ (φ z).toReal ∧ (φ z).toReal ≤ c := by
    intro z hz
    have hne : φ z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hz (EReal.coe_lt_top _))
    have e := EReal.coe_toReal hne (hbot z)
    constructor
    · have := hnonneg z
      rw [← e] at this
      exact EReal.coe_nonneg.1 this
    · rw [← e] at hz
      exact EReal.coe_le_coe_iff.1 hz
  -- (i) the energy bound on the arc
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, φ (K.scale 1 (ν t)) ≤ ((2 ^ p * c : ℝ) : EReal) := by
    intro t ht
    rcases (dist_nonneg : 0 ≤ dist (ν 0) (ν 1)).eq_or_lt with hz | hpos
    · rw [eq_unit_of_length_zero K hlsc hν hz.symm ht]
      refine h0.trans (EReal.coe_le_coe_iff.2 ?_)
      nlinarith
    · have hlen : dist (ν 0) (ν 1) ≤ Real.pi / 2 := hP _ _
      obtain ⟨γ, hγ, hγ0, hγ1, hγt⟩ := exists_chord K hν hpos (by linarith)
      obtain ⟨u, hu, ρ, hρ0, hρ1, hγu⟩ := hγt t ht
      have hg0 : γ 0 ∈ dom φ := by rw [hγ0]; exact hd0
      have hg1 : γ 1 ∈ dom φ := by rw [hγ1]; exact hd1
      -- energy on the chord is at most `c`
      have hch := (hconv γ hγ hg0 hg1).endpointInequality hg0 hg1 u hu
      rw [hγu, hγ0, hγ1] at hch
      have hr0 := hreal h0
      have hr1 := hreal h1
      have hchc : φ (K.scale ρ (ν t)) ≤ (c : EReal) := by
        refine hch.trans (EReal.coe_le_coe_iff.2 ?_)
        have e1 := mul_le_mul_of_nonneg_left hr0.2 (sub_nonneg.2 hu.2)
        have e2 := mul_le_mul_of_nonneg_left hr1.2 hu.1
        nlinarith
      have hrρ := hreal hchc
      have hdρ : K.scale ρ (ν t) ∈ dom φ := lt_of_le_of_lt hchc (EReal.coe_lt_top _)
      -- the chord radius is at least `2^{-1/2}`
      have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (dist (ν 0) (ν 1) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      rw [Real.cos_pi_div_four] at hcos
      have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
      have hρpos : 0 < ρ := by linarith
      have hρsq : 1 / 2 ≤ ρ ^ 2 := by
        have h22 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        nlinarith
      have hρsq1 : ρ ^ 2 ≤ 1 := by nlinarith
      have hmρ : (1 / ρ) ^ 2 * ρ ^ 2 = 1 := by field_simp
      have hm0 : 0 ≤ (1 / ρ) ^ 2 := sq_nonneg _
      have hm1 : 1 ≤ (1 / ρ) ^ 2 := by nlinarith
      have hm2 : (1 / ρ) ^ 2 ≤ 2 := by nlinarith
      have hd := hdil (ν t) ρ ((1 / ρ) ^ 2) hρpos hm1 hdρ
      rw [Real.sqrt_sq (by positivity), one_div_mul_cancel hρpos.ne'] at hd
      refine hd.trans (EReal.coe_le_coe_iff.2 ?_)
      have hpow : ((1 / ρ) ^ 2) ^ p ≤ 2 ^ p := Real.rpow_le_rpow hm0 hm2 hp
      have hpow0 : 0 ≤ ((1 / ρ) ^ 2) ^ p := Real.rpow_nonneg hm0 p
      nlinarith [mul_le_mul hpow hrρ.2 hrρ.1 (by linarith : (0 : ℝ) ≤ 2 ^ p)]
  refine ⟨hi, ?_⟩
  -- (ii) transfer with `Λ = 0` and `C = 2 p 2^p c`
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, K.scale 1 (ν t) ∈ dom φ :=
    fun t ht => lt_of_le_of_lt (hi t ht) (EReal.coe_lt_top _)
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      radialDeriv K φ (ν t) ≤ ((2 * p * 2 ^ p * c : ℝ) : EReal) := by
    intro t ht
    refine (hDr (ν t) (hfin t ht)).trans (EReal.coe_le_coe_iff.2 ?_)
    have hle : (φ (K.scale 1 (ν t))).toReal ≤ 2 ^ p * c := by
      have := EReal.toReal_le_toReal (hi t ht) (hbot _) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at this
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * p)
    linarith
  exact (tr_T1_of_baseDiam K hP hlsc hbot hconv hν hfin hD).mono (le_of_eq (by ring))

/-- **Proposition `tr:negpowers`, abstract core.** -/
theorem tr_negpowers (K : MetricCone P C) (hP : BaseDiamLeHalfPi P) {φ : C → EReal} {q : ℝ}
    (hq : 0 ≤ q) (hlsc : LowerSemicontinuous φ) (hbot : NeverBot φ)
    (hconv : StronglyGeodesicallyConvex φ 0)
    (hfin : ∀ ν' : P, K.scale 1 ν' ∈ dom φ) (hnonpos : ∀ ν' : P, φ (K.scale 1 ν') ≤ 0)
    (hDr : ∀ ν' : P,
      radialDeriv K φ ν' ≤ ((2 * q * (φ (K.scale 1 ν')).toReal : ℝ) : EReal))
    {ν : ℝ → P} (hν : IsGeodesic ν) :
    (∀ t ∈ Icc (0 : ℝ) 1, (φ (K.scale 1 (ν t))).toReal
        ≤ max (φ (K.scale 1 (ν 0))).toReal (φ (K.scale 1 (ν 1))).toReal) ∧
      IsLamConvexAlong (fun ν' : P => φ (K.scale 1 ν'))
        (-(2 * q * max (φ (K.scale 1 (ν 0))).toReal (φ (K.scale 1 (ν 1))).toReal)) ν := by
  have hf0 : ∀ ν' : P, (φ (K.scale 1 ν')).toReal ≤ 0 := by
    intro ν'
    have := EReal.toReal_le_toReal (hnonpos ν') (hbot _) EReal.zero_ne_top
    rwa [EReal.toReal_zero] at this
  -- first pass: `C = 0`
  have hD0 : ∀ t ∈ Icc (0 : ℝ) 1, radialDeriv K φ (ν t) ≤ ((0 : ℝ) : EReal) := by
    intro t _
    refine (hDr (ν t)).trans (EReal.coe_le_coe_iff.2 ?_)
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * q) (neg_nonneg.2 (hf0 (ν t)))
    linarith
  have hconv0 := tr_T1_of_baseDiam K hP hlsc hbot hconv hν (fun t _ => hfin (ν t)) hD0
  have hmax : ∀ t ∈ Icc (0 : ℝ) 1, (φ (K.scale 1 (ν t))).toReal
      ≤ max (φ (K.scale 1 (ν 0))).toReal (φ (K.scale 1 (ν 1))).toReal := by
    intro t ht
    have h := hconv0.endpointInequality (hfin _) (hfin _) t ht
    have h' : φ (K.scale 1 (ν t)) ≤
        (((1 - t) * (φ (K.scale 1 (ν 0))).toReal + t * (φ (K.scale 1 (ν 1))).toReal
          - (0 - 0) / 2 * t * (1 - t) * dist (ν 0) (ν 1) ^ 2 : ℝ) : EReal) := h
    have hr := EReal.toReal_le_toReal h' (hbot _) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hr
    have e1 := mul_le_mul_of_nonneg_left
      (le_max_left (φ (K.scale 1 (ν 0))).toReal (φ (K.scale 1 (ν 1))).toReal)
      (sub_nonneg.2 ht.2)
    have e2 := mul_le_mul_of_nonneg_left
      (le_max_right (φ (K.scale 1 (ν 0))).toReal (φ (K.scale 1 (ν 1))).toReal) ht.1
    linarith
  refine ⟨hmax, ?_⟩
  -- second pass: `C = 2 q max`
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, radialDeriv K φ (ν t) ≤
      ((2 * q * max (φ (K.scale 1 (ν 0))).toReal (φ (K.scale 1 (ν 1))).toReal : ℝ) : EReal) := by
    intro t ht
    refine (hDr (ν t)).trans (EReal.coe_le_coe_iff.2 ?_)
    exact mul_le_mul_of_nonneg_left (hmax t ht) (by positivity)
  exact (tr_T1_of_baseDiam K hP hlsc hbot hconv hν (fun t _ => hfin (ν t)) hD).mono
    (le_of_eq (by ring))

end EVIPaper.Sec3
