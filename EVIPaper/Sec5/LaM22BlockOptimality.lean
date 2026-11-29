module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETDensitySufficiency
public import EVIPaper.Found.E.LETOptimalConeBalance
public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Sec5.LaM22SmallComponent
public import EVIPaper.Sec5.LaM22TestMeasures
import Mathlib.Tactic

/-! codex. Decoupling and radial classification of the two-block tests in F1 §131.2(1). -/

@[expose] public section

open EVIPaper EVIPaper.LogEntropyTransport EVIPaper.PhysicalCone MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace LaM22BlockOptimality

open Classical

/-- The three possibilities for the endpoints of an optimal physical cone pair. -/
def EndpointPair {X : Type*} (o : X) (background source target : Set X) (k κ : ℝ)
    (z : PhysicalCone X × PhysicalCone X) : Prop :=
  (radius z.1 = 0 ∧ radius z.2 = 0) ∨
  (0 < radius z.1 ∧ 0 < radius z.2 ∧ baseWithDefault o z.1 ∈ background ∧
    baseWithDefault o z.2 = baseWithDefault o z.1 ∧ radius z.2 = k * radius z.1) ∨
  (0 < radius z.1 ∧ 0 < radius z.2 ∧ baseWithDefault o z.1 ∈ source ∧
    baseWithDefault o z.2 ∈ target ∧ κ * radius z.1 ≤ radius z.2)

variable {X : Type*} [MeasurableSpace X]

/-- Patch a constant background density and a Radon–Nikodym density on a disjoint block. -/
private theorem withDensity_blocks (m u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hac : v ≪ u) {G : Set X} (hm : ∀ᵐ x ∂m, x ∈ G) (hu : ∀ᵐ x ∂u, x ∉ G)
    (l t k : ℝ≥0) :
    let f := G.piecewise (fun _ : X ↦ (k : ℝ)) (fun x ↦ (v.rnDeriv u x).toReal)
    ((l : ℝ≥0∞) • m + (t : ℝ≥0∞) • u).withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      ((l * k : ℝ≥0) : ℝ≥0∞) • m + (t : ℝ≥0∞) • v := by
  classical
  intro f
  have h₀ : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[m] fun _ ↦ (k : ℝ≥0∞) := by
    filter_upwards [hm] with x hx
    simp [f, hx]
  have h₁ : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[u] v.rnDeriv u := by
    filter_upwards [hu, Measure.rnDeriv_lt_top v u] with x hx hfin
    simp [f, hx, ENNReal.ofReal_toReal hfin.ne]
  rw [withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure,
    withDensity_congr_ae h₀, withDensity_congr_ae h₁, withDensity_const, smul_smul,
    Measure.withDensity_rnDeriv_eq v u hac, ENNReal.coe_mul]

private theorem ae_density_representative (u v : FiniteMeasure X)
    (w : X → ℝ) (hw : Measurable w) (nw : ∀ x, 0 ≤ w x)
    (hm : u.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (w x)) = v.toMeasure) :
    ∀ᵐ x ∂u.toMeasure, (v.toMeasure.rnDeriv u x).toReal = w x := by
  rw [← hm]
  filter_upwards [Measure.rnDeriv_withDensity u.toMeasure hw.ennreal_ofReal] with x hx
  exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (nw x))

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem ae_positive_base (o : X) {S : Set X} (hS : MeasurableSet S) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (h : homogeneousMarginalAt i α Sᶜ = 0) :
    ∀ᵐ z ∂α.toMeasure, 0 < radius (ConePair.coord i z) →
      baseWithDefault o (ConePair.coord i z) ∈ S := by
  filter_upwards [ae_positive_mem_of_homogeneousMarginalAt hS i α h] with z hz
  intro hr
  generalize he : ConePair.coord i z = p at hr ⊢
  rcases p with ⟨u | q⟩
  · exact ((lt_irrefl 0) hr).elim
  · exact hz q he

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem equal_base_of_hopfLaxCos_sq (x y : X) (h : 1 ≤ hopfLaxCos (dist x y) ^ 2) :
    y = x := by
  by_contra hn
  have hθ : 0 < min (dist x y) (Real.pi / 2) :=
    lt_min (dist_pos.mpr (Ne.symm hn)) Real.pi_div_two_pos
  have hc : hopfLaxCos (dist x y) < 1 := by
    simpa [hopfLaxCos] using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
      (by norm_num : (0 : ℝ) ≤ 0) (min_le_right (dist x y) _) hθ
  exact (not_lt_of_ge h) (by
    simpa using pow_lt_pow_left₀ hc (hopfLaxCos_nonneg dist_nonneg) (by norm_num : (2 : ℕ) ≠ 0))

/-- Contact of prescribed Borel density representatives determines every physical optimizer,
including pairs with one zero radius, where the other radius must then also vanish. -/
private theorem classify_optimal (o : X) {μ ν : FiniteMeasure X} (η : OrdinaryPlan μ ν)
    (hopt : ∀ π : FiniteMeasure (X × X), objective μ ν η.1 ≤ objective μ ν π)
    {G A B : Set X} {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ)
    (f g : X → ℝ) (mf : Measurable f) (mg : Measurable g)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ y, 0 ≤ g y)
    (hf : μ.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)) = η.1.toMeasure.fst)
    (hg : ν.toMeasure.withDensity (fun y ↦ ENNReal.ofReal (g y)) = η.1.toMeasure.snd)
    (mS : MeasurableSet (G ∪ A)) (mT : MeasurableSet (G ∪ B))
    (hS : ∀ᵐ x ∂μ.toMeasure, x ∈ G ∪ A) (hT : ∀ᵐ x ∂ν.toMeasure, x ∈ G ∪ B)
    (fG : ∀ x ∈ G, f x = k) (gG : ∀ x ∈ G, g x = k⁻¹)
    (fA : ∀ x ∈ A, κ ≤ f x) (gB : ∀ y ∈ B, 0 < g y ∧ g y ≤ κ⁻¹)
    (strictAG : ∀ x ∈ A, ∀ y ∈ G, hopfLaxCos (dist x y) ^ 2 < f x * g y)
    (strictGB : ∀ x ∈ G, ∀ y ∈ B, hopfLaxCos (dist x y) ^ 2 < f x * g y)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hcost : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    ∀ᵐ z ∂α.toMeasure, EndpointPair o G A B k κ z := by
  let a := fun x ↦ (η.1.toMeasure.fst.rnDeriv μ x).toReal
  let b := fun y ↦ (η.1.toMeasure.snd.rnDeriv ν y).toReal
  have has : ∀ᵐ x ∂μ.toMeasure, x ∈ (G ∪ A) ∩ {u | a u = f u} :=
    hS.and (ae_density_representative μ ⟨η.1.toMeasure.fst, inferInstance⟩ f mf nf hf)
  have hbt : ∀ᵐ y ∂ν.toMeasure, y ∈ (G ∪ B) ∩ {v | b v = g v} :=
    hT.and (ae_density_representative ν ⟨η.1.toMeasure.snd, inferInstance⟩ g mg ng hg)
  have hu := ae_positive_base o
    (mS.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal mf)) 0 α
    (hα.1 ▸ has)
  have hv := ae_positive_base o
    (mT.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal mg)) 1 α
    (hα.2 ▸ hbt)
  filter_upwards [hu, hv, ae_weightedSqrtDensity_balance_of_optimal o hα hcost η
    (fun π ↦ hopt π.1)] with z h₀ h₁ hbal
  let x := baseWithDefault o z.1
  let y := baseWithDefault o z.2
  let R := radius z.1
  let S := radius z.2
  change 0 < R → x ∈ (G ∪ A) ∩ {u | a u = f u} at h₀
  change 0 < S → y ∈ (G ∪ B) ∩ {v | b v = g v} at h₁
  obtain ⟨he, hp⟩ := hbal
  change R * Real.sqrt (a x) = S * Real.sqrt (b y) at he
  change (R * Real.sqrt (a x)) * (S * Real.sqrt (b y)) = physicalInteraction z / 2 at hp
  have nR : 0 ≤ R := radius_nonneg _
  have nS : 0 ≤ S := radius_nonneg _
  have pos₀ (h : 0 < R) : 0 < a x := by
    obtain ⟨hx, eq⟩ := h₀ h
    change a x = f x at eq
    rcases hx with h | h
    · rw [eq, fG x h]; exact hk
    · rw [eq]; exact hκ.trans_le (fA x h)
  have pos₁ (h : 0 < S) : 0 < b y := by
    obtain ⟨hy, eq⟩ := h₁ h
    change b y = g y at eq
    rcases hy with h | h
    · rw [eq, gG y h]; exact inv_pos.mpr hk
    · rw [eq]; exact (gB y h).1
  rcases nR.eq_or_lt with hR | hR
  · left
    refine ⟨hR.symm, le_antisymm (le_of_not_gt fun hS ↦ ?_) nS⟩
    rw [← hR, zero_mul] at he
    exact (mul_pos hS (Real.sqrt_pos.mpr (pos₁ hS))).ne' he.symm
  have hS' : 0 < S := by
    by_contra! h
    rw [le_antisymm h nS, zero_mul] at he
    exact (mul_pos hR (Real.sqrt_pos.mpr (pos₀ hR))).ne' he
  obtain ⟨hx, ex⟩ := h₀ hR
  obtain ⟨hy, ey⟩ := h₁ hS'
  change a x = f x at ex
  change b y = g y at ey
  rw [ex, ey] at he hp
  have hrad := congrArg (fun t : ℝ ↦ t ^ 2) he
  simp only [mul_pow, Real.sq_sqrt (nf x), Real.sq_sqrt (ng y)] at hrad
  have hphys := physicalInteraction_eq_cos o z.1 z.2
  change physicalInteraction z = 2 * R * S * Real.cos (min (dist x y) Real.pi) at hphys
  have hc : Real.sqrt (f x) * Real.sqrt (g y) = Real.cos (min (dist x y) Real.pi) := by
    apply mul_left_cancel₀ (mul_pos hR hS').ne' (b := Real.sqrt (f x) * Real.sqrt (g y))
    rw [hphys] at hp
    linarith only [hp]
  have hle : f x * g y ≤ hopfLaxCos (dist x y) ^ 2 := by
    have h := (le_max_left (Real.cos (min (dist x y) Real.pi)) 0).trans_eq
      (max_coneCos_zero_eq_hopfLaxCos dist_nonneg)
    rw [← hc] at h
    simpa only [mul_pow, Real.sq_sqrt (nf x), Real.sq_sqrt (ng y)] using
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · right; left
    rw [fG x hx, gG y hy, mul_inv_cancel₀ hk.ne'] at hle
    refine ⟨hR, hS', hx, equal_base_of_hopfLaxCos_sq x y hle, ?_⟩
    rw [fG x hx, gG y hy, ← div_eq_mul_inv] at hrad
    have hs := (eq_div_iff hk.ne').mp hrad
    exact (sq_eq_sq₀ nS (mul_nonneg hk.le nR)).mp (by dsimp only [S, R] at *; nlinarith only [hs])
  · exact (not_lt_of_ge hle (strictGB x hx y hy)).elim
  · exact (not_lt_of_ge hle (strictAG x hx y hy)).elim
  · right; right
    refine ⟨hR, hS', hx, hy, ?_⟩
    have hs : R ^ 2 * κ ≤ S ^ 2 * κ⁻¹ :=
      (mul_le_mul_of_nonneg_left (fA x hx) (sq_nonneg R)).trans
        (hrad.le.trans (mul_le_mul_of_nonneg_left (gB y hy).2 (sq_nonneg S)))
    rw [← div_eq_mul_inv] at hs
    exact (sq_le_sq₀ (mul_nonneg hκ.le nR) nS).mp (by
      change (κ * R) ^ 2 ≤ S ^ 2
      nlinarith only [(le_div_iff₀ hκ).mp hs])

/-- The ordinary test plan. The background diagonal receives the geometric mean of its
two endpoint masses, expressed as its first mass times its density ratio. -/
noncomputable def decoupledPlan (w : FiniteMeasure X) (π : FiniteMeasure (X × X)) (a b : ℝ≥0) :
    FiniteMeasure (X × X) :=
  ((1 - a) * NNReal.sqrt ((1 - b) / (1 - a))) • w.map (fun x ↦ (x, x)) + a • π

omit [BorelSpace X] [SecondCountableTopology X] [MetricSpace X] in
/-- The coefficient of the diagonal is exactly the geometric mean of the background masses.
This identity also holds when either mass vanishes. -/
theorem decoupledPlan_eq_geometric_mean (w : FiniteMeasure X) (π : FiniteMeasure (X × X))
    (a b : ℝ≥0) : decoupledPlan w π a b =
      NNReal.sqrt ((1 - a) * (1 - b)) • w.map (fun x ↦ (x, x)) + a • π := by
  unfold decoupledPlan
  congr 2
  symm
  rw [NNReal.sqrt_eq_iff_eq_sq, mul_pow, NNReal.sq_sqrt]
  by_cases h : 1 - a = 0
  · simp [h]
  · field_simp

open LaM22TestMeasures LaM22EndpointGeometry

/-- The normalized block as a finite measure on the base. -/
noncomputable abbrev blockMeasure (m : Measure X) [IsFiniteMeasure m] (G : Set X) (hG : m G ≠ 0) :
    FiniteMeasure X := (SHKMeasure.normalizedBlock m G hG).toHKMeasure.toFiniteMeasure

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem blockMeasure_conull (m : Measure X) [IsFiniteMeasure m] (G : Set X)
    (mG : MeasurableSet G) (hG : m G ≠ 0) :
    ∀ᵐ x ∂(blockMeasure m G hG).toMeasure, x ∈ G := by
  change ((m G)⁻¹ • m.restrict G) Gᶜ = 0
  simp [Measure.smul_apply, Measure.restrict_apply mG.compl]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem blockMeasure_mass (m : Measure X) [IsFiniteMeasure m] (G : Set X) (hG : m G ≠ 0) :
    (blockMeasure m G hG).toMeasure.real univ = 1 := by
  change (SHKMeasure.normalizedBlock m G hG).toProbabilityMeasure.toMeasure.real univ = 1
  simp [Measure.real]

/-- Strict inequality on both crossed rectangles for the canonical marginal densities.
Removing null sets from both endpoints makes the comparison pointwise on the whole rectangle. -/
def StrictCrossSlack (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (G : Set X) : Prop :=
  ∃ S T : Set X, MeasurableSet S ∧ MeasurableSet T ∧ μ.toMeasure Sᶜ = 0 ∧ ν.toMeasure Tᶜ = 0 ∧
    ∀ x ∈ S, ∀ y ∈ T, ((x ∈ G ∧ y ∉ G) ∨ (x ∉ G ∧ y ∈ G)) →
      hopfLaxCos (dist x y) ^ 2 <
        (γ.toMeasure.fst.rnDeriv μ x).toReal * (γ.toMeasure.snd.rnDeriv ν y).toReal

/-- For the two separated test blocks, the explicit diagonal plus the scaled small
optimizer minimizes the ordinary objective. Its mass gives the squared HK distance.
Every optimal physical plan has the stated three endpoint and radius alternatives. -/
theorem decoupled_optimal (m : Measure X) [IsFiniteMeasure m] (s : Blocks m) (o : X)
    {D q r : ℝ} (hr : RadiusConditions D q r)
    (hsource : IsClosed s.source) (htarget : IsClosed s.target)
    (hnear : ∀ x ∈ s.source, ∀ y ∈ s.target, dist x y ≤ r + r ^ 2)
    (hfar : ∀ x ∈ s.background, ∀ y ∈ s.target, D - 2 * r ≤ dist x y)
    {a b M : ℝ≥0} (ha₀ : 0 < a) (ha : a < 1) (hb : b < 1)
    (hM : (M : ℝ) = q ^ 2) (hab : b = M * a)
    (hcross : q * Real.cos (D - 2 * r) ^ 2 <
      Real.sqrt ((1 - (b : ℝ)) / (1 - (a : ℝ))) * Real.cos (r + r ^ 2) ^ 2)
    (π : OrdinaryPlan (blockMeasure m s.source s.source_nonzero)
      (M • blockMeasure m s.target s.target_nonzero))
    (hopt : ∀ τ : FiniteMeasure (X × X),
      objective (blockMeasure m s.source s.source_nonzero)
          (M • blockMeasure m s.target s.target_nonzero) π.1 ≤
        objective (blockMeasure m s.source s.source_nonzero)
          (M • blockMeasure m s.target s.target_nonzero) τ) :
    let u := (endpoint m s.background_nonzero s.source_nonzero a ha.le).toHKMeasure
    let v := (endpoint m s.background_nonzero s.target_nonzero b hb.le).toHKMeasure
    let γ := decoupledPlan (blockMeasure m s.background s.background_nonzero) π.1 a b
    let k := Real.sqrt ((1 - (b : ℝ)) / (1 - (a : ℝ)))
    let κ := q * Real.cos (r + r ^ 2) ^ 2
    (∀ τ : FiniteMeasure (X × X), objective u.toFiniteMeasure v.toFiniteMeasure γ ≤
      objective u.toFiniteMeasure v.toFiniteMeasure τ) ∧
    hkDistance u v ^ 2 + 2 * γ.toMeasure.real univ = 2 ∧
    StrictCrossSlack u.toFiniteMeasure v.toFiniteMeasure γ s.background ∧
    ∀ α : FiniteMeasure (PhysicalCone X × PhysicalCone X), AdmissiblePlan u v α →
      conePlanCost α = hkCostInf u v → ∀ᵐ z ∂α.toMeasure,
        EndpointPair o s.background s.source s.target k κ z := by
  classical
  intro u v γ k κ
  let w := blockMeasure m s.background s.background_nonzero
  let p := blockMeasure m s.source s.source_nonzero
  let t := blockMeasure m s.target s.target_nonzero
  let v₀ := M • t
  let c := Real.cos (r + r ^ 2) ^ 2
  let K := NNReal.sqrt ((1 - b) / (1 - a))
  have ha' : 0 < 1 - a := tsub_pos_of_lt ha
  have hb' : 0 < 1 - b := tsub_pos_of_lt hb
  have hk₀ : 0 < K := NNReal.sqrt_pos.mpr (div_pos hb' ha')
  have hq : 0 < q := zero_lt_one.trans hr.one_lt_q
  have hbig : 1 < M := by
    change (1 : ℝ) < M
    rw [hM]
    nlinarith only [hr.one_lt_q, sq_nonneg (q - 1)]
  have hab' : a < b := hab ▸ lt_mul_of_one_lt_left ha₀ hbig
  have hk₁ : K ≤ 1 :=
    NNReal.sqrt_le_one.mpr ((div_le_one ha').mpr (tsub_le_tsub_left hab'.le 1))
  have hk : (K : ℝ) = k := by simp only [K, k, Real.coe_sqrt, NNReal.coe_div, NNReal.coe_sub ha.le,
    NNReal.coe_sub hb.le, NNReal.coe_one]
  have hkpos : 0 < k := hk ▸ hk₀
  have hkle : k ≤ 1 := hk ▸ hk₁
  have hcoef : (1 - b) * K⁻¹ = (1 - a) * K := by
    have he : K ^ 2 = (1 - b) / (1 - a) := NNReal.sq_sqrt _
    have hh := (eq_div_iff ha'.ne').mp he
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hk₀.ne').mpr
    rw [← hh]
    ring
  have hR : 0 ≤ r + r ^ 2 := add_nonneg hr.pos.le (sq_nonneg _)
  have hcos : 0 < Real.cos (r + r ^ 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr.near_angle⟩
  have hc : 0 < c := sq_pos_of_pos hcos
  have hκ : 1 < κ := hr.growth
  have hκpos := zero_lt_one.trans hκ
  have hw : ∀ᵐ x ∂w.toMeasure, x ∈ s.background :=
    blockMeasure_conull m _ s.background_measurable s.background_nonzero
  have hp : ∀ᵐ x ∂p.toMeasure, x ∈ s.source :=
    blockMeasure_conull m _ s.source_measurable s.source_nonzero
  have ht : ∀ᵐ x ∂v₀.toMeasure, x ∈ s.target :=
    Measure.ae_smul_measure (blockMeasure_conull m _ s.target_measurable s.target_nonzero) M
  have hps := Measure.support_subset_of_isClosed hsource hp
  have hts := Measure.support_subset_of_isClosed htarget ht
  have hm₁ : v₀.toMeasure.real univ = q ^ 2 := by
    change ((M : ℝ≥0∞) • t.toMeasure).real univ = _
    rw [measureReal_ennreal_smul_apply, ENNReal.coe_toReal, blockMeasure_mass, mul_one, hM]
  obtain ⟨A, B, mA, mB, conA, conB, subA, subB, boundA, boundB, smallProd, smallContact⟩ :=
    LaM22SmallComponent.smallComponent_density_bounds π (fun τ ↦ hopt τ.1) hq hR hr.near_angle
      (blockMeasure_mass _ _ _) hm₁ (fun x hx y hy ↦ hnear x (hps hx) y (hts hy))
  have inA := subA.trans hps
  have inB := subB.trans hts
  have outA {x} (hx : x ∈ A) : x ∉ s.background := fun h ↦ s.source_disjoint.le_bot ⟨h, inA hx⟩
  have outB {x} (hx : x ∈ B) : x ∉ s.background := fun h ↦ s.target_disjoint.le_bot ⟨h, inB hx⟩
  let f := s.background.piecewise (fun _ : X ↦ (K : ℝ))
    (fun x ↦ (π.1.toMeasure.fst.rnDeriv p x).toReal)
  let g := s.background.piecewise (fun _ : X ↦ ((K⁻¹ : ℝ≥0) : ℝ))
    (fun y ↦ (π.1.toMeasure.snd.rnDeriv v₀ y).toReal)
  have mf : Measurable f := Measurable.piecewise s.background_measurable measurable_const
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mg : Measurable g := Measurable.piecewise s.background_measurable measurable_const
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have nf (x) : 0 ≤ f x := by by_cases hx : x ∈ s.background <;> simp [f, hx]
  have ng (x) : 0 ≤ g x := by by_cases hx : x ∈ s.background <;> simp [g, hx]
  have fG (x) (hx : x ∈ s.background) : f x = k := by simpa [f, hx] using hk
  have gG (x) (hx : x ∈ s.background) : g x = k⁻¹ := by simp [g, hx, hk]
  have fA (x) (hx : x ∈ A) : κ ≤ f x := by simpa [f, outA hx, p, κ] using (boundA x hx).1
  have gB (y) (hy : y ∈ B) : c / q ≤ g y ∧ g y ≤ κ⁻¹ := by
    simpa [g, outB hy, v₀, t, c, κ] using boundB y hy
  have strictAG (x) (hx : x ∈ A) (y) (hy : y ∈ s.background) :
      hopfLaxCos (dist x y) ^ 2 < f x * g y := by
    rw [gG y hy]
    have hinv : 1 ≤ k⁻¹ := (one_le_inv₀ hkpos).mpr hkle
    calc
      _ ≤ 1 := pow_le_one₀ (hopfLaxCos_nonneg dist_nonneg) (hopfLaxCos_le_one _)
      _ < κ := hκ
      _ ≤ f x := fA x hx
      _ ≤ f x * k⁻¹ := le_mul_of_one_le_right (nf x) hinv
  have strictGB (x) (hx : x ∈ s.background) (y) (hy : y ∈ B) :
      hopfLaxCos (dist x y) ^ 2 < f x * g y := by
    have hD₀ : 0 ≤ D - 2 * r := by linarith only [hr.separated, hr.pos]
    have hDπ : D - 2 * r ≤ Real.pi / 2 := by linarith only [hr.diameter, hr.pos]
    have hd := le_min (hfar x hx y (inB hy)) hDπ
    have hcosle : hopfLaxCos (dist x y) ≤ Real.cos (D - 2 * r) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hD₀
        (by linarith [min_le_right (dist x y) (Real.pi / 2), Real.pi_pos]) hd
    rw [fG x hx]
    calc
      _ ≤ Real.cos (D - 2 * r) ^ 2 := pow_le_pow_left₀ (hopfLaxCos_nonneg dist_nonneg) hcosle 2
      _ < k * (c / q) := by rw [← mul_div_assoc, lt_div_iff₀ hq]; linarith only [hcross]
      _ ≤ k * g y := mul_le_mul_of_nonneg_left (gB y hy).1 hkpos.le
  have prod (x) (hx : x ∈ s.background ∪ A) (y) (hy : y ∈ s.background ∪ B) :
      hopfLaxCos (dist x y) ^ 2 ≤ f x * g y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [fG _ hx, gG _ hy, mul_inv_cancel₀ hkpos.ne']
      exact pow_le_one₀ (hopfLaxCos_nonneg dist_nonneg) (hopfLaxCos_le_one _)
    · exact (strictGB x hx y hy).le
    · exact (strictAG x hx y hy).le
    · simpa [f, g, outA hx, outB hy, p, v₀, t] using smallProd x hx y hy
  have hdiag : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
  have γdef : γ.toMeasure = (((1 - a) * K : ℝ≥0) : ℝ≥0∞) • w.toMeasure.map (fun x ↦ (x, x)) +
      (a : ℝ≥0∞) • π.1.toMeasure := rfl
  have hfst : γ.toMeasure.fst = (((1 - a) * K : ℝ≥0) : ℝ≥0∞) • w.toMeasure +
      (a : ℝ≥0∞) • π.1.toMeasure.fst := by
    rw [γdef, Measure.fst_add]
    simp only [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst hdiag, Function.comp_def, Measure.map_id']
  have hsnd : γ.toMeasure.snd = (((1 - b) * K⁻¹ : ℝ≥0) : ℝ≥0∞) • w.toMeasure +
      (a : ℝ≥0∞) • π.1.toMeasure.snd := by
    rw [γdef, hcoef, Measure.snd_add]
    simp only [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_map measurable_snd hdiag, Function.comp_def, Measure.map_id']
  have udef : u.toFiniteMeasure.toMeasure =
      ((1 - a : ℝ≥0) : ℝ≥0∞) • w.toMeasure + (a : ℝ≥0∞) • p.toMeasure := rfl
  have vdef : v.toFiniteMeasure.toMeasure =
      ((1 - b : ℝ≥0) : ℝ≥0∞) • w.toMeasure + (a : ℝ≥0∞) • v₀.toMeasure := by
    change _ + (b : ℝ≥0∞) • t.toMeasure =
      _ + (a : ℝ≥0∞) • (M : ℝ≥0∞) • t.toMeasure
    rw [smul_smul, ← ENNReal.coe_mul, mul_comm a M, ← hab]
    rfl
  have wf : u.toFiniteMeasure.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      γ.toMeasure.fst := by
    rw [udef, hfst]
    exact withDensity_blocks w.toMeasure p.toMeasure π.1.toMeasure.fst π.2.1 hw
      (hp.mono fun _ h ↦ fun h' ↦ s.source_disjoint.le_bot ⟨h', h⟩) (1 - a) a K
  have wg : v.toFiniteMeasure.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      γ.toMeasure.snd := by
    rw [vdef, hsnd]
    exact withDensity_blocks w.toMeasure v₀.toMeasure π.1.toMeasure.snd π.2.2 hw
      (ht.mono fun _ h ↦ fun h' ↦ s.target_disjoint.le_bot ⟨h', h⟩) (1 - b) a K⁻¹
  have su : ∀ᵐ x ∂u.toFiniteMeasure.toMeasure, x ∈ s.background ∪ A := by
    rw [udef, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (hw.mono fun _ h ↦ Or.inl h) _,
      Measure.ae_smul_measure ((show ∀ᵐ x ∂p.toMeasure, x ∈ A from conA).mono fun _ h ↦ Or.inr h) _⟩
  have sv : ∀ᵐ x ∂v.toFiniteMeasure.toMeasure, x ∈ s.background ∪ B := by
    rw [vdef, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (hw.mono fun _ h ↦ Or.inl h) _,
      Measure.ae_smul_measure
        ((show ∀ᵐ y ∂v₀.toMeasure, y ∈ B from conB).mono fun _ h ↦ Or.inr h) _⟩
  have contact : ∀ᵐ z ∂γ.toMeasure, f z.1 * g z.2 = hopfLaxCos (dist z.1 z.2) ^ 2 := by
    rw [γdef, ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure
      apply (ae_map_iff hdiag.aemeasurable (measurableSet_eq_fun
        ((mf.comp measurable_fst).mul (mg.comp measurable_snd))
        (by unfold hopfLaxCos; fun_prop))).mpr
      filter_upwards [hw] with x hx
      simp [fG x hx, gG x hx, hkpos.ne']
    · apply Measure.ae_smul_measure
      filter_upwards [smallContact] with z hz
      simpa [f, g, outA hz.1, outB hz.2.1, p, t, v₀] using hz.2.2
  have minimizes := minimizes_of_density_contact γ mf.ennreal_ofReal mg.ennreal_ofReal wf wg
    (s.background_measurable.union mA) (s.background_measurable.union mB) su sv
    (fun x hx y hy ↦ by
      simpa only [ENNReal.ofReal_mul (nf x), hopfLaxCos] using
        ENNReal.ofReal_le_ofReal (prod x hx y hy))
    (contact.mono fun z hz ↦ by
      simpa only [ENNReal.ofReal_mul (nf z.1), hopfLaxCos] using congrArg ENNReal.ofReal hz)
  let Γ : OrdinaryPlan u.toFiniteMeasure v.toFiniteMeasure :=
    ⟨γ, wf ▸ withDensity_absolutelyContinuous _ _, wg ▸ withDensity_absolutelyContinuous _ _⟩
  refine ⟨minimizes, ?_, ?_, fun α hα hcost ↦ ?_⟩
  · have h := hkDistance_sq_add_twice_mass_of_minimizes Γ (fun τ ↦ minimizes τ.1)
    have mass (p : SHKMeasure X) : p.toHKMeasure.toFiniteMeasure.toMeasure.real univ = 1 := by
      change p.toProbabilityMeasure.toMeasure.real univ = 1
      simp [Measure.real]
    have um : u.toFiniteMeasure.toMeasure.real univ = 1 :=
      mass (endpoint m s.background_nonzero s.source_nonzero a ha.le)
    have vm : v.toFiniteMeasure.toMeasure.real univ = 1 :=
      mass (endpoint m s.background_nonzero s.target_nonzero b hb.le)
    simpa only [um, vm, one_add_one_eq_two] using h
  · let S := (s.background ∪ A) ∩ {x | (γ.toMeasure.fst.rnDeriv u.toFiniteMeasure x).toReal = f x}
    let T := (s.background ∪ B) ∩ {y | (γ.toMeasure.snd.rnDeriv v.toFiniteMeasure y).toReal = g y}
    have mS : MeasurableSet S := (s.background_measurable.union mA).inter
      (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal mf)
    have mT : MeasurableSet T := (s.background_measurable.union mB).inter
      (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal mg)
    refine ⟨S, T, mS, mT, su.and (ae_density_representative u.toFiniteMeasure
      ⟨γ.toMeasure.fst, inferInstance⟩ f mf nf wf), sv.and (ae_density_representative
      v.toFiniteMeasure ⟨γ.toMeasure.snd, inferInstance⟩ g mg ng wg), ?_⟩
    rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ cross
    change (γ.toMeasure.fst.rnDeriv u.toFiniteMeasure x).toReal = f x at ex
    change (γ.toMeasure.snd.rnDeriv v.toFiniteMeasure y).toReal = g y at ey
    rw [ex, ey]
    rcases cross with ⟨hxG, hyG⟩ | ⟨hxG, hyG⟩
    · exact strictGB x hxG y (hy.resolve_left hyG)
    · exact strictAG x (hx.resolve_left hxG) y hyG
  · have he := classify_optimal o Γ minimizes hkpos hκpos f g mf mg nf ng wf wg
      (s.background_measurable.union mA) (s.background_measurable.union mB) su sv fG gG fA
      (fun y hy ↦ ⟨(div_pos hc hq).trans_le (gB y hy).1, (gB y hy).2⟩)
      strictAG strictGB α hα hcost
    filter_upwards [he] with z hz
    rcases hz with hz | hz | ⟨h₀, h₁, hx, hy, hrad⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨h₀, h₁, inA hx, inB hy, hrad⟩)

/-- Every physical optimizer has the block structure, without prescribing an ordinary
optimizer. Existence for the small pair follows from concrete HK attainment. -/
theorem ae_endpointPair [CompleteSpace X] (m : Measure X) [IsFiniteMeasure m] (s : Blocks m) (o : X)
    {D q r : ℝ} (hr : RadiusConditions D q r)
    (hsource : IsClosed s.source) (htarget : IsClosed s.target)
    (hnear : ∀ x ∈ s.source, ∀ y ∈ s.target, dist x y ≤ r + r ^ 2)
    (hfar : ∀ x ∈ s.background, ∀ y ∈ s.target, D - 2 * r ≤ dist x y)
    {a b M : ℝ≥0} (ha₀ : 0 < a) (ha : a < 1) (hb : b < 1)
    (hM : (M : ℝ) = q ^ 2) (hab : b = M * a)
    (hcross : q * Real.cos (D - 2 * r) ^ 2 <
      Real.sqrt ((1 - (b : ℝ)) / (1 - (a : ℝ))) * Real.cos (r + r ^ 2) ^ 2) :
    let u := (endpoint m s.background_nonzero s.source_nonzero a ha.le).toHKMeasure
    let v := (endpoint m s.background_nonzero s.target_nonzero b hb.le).toHKMeasure
    let k := Real.sqrt ((1 - (b : ℝ)) / (1 - (a : ℝ)))
    let κ := q * Real.cos (r + r ^ 2) ^ 2
    ∀ α : FiniteMeasure (PhysicalCone X × PhysicalCone X), AdmissiblePlan u v α →
      conePlanCost α = hkCostInf u v → ∀ᵐ z ∂α.toMeasure,
        EndpointPair o s.background s.source s.target k κ z := by
  obtain ⟨π, _, hopt⟩ := exists_ordinaryPlan_minimizes (blockMeasure m s.source s.source_nonzero)
    (M • blockMeasure m s.target s.target_nonzero)
  exact (decoupled_optimal m s o hr hsource htarget hnear hfar ha₀ ha hb hM hab hcross π hopt).2.2.2

/-- Quantitative estimates in Step 4 from the explicit mass identity (E.3). Here
`b = M ε²` in the paper. The two unequal positive background masses distinguish the endpoints. -/
theorem distance_bounds_of_decoupled_mass [CompleteSpace X]
    (m : Measure X) [IsFiniteMeasure m] (s : Blocks m) {a b : ℝ≥0} (hab : a < b) (hb : b < 1)
    (π : FiniteMeasure (X × X)) :
    let u := endpoint m s.background_nonzero s.source_nonzero a (hab.trans hb).le
    let v := endpoint m s.background_nonzero s.target_nonzero b hb.le
    let γ := decoupledPlan (blockMeasure m s.background s.background_nonzero) π a b
    let L := hkDistance u.toHKMeasure v.toHKMeasure
    L ^ 2 + 2 * γ.toMeasure.real univ = 2 →
      0 < L ∧ L ^ 2 < 2 * (b : ℝ) ∧ dist u v < Real.pi / 2 * Real.sqrt (b : ℝ) := by
  intro u v γ L hmass
  let : Nonempty X := nonempty_of_isProbabilityMeasure u.toProbabilityMeasure.toMeasure
  let w := blockMeasure m s.background s.background_nonzero
  let K := NNReal.sqrt ((1 - b) / (1 - a))
  have ha := hab.trans hb
  have ha' : 0 < 1 - a := tsub_pos_of_lt ha
  have hb' : 0 < 1 - b := tsub_pos_of_lt hb
  have hweights : 1 - b < 1 - a := by
    change ((1 - b : ℝ≥0) : ℝ) < ((1 - a : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub hb.le, NNReal.coe_sub ha.le]
    linarith only [show (a : ℝ) < b from hab]
  have hkpos : 0 < K := NNReal.sqrt_pos.mpr (div_pos hb' ha')
  have hklt : K < 1 := by
    simpa [K] using NNReal.sqrt_lt_sqrt.mpr ((div_lt_one ha').mpr hweights)
  have hweight : 1 - b < (1 - a) * K := by
    calc
      1 - b = ((1 - a) * K) * K := by
        have hs := (eq_div_iff ha'.ne').mp (NNReal.sq_sqrt ((1 - b) / (1 - a)))
        simpa only [K, pow_two, mul_comm, mul_left_comm, mul_assoc] using hs.symm
      _ < _ := mul_lt_of_lt_one_right (mul_pos ha' hkpos) hklt
  have hγ : γ.toMeasure.real univ =
      (((1 - a) * K : ℝ≥0) : ℝ) + (a : ℝ) * π.toMeasure.real univ := by
    change (((1 - a) * K) • (w.map (fun x ↦ (x, x))).toMeasure + a • π.toMeasure).real univ = _
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
    have hdiag : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
    have hw : (w.map (fun x ↦ (x, x))).toMeasure.real univ = 1 := by
      rw [Measure.real, FiniteMeasure.toMeasure_map, Measure.map_apply hdiag MeasurableSet.univ,
        preimage_univ]
      exact blockMeasure_mass _ _ _
    rw [hw, mul_one]
  have hγgt : 1 - (b : ℝ) < γ.toMeasure.real univ := by
    rw [hγ, ← NNReal.coe_one, ← NNReal.coe_sub hb.le]
    exact (show ((1 - b : ℝ≥0) : ℝ) < ((1 - a) * K : ℝ≥0) from hweight).trans_le
      (le_add_of_nonneg_right (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg))
  have hsq : L ^ 2 < 2 * (b : ℝ) := by linarith only [hmass, hγgt]
  have bg {A : Set X} (hd : Disjoint s.background A) (nz : m A ≠ 0) (t : ℝ≥0) (ht : t ≤ 1) :
      (endpoint m s.background_nonzero nz t ht).toProbabilityMeasure.toMeasure.real s.background =
        1 - (t : ℝ) := by
    rw [Measure.real, endpoint_measure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply s.background_measurable,
      Measure.restrict_apply s.background_measurable, inter_self, hd.inter_eq]
    simp only [smul_eq_mul, measure_empty, mul_zero, add_zero, mul_assoc,
      ENNReal.inv_mul_cancel s.background_nonzero (measure_ne_top _ _), mul_one,
      ENNReal.coe_toReal, NNReal.coe_sub ht, NNReal.coe_one]
  have huv : u.toHKMeasure ≠ v.toHKMeasure := by
    intro he
    have hh := congrArg (fun z : HKMeasure X ↦ z.toFiniteMeasure.toMeasure.real s.background) he
    change u.toProbabilityMeasure.toMeasure.real s.background =
      v.toProbabilityMeasure.toMeasure.real s.background at hh
    dsimp only [u, v] at hh
    rw [bg s.source_disjoint, bg s.target_disjoint] at hh
    linarith only [hh, show (a : ℝ) < b from hab]
  have hpos : 0 < L := lt_of_le_of_ne (hkDistance_nonneg _ _)
    (fun h ↦ huv ((hkDistance_eq_zero_iff _ _).mp h.symm))
  have hsphere := SHKMeasure.metricCone.dist_le_mul_dist_unit u v
    (SHKMeasure.sphere.dist_le_pi_div_two u v)
  have coneOne (z : SHKMeasure X) : SHKMeasure.metricCone.scale 1 z = z.toHKMeasure := by simp
  rw [coneOne, coneOne, HKMeasure.dist_eq_hkDistance] at hsphere
  refine ⟨hpos, hsq, hsphere.trans_lt ?_⟩
  calc
    _ < Real.pi / (2 * Real.sqrt 2) * Real.sqrt (2 * (b : ℝ)) :=
      mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt hsq) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp

end LaM22BlockOptimality
