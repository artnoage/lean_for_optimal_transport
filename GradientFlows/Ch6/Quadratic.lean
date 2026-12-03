module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Injectivity

/-!
# AGS §6.2.3: the quadratic case

For the cost `c(x, y) = ‖x − y‖²/2` on a real inner product space (`quadCost`), the theory of §6.1
becomes classical convex analysis.

* `cMonotone_iff_cCyclicMonotone`: for any finite cost, c-monotonicity (all permutations) is
  equivalent to its cyclic form, through Rockafellar's construction.
* `cMonotone_quadCost_iff`: c-monotone sets are the cyclically monotone sets (6.2.10).
* `quadTilde_cTransform`: `(u^c)~ = (ũ)*`, with `ũ = ‖·‖²/2 − u` and `*` the Fenchel conjugate.
* `lowerSemicontinuous_quadTilde`, `convex_epigraph_quadTilde`: `ũ` is l.s.c. and convex when `u` is
  c-concave.
* `add_cTransform_quadCost_iff`, `add_fenchelConj_eq_iff`: `u(x) + u^c(y) = c(x, y)` iff
  `ũ(x) + ũ*(y) = ⟨x, y⟩` iff `y ∈ ∂ũ(x)`.
* `exists_convex_of_cyclicallyMonotone`, `cyclicallyMonotone_of_subgradient`: Rockafellar's theorem.
* `optimal_tfae_quadCost`: for `μ, ν ∈ P₂(X)`, optimality ⇔ cyclically monotone support ⇔ (6.2.11);
  `exists_convex_potential_quadCost` gives one convex potential for all optimal plans.
* `fenchelConj_fenchelConj_eq` (Fenchel–Moreau) and `cConcave_quadCost_iff`: the first bullet, with the
  converse corrected for improper functions.
* `brenier_hilbert`, `brenier_euclidean`: Brenier's theorem.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Cyclic c-monotonicity -/

section Cyclic

variable {X Y : Type*}

/-- **For a finite cost, c-monotonicity is equivalent to cyclic c-monotonicity.** The Rockafellar
potential `ϕ` of a cyclically c-monotone set satisfies `ϕ(x) + ϕ^c(y) = c(x, y)` on it, hence
`∑ c(xᵢ, y_σ(i)) ≥ ∑ ϕ(xᵢ) + ϕ^c(y_σ(i)) = ∑ c(xᵢ, yᵢ)` for every permutation `σ`. -/
theorem cMonotone_iff_cCyclicMonotone {c : X × Y → ℝ≥0∞} (hfin : ∀ z, c z ≠ ⊤)
    {Γ : Set (X × Y)} : CMonotone c Γ ↔ CCyclicMonotone c Γ := by
  refine ⟨CMonotone.cyclic, fun hΓ n p hp σ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨ϕ, -, -, hϕtop, -, hϕbot, hϕeq⟩ :=
    exists_rockafellar_potential_of_cyclic hfin hΓ (hp ⟨0, hn⟩)
  have key : ∀ i, cTransform c ϕ (p i).2 ≠ ⊥ ∧ cTransform c ϕ (p i).2 ≠ ⊤ ∧
      (cTransform c ϕ (p i).2).toReal = (c (p i)).toReal - (ϕ (p i).1).toReal := by
    intro i
    have h := hϕeq _ (hp i)
    rw [← EReal.coe_ennreal_toReal (hfin _)] at h
    exact EReal.finite_of_add_eq (hϕbot _ (hp i)) (hϕtop _) h
  have hreal : ∑ i, (c (p i)).toReal ≤ ∑ i, (c ((p i).1, (p (σ i)).2)).toReal := by
    calc ∑ i, (c (p i)).toReal
        = ∑ i, ((ϕ (p i).1).toReal + (cTransform c ϕ (p i).2).toReal) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(key i).2.2]; ring
      _ = ∑ i, ((ϕ (p i).1).toReal + (cTransform c ϕ (p (σ i)).2).toReal) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Equiv.sum_comp σ (fun i ↦ (cTransform c ϕ (p i).2).toReal)]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ toReal_add_toReal_cTransform_le hfin
            (hϕbot _ (hp i)) (hϕtop _) (key (σ i)).1 (key (σ i)).2.1
  rwa [← ENNReal.toReal_sum (fun i _ ↦ hfin _), ← ENNReal.toReal_sum (fun i _ ↦ hfin _),
    ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fun i _ ↦ hfin _)
      (ENNReal.sum_ne_top.2 fun i _ ↦ hfin _)] at hreal

theorem rev_finRotate_symm (n : ℕ) (i : Fin n) :
    Fin.rev ((finRotate n).symm i) = finRotate n (Fin.rev i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [finRotate_symm_apply, Fin.rev_sub, eq_comm, ← Equiv.eq_symm_apply, finRotate_symm_apply]
    exact (add_sub_cancel_right _ _).symm

end Cyclic

/-! ### The quadratic cost -/

section Quadratic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

omit [InnerProductSpace ℝ X] in
theorem pCost_two (z : X × X) : pCost 2 z = ‖z.1 - z.2‖ ^ 2 / 2 := by
  rw [pCost, Real.rpow_two]

/-- The quadratic cost `c(x, y) = ‖x − y‖²/2` (the case `p = 2` of `pCost`). -/
noncomputable abbrev quadCost : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (pCost 2 z)

theorem quadCost_toReal (z : X × X) :
    (quadCost z).toReal = ‖z.1‖ ^ 2 / 2 - ⟪z.1, z.2⟫ + ‖z.2‖ ^ 2 / 2 := by
  rw [ENNReal.toReal_ofReal (by rw [pCost_two]; positivity), pCost_two, norm_sub_sq_real]
  ring

theorem quadCost_coe (z : X × X) :
    (quadCost z : EReal) = ((‖z.1‖ ^ 2 / 2 - ⟪z.1, z.2⟫ + ‖z.2‖ ^ 2 / 2 : ℝ) : EReal) := by
  rw [← quadCost_toReal, EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top]

omit [InnerProductSpace ℝ X] in
theorem quadCost_ne_top (z : X × X) : quadCost z ≠ ⊤ := ENNReal.ofReal_ne_top

omit [InnerProductSpace ℝ X] in
theorem quadCost_swap (x y : X) : quadCost (x, y) = quadCost (y, x) := by
  show ENNReal.ofReal (pCost 2 (x, y)) = ENNReal.ofReal (pCost 2 (y, x))
  rw [pCost_two, pCost_two, norm_sub_rev]

/-- **Cyclic monotonicity (6.2.10)**: `∑ₖ ⟨xₖ − x_{k−1}, yₖ⟩ ≥ 0` for every cyclic choice of points
`(xₖ, yₖ) ∈ Γ` (indices mod `n`). -/
def CyclicallyMonotone (Γ : Set (X × X)) : Prop :=
  ∀ (n : ℕ) (p : Fin n → X × X), (∀ i, p i ∈ Γ) →
    0 ≤ ∑ i, ⟪(p i).1 - (p ((finRotate n).symm i)).1, (p i).2⟫

theorem sum_inner_rev (n : ℕ) (p : Fin n → X × X) :
    ∑ i, ⟪(p (Fin.rev i)).1 - (p (Fin.rev ((finRotate n).symm i))).1, (p (Fin.rev i)).2⟫ =
      ∑ j, ⟪(p j).1 - (p (finRotate n j)).1, (p j).2⟫ := by
  simp_rw [rev_finRotate_symm]
  exact Equiv.sum_comp Fin.revPerm (fun j ↦ ⟪(p j).1 - (p (finRotate n j)).1, (p j).2⟫)

theorem quadCost_cyclic_iff (n : ℕ) (p : Fin n → X × X) :
    ∑ i, quadCost (p i) ≤ ∑ i, quadCost ((p i).1, (p ((finRotate n).symm i)).2) ↔
      0 ≤ ∑ j, ⟪(p j).1 - (p (finRotate n j)).1, (p j).2⟫ := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fun i _ ↦ quadCost_ne_top _)
    (ENNReal.sum_ne_top.2 fun i _ ↦ quadCost_ne_top _),
    ENNReal.toReal_sum (fun i _ ↦ quadCost_ne_top _),
    ENNReal.toReal_sum (fun i _ ↦ quadCost_ne_top _)]
  simp only [quadCost_toReal]
  have e1 : ∑ i, ‖(p ((finRotate n).symm i)).2‖ ^ 2 / 2 = ∑ i, ‖(p i).2‖ ^ 2 / 2 :=
    Equiv.sum_comp (finRotate n).symm (fun i ↦ ‖(p i).2‖ ^ 2 / 2)
  have e2 : ∑ i, ⟪(p i).1, (p ((finRotate n).symm i)).2⟫ = ∑ j, ⟪(p (finRotate n j)).1, (p j).2⟫ := by
    rw [← Equiv.sum_comp (finRotate n) (fun i ↦ ⟪(p i).1, (p ((finRotate n).symm i)).2⟫)]
    simp only [Equiv.symm_apply_apply]
  have e3 : ∑ j, ⟪(p j).1 - (p (finRotate n j)).1, (p j).2⟫ =
      ∑ j, ⟪(p j).1, (p j).2⟫ - ∑ j, ⟪(p (finRotate n j)).1, (p j).2⟫ := by
    simp [inner_sub_left, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e3]
  constructor <;> intro h <;> linarith

/-- **c-monotone = cyclically monotone** for the quadratic cost (AGS §6.2.3, (6.2.10)). -/
theorem cMonotone_quadCost_iff {Γ : Set (X × X)} :
    CMonotone quadCost Γ ↔ CyclicallyMonotone Γ := by
  rw [cMonotone_iff_cCyclicMonotone quadCost_ne_top]
  constructor
  · intro h n p hp
    have := (quadCost_cyclic_iff n (p ∘ Fin.rev)).1 (h n _ fun i ↦ hp _)
    rw [← sum_inner_rev] at this
    simpa using this
  · intro h n p hp
    rw [quadCost_cyclic_iff, ← sum_inner_rev]
    exact h n _ fun i ↦ hp _

/-! ### `ũ = ‖·‖²/2 − u` and the Fenchel conjugate -/

theorem EReal.coe_sub_coe_sub (r : ℝ) (a : EReal) : (r : EReal) - ((r : EReal) - a) = a := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe a => rw [← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring

theorem EReal.coe_sub_iInf {ι : Sort*} (r : ℝ) (f : ι → EReal) :
    (r : EReal) - ⨅ i, f i = ⨆ i, ((r : EReal) - f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.sub_le_sub le_rfl (iInf_le f i))
  set S := ⨆ i, ((r : EReal) - f i)
  have h : (r : EReal) - S ≤ ⨅ i, f i := le_iInf fun i ↦ by
    calc (r : EReal) - S ≤ (r : EReal) - ((r : EReal) - f i) :=
          EReal.sub_le_sub le_rfl (le_iSup (fun i ↦ (r : EReal) - f i) i)
      _ = f i := EReal.coe_sub_coe_sub r (f i)
  calc (r : EReal) - ⨅ i, f i ≤ (r : EReal) - ((r : EReal) - S) := EReal.sub_le_sub le_rfl h
    _ = S := EReal.coe_sub_coe_sub r S

/-- `ũ(x) = ‖x‖²/2 − u(x)`. -/
noncomputable def quadTilde (u : X → EReal) (x : X) : EReal := ((‖x‖ ^ 2 / 2 : ℝ) : EReal) - u x

/-- The Legendre–Fenchel–Moreau conjugate `f*(y) = sup_x ⟨x, y⟩ − f(x)`. -/
noncomputable def fenchelConj (f : X → EReal) (y : X) : EReal := ⨆ x, ((⟪x, y⟫ : ℝ) : EReal) - f x

omit [InnerProductSpace ℝ X] in
theorem quadTilde_quadTilde (u : X → EReal) : quadTilde (quadTilde u) = u :=
  funext fun x ↦ EReal.coe_sub_coe_sub _ (u x)

omit [InnerProductSpace ℝ X] in
theorem quadTilde_ne_bot {u : X → EReal} {x : X} (h : u x ≠ ⊤) : quadTilde u x ≠ ⊥ := by
  unfold quadTilde
  induction hu : u x using EReal.rec with
  | bot => simp
  | top => exact absurd hu h
  | coe a => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _

theorem sub_csub_quadCost (x y : X) (a : EReal) :
    ((‖y‖ ^ 2 / 2 : ℝ) : EReal) - csub (quadCost (x, y)) a =
      ((⟪x, y⟫ : ℝ) : EReal) - (((‖x‖ ^ 2 / 2 : ℝ) : EReal) - a) := by
  rw [csub_of_ne_top (quadCost_ne_top _), quadCost_coe]
  induction a using EReal.rec with
  | bot => rw [EReal.coe_sub_bot, EReal.sub_top, EReal.coe_sub_bot, EReal.sub_top]
  | top => rw [EReal.sub_top, EReal.coe_sub_bot, EReal.sub_top, EReal.coe_sub_bot]
  | coe a =>
    simp only [← EReal.coe_sub]
    congr 1
    ring

/-- **`(u^c)~ = (ũ)*`** (AGS §6.2.3, second bullet). -/
theorem quadTilde_cTransform (u : X → EReal) :
    quadTilde (cTransform quadCost u) = fenchelConj (quadTilde u) := by
  funext y
  unfold quadTilde cTransform fenchelConj
  rw [EReal.coe_sub_iInf]
  exact iSup_congr fun x ↦ sub_csub_quadCost x y (u x)

omit [InnerProductSpace ℝ X] in
theorem cTransform'_quadCost (v : X → EReal) : cTransform' quadCost v = cTransform quadCost v := by
  funext x
  unfold cTransform' cTransform
  exact iInf_congr fun y ↦ by rw [quadCost_swap]

theorem quadTilde_cTransform' (v : X → EReal) :
    quadTilde (cTransform' quadCost v) = fenchelConj (quadTilde v) := by
  rw [cTransform'_quadCost, quadTilde_cTransform]

theorem lowerSemicontinuous_fenchelConj (g : X → EReal) : LowerSemicontinuous (fenchelConj g) := by
  refine lowerSemicontinuous_iSup fun x ↦ Continuous.lowerSemicontinuous ?_
  generalize g x = b
  induction b using EReal.rec with
  | bot => simp only [EReal.coe_sub_bot]; exact continuous_const
  | top => simp only [EReal.sub_top]; exact continuous_const
  | coe b =>
    simp only [← EReal.coe_sub]
    exact continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).sub continuous_const)

theorem convex_epigraph_fenchelConj (g : X → EReal) :
    Convex ℝ {p : X × ℝ | fenchelConj g p.1 ≤ (p.2 : EReal)} := by
  have h : {p : X × ℝ | fenchelConj g p.1 ≤ (p.2 : EReal)} =
      ⋂ x, {p : X × ℝ | ((⟪x, p.1⟫ : ℝ) : EReal) - g x ≤ (p.2 : EReal)} := by
    ext p; simp [fenchelConj, iSup_le_iff]
  rw [h]
  refine convex_iInter fun x ↦ ?_
  generalize g x = b
  induction b using EReal.rec with
  | bot =>
    convert convex_empty (𝕜 := ℝ) (E := X × ℝ)
    ext p; simp
  | top =>
    convert convex_univ (𝕜 := ℝ) (E := X × ℝ)
    ext p; simp
  | coe b =>
    intro p hp q hq s t hs ht hst
    simp only [mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_add_right, inner_smul_right] at hp hq ⊢
    have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hp hs, mul_le_mul_of_nonneg_left hq ht, hb]

/-- **c-concave functions are `‖·‖²/2` minus a convex l.s.c. function** (AGS §6.2.3, first bullet,
forward direction): `ũ` is l.s.c. and has a convex epigraph. -/
theorem lowerSemicontinuous_quadTilde {u : X → EReal} (hu : CConcave quadCost u) :
    LowerSemicontinuous (quadTilde u) := by
  obtain ⟨v, rfl⟩ := hu
  rw [quadTilde_cTransform']
  exact lowerSemicontinuous_fenchelConj _

theorem convex_epigraph_quadTilde {u : X → EReal} (hu : CConcave quadCost u) :
    Convex ℝ {p : X × ℝ | quadTilde u p.1 ≤ (p.2 : EReal)} := by
  obtain ⟨v, rfl⟩ := hu
  rw [quadTilde_cTransform']
  exact convex_epigraph_fenchelConj _

/-! ### Subgradients -/

/-- `y ∈ ∂ϕ(x)`: `ϕ(x)` is finite and `ϕ(z) ≥ ϕ(x) + ⟨y, z − x⟩` for all `z`. -/
def IsSubgradient (ϕ : X → EReal) (x y : X) : Prop :=
  ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤ ∧ ∀ z, ϕ x + ((⟪y, z - x⟫ : ℝ) : EReal) ≤ ϕ z

theorem EReal.ne_bot_ne_top_of_add_eq_coe {a b : EReal} {r : ℝ} (h : a + b = (r : EReal)) :
    a ≠ ⊥ ∧ a ≠ ⊤ := by
  induction a using EReal.rec with
  | bot => simp at h
  | top =>
    induction b using EReal.rec with
    | bot => simp at h
    | top => simp at h
    | coe b => simp at h
  | coe a => exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- **Fenchel–Young equality**: `ϕ(x) + ϕ*(y) = ⟨x, y⟩` iff `y ∈ ∂ϕ(x)`. -/
theorem add_fenchelConj_eq_iff (ϕ : X → EReal) (x y : X) :
    ϕ x + fenchelConj ϕ y = ((⟪x, y⟫ : ℝ) : EReal) ↔ IsSubgradient ϕ x y := by
  have cxy := real_inner_comm x y
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := EReal.ne_bot_ne_top_of_add_eq_coe h
    obtain ⟨h3, h4, h5⟩ := EReal.finite_of_add_eq h1 h2 h
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ϕ x = a := ⟨(ϕ x).toReal, (EReal.coe_toReal h2 h1).symm⟩
    have hF : fenchelConj ϕ y = ((⟪x, y⟫ - a : ℝ) : EReal) := by
      rw [← EReal.coe_toReal h4 h3, h5, ha, EReal.toReal_coe]
    refine ⟨h1, h2, fun z ↦ ?_⟩
    have hz : ((⟪z, y⟫ : ℝ) : EReal) - ϕ z ≤ fenchelConj ϕ y :=
      le_iSup (fun z ↦ ((⟪z, y⟫ : ℝ) : EReal) - ϕ z) z
    rw [hF] at hz
    rw [ha]
    induction hϕz : ϕ z using EReal.rec with
    | bot => rw [hϕz, EReal.coe_sub_bot] at hz; exact absurd hz (not_le.2 (EReal.coe_lt_top _))
    | top => exact le_top
    | coe w =>
      rw [hϕz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right]
      have czy := real_inner_comm z y
      linarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ϕ x = a := ⟨(ϕ x).toReal, (EReal.coe_toReal h2 h1).symm⟩
    have hle : fenchelConj ϕ y ≤ ((⟪x, y⟫ - a : ℝ) : EReal) := iSup_le fun z ↦ by
      have := h3 z
      rw [ha, ← EReal.coe_add] at this
      induction hϕz : ϕ z using EReal.rec with
      | bot => rw [hϕz] at this; exact absurd this (not_le.2 (EReal.bot_lt_coe _))
      | top => rw [EReal.sub_top]; exact bot_le
      | coe w =>
        rw [hϕz, EReal.coe_le_coe_iff, inner_sub_right] at this
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have czy := real_inner_comm z y
        linarith
    have hge : ((⟪x, y⟫ - a : ℝ) : EReal) ≤ fenchelConj ϕ y := by
      refine le_trans (le_of_eq ?_) (le_iSup (fun z ↦ ((⟪z, y⟫ : ℝ) : EReal) - ϕ z) x)
      rw [ha, ← EReal.coe_sub]
    rw [ha, le_antisymm hle hge, ← EReal.coe_add]
    congr 1
    ring

omit [InnerProductSpace ℝ X] in
theorem EReal.ne_of_coe_sub {r : ℝ} {a : EReal} (h1 : (r : EReal) - a ≠ ⊥)
    (h2 : (r : EReal) - a ≠ ⊤) : a ≠ ⊥ ∧ a ≠ ⊤ := by
  induction a using EReal.rec with
  | bot => exact absurd (EReal.coe_sub_bot r) h2
  | top => exact absurd (EReal.sub_top _) h1
  | coe a => exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- **`u(x) + u^c(y) = c(x, y)` iff `ũ(x) + ũ*(y) = ⟨x, y⟩`.** -/
theorem add_cTransform_quadCost_iff (u : X → EReal) (x y : X) :
    u x + cTransform quadCost u y = quadCost (x, y) ↔
      quadTilde u x + fenchelConj (quadTilde u) y = ((⟪x, y⟫ : ℝ) : EReal) := by
  rw [← quadTilde_cTransform, quadCost_coe]
  unfold quadTilde
  generalize cTransform quadCost u y = w
  by_cases hf : u x ≠ ⊥ ∧ u x ≠ ⊤ ∧ w ≠ ⊥ ∧ w ≠ ⊤
  · obtain ⟨h1, h2, h3, h4⟩ := hf
    rw [← EReal.coe_toReal h2 h1, ← EReal.coe_toReal h4 h3]
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      obtain ⟨h1, h2⟩ := EReal.ne_bot_ne_top_of_add_eq_coe h
      obtain ⟨h3, h4, -⟩ := EReal.finite_of_add_eq h1 h2 h
      exact absurd ⟨h1, h2, h3, h4⟩ hf
    · intro h
      obtain ⟨h1, h2⟩ := EReal.ne_bot_ne_top_of_add_eq_coe h
      obtain ⟨h3, h4, -⟩ := EReal.finite_of_add_eq h1 h2 h
      obtain ⟨h5, h6⟩ := EReal.ne_of_coe_sub h1 h2
      obtain ⟨h7, h8⟩ := EReal.ne_of_coe_sub h3 h4
      exact absurd ⟨h5, h6, h7, h8⟩ hf

/-- **Rockafellar's theorem**: a cyclically monotone set lies in the graph of the subdifferential
of a convex l.s.c. function `ϕ : X → (−∞, +∞]`. -/
theorem exists_convex_of_cyclicallyMonotone {Γ : Set (X × X)} (hΓ : CyclicallyMonotone Γ) :
    ∃ ϕ : X → EReal, LowerSemicontinuous ϕ ∧ Convex ℝ {p : X × ℝ | ϕ p.1 ≤ (p.2 : EReal)} ∧
      (∀ x, ϕ x ≠ ⊥) ∧ ∀ z ∈ Γ, IsSubgradient ϕ z.1 z.2 := by
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨fun _ ↦ 0, lowerSemicontinuous_const, ?_, fun _ ↦ by simp, by simp⟩
    intro p hp q hq s t hs ht hst
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    rw [EReal.coe_add, ← EReal.coe_zero]
    exact_mod_cast add_nonneg (mul_nonneg hs (EReal.coe_nonneg.1 hp))
      (mul_nonneg ht (EReal.coe_nonneg.1 hq))
  have hc := (cMonotone_iff_cCyclicMonotone quadCost_ne_top).1 (cMonotone_quadCost_iff.2 hΓ)
  obtain ⟨u, hu, -, hutop, -, -, hueq⟩ := exists_rockafellar_potential_of_cyclic
    quadCost_ne_top hc hz₀
  refine ⟨quadTilde u, lowerSemicontinuous_quadTilde hu, convex_epigraph_quadTilde hu,
    fun x ↦ quadTilde_ne_bot (hutop x), fun z hz ↦ ?_⟩
  rw [← add_fenchelConj_eq_iff, ← add_cTransform_quadCost_iff]
  exact hueq z hz

/-- **Converse of Rockafellar's theorem**: every subset of the graph of a subdifferential is
cyclically monotone. -/
theorem cyclicallyMonotone_of_subgradient {ϕ : X → EReal} {Γ : Set (X × X)}
    (h : ∀ z ∈ Γ, IsSubgradient ϕ z.1 z.2) : CyclicallyMonotone Γ := by
  intro n p hp
  set a : Fin n → ℝ := fun i ↦ (ϕ (p i).1).toReal
  have ha : ∀ i, ϕ (p i).1 = (a i : EReal) := fun i ↦
    (EReal.coe_toReal (h _ (hp i)).2.1 (h _ (hp i)).1).symm
  have hi : ∀ i, a i + ⟪(p i).2, (p ((finRotate n).symm i)).1 - (p i).1⟫ ≤
      a ((finRotate n).symm i) := fun i ↦ by
    have := (h _ (hp i)).2.2 (p ((finRotate n).symm i)).1
    rwa [ha, ha, ← EReal.coe_add, EReal.coe_le_coe_iff] at this
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n).symm a] at hs
  have : ∑ i, ⟪(p i).1 - (p ((finRotate n).symm i)).1, (p i).2⟫ =
      -∑ i, ⟪(p i).2, (p ((finRotate n).symm i)).1 - (p i).1⟫ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [this]
  linarith

end Quadratic

/-! ### Optimality for `μ, ν ∈ P₂(X)` -/

section Optimality

/-- A c-concave function (finite cost) which is `< +∞` somewhere is `< +∞` everywhere. -/
theorem CConcave.ne_top {X Y : Type*} {c : X × Y → ℝ≥0∞} (hfin : ∀ z, c z ≠ ⊤) {u : X → EReal}
    (hu : CConcave c u) {x₀ : X} (h0 : u x₀ ≠ ⊤) (x : X) : u x ≠ ⊤ := by
  obtain ⟨v, rfl⟩ := hu
  intro hx
  apply h0
  have hv : ∀ y, v y = ⊥ := fun y ↦ by
    have h : csub (c (x, y)) (v y) = ⊤ := top_unique (hx ▸ iInf_le _ y)
    rw [csub_of_ne_top (hfin _)] at h
    rw [← EReal.coe_ennreal_toReal (hfin _)] at h
    induction hvy : v y using EReal.rec with
    | bot => rfl
    | top => rw [hvy, EReal.sub_top] at h; exact absurd h (by decide)
    | coe b => rw [hvy, ← EReal.coe_sub] at h; exact absurd h (EReal.coe_ne_top _)
  refine top_unique (le_iInf fun y ↦ ?_)
  rw [hv y, csub_of_ne_top (hfin _), EReal.sub_bot (EReal.coe_ennreal_ne_bot _)]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem quadCost_le_add (x y : X) : quadCost (x, y) ≤ ENNReal.ofReal (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [pCost_two]
  have h := norm_sub_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖)]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem continuous_quadCost : Continuous (quadCost : X × X → ℝ≥0∞) :=
  ENNReal.continuous_ofReal.comp (continuous_pCost (by norm_num : (0 : ℝ) < 2))

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- For `μ, ν ∈ P₂(X)` the quadratic cost satisfies (6.1.3), (6.1.4) and has finite minimum. -/
theorem quadCost_setup {μ ν : ProbabilityMeasure X}
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure X)) :
    0 < (μ : Measure X) {x | ∫⁻ y, quadCost (x, y) ∂(ν : Measure X) < ⊤} ∧
      0 < (ν : Measure X) {y | ∫⁻ x, quadCost (x, y) ∂(μ : Measure X) < ⊤} ∧
      kantorovichCost quadCost μ ν ≠ ⊤ := by
  have h68 : ∫⁻ z, quadCost z ∂((μ : Measure X).prod (ν : Measure X)) ≠ ⊤ :=
    lintegral_prod_ne_top_of_le_add (μ : Measure X) (ν : Measure X) hμ2 hν2 quadCost_le_add
  obtain ⟨h613, h614⟩ := pos_measure_lintegral_lt_top_of_lintegral_prod_ne_top
    continuous_quadCost.measurable (μ : Measure X) (ν : Measure X) h68
  refine ⟨h613, h614, ?_⟩
  let γp : ProbabilityMeasure (X × X) := ⟨(μ : Measure X).prod (ν : Measure X), inferInstance⟩
  have hγp : γp ∈ transportPlans μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  exact ne_top_of_le_ne_top h68 (kantorovichCost_le_planCost hγp)

/-- **Optimal plans have cyclically monotone support** (AGS §6.2.3, fourth bullet). -/
theorem cyclicallyMonotone_support_of_mem_optimalPlans {μ ν : ProbabilityMeasure X}
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure X)) {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ optimalPlans quadCost μ ν) : CyclicallyMonotone (γ : Measure (X × X)).support := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  obtain ⟨-, -, hcost⟩ := quadCost_setup hμ2 hν2
  exact cMonotone_quadCost_iff.1 (cMonotone_support_of_mem_optimalPlans' hX hX continuous_quadCost
    hγ (by rw [hγ.2]; exact hcost))

/-- **A plan concentrated on a cyclically monotone Borel set is optimal** (AGS §6.2.3, fourth
bullet). -/
theorem mem_optimalPlans_of_cyclicallyMonotone {μ ν : ProbabilityMeasure X}
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure X)) {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν) {Γ : Set (X × X)} (hΓm : MeasurableSet Γ)
    (hΓ0 : (γ : Measure (X × X)) Γᶜ = 0) (hΓ : CyclicallyMonotone Γ) :
    γ ∈ optimalPlans quadCost μ ν := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  obtain ⟨h613, h614, -⟩ := quadCost_setup hμ2 hν2
  exact (mem_optimalPlans_of_cMonotone hX hX continuous_quadCost.lowerSemicontinuous
    quadCost_ne_top h613 h614 hγ hΓm hΓ0 (cMonotone_quadCost_iff.2 hΓ)).1

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem measurable_quadTilde {u : X → EReal} (hu : Measurable u) [OpensMeasurableSpace X] :
    Measurable (quadTilde u) := by
  have h : quadTilde u = fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) + -u x := by
    funext x; rw [quadTilde, sub_eq_add_neg]
  rw [h]
  exact (continuous_coe_real_ereal.comp ((continuous_norm.pow 2).div_const 2)).measurable.add
    (continuous_neg.measurable.comp hu)

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
theorem quadTilde_finite {u : X → EReal} {x : X} (h1 : u x ≠ ⊥) (h2 : u x ≠ ⊤) :
    quadTilde u x ≠ ⊥ ∧ quadTilde u x ≠ ⊤ ∧
      (quadTilde u x).toReal = ‖x‖ ^ 2 / 2 - (u x).toReal := by
  unfold quadTilde
  rw [← EReal.coe_toReal h2 h1, ← EReal.coe_sub, EReal.toReal_coe]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, rfl⟩

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem integrable_quadTilde {μ : Measure X} (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    {u : X → EReal} (hfin : ∀ᵐ x ∂μ, u x ≠ ⊥ ∧ u x ≠ ⊤)
    (hint : Integrable (fun x ↦ (u x).toReal) μ) :
    Integrable (fun x ↦ (quadTilde u x).toReal) μ := by
  refine ((hμ2.div_const 2).sub hint).congr ?_
  filter_upwards [hfin] with x hx
  exact ((quadTilde_finite hx.1 hx.2).2.2).symm

/-- **Sufficiency of (6.2.11)** (AGS §6.2.3, fourth bullet): if `ϕ̃ ∈ L¹(μ)` is Borel and
`ϕ̃(x) + ϕ̃*(y) = ⟨x, y⟩` `γ`-a.e., then `γ` is optimal. Only `μ ∈ P₂(X)` is needed, and neither
convexity nor lower semicontinuity of `ϕ̃`. -/
theorem mem_optimalPlans_of_fenchel {μ ν : ProbabilityMeasure X}
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X)) {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν) {ϕ : X → EReal} (hϕm : Measurable ϕ)
    (hϕfin : ∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤)
    (hϕint : Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X))
    (h : ∀ᵐ z ∂(γ : Measure (X × X)), ϕ z.1 + fenchelConj ϕ z.2 = ((⟪z.1, z.2⟫ : ℝ) : EReal)) :
    γ ∈ optimalPlans quadCost μ ν := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  set u := quadTilde ϕ with hu
  have hu' : quadTilde u = ϕ := quadTilde_quadTilde ϕ
  have hufin : ∀ᵐ x ∂(μ : Measure X), u x ≠ ⊥ ∧ u x ≠ ⊤ :=
    hϕfin.mono fun x hx ↦ ⟨(quadTilde_finite hx.1 hx.2).1, (quadTilde_finite hx.1 hx.2).2.1⟩
  have huint : Integrable (fun x ↦ (u x).toReal) (μ : Measure X) :=
    integrable_quadTilde hμ2 hϕfin hϕint
  refine mem_optimalPlans_of_ae_add_cTransform_eq hX hX continuous_quadCost.measurable
    quadCost_ne_top hγ (measurable_quadTilde hϕm) hufin huint ?_
  filter_upwards [h] with z hz
  rw [add_cTransform_quadCost_iff, hu']
  exact hz

/-- **Necessity of (6.2.11), with a maximal potential** (AGS §6.2.3, fourth bullet): for
`μ, ν ∈ P₂(X)` there is a convex l.s.c. `ϕ̃ : X → (−∞, +∞]`, finite `μ`-a.e. and in `L¹(μ)`, with
`ϕ̃(x) + ϕ̃*(y) = ⟨x, y⟩`, i.e. `y ∈ ∂ϕ̃(x)`, `γ`-a.e. for **every** optimal plan `γ`. -/
theorem exists_convex_potential_quadCost {μ ν : ProbabilityMeasure X}
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure X)) :
    ∃ ϕ : X → EReal, LowerSemicontinuous ϕ ∧ Convex ℝ {p : X × ℝ | ϕ p.1 ≤ (p.2 : EReal)} ∧
      (∀ x, ϕ x ≠ ⊥) ∧ (∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊤) ∧
      Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X) ∧
      ∀ γ ∈ optimalPlans quadCost μ ν, ∀ᵐ z ∂(γ : Measure (X × X)),
        ϕ z.1 + fenchelConj ϕ z.2 = ((⟪z.1, z.2⟫ : ℝ) : EReal) ∧ IsSubgradient ϕ z.1 z.2 := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  obtain ⟨h613, h614, hcost⟩ := quadCost_setup hμ2 hν2
  obtain ⟨φ, hφc, hφ⟩ := exists_isMaximalKantorovichPotential hX hX
    continuous_quadCost.lowerSemicontinuous quadCost_ne_top h613 h614 hcost
  obtain ⟨x₀, hx₀⟩ := hφ.ae_ne.exists
  have htop : ∀ x, φ x ≠ ⊤ := hφc.ne_top quadCost_ne_top hx₀.2
  refine ⟨quadTilde φ, lowerSemicontinuous_quadTilde hφc, convex_epigraph_quadTilde hφc,
    fun x ↦ quadTilde_ne_bot (htop x),
    hφ.ae_ne.mono fun x hx ↦ (quadTilde_finite hx.1 hx.2).2.1,
    integrable_quadTilde hμ2 hφ.ae_ne hφ.integrable, fun γ hγ ↦ ?_⟩
  filter_upwards [hφ.ae_add_cTransform_eq continuous_quadCost.measurable quadCost_ne_top hγ]
    with z hz
  have h := (add_cTransform_quadCost_iff φ z.1 z.2).1 hz
  exact ⟨h, (add_fenchelConj_eq_iff _ _ _).1 h⟩

/-- **AGS §6.2.3, fourth bullet**: for `μ, ν ∈ P₂(X)` and `γ ∈ Γ(μ, ν)`, the following are
equivalent: `γ` is optimal; `supp γ` is cyclically monotone; there is a convex l.s.c.
`ϕ̃ ∈ L¹(μ)` with `ϕ̃(x) + ϕ̃*(y) = ⟨x, y⟩` `γ`-a.e. (6.2.11). -/
theorem optimal_tfae_quadCost {μ ν : ProbabilityMeasure X}
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure X)) {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν) :
    List.TFAE [γ ∈ optimalPlans quadCost μ ν,
      CyclicallyMonotone (γ : Measure (X × X)).support,
      ∃ ϕ : X → EReal, LowerSemicontinuous ϕ ∧ Convex ℝ {p : X × ℝ | ϕ p.1 ≤ (p.2 : EReal)} ∧
        (∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤) ∧
        Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X) ∧
        ∀ᵐ z ∂(γ : Measure (X × X)), ϕ z.1 + fenchelConj ϕ z.2 = ((⟪z.1, z.2⟫ : ℝ) : EReal)] := by
  tfae_have 1 → 2 := cyclicallyMonotone_support_of_mem_optimalPlans hμ2 hν2
  tfae_have 2 → 1 := fun h ↦ mem_optimalPlans_of_cyclicallyMonotone hμ2 hν2 hγ
    Measure.isClosed_support.measurableSet Measure.measure_compl_support h
  tfae_have 1 → 3 := fun h ↦ by
    obtain ⟨ϕ, hl, hc, hb, ht, hi, he⟩ := exists_convex_potential_quadCost hμ2 hν2
    exact ⟨ϕ, hl, hc, ht.mono fun x hx ↦ ⟨hb x, hx⟩, hi, (he γ h).mono fun z hz ↦ hz.1⟩
  tfae_have 3 → 1 := fun ⟨ϕ, hl, _, hf, hi, he⟩ ↦
    mem_optimalPlans_of_fenchel hμ2 hγ hl.measurable hf hi he
  tfae_finish

end Optimality

/-! ### Fenchel–Moreau and the first bullet -/

section FenchelMoreau

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- `f** ≤ f`. -/
theorem fenchelConj_fenchelConj_le (f : X → EReal) : fenchelConj (fenchelConj f) ≤ f := by
  intro x
  refine iSup_le fun y ↦ ?_
  have h : ((⟪x, y⟫ : ℝ) : EReal) - f x ≤ fenchelConj f y :=
    le_iSup (fun z ↦ ((⟪z, y⟫ : ℝ) : EReal) - f z) x
  calc ((⟪y, x⟫ : ℝ) : EReal) - fenchelConj f y
      ≤ ((⟪x, y⟫ : ℝ) : EReal) - (((⟪x, y⟫ : ℝ) : EReal) - f x) := by
        rw [real_inner_comm]; exact EReal.sub_le_sub le_rfl h
    _ = f x := EReal.coe_sub_coe_sub _ _

/-- An affine minorant `z ↦ ⟪z, y⟫ − β` of `f` is a minorant of `f**`. -/
theorem le_fenchelConj_fenchelConj {f : X → EReal} {y : X} {β : ℝ}
    (h : ∀ z, ((⟪z, y⟫ - β : ℝ) : EReal) ≤ f z) (x : X) :
    ((⟪x, y⟫ - β : ℝ) : EReal) ≤ fenchelConj (fenchelConj f) x := by
  have hF : fenchelConj f y ≤ (β : EReal) := iSup_le fun z ↦ by
    have := h z
    induction hfz : f z using EReal.rec with
    | bot => rw [hfz] at this; exact absurd this (not_le.2 (EReal.bot_lt_coe _))
    | top => rw [EReal.sub_top]; exact bot_le
    | coe w =>
      rw [hfz, EReal.coe_le_coe_iff] at this
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  calc ((⟪x, y⟫ - β : ℝ) : EReal) = ((⟪y, x⟫ : ℝ) : EReal) - β := by
        rw [EReal.coe_sub, real_inner_comm x y]
    _ ≤ ((⟪y, x⟫ : ℝ) : EReal) - fenchelConj f y := EReal.sub_le_sub le_rfl hF
    _ ≤ _ := le_iSup (fun y ↦ ((⟪y, x⟫ : ℝ) : EReal) - fenchelConj f y) y

theorem minorant_of_sep {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥) {w : X} {a s : ℝ} (ha : 0 < a)
    (h : ∀ z (r : ℝ), f z ≤ r → s < ⟪w, z⟫ + a * r) (z : X) :
    ((⟪z, -(a⁻¹ • w)⟫ - (-(s / a)) : ℝ) : EReal) ≤ f z := by
  induction hfz : f z using EReal.rec with
  | bot => exact absurd hfz (hbot z)
  | top => exact le_top
  | coe r =>
    have := h z r (le_of_eq hfz)
    rw [EReal.coe_le_coe_iff, inner_neg_right, inner_smul_right, real_inner_comm w z,
      show -(a⁻¹ * ⟪w, z⟫) - -(s / a) = (s - ⟪w, z⟫) / a by rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
      div_le_iff₀ ha]
    linarith

variable [CompleteSpace X]

/-- Separation of a point below the graph from the closed convex epigraph. -/
theorem exists_sep_epigraph {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) {x : X} {t : ℝ} (ht : (t : EReal) < f x) :
    ∃ (w : X) (a s : ℝ), ⟪w, x⟫ + a * t < s ∧ ∀ z (r : ℝ), f z ≤ r → s < ⟪w, z⟫ + a * r := by
  have hclosed : IsClosed {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} :=
    hlsc.isClosed_epigraph.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  have hnot : (x, t) ∉ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := fun h ↦ (not_le.2 ht) h
  obtain ⟨φ, s, h1, h2⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  set L : StrongDual ℝ X := φ.comp (ContinuousLinearMap.inl ℝ X ℝ) with hL
  have hφ : ∀ z (r : ℝ), φ (z, r) = ⟪(InnerProductSpace.toDual ℝ X).symm L, z⟫ + φ (0, 1) * r := by
    intro z r
    rw [InnerProductSpace.toDual_symm_apply]
    have : ((z, r) : X × ℝ) = (z, 0) + r • ((0 : X), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul, hL, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, mul_comm]
  refine ⟨(InnerProductSpace.toDual ℝ X).symm L, φ (0, 1), s, by rw [← hφ]; exact h1,
    fun z r hr ↦ ?_⟩
  rw [← hφ]
  exact h2 _ hr

/-- **Affine minorants** of a convex l.s.c. `f : X → (−∞, +∞]` that is finite somewhere: below
every point of the epigraph's complement passes an affine minorant `z ↦ ⟪z, y⟫ − β`. -/
theorem exists_affine_minorant {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ z, f z ≠ ⊥)
    {x₀ : X} (hx₀ : f x₀ ≠ ⊤) {x : X} {t : ℝ} (ht : (t : EReal) < f x) :
    ∃ (y : X) (β : ℝ), (∀ z, ((⟪z, y⟫ - β : ℝ) : EReal) ≤ f z) ∧ t < ⟪x, y⟫ - β := by
  have pos : ∀ {x : X} {t : ℝ} (w : X) (a s : ℝ), 0 < a → ⟪w, x⟫ + a * t < s →
      (∀ z (r : ℝ), f z ≤ r → s < ⟪w, z⟫ + a * r) →
      ∃ (y : X) (β : ℝ), (∀ z, ((⟪z, y⟫ - β : ℝ) : EReal) ≤ f z) ∧ t < ⟪x, y⟫ - β := by
    intro x t w a s ha h1 h2
    refine ⟨-(a⁻¹ • w), -(s / a), minorant_of_sep hbot ha h2, ?_⟩
    rw [inner_neg_right, inner_smul_right, real_inner_comm w x,
      show -(a⁻¹ * ⟪w, x⟫) - -(s / a) = (s - ⟪w, x⟫) / a by rw [div_eq_mul_inv, div_eq_mul_inv]; ring,
      lt_div_iff₀ ha]
    linarith
  have hfin : ∀ {x : X} {t : ℝ}, f x ≠ ⊤ → (t : EReal) < f x →
      ∃ (y : X) (β : ℝ), (∀ z, ((⟪z, y⟫ - β : ℝ) : EReal) ≤ f z) ∧ t < ⟪x, y⟫ - β := by
    intro x t hx ht
    obtain ⟨w, a, s, h1, h2⟩ := exists_sep_epigraph hlsc hconv ht
    have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx (hbot x)).symm
    have h3 := h2 x (f x).toReal hr.le
    have htr : t < (f x).toReal := by rw [hr] at ht; exact_mod_cast ht
    have ha : 0 < a := by nlinarith
    exact pos w a s ha h1 h2
  by_cases hx : f x ≠ ⊤
  · exact hfin hx ht
  obtain ⟨w, a, s, h1, h2⟩ := exists_sep_epigraph hlsc hconv ht
  have hr₀ : f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hx₀ (hbot x₀)).symm
  have ha : 0 ≤ a := by
    by_contra ha
    push Not at ha
    have h3 := h2 x₀ (max (f x₀).toReal ((s - ⟪w, x₀⟫) / a))
      (hr₀.le.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
    have h4 : (s - ⟪w, x₀⟫) / a ≤ max (f x₀).toReal ((s - ⟪w, x₀⟫) / a) := le_max_right _ _
    rw [div_le_iff_of_neg ha] at h4
    linarith
  rcases ha.lt_or_eq with ha | ha
  · exact pos w a s ha h1 h2
  subst ha
  simp only [zero_mul, add_zero] at h1 h2
  obtain ⟨y₀, β₀, hm, -⟩ := hfin hx₀ (t := (f x₀).toReal - 1)
    (by rw [hr₀]; exact_mod_cast (by linarith : (f x₀).toReal - 1 < (f x₀).toReal))
  have hgap : 0 < s - ⟪w, x⟫ := by linarith
  set k := (|t - (⟪x, y₀⟫ - β₀)| + 1) / (s - ⟪w, x⟫) with hk_def
  have hk : 0 ≤ k := div_nonneg (by positivity) hgap.le
  refine ⟨y₀ - k • w, β₀ - k * s, fun z ↦ ?_, ?_⟩
  · induction hfz : f z using EReal.rec with
    | bot => exact absurd hfz (hbot z)
    | top => exact le_top
    | coe r =>
      have h5 := h2 z r (le_of_eq hfz)
      have h6 := hm z
      rw [hfz, EReal.coe_le_coe_iff] at h6
      rw [EReal.coe_le_coe_iff, inner_sub_right, inner_smul_right, real_inner_comm w z]
      nlinarith [mul_le_mul_of_nonneg_left h5.le hk]
  · rw [inner_sub_right, inner_smul_right, real_inner_comm w x]
    have h7 : k * s - k * ⟪w, x⟫ = |t - (⟪x, y₀⟫ - β₀)| + 1 := by
      rw [← mul_sub, hk_def]; exact div_mul_cancel₀ _ hgap.ne'
    have := le_abs_self (t - (⟪x, y₀⟫ - β₀))
    linarith

/-- **Fenchel–Moreau** in a Hilbert space: a convex l.s.c. `f : X → [−∞, +∞]` which is either
never `−∞` or identically `−∞` equals its biconjugate. -/
theorem fenchelConj_fenchelConj_eq {f : X → EReal} (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hbot : (∀ x, f x ≠ ⊥) ∨ ∀ x, f x = ⊥) : fenchelConj (fenchelConj f) = f := by
  refine le_antisymm (fenchelConj_fenchelConj_le f) fun x ↦ ?_
  rcases hbot with hbot | hbot
  · by_cases hdom : ∃ x₀, f x₀ ≠ ⊤
    · obtain ⟨x₀, hx₀⟩ := hdom
      by_contra hlt
      push Not at hlt
      obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      obtain ⟨y, β, hm, hyt⟩ := exists_affine_minorant hlsc hconv hbot hx₀ ht2
      exact absurd ((EReal.coe_lt_coe_iff.2 hyt).trans_le (le_fenchelConj_fenchelConj hm x))
        (not_lt.2 ht1.le)
    · push Not at hdom
      have h1 : fenchelConj f = fun _ ↦ ⊥ := funext fun y ↦
        le_bot_iff.1 (iSup_le fun z ↦ by rw [hdom z, EReal.sub_top])
      rw [h1, hdom x]
      exact le_iSup_of_le (0 : X) (le_of_eq (EReal.coe_sub_bot _).symm)
  · rw [hbot x]; exact bot_le

/-- **AGS §6.2.3, first bullet** (corrected, see the errata): `u : X → [−∞, +∞]` is c-concave for
the quadratic cost iff `ũ = ‖·‖²/2 − u` is l.s.c. and convex and either never `−∞` or
identically `−∞`. Without the last condition the converse fails. -/
theorem cConcave_quadCost_iff {u : X → EReal} :
    CConcave quadCost u ↔ LowerSemicontinuous (quadTilde u) ∧
      Convex ℝ {p : X × ℝ | quadTilde u p.1 ≤ (p.2 : EReal)} ∧
      ((∀ x, quadTilde u x ≠ ⊥) ∨ ∀ x, quadTilde u x = ⊥) := by
  constructor
  · intro hu
    refine ⟨lowerSemicontinuous_quadTilde hu, convex_epigraph_quadTilde hu, ?_⟩
    by_cases h : ∃ x₀, u x₀ ≠ ⊤
    · obtain ⟨x₀, hx₀⟩ := h
      exact Or.inl fun x ↦ quadTilde_ne_bot (hu.ne_top quadCost_ne_top hx₀ x)
    · push Not at h
      exact Or.inr fun x ↦ by rw [quadTilde, h x, EReal.sub_top]
  · rintro ⟨hl, hc, hb⟩
    refine ⟨quadTilde (fenchelConj (quadTilde u)), ?_⟩
    have h := quadTilde_cTransform' (quadTilde (fenchelConj (quadTilde u)))
    rw [quadTilde_quadTilde, fenchelConj_fenchelConj_eq hl hc hb] at h
    have h' := congrArg quadTilde h
    rw [quadTilde_quadTilde, quadTilde_quadTilde] at h'
    exact h'.symm

end FenchelMoreau

/-! ### Brenier's theorem -/

section Brenier

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem lintegral_rpow_two_ne_top {μ : Measure X} (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂μ ≠ ⊤ := by
  simp only [Real.rpow_two]
  exact (lintegral_ofReal_ne_top_iff_integrable hμ2.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ sq_nonneg _)).2 hμ2

/-- **Brenier's theorem in Hilbert spaces** (AGS §6.2.3, last bullet, with Theorem 6.2.10 for
`p = 2`): for `μ` regular and `μ, ν ∈ P₂(X)` the optimal plan is unique and induced by a Borel map
`r` with `r(x) ∈ ∂ϕ̃(x)` `μ`-a.e., for a convex l.s.c. `ϕ̃ : X → (−∞, +∞]` in `L¹(μ)`. -/
theorem brenier_hilbert {μ ν : ProbabilityMeasure X} (hreg : IsRegularMeasure (μ : Measure X))
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure X)) :
    ∃ r : X → X, Measurable r ∧ (μ : Measure X).map r = ν ∧
      graphPlan μ r ∈ optimalPlans quadCost μ ν ∧
      (∀ γ ∈ optimalPlans quadCost μ ν, γ = graphPlan μ r) ∧
      ∃ ϕ : X → EReal, LowerSemicontinuous ϕ ∧ Convex ℝ {p : X × ℝ | ϕ p.1 ≤ (p.2 : EReal)} ∧
        (∀ x, ϕ x ≠ ⊥) ∧ Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X) ∧
        ∀ᵐ x ∂(μ : Measure X), IsSubgradient ϕ x (r x) := by
  obtain ⟨r, hr, hmap, -, hopt, huniq⟩ := existsUnique_optimalMap_hilbert
    Real.HolderConjugate.two_two hreg (lintegral_rpow_two_ne_top hμ2) (lintegral_rpow_two_ne_top hν2)
  obtain ⟨ϕ, hl, hc, hb, -, hi, he⟩ := exists_convex_potential_quadCost hμ2 hν2
  refine ⟨r, hr, hmap, hopt, huniq, ϕ, hl, hc, hb, hi, ?_⟩
  have h := he _ hopt
  rw [graphPlan, ProbabilityMeasure.toMeasure_map] at h
  exact (ae_of_ae_map (measurable_id'.prodMk hr).aemeasurable h).mono fun x hx ↦ hx.2

end Brenier

section BrenierEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Brenier's theorem in `ℝᵈ`** (AGS §6.2.3, last bullet): for `μ ∈ P₂ʳ(ℝᵈ)` (`μ ≪ 𝓛ᵈ`) and
`ν ∈ P₂(ℝᵈ)` the optimal plan is unique and induced by a map `r ∈ ∂ϕ̃`, `ϕ̃` convex l.s.c.;
if also `ν ≪ 𝓛ᵈ`, the reverse optimal map `s` satisfies `s ∘ r = id` `μ`-a.e. -/
theorem brenier_euclidean {μ ν : ProbabilityMeasure E} (hμ : (μ : Measure E) ≪ volume)
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure E))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure E)) :
    ∃ r : E → E, Measurable r ∧ (μ : Measure E).map r = ν ∧
      graphPlan μ r ∈ optimalPlans quadCost μ ν ∧
      (∀ γ ∈ optimalPlans quadCost μ ν, γ = graphPlan μ r) ∧
      (∃ ϕ : E → EReal, LowerSemicontinuous ϕ ∧ Convex ℝ {p : E × ℝ | ϕ p.1 ≤ (p.2 : EReal)} ∧
        (∀ x, ϕ x ≠ ⊥) ∧ Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure E) ∧
        ∀ᵐ x ∂(μ : Measure E), IsSubgradient ϕ x (r x)) ∧
      ((ν : Measure E) ≪ volume → ∃ s : E → E, Measurable s ∧
        graphPlan ν s ∈ optimalPlans quadCost ν μ ∧ ∀ᵐ x ∂(μ : Measure E), s (r x) = x) := by
  obtain ⟨r, hr, hmap, hopt, huniq, hϕ⟩ :=
    brenier_hilbert (isRegularMeasure_iff_absolutelyContinuous_volume.2 hμ) hμ2 hν2
  refine ⟨r, hr, hmap, hopt, huniq, hϕ, fun hν ↦ ?_⟩
  obtain ⟨s, hs, -, -, hsopt, -⟩ := existsUnique_optimalMap_hilbert Real.HolderConjugate.two_two
    (isRegularMeasure_iff_absolutelyContinuous_volume.2 hν) (lintegral_rpow_two_ne_top hν2)
    (lintegral_rpow_two_ne_top hμ2)
  have hsym : (quadCost : E × E → ℝ≥0∞) ∘ Prod.swap = quadCost := by
    funext z; exact (quadCost_swap z.1 z.2).symm
  have hsopt' : graphPlan ν s ∈ optimalPlans (quadCost ∘ Prod.swap) ν μ := by
    rw [hsym]; exact hsopt
  exact ⟨s, hs, hsopt, ae_comp_eq_of_optimalMaps continuous_quadCost.measurable hr hs huniq hsopt'⟩

end BrenierEuclidean

end GradientFlows
