module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.CTransform

/-!
# Rockafellar's potential of a c-monotone set

Step 1 of the sufficiency part of AGS Theorem 6.1.4 (p. 137), the generalised Rockafellar
construction. Let `c` be real valued, `Γ` c-monotone and `(x₀, y₀) ∈ Γ`. For a chain
`(x₀, y₀) = q₀, q₁ = (x₁, y₁), …, q_k = (x_k, y_k)` in `Γ` put

  `V(x, q) = c(x, y_k) − c(x_k, y_k) + ∑_{i<k} (c(x_{i+1}, y_i) − c(x_i, y_i))`

and `ϕ(x) = inf_q V(x, q)`. Then (`exists_rockafellar_potential`):

* `ϕ(x₀) = 0` (c-monotonicity along the cyclic permutation of a chain), `ϕ < +∞`;
* (6.1.5): `ϕ(x') ≤ ϕ(x) + c(x', y) − c(x, y)` for `(x, y) ∈ Γ` (append `(x, y)` to a chain);
* `ϕ > −∞` on the first projection of `Γ`, and `ϕ` is c-concave;
* (6.1.6): `ϕ(x) + ϕ^c(y) = c(x, y)` on `Γ`.

## Main definitions
* `GradientFlows.chainVal` — `V(x, q)`; `GradientFlows.rockafellarPotential`.

## Main theorems
* `GradientFlows.exists_rockafellar_potential`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace GradientFlows

theorem EReal.le_add_coe_iff (a b : EReal) (d : ℝ) : a ≤ b + d ↔ a - d ≤ b := by
  induction a using EReal.rec with
  | bot => simp
  | top =>
    induction b using EReal.rec with
    | bot => simp
    | top => simp
    | coe b =>
      constructor
      · intro h; exact absurd h (by rw [← EReal.coe_add]; exact not_le.2 (EReal.coe_lt_top _))
      · intro h; exact absurd h (by simp)
  | coe a =>
    induction b using EReal.rec with
    | bot => simp [← EReal.coe_sub]
    | top => simp
    | coe b =>
      rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

variable {X Y : Type*}

/-- `−c(x_k, y_k) + ∑_{i<k} (c(x_{i+1}, y_i) − c(x_i, y_i))` for a chain `q₀, …, q_k`. -/
def chainTail (c' : X × Y → ℝ) {k : ℕ} (q : Fin (k + 1) → X × Y) : ℝ :=
  -c' (q (Fin.last k)) + ∑ i : Fin k, (c' ((q i.succ).1, (q i.castSucc).2) - c' (q i.castSucc))

/-- The chain value `V(x, q) = c(x, y_k) + chainTail q`. -/
def chainVal (c' : X × Y → ℝ) (x : X) {k : ℕ} (q : Fin (k + 1) → X × Y) : ℝ :=
  c' (x, (q (Fin.last k)).2) + chainTail c' q

/-- Appending `z` to a chain. -/
theorem chainTail_snoc (c' : X × Y → ℝ) {k : ℕ} (q : Fin (k + 1) → X × Y) (z : X × Y) :
    chainTail c' (Fin.snoc q z : Fin (k + 2) → X × Y) = chainVal c' z.1 q - c' z := by
  unfold chainTail chainVal
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, chainTail]
  ring

/-- The cyclic permutation `σ(0) = k`, `σ(i + 1) = i`. -/
theorem finRotate_symm_zero (k : ℕ) : (finRotate (k + 1)).symm 0 = Fin.last k := by
  rw [Equiv.symm_apply_eq, finRotate_last]

theorem finRotate_symm_succ {k : ℕ} (i : Fin k) :
    (finRotate (k + 1)).symm i.succ = i.castSucc := by
  rw [Equiv.symm_apply_eq]
  ext
  rw [finRotate_of_lt (by simp [Fin.is_lt])]
  simp

/-- **Cyclic c-monotonicity**: the inequality of Definition 6.1.3 for the cyclic permutations only,
`∑ c(xᵢ, yᵢ) ≤ ∑ c(xᵢ, y_{i−1})` (indices mod `n`). Rockafellar's construction needs no more. -/
def CCyclicMonotone (c : X × Y → ℝ≥0∞) (Γ : Set (X × Y)) : Prop :=
  ∀ (n : ℕ) (p : Fin n → X × Y), (∀ i, p i ∈ Γ) →
    ∑ i, c (p i) ≤ ∑ i, c ((p i).1, (p ((finRotate n).symm i)).2)

theorem CMonotone.cyclic {c : X × Y → ℝ≥0∞} {Γ : Set (X × Y)} (h : CMonotone c Γ) :
    CCyclicMonotone c Γ := fun n p hp ↦ h n p hp (finRotate n).symm

/-- c-monotonicity along the cyclic permutation of a chain starting at `(x₀, y₀)`:
`V(x₀, q) ≥ 0`. -/
theorem chainVal_nonneg {c : X × Y → ℝ≥0∞} (hfin : ∀ z, c z ≠ ⊤) {Γ : Set (X × Y)}
    (hΓ : CCyclicMonotone c Γ) {k : ℕ} {q : Fin (k + 1) → X × Y} (hq : ∀ i, q i ∈ Γ) :
    0 ≤ chainVal (fun z ↦ (c z).toReal) (q 0).1 q := by
  have h := hΓ (k + 1) q hq
  have hr := (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fun i _ ↦ hfin _)
    (ENNReal.sum_ne_top.2 fun i _ ↦ hfin _)).2 h
  rw [ENNReal.toReal_sum (fun i _ ↦ hfin _), ENNReal.toReal_sum (fun i _ ↦ hfin _),
    Fin.sum_univ_castSucc, Fin.sum_univ_succ, finRotate_symm_zero] at hr
  simp only [finRotate_symm_succ] at hr
  unfold chainVal chainTail
  rw [Finset.sum_sub_distrib]
  linarith

variable (c : X × Y → ℝ≥0∞) (Γ : Set (X × Y)) (z₀ : X × Y)

/-- **Rockafellar's potential** `ϕ(x) = inf_q V(x, q)` over the chains in `Γ` starting at `z₀`. -/
noncomputable def rockafellarPotential (x : X) : EReal :=
  ⨅ (k : ℕ) (q : Fin (k + 1) → X × Y) (_ : (∀ i, q i ∈ Γ) ∧ q 0 = z₀),
    ((chainVal (fun z ↦ (c z).toReal) x q : ℝ) : EReal)

variable {c Γ z₀}

theorem rockafellarPotential_le {x : X} {k : ℕ} {q : Fin (k + 1) → X × Y} (hq : ∀ i, q i ∈ Γ)
    (hq0 : q 0 = z₀) :
    rockafellarPotential c Γ z₀ x ≤ (chainVal (fun z ↦ (c z).toReal) x q : EReal) :=
  iInf_le_of_le k (iInf_le_of_le q (iInf_le_of_le ⟨hq, hq0⟩ le_rfl))

/-- **(6.1.5)** `ϕ(x') ≤ ϕ(x) + c(x', y) − c(x, y)` for `(x, y) ∈ Γ`. -/
theorem rockafellarPotential_le_add {z : X × Y} (hz : z ∈ Γ) (x' : X) :
    rockafellarPotential c Γ z₀ x' ≤
      rockafellarPotential c Γ z₀ z.1 + (((c (x', z.2)).toReal - (c z).toReal : ℝ) : EReal) := by
  rw [EReal.le_add_coe_iff]
  refine le_iInf fun k ↦ le_iInf fun q ↦ le_iInf fun hq ↦ ?_
  rw [← EReal.le_add_coe_iff]
  refine (rockafellarPotential_le (q := (Fin.snoc q z : Fin (k + 2) → X × Y)) (fun i ↦ ?_) ?_).trans
    (le_of_eq ?_)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hz
    · simpa using hq.1 j
  · simpa [Fin.snoc] using hq.2
  · unfold chainVal
    rw [chainTail_snoc]
    simp only [Fin.snoc_last, chainVal]
    rw [← EReal.coe_add]
    congr 1
    ring

theorem rockafellarPotential_self_of_cyclic (hfin : ∀ z, c z ≠ ⊤) (hΓ : CCyclicMonotone c Γ)
    (hz₀ : z₀ ∈ Γ) : rockafellarPotential c Γ z₀ z₀.1 = 0 := by
  refine le_antisymm ?_ (le_iInf fun k ↦ le_iInf fun q ↦ le_iInf fun hq ↦ ?_)
  · refine (rockafellarPotential_le (q := fun _ : Fin 1 ↦ z₀) (fun _ ↦ hz₀) rfl).trans_eq ?_
    simp [chainVal, chainTail]
  · have := chainVal_nonneg hfin hΓ hq.1
    rw [hq.2] at this
    exact_mod_cast this

theorem rockafellarPotential_self (hfin : ∀ z, c z ≠ ⊤) (hΓ : CMonotone c Γ) (hz₀ : z₀ ∈ Γ) :
    rockafellarPotential c Γ z₀ z₀.1 = 0 :=
  rockafellarPotential_self_of_cyclic hfin hΓ.cyclic hz₀

theorem rockafellarPotential_ne_top (hz₀ : z₀ ∈ Γ) (x : X) : rockafellarPotential c Γ z₀ x ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (rockafellarPotential_le (q := fun _ : Fin 1 ↦ z₀) (k := 0) (fun _ ↦ hz₀) rfl)

/-- `ϕ > −∞` on the first projection of `Γ`. -/
theorem rockafellarPotential_ne_bot_of_cyclic (hfin : ∀ z, c z ≠ ⊤) (hΓ : CCyclicMonotone c Γ)
    (hz₀ : z₀ ∈ Γ) {z : X × Y} (hz : z ∈ Γ) : rockafellarPotential c Γ z₀ z.1 ≠ ⊥ := by
  intro h
  have := rockafellarPotential_le_add (c := c) (z₀ := z₀) hz z₀.1
  rw [rockafellarPotential_self_of_cyclic hfin hΓ hz₀, h, EReal.bot_add] at this
  exact zero_ne_bot (le_bot_iff.1 this)
where zero_ne_bot : (0 : EReal) ≠ ⊥ := by decide

theorem rockafellarPotential_ne_bot (hfin : ∀ z, c z ≠ ⊤) (hΓ : CMonotone c Γ) (hz₀ : z₀ ∈ Γ)
    {z : X × Y} (hz : z ∈ Γ) : rockafellarPotential c Γ z₀ z.1 ≠ ⊥ :=
  rockafellarPotential_ne_bot_of_cyclic hfin hΓ.cyclic hz₀ hz

/-- **(6.1.6)**: `ϕ(x) + ϕ^c(y) = c(x, y)` on `Γ`. -/
theorem rockafellarPotential_add_cTransform_of_cyclic (hfin : ∀ z, c z ≠ ⊤)
    (hΓ : CCyclicMonotone c Γ) (hz₀ : z₀ ∈ Γ) {z : X × Y} (hz : z ∈ Γ) :
    rockafellarPotential c Γ z₀ z.1 + cTransform c (rockafellarPotential c Γ z₀) z.2 = c z := by
  set ϕ := rockafellarPotential c Γ z₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ϕ z.1 = r :=
    ⟨(ϕ z.1).toReal, (EReal.coe_toReal (rockafellarPotential_ne_top hz₀ _)
      (rockafellarPotential_ne_bot_of_cyclic hfin hΓ hz₀ hz)).symm⟩
  refine le_antisymm (add_cTransform_le c ϕ z.1 z.2) ?_
  have hcz : (c z : EReal) = ((c z).toReal : EReal) := by
    rw [EReal.coe_ennreal_toReal (hfin z)]
  have hle : (((c z).toReal - r : ℝ) : EReal) ≤ cTransform c ϕ z.2 := by
    refine le_cTransform_iff.2 fun x' ↦ ?_
    have h1 := rockafellarPotential_le_add (c := c) (z₀ := z₀) hz x'
    change ϕ x' ≤ ϕ z.1 + _ at h1
    rw [hr, ← EReal.coe_add] at h1
    rw [← EReal.coe_ennreal_toReal (hfin (x', z.2))]
    induction h : ϕ x' using EReal.rec with
    | bot => simp
    | top => rw [h] at h1; exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
    | coe a =>
      rw [h, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  calc (c z : EReal) = (r : EReal) + (((c z).toReal - r : ℝ) : EReal) := by
        rw [hcz, ← EReal.coe_add]; congr 1; ring
    _ ≤ ϕ z.1 + cTransform c ϕ z.2 := by rw [hr]; exact add_le_add_right hle _

theorem rockafellarPotential_add_cTransform (hfin : ∀ z, c z ≠ ⊤) (hΓ : CMonotone c Γ)
    (hz₀ : z₀ ∈ Γ) {z : X × Y} (hz : z ∈ Γ) :
    rockafellarPotential c Γ z₀ z.1 + cTransform c (rockafellarPotential c Γ z₀) z.2 = c z :=
  rockafellarPotential_add_cTransform_of_cyclic hfin hΓ.cyclic hz₀ hz

/-- Rockafellar's potential is c-concave: `ϕ^{cc} ≤ ϕ`. -/
theorem cConcave_rockafellarPotential (hfin : ∀ z, c z ≠ ⊤) :
    CConcave c (rockafellarPotential c Γ z₀) := by
  set ϕ := rockafellarPotential c Γ z₀
  refine cConcave_iff.2 (le_antisymm (fun x ↦ ?_) (le_cTransform'_cTransform c ϕ))
  refine le_iInf fun k ↦ le_iInf fun q ↦ le_iInf fun hq ↦ ?_
  -- `ϕ^c(y_k) ≥ −chainTail q`, since `ϕ(x') ≤ c(x', y_k) + chainTail q` for every `x'`
  have hψ : ((-chainTail (fun z ↦ (c z).toReal) q : ℝ) : EReal) ≤
      cTransform c ϕ (q (Fin.last k)).2 := by
    refine le_cTransform_iff.2 fun x' ↦ ?_
    have h1 := rockafellarPotential_le (c := c) (x := x') hq.1 hq.2
    rw [← EReal.coe_ennreal_toReal (hfin _)]
    unfold chainVal at h1
    change ϕ x' ≤ _ at h1
    induction h : ϕ x' using EReal.rec with
    | bot => simp
    | top => rw [h] at h1; exact absurd h1 (not_le.2 (EReal.coe_lt_top _))
    | coe a =>
      rw [h, EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  refine (iInf_le _ (q (Fin.last k)).2).trans ?_
  refine (csub_le_csub_right hψ).trans ?_
  rw [csub_of_ne_top (hfin _), ← EReal.coe_ennreal_toReal (hfin _), ← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.2 (by unfold chainVal; linarith)

/-- **Rockafellar's construction** (AGS Theorem 6.1.4, Step 1), from cyclic c-monotonicity. -/
theorem exists_rockafellar_potential_of_cyclic (hfin : ∀ z, c z ≠ ⊤) (hΓ : CCyclicMonotone c Γ)
    (hz₀ : z₀ ∈ Γ) :
    ∃ ϕ : X → EReal, CConcave c ϕ ∧ ϕ z₀.1 = 0 ∧ (∀ x, ϕ x ≠ ⊤) ∧
      (∀ z ∈ Γ, ∀ x', ϕ x' ≤ ϕ z.1 + (((c (x', z.2)).toReal - (c z).toReal : ℝ) : EReal)) ∧
      (∀ z ∈ Γ, ϕ z.1 ≠ ⊥) ∧ (∀ z ∈ Γ, ϕ z.1 + cTransform c ϕ z.2 = c z) :=
  ⟨rockafellarPotential c Γ z₀, cConcave_rockafellarPotential hfin,
    rockafellarPotential_self_of_cyclic hfin hΓ hz₀, rockafellarPotential_ne_top hz₀,
    fun _ hz x' ↦ rockafellarPotential_le_add hz x',
    fun _ hz ↦ rockafellarPotential_ne_bot_of_cyclic hfin hΓ hz₀ hz,
    fun _ hz ↦ rockafellarPotential_add_cTransform_of_cyclic hfin hΓ hz₀ hz⟩

/-- **Rockafellar's construction** (AGS Theorem 6.1.4, Step 1). -/
theorem exists_rockafellar_potential (hfin : ∀ z, c z ≠ ⊤) (hΓ : CMonotone c Γ) (hz₀ : z₀ ∈ Γ) :
    ∃ ϕ : X → EReal, CConcave c ϕ ∧ ϕ z₀.1 = 0 ∧ (∀ x, ϕ x ≠ ⊤) ∧
      (∀ z ∈ Γ, ∀ x', ϕ x' ≤ ϕ z.1 + (((c (x', z.2)).toReal - (c z).toReal : ℝ) : EReal)) ∧
      (∀ z ∈ Γ, ϕ z.1 ≠ ⊥) ∧ (∀ z ∈ Γ, ϕ z.1 + cTransform c ϕ z.2 = c z) :=
  exists_rockafellar_potential_of_cyclic hfin hΓ.cyclic hz₀

end GradientFlows
