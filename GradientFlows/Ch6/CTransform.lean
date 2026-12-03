module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# AGS Definitions 6.1.2–6.1.3: c-transforms, c-concavity, c-monotone sets

Formalises `AGS-6.1.2` and `AGS-6.1.3` (p. 136). The cost is `c : X × Y → [0, ∞]`; potentials take
values in `EReal = [−∞, +∞]`.

The c-transform of `u : X → EReal` is `u^c(y) = inf_x c(x, y) − u(x)`, where the book reads the
indeterminate `+∞ − (+∞)` as `+∞`. We encode this by `csub a b`, equal to `⊤` when `a = ⊤` and to
`a − b` otherwise. The key fact (`le_csub_iff`) is that `v ≤ csub a u ↔ u + v ≤ a` in `EReal`
(where `⊥ + ⊤ = ⊥`), a relation symmetric in `u` and `v`. Hence

  `v ≤ u^c(y) ↔ ∀ x, u(x) + v ≤ c(x, y)`,

and the usual identities follow: `u ≤ u^{cc}`, `u^{ccc} = u^c`, and `u` is c-concave (a
c-transform) iff `u^{cc} = u`.

## Main definitions
* `GradientFlows.csub` — the subtraction `[0, ∞] × [−∞, ∞] → [−∞, ∞]` with `∞ − ∞ = ∞`.
* `GradientFlows.cTransform c u : Y → EReal` and `GradientFlows.cTransform' c v : X → EReal`.
* `GradientFlows.CConcave c u`, `GradientFlows.CConcave' c v`.
* `GradientFlows.CMonotone c Γ` — Definition 6.1.3.

## Main theorems
* `GradientFlows.le_cTransform_iff`, `GradientFlows.le_cTransform'_iff`.
* `GradientFlows.le_cTransform'_cTransform` (`u ≤ u^{cc}`),
  `GradientFlows.cTransform_cTransform'_cTransform` (`u^{ccc} = u^c`),
  `GradientFlows.cConcave_iff` (`u` c-concave iff `u^{cc} = u`).
* `GradientFlows.cTransform'_eq_iInf` — the representation (6.1.2) as an infimum of
  `c(·, y) + t_y`.
* `GradientFlows.CMonotone.mono`, `GradientFlows.CMonotone.closure` (continuous costs).
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal

namespace GradientFlows

/-- Subtraction `a − b` of an extended real from an element of `[0, ∞]`, with the convention
`∞ − b = ∞` (in particular `∞ − ∞ = ∞`, AGS Definition 6.1.2). -/
noncomputable def csub (a : ℝ≥0∞) (b : EReal) : EReal :=
  if a = ⊤ then ⊤ else (a : EReal) - b

@[simp] theorem csub_top (b : EReal) : csub ⊤ b = ⊤ := ite_eq_left_iff.2 fun h ↦ absurd rfl h

theorem csub_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) (b : EReal) : csub a b = (a : EReal) - b :=
  by simp [csub, ha]

theorem le_coe_sub_iff (r : ℝ) (u v : EReal) : v ≤ (r : EReal) - u ↔ u + v ≤ r := by
  induction u using EReal.rec with
  | bot => simp
  | top =>
    induction v using EReal.rec with
    | bot => simp
    | top => simp
    | coe v => simp
  | coe u =>
    induction v using EReal.rec with
    | bot => simp
    | top =>
      have : (r : EReal) - u ≠ ⊤ := by rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
      simp [this]
    | coe v =>
      rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- **The basic duality**: `v ≤ a − u ↔ u + v ≤ a`, with the conventions of `csub` and of
`EReal` (`⊥ + ⊤ = ⊥`). -/
theorem le_csub_iff {a : ℝ≥0∞} {u v : EReal} : v ≤ csub a u ↔ u + v ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rw [csub_of_ne_top ha, ← EReal.coe_ennreal_toReal ha]
  exact le_coe_sub_iff _ u v

theorem csub_le_csub_right {a : ℝ≥0∞} {b b' : EReal} (h : b ≤ b') : csub a b' ≤ csub a b := by
  rw [le_csub_iff]
  have h' : b' + csub a b' ≤ a := le_csub_iff.1 (le_refl (csub a b'))
  exact (add_le_add_left h _).trans h'

variable {X Y : Type*}

/-- The c-transform `u^c(y) = inf_x c(x, y) − u(x)` of `u : X → [−∞, ∞]` (Definition 6.1.2). -/
noncomputable def cTransform (c : X × Y → ℝ≥0∞) (u : X → EReal) (y : Y) : EReal :=
  ⨅ x, csub (c (x, y)) (u x)

/-- The c-transform `v^c(x) = inf_y c(x, y) − v(y)` of `v : Y → [−∞, ∞]` (Definition 6.1.2). -/
noncomputable def cTransform' (c : X × Y → ℝ≥0∞) (v : Y → EReal) (x : X) : EReal :=
  ⨅ y, csub (c (x, y)) (v y)

theorem le_cTransform_iff {c : X × Y → ℝ≥0∞} {u : X → EReal} {y : Y} {t : EReal} :
    t ≤ cTransform c u y ↔ ∀ x, u x + t ≤ c (x, y) := by
  simp only [cTransform, le_iInf_iff, le_csub_iff]

theorem le_cTransform'_iff {c : X × Y → ℝ≥0∞} {v : Y → EReal} {x : X} {t : EReal} :
    t ≤ cTransform' c v x ↔ ∀ y, t + v y ≤ c (x, y) := by
  simp only [cTransform', le_iInf_iff, le_csub_iff, add_comm (v _)]

/-- `u(x) + u^c(y) ≤ c(x, y)`. -/
theorem add_cTransform_le (c : X × Y → ℝ≥0∞) (u : X → EReal) (x : X) (y : Y) :
    u x + cTransform c u y ≤ c (x, y) :=
  le_cTransform_iff.1 le_rfl x

/-- `v^c(x) + v(y) ≤ c(x, y)`. -/
theorem cTransform'_add_le (c : X × Y → ℝ≥0∞) (v : Y → EReal) (x : X) (y : Y) :
    cTransform' c v x + v y ≤ c (x, y) :=
  le_cTransform'_iff.1 le_rfl y

theorem cTransform_le_csub (c : X × Y → ℝ≥0∞) (u : X → EReal) (x : X) (y : Y) :
    cTransform c u y ≤ csub (c (x, y)) (u x) :=
  iInf_le _ x

theorem cTransform_antitone (c : X × Y → ℝ≥0∞) {u u' : X → EReal} (h : u ≤ u') :
    cTransform c u' ≤ cTransform c u := fun _ ↦
  iInf_mono fun x ↦ csub_le_csub_right (h x)

theorem cTransform'_antitone (c : X × Y → ℝ≥0∞) {v v' : Y → EReal} (h : v ≤ v') :
    cTransform' c v' ≤ cTransform' c v := fun _ ↦
  iInf_mono fun y ↦ csub_le_csub_right (h y)

/-- `u ≤ u^{cc}`. -/
theorem le_cTransform'_cTransform (c : X × Y → ℝ≥0∞) (u : X → EReal) :
    u ≤ cTransform' c (cTransform c u) := fun x ↦
  le_cTransform'_iff.2 fun y ↦ add_cTransform_le c u x y

/-- `v ≤ v^{cc}`. -/
theorem le_cTransform_cTransform' (c : X × Y → ℝ≥0∞) (v : Y → EReal) :
    v ≤ cTransform c (cTransform' c v) := fun y ↦
  le_cTransform_iff.2 fun x ↦ cTransform'_add_le c v x y

/-- `u^{ccc} = u^c`. -/
theorem cTransform_cTransform'_cTransform (c : X × Y → ℝ≥0∞) (u : X → EReal) :
    cTransform c (cTransform' c (cTransform c u)) = cTransform c u :=
  le_antisymm (cTransform_antitone c (le_cTransform'_cTransform c u))
    (le_cTransform_cTransform' c _)

/-- `v^{ccc} = v^c`. -/
theorem cTransform'_cTransform_cTransform' (c : X × Y → ℝ≥0∞) (v : Y → EReal) :
    cTransform' c (cTransform c (cTransform' c v)) = cTransform' c v :=
  le_antisymm (cTransform'_antitone c (le_cTransform_cTransform' c v))
    (le_cTransform'_cTransform c _)

/-- `u : X → [−∞, ∞]` is c-concave if it is the c-transform of some `v : Y → [−∞, ∞]`. -/
def CConcave (c : X × Y → ℝ≥0∞) (u : X → EReal) : Prop := ∃ v : Y → EReal, u = cTransform' c v

/-- `v : Y → [−∞, ∞]` is c-concave if it is the c-transform of some `u : X → [−∞, ∞]`. -/
def CConcave' (c : X × Y → ℝ≥0∞) (v : Y → EReal) : Prop := ∃ u : X → EReal, v = cTransform c u

/-- **`u` is c-concave iff `u^{cc} = u`.** -/
theorem cConcave_iff {c : X × Y → ℝ≥0∞} {u : X → EReal} :
    CConcave c u ↔ cTransform' c (cTransform c u) = u := by
  refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨v, rfl⟩
  exact cTransform'_cTransform_cTransform' c v

theorem cConcave'_iff {c : X × Y → ℝ≥0∞} {v : Y → EReal} :
    CConcave' c v ↔ cTransform c (cTransform' c v) = v := by
  refine ⟨?_, fun h ↦ ⟨_, h.symm⟩⟩
  rintro ⟨u, rfl⟩
  exact cTransform_cTransform'_cTransform c u

theorem cConcave'_cTransform (c : X × Y → ℝ≥0∞) (u : X → EReal) : CConcave' c (cTransform c u) :=
  ⟨u, rfl⟩

theorem cConcave_cTransform' (c : X × Y → ℝ≥0∞) (v : Y → EReal) : CConcave c (cTransform' c v) :=
  ⟨v, rfl⟩

/-- **The representation (6.1.2)**: for `v : Y → [−∞, ∞)`, the c-transform `v^c` is the infimum
of the functions `c(·, y) + t_y`, `t_y = −v(y) ∈ ℝ`, over the `y` with `v(y) > −∞`. -/
theorem cTransform'_eq_iInf (c : X × Y → ℝ≥0∞) {v : Y → EReal} (hv : ∀ y, v y ≠ ⊤) (x : X) :
    cTransform' c v x = ⨅ (y : Y) (_ : v y ≠ ⊥), (c (x, y) : EReal) + (-(v y).toReal : ℝ) := by
  unfold cTransform'
  refine le_antisymm (le_iInf₂ fun y hy ↦ ?_) (le_iInf fun y ↦ ?_)
  · refine (iInf_le _ y).trans ?_
    rcases eq_or_ne (c (x, y)) ⊤ with h | h
    · simp [h]
    · rw [csub_of_ne_top h, sub_eq_add_neg, EReal.coe_neg, EReal.coe_toReal (hv y) hy]
  · rcases eq_or_ne (v y) ⊥ with hy | hy
    · rcases eq_or_ne (c (x, y)) ⊤ with h | h
      · simp [h]
      · rw [csub_of_ne_top h, hy]
        simp [EReal.sub_bot (EReal.coe_ennreal_ne_bot _)]
    · refine (iInf₂_le y hy).trans_eq ?_
      rcases eq_or_ne (c (x, y)) ⊤ with h | h
      · simp [h]
      · rw [csub_of_ne_top h, sub_eq_add_neg, EReal.coe_neg, EReal.coe_toReal (hv y) hy]

/-- **Definition 6.1.3**: `Γ ⊆ X × Y` is c-monotone if
`∑ c(xᵢ, yᵢ) ≤ ∑ c(xᵢ, y_{σ(i)})` for all `(x₁, y₁), …, (xₙ, yₙ) ∈ Γ` and permutations `σ`. -/
def CMonotone (c : X × Y → ℝ≥0∞) (Γ : Set (X × Y)) : Prop :=
  ∀ (n : ℕ) (p : Fin n → X × Y), (∀ i, p i ∈ Γ) → ∀ σ : Equiv.Perm (Fin n),
    ∑ i, c (p i) ≤ ∑ i, c ((p i).1, (p (σ i)).2)

theorem CMonotone.mono {c : X × Y → ℝ≥0∞} {Γ Γ' : Set (X × Y)} (h : CMonotone c Γ)
    (h' : Γ' ⊆ Γ) : CMonotone c Γ' := fun n p hp σ ↦ h n p (fun i ↦ h' (hp i)) σ

theorem cMonotone_empty (c : X × Y → ℝ≥0∞) : CMonotone c ∅ := fun n p hp σ ↦ by
  rcases n with _ | n
  · simp
  · exact absurd (hp 0) (notMem_empty _)

/-- For a continuous cost, the closure of a c-monotone set is c-monotone. -/
theorem CMonotone.closure [TopologicalSpace X] [TopologicalSpace Y] {c : X × Y → ℝ≥0∞}
    (hc : Continuous c) {Γ : Set (X × Y)} (h : CMonotone c Γ) : CMonotone c (closure Γ) := by
  intro n p hp σ
  have hclosed : IsClosed {q : Fin n → X × Y |
      ∑ i, c (q i) ≤ ∑ i, c ((q i).1, (q (σ i)).2)} := by
    refine isClosed_le ?_ ?_
    · exact continuous_finsetSum _ fun i _ ↦ hc.comp (continuous_apply i)
    · exact continuous_finsetSum _ fun i _ ↦
        hc.comp (((continuous_apply i).fst).prodMk ((continuous_apply (σ i)).snd))
  have hsub : (Set.pi univ fun _ ↦ Γ) ⊆ {q : Fin n → X × Y |
      ∑ i, c (q i) ≤ ∑ i, c ((q i).1, (q (σ i)).2)} := fun q hq ↦
    h n q (fun i ↦ hq i (mem_univ i)) σ
  have := closure_minimal hsub hclosed
  rw [closure_pi_set] at this
  exact this fun i _ ↦ hp i

end GradientFlows
