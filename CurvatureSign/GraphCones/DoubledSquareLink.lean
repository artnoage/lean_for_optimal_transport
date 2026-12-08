module

public import CurvatureSign.GraphCones.FiniteLink
public import CurvatureSign.GraphCones.TaylorCycleCone

/-!
# The doubled square metric link

Start from a 4-cycle whose edges have angular length `l = 3π/8` and double each edge in parallel
(Section `s:link`, paragraph *The doubled square*).

The intrinsic metric has a clean closed form via the 1-Lipschitz folding map
`dsFold : DoubledSquarePoint → AddCircle (4 * dsLength)`:
- on interior points of two parallel copies `(k, false)` and `(k, true)` of the same edge `k`,
  `dist = min (s + t) (2 * dsLength - s - t)`;
- on all other pairs, `dist p q = dist (dsFold p) (dsFold q)`.

Every choice `choice : Fin 4 → Bool` of one copy per square edge defines an isometric embedding
`dsLiftArc choice : AddCircle (4 * dsLength) → DoubledSquarePoint` of the circle of circumference
`3π/2`. Each pair `(k, false), (k, true)` also forms a two-edge circle `dsTwoEdgeLoop k` of
circumference `3π/4 < π` covering every direction in the link.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2

/-- Edge length `l = 3π/8` of the doubled square link. -/
noncomputable def dsLength : ℝ := 3 * π / 8

theorem dsLength_pos : 0 < dsLength := by
  unfold dsLength; linarith only [pi_pos]

theorem dsLength_lt_half_pi : dsLength < π / 2 := by
  unfold dsLength; linarith only [pi_pos]

theorem four_dsLength_pos : 0 < 4 * dsLength := by
  linarith only [dsLength_pos]

/-- Points of the doubled square metric graph: 4 vertices `Fin 4` and 8 open edges
`(k, b) : Fin 4 × Bool` joining `k` to `k + 1` mod 4, each of length `dsLength = 3π/8`. -/
inductive DoubledSquarePoint where
  | vertex (k : Fin 4)
  | inside (k : Fin 4) (b : Bool) (t : Ioo (0 : ℝ) dsLength)

/-- Next vertex `k + 1` modulo 4 on the square. -/
def dsNext (k : Fin 4) : Fin 4 := k + 1

/-- Arclength coordinate `t ∈ [0, dsLength]` along edge `(k, b)` from `k` to `k + 1`. -/
noncomputable def dsSite (k : Fin 4) (b : Bool) (t : ℝ) : DoubledSquarePoint :=
  if h₀ : t ≤ 0 then .vertex k
  else if h₁ : dsLength ≤ t then .vertex (dsNext k)
  else .inside k b ⟨t, lt_of_not_ge h₀, lt_of_not_ge h₁⟩

@[simp] theorem dsSite_zero (k : Fin 4) (b : Bool) : dsSite k b 0 = .vertex k := by
  simp [dsSite]

@[simp] theorem dsSite_end (k : Fin 4) (b : Bool) :
    dsSite k b dsLength = .vertex (dsNext k) := by
  simp [dsSite, dsLength_pos.not_ge]

@[simp] theorem dsSite_inside (k : Fin 4) (b : Bool) (t : Ioo (0 : ℝ) dsLength) :
    dsSite k b t.1 = .inside k b t := by
  simp [dsSite, t.2.1.not_ge, t.2.2.not_ge]

/-- Folding map sending each parallel pair `(k, false), (k, true)` onto the `k`-th edge of the
circle `AddCircle (4 * dsLength)` of circumference `3π/2`. -/
noncomputable def dsFold : DoubledSquarePoint → AddCircle (4 * dsLength)
  | .vertex k => ((k.val : ℝ) * dsLength : ℝ)
  | .inside k _ t => ((k.val : ℝ) * dsLength + t.1 : ℝ)

theorem dsFold_dsSite (k : Fin 4) (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 dsLength) :
    dsFold (dsSite k b t) = (((k.val : ℝ) * dsLength + t : ℝ) : AddCircle (4 * dsLength)) := by
  rcases ht.1.eq_or_lt with rfl | h₀
  · simp [dsSite_zero, dsFold]
  rcases ht.2.eq_or_lt with rfl | h₁
  · simp only [dsSite_end, dsFold, dsNext]
    fin_cases k
    · norm_num [show (1 : ℝ) * dsLength = 0 * dsLength + dsLength by ring]
    · norm_num [show (2 : ℝ) * dsLength = 1 * dsLength + dsLength by ring]
    · norm_num [show (3 : ℝ) * dsLength = 2 * dsLength + dsLength by ring]
    · change (((0 : Fin 4).val : ℝ) * dsLength : AddCircle (4 * dsLength)) =
        (((3 : ℝ) * dsLength + dsLength : ℝ) : AddCircle (4 * dsLength))
      have h4 : (3 : ℝ) * dsLength + dsLength = (0 : ℝ) + 4 * dsLength := by ring
      rw [h4, AddCircle.coe_add_period]
      simp
  · simp [dsSite, h₀.not_ge, h₁.not_ge, dsFold]

/-- Canonical representative in `[0, 4 * dsLength)` of a point on `AddCircle (4 * dsLength)`. -/
noncomputable def dsCircleRep (u : AddCircle (4 * dsLength)) : ℝ :=
  letI : Fact (0 < 4 * dsLength) := ⟨four_dsLength_pos⟩
  (AddCircle.equivIco (4 * dsLength) 0 u).val

theorem dsCircleRep_mem (u : AddCircle (4 * dsLength)) :
    dsCircleRep u ∈ Ico 0 (4 * dsLength) := by
  let _ : Fact (0 < 4 * dsLength) := ⟨four_dsLength_pos⟩
  simpa only [dsCircleRep, zero_add] using (AddCircle.equivIco (4 * dsLength) 0 u).property

theorem coe_dsCircleRep (u : AddCircle (4 * dsLength)) :
    ((dsCircleRep u : ℝ) : AddCircle (4 * dsLength)) = u := by
  let _ : Fact (0 < 4 * dsLength) := ⟨four_dsLength_pos⟩
  exact AddCircle.coe_equivIco

theorem dsCircleRep_of_mem {x : ℝ} (hx : x ∈ Ico 0 (4 * dsLength)) :
    dsCircleRep (x : AddCircle (4 * dsLength)) = x := by
  let _ : Fact (0 < 4 * dsLength) := ⟨four_dsLength_pos⟩
  have hmem : x ∈ Ico (0 : ℝ) (0 + 4 * dsLength) := by simpa only [zero_add] using hx
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := 4 * dsLength) (a := 0) hmem)

/-- Lift of `AddCircle (4 * dsLength)` into `DoubledSquarePoint` selecting edge copy `choice k`
on each open edge `k : Fin 4`. -/
noncomputable def dsLiftArc (choice : Fin 4 → Bool) (u : AddCircle (4 * dsLength)) :
    DoubledSquarePoint :=
  let x := dsCircleRep u
  if x < dsLength then dsSite 0 (choice 0) x
  else if x < 2 * dsLength then dsSite 1 (choice 1) (x - dsLength)
  else if x < 3 * dsLength then dsSite 2 (choice 2) (x - 2 * dsLength)
  else dsSite 3 (choice 3) (x - 3 * dsLength)

/-- Isometric circle embedding choosing `false` on every edge of the square. -/
noncomputable def dsCircleEmbed : AddCircle (4 * dsLength) → DoubledSquarePoint :=
  dsLiftArc (fun _ ↦ false)

theorem dsFold_dsLiftArc (choice : Fin 4 → Bool) (u : AddCircle (4 * dsLength)) :
    dsFold (dsLiftArc choice u) = u := by
  have hx := dsCircleRep_mem u
  unfold dsLiftArc
  dsimp only
  split_ifs with h1 h2 h3
  · rw [dsFold_dsSite 0 (choice 0) ⟨hx.1, h1.le⟩]
    simp [coe_dsCircleRep]
  · rw [dsFold_dsSite 1 (choice 1) ⟨by linarith only [h1], by linarith only [h2]⟩]
    have : ((1 : Fin 4).val : ℝ) * dsLength + (dsCircleRep u - dsLength) = dsCircleRep u := by
      simp only [Fin.val_one, Nat.cast_one]; ring
    rw [this, coe_dsCircleRep]
  · rw [dsFold_dsSite 2 (choice 2) ⟨by linarith only [h2], by linarith only [h3]⟩]
    have : ((2 : Fin 4).val : ℝ) * dsLength + (dsCircleRep u - 2 * dsLength) = dsCircleRep u := by
      simp only [Fin.val_two, Nat.cast_ofNat]; ring
    rw [this, coe_dsCircleRep]
  · rw [dsFold_dsSite 3 (choice 3) ⟨by linarith only [h3], by linarith only [hx.2]⟩]
    have : ((3 : Fin 4).val : ℝ) * dsLength + (dsCircleRep u - 3 * dsLength) = dsCircleRep u := by
      change (3 : ℝ) * dsLength + (dsCircleRep u - 3 * dsLength) = dsCircleRep u; ring
    rw [this, coe_dsCircleRep]

theorem dsLiftArc_vertex (choice : Fin 4 → Bool) (k : Fin 4) :
    dsLiftArc choice (dsFold (.vertex k)) = .vertex k := by
  have hl := dsLength_pos
  fin_cases k
  · have hrep : dsCircleRep (dsFold (.vertex 0)) = 0 := by
      simp only [dsFold, Fin.val_zero, Nat.cast_zero, zero_mul]
      exact dsCircleRep_of_mem ⟨le_rfl, four_dsLength_pos⟩
    simp [dsLiftArc, hrep, hl]
  · have hrep : dsCircleRep (dsFold (.vertex 1)) = dsLength := by
      simp only [dsFold, Fin.val_one, Nat.cast_one, one_mul]
      exact dsCircleRep_of_mem ⟨hl.le, by linarith only [hl]⟩
    simp [dsLiftArc, hrep, show dsLength < 2 * dsLength by linarith only [hl]]
  · have hrep : dsCircleRep (dsFold (.vertex 2)) = 2 * dsLength := by
      simp only [dsFold, Fin.val_two, Nat.cast_ofNat]
      exact dsCircleRep_of_mem ⟨by linarith only [hl], by linarith only [hl]⟩
    simp [dsLiftArc, hrep, show ¬(2 * dsLength < dsLength) by linarith only [hl],
      show 2 * dsLength < 3 * dsLength by linarith only [hl]]
  · have hrep : dsCircleRep (dsFold (.vertex 3)) = 3 * dsLength := by
      change dsCircleRep (((3 : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) = 3 * dsLength
      exact dsCircleRep_of_mem ⟨by linarith only [hl], by linarith only [hl]⟩
    simp [dsLiftArc, hrep, show ¬(3 * dsLength < dsLength) by linarith only [hl],
      show ¬(3 * dsLength < 2 * dsLength) by linarith only [hl]]

theorem dsLiftArc_inside (choice : Fin 4 → Bool) (k : Fin 4) (b : Bool)
    (t : Ioo (0 : ℝ) dsLength) (hch : choice k = b) :
    dsLiftArc choice (dsFold (.inside k b t)) = .inside k b t := by
  have hl := dsLength_pos
  have ht1 := t.2.1
  have ht2 := t.2.2
  fin_cases k
  · have hrep : dsCircleRep (dsFold (.inside 0 b t)) = t.1 := by
      simp only [dsFold, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
      exact dsCircleRep_of_mem ⟨ht1.le, by linarith only [ht2, hl]⟩
    have hc : choice 0 = b := hch
    simp [dsLiftArc, hrep, ht2, hc]
  · have hrep : dsCircleRep (dsFold (.inside 1 b t)) = dsLength + t.1 := by
      simp only [dsFold, Fin.val_one, Nat.cast_one, one_mul]
      exact dsCircleRep_of_mem ⟨by linarith only [ht1, hl], by linarith only [ht2, hl]⟩
    have hc : choice 1 = b := hch
    simp [dsLiftArc, hrep, show ¬(dsLength + t.1 < dsLength) by linarith only [ht1],
      show dsLength + t.1 < 2 * dsLength by linarith only [ht2], hc]
  · have hrep : dsCircleRep (dsFold (.inside 2 b t)) = 2 * dsLength + t.1 := by
      simp only [dsFold, Fin.val_two, Nat.cast_ofNat]
      exact dsCircleRep_of_mem ⟨by linarith only [ht1, hl], by linarith only [ht2, hl]⟩
    have hc : choice 2 = b := hch
    simp [dsLiftArc, hrep, show ¬(2 * dsLength + t.1 < dsLength) by linarith only [ht1, hl],
      show ¬(2 * dsLength + t.1 < 2 * dsLength) by linarith only [ht1],
      show 2 * dsLength + t.1 < 3 * dsLength by linarith only [ht2], hc]
  · have hrep : dsCircleRep (dsFold (.inside 3 b t)) = 3 * dsLength + t.1 := by
      change dsCircleRep (((3 : ℝ) * dsLength + t.1 : ℝ) : AddCircle (4 * dsLength)) = 3 * dsLength + t.1
      exact dsCircleRep_of_mem ⟨by linarith only [ht1, hl], by linarith only [ht2, hl]⟩
    have hc : choice 3 = b := hch
    simp [dsLiftArc, hrep, show ¬(3 * dsLength + t.1 < dsLength) by linarith only [ht1, hl],
      show ¬(3 * dsLength + t.1 < 2 * dsLength) by linarith only [ht1, hl],
      show ¬(3 * dsLength + t.1 < 3 * dsLength) by linarith only [ht1], hc]

theorem dsLiftArc_not_parallel (choice : Fin 4 → Bool) (u v : AddCircle (4 * dsLength))
    {k : Fin 4} {b₁ b₂ : Bool} {s t : Ioo (0 : ℝ) dsLength}
    (hu : dsLiftArc choice u = .inside k b₁ s)
    (hv : dsLiftArc choice v = .inside k b₂ t) : b₁ = b₂ := by
  have extract : ∀ w b r, dsLiftArc choice w = .inside k b r → b = choice k := by
    intro w b r hw
    unfold dsLiftArc at hw
    dsimp only at hw
    split_ifs at hw <;>
    · unfold dsSite at hw
      split_ifs at hw
      simp only [DoubledSquarePoint.inside.injEq] at hw
      obtain ⟨rfl, rfl, _⟩ := hw
      rfl
  exact (extract u b₁ s hu).trans (extract v b₂ t hv).symm

/-- Intrinsic path distance on `DoubledSquarePoint`. -/
noncomputable def dsDist (p q : DoubledSquarePoint) : ℝ :=
  match p, q with
  | .inside k₁ b₁ s, .inside k₂ b₂ t =>
    if k₁ = k₂ ∧ b₁ ≠ b₂ then min (s.1 + t.1) (2 * dsLength - s.1 - t.1)
    else dist (dsFold (.inside k₁ b₁ s)) (dsFold (.inside k₂ b₂ t))
  | _, _ => dist (dsFold p) (dsFold q)

private theorem circle_dist_same_edge {k : Fin 4} {s t : ℝ}
    (hs : s ∈ Icc 0 dsLength) (ht : t ∈ Icc 0 dsLength) :
    dist (((k.val : ℝ) * dsLength + s : ℝ) : AddCircle (4 * dsLength))
      (((k.val : ℝ) * dsLength + t : ℝ) : AddCircle (4 * dsLength)) = |s - t| := by
  have hshift : dist (((k.val : ℝ) * dsLength + s : ℝ) : AddCircle (4 * dsLength))
      (((k.val : ℝ) * dsLength + t : ℝ) : AddCircle (4 * dsLength)) =
      dist (s : AddCircle (4 * dsLength)) (t : AddCircle (4 * dsLength)) := by
    rw [AddCircle.coe_add, AddCircle.coe_add, dist_add_left]
  rw [hshift]
  rcases le_total s t with hst | hts
  · rw [TetrahedralCycle.circle_dist_min four_dsLength_pos hst (by linarith only [hs.1, ht.2, dsLength_pos]),
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    exact min_eq_left (by linarith only [hs.1, ht.2, dsLength_pos])
  · rw [dist_comm,
      TetrahedralCycle.circle_dist_min four_dsLength_pos hts (by linarith only [ht.1, hs.2, dsLength_pos]),
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact min_eq_left (by linarith only [ht.1, hs.2, dsLength_pos])

private theorem dsFold_nonexpansive_raw (p q : DoubledSquarePoint) :
    dist (dsFold p) (dsFold q) ≤ dsDist p q := by
  cases p with
  | vertex k₁ => exact le_rfl
  | inside k₁ b₁ s =>
    cases q with
    | vertex k₂ => exact le_rfl
    | inside k₂ b₂ t =>
      dsimp only [dsDist]
      split_ifs with h
      · obtain ⟨rfl, _⟩ := h
        simp only [dsFold]
        rw [circle_dist_same_edge ⟨s.2.1.le, s.2.2.le⟩ ⟨t.2.1.le, t.2.2.le⟩]
        apply le_min
        · exact abs_le.mpr ⟨by linarith only [s.2.1, t.2.1], by linarith only [s.2.1, t.2.1]⟩
        · exact abs_le.mpr ⟨by linarith only [s.2.2, t.2.2], by linarith only [s.2.2, t.2.2]⟩
      · exact le_rfl

theorem dsDist_self (p : DoubledSquarePoint) : dsDist p p = 0 := by
  cases p with
  | vertex k => exact dist_self _
  | inside k b s =>
    dsimp only [dsDist]
    simp

theorem dsDist_comm (p q : DoubledSquarePoint) : dsDist p q = dsDist q p := by
  cases p with
  | vertex k₁ => cases q <;> exact dist_comm _ _
  | inside k₁ b₁ s =>
    cases q with
    | vertex k₂ => exact dist_comm _ _
    | inside k₂ b₂ t =>
      dsimp only [dsDist]
      by_cases h : k₁ = k₂ ∧ b₁ ≠ b₂
      · have h' : k₂ = k₁ ∧ b₂ ≠ b₁ := ⟨h.1.symm, h.2.symm⟩
        rw [ite_eq_left h, ite_eq_left h']
        congr 1 <;> ring
      · have h' : ¬(k₂ = k₁ ∧ b₂ ≠ b₁) := fun ⟨a, b⟩ ↦ h ⟨a.symm, b.symm⟩
        rw [ite_eq_right h, ite_eq_right h', dist_comm]

private theorem dsFold_rep (p : DoubledSquarePoint) :
    match p with
    | .vertex k => dsCircleRep (dsFold p) = (k.val : ℝ) * dsLength
    | .inside k _ t => dsCircleRep (dsFold p) = (k.val : ℝ) * dsLength + t.1 := by
  have hl := dsLength_pos
  cases p with
  | vertex k =>
    have hk : (k.val : ℝ) * dsLength ∈ Ico 0 (4 * dsLength) := by
      have hk4 : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hl.le, by nlinarith only [hk4, hl]⟩
    exact dsCircleRep_of_mem hk
  | inside k b t =>
    have hkt : (k.val : ℝ) * dsLength + t.1 ∈ Ico 0 (4 * dsLength) := by
      have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have hk3 : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact ⟨by nlinarith only [hk0, hl, t.2.1], by nlinarith only [hk3, hl, t.2.2]⟩
    exact dsCircleRep_of_mem hkt

theorem dsDist_eq_zero {p q : DoubledSquarePoint} (h : dsDist p q = 0) : p = q := by
  have hfold : dsFold p = dsFold q := by
    apply dist_eq_zero.mp
    exact le_antisymm (h ▸ dsFold_nonexpansive_raw p q) dist_nonneg
  have hrep : dsCircleRep (dsFold p) = dsCircleRep (dsFold q) := congrArg dsCircleRep hfold
  have hl := dsLength_pos
  cases p with
  | vertex k₁ =>
    have hp := dsFold_rep (.vertex k₁); dsimp only at hp
    cases q with
    | vertex k₂ =>
      have hq := dsFold_rep (.vertex k₂); dsimp only at hq
      rw [hp, hq] at hrep
      have hval : (k₁.val : ℝ) = k₂.val := mul_right_cancel₀ hl.ne' hrep
      have : k₁.val = k₂.val := Nat.cast_injective hval
      exact congrArg DoubledSquarePoint.vertex (Fin.ext this)
    | inside k₂ b₂ t =>
      have hq := dsFold_rep (.inside k₂ b₂ t); dsimp only at hq
      rw [hp, hq] at hrep
      exfalso
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hrep <;> linarith only [hrep, hl, t.2.1, t.2.2]
  | inside k₁ b₁ s =>
    have hp := dsFold_rep (.inside k₁ b₁ s); dsimp only at hp
    cases q with
    | vertex k₂ =>
      have hq := dsFold_rep (.vertex k₂); dsimp only at hq
      rw [hp, hq] at hrep
      exfalso
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hrep <;> linarith only [hrep, hl, s.2.1, s.2.2]
    | inside k₂ b₂ t =>
      have hq := dsFold_rep (.inside k₂ b₂ t); dsimp only at hq
      rw [hp, hq] at hrep
      have hk : k₁ = k₂ := by
        by_contra hne
        fin_cases k₁ <;> fin_cases k₂ <;> simp_all <;> linarith only [hrep, hl, s.2.1, s.2.2, t.2.1, t.2.2]
      subst hk
      have hst : s = t := Subtype.ext (by linarith only [hrep])
      subst hst
      by_cases hb : b₁ = b₂
      · subst hb; rfl
      · exfalso
        dsimp only [dsDist] at h
        rw [ite_eq_left ⟨rfl, hb⟩] at h
        have hpos : 0 < min (s.1 + s.1) (2 * dsLength - s.1 - s.1) :=
          lt_min (by linarith only [s.2.1]) (by linarith only [s.2.2])
        linarith only [h, hpos]

theorem dsExists_outside_shift (k : Fin 4) (r : DoubledSquarePoint)
    (hr : ∀ b t, r ≠ .inside k b t) :
    ∃ x ∈ Icc dsLength (4 * dsLength),
      dsFold r = (((k.val : ℝ) * dsLength + x : ℝ) : AddCircle (4 * dsLength)) := by
  have hl := dsLength_pos
  have shift_step : ∀ (a b : Fin 4),
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧
        (((b.val : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) =
        ((((a.val : ℝ) * dsLength + (m : ℝ) * dsLength) : ℝ) : AddCircle (4 * dsLength)) := by
    intro a b
    by_cases hlt : a.val < b.val
    · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
      congr 1
      have hcast : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) :=
        Nat.cast_sub (le_of_lt hlt)
      rw [hcast]; ring
    · refine ⟨b.val + 4 - a.val, by omega, by omega, ?_⟩
      have hcast : ((b.val + 4 - a.val : ℕ) : ℝ) = (b.val : ℝ) + 4 - (a.val : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
      have hring : (a.val : ℝ) * dsLength + ((b.val + 4 - a.val : ℕ) : ℝ) * dsLength =
          (b.val : ℝ) * dsLength + 4 * dsLength := by rw [hcast]; ring
      rw [hring, AddCircle.coe_add_period]
  cases r with
  | vertex v =>
    obtain ⟨m, hm1, hm4, hfold⟩ := shift_step k v
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm4' : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    exact ⟨(m : ℝ) * dsLength, ⟨by nlinarith only [hm1', hl], by nlinarith only [hm4', hl]⟩, hfold⟩
  | inside k' b' u =>
    have hne : k' ≠ k := fun h ↦ hr b' u (h ▸ rfl)
    obtain ⟨m, hm1, hm4, hfold⟩ := shift_step k k'
    have hm3 : m ≤ 3 := by
      have hne_val : k'.val ≠ k.val := fun h ↦ hne (Fin.ext h)
      by_contra hgt
      have hm4_eq : m = 4 := by omega
      subst hm4_eq
      have h4eq : (((k'.val : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) =
          (((k.val : ℝ) * dsLength : ℝ) : AddCircle (4 * dsLength)) := by
        rw [hfold, show (k.val : ℝ) * dsLength + (4 : ℕ) * dsLength =
            (k.val : ℝ) * dsLength + 4 * dsLength by norm_num, AddCircle.coe_add_period]
      have hrep := congrArg dsCircleRep h4eq
      have h1 := dsFold_rep (.vertex k'); dsimp only [dsFold] at h1
      have h2 := dsFold_rep (.vertex k); dsimp only [dsFold] at h2
      rw [h1, h2] at hrep
      exact hne_val (Nat.cast_injective (mul_right_cancel₀ hl.ne' hrep))
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm3' : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    refine ⟨(m : ℝ) * dsLength + u.1,
      ⟨by nlinarith only [hm1', hl, u.2.1], by nlinarith only [hm3', hl, u.2.2]⟩, ?_⟩
    simp only [dsFold]
    rw [AddCircle.coe_add, hfold, ← AddCircle.coe_add]
    congr 1; ring

theorem dsDist_triangle (p r q : DoubledSquarePoint) :
    dsDist p q ≤ dsDist p r + dsDist r q := by
  -- Check whether `(p, q)` is the parallel-edge case
  have hnonpar : dsDist p q = dist (dsFold p) (dsFold q) →
      dsDist p q ≤ dsDist p r + dsDist r q := by
    intro heq
    rw [heq]
    exact (dist_triangle (dsFold p) (dsFold r) (dsFold q)).trans
      (add_le_add (dsFold_nonexpansive_raw p r) (dsFold_nonexpansive_raw r q))
  cases p with
  | vertex _ => exact hnonpar rfl
  | inside k₁ b₁ s =>
    cases q with
    | vertex _ => exact hnonpar rfl
    | inside k₂ b₂ t =>
      by_cases hpar : k₁ = k₂ ∧ b₁ ≠ b₂
      · obtain ⟨rfl, hb⟩ := hpar
        have hpq : dsDist (.inside k₁ b₁ s) (.inside k₁ b₂ t) =
            min (s.1 + t.1) (2 * dsLength - s.1 - t.1) := by
          unfold dsDist; exact ite_eq_left ⟨rfl, hb⟩
        rw [hpq]
        by_cases hr_on : ∃ b u, r = .inside k₁ b u
        · obtain ⟨b, u, rfl⟩ := hr_on
          by_cases hbb₁ : b = b₁
          · subst hbb₁
            have hpr : dsDist (.inside k₁ b s) (.inside k₁ b u) = |s.1 - u.1| := by
              dsimp only [dsDist]
              rw [ite_eq_right (by simp)]
              exact circle_dist_same_edge ⟨s.2.1.le, s.2.2.le⟩ ⟨u.2.1.le, u.2.2.le⟩
            have hrq : dsDist (.inside k₁ b u) (.inside k₁ b₂ t) =
                min (u.1 + t.1) (2 * dsLength - u.1 - t.1) := by
              dsimp only [dsDist]; exact ite_eq_left ⟨rfl, hb⟩
            rw [hpr, hrq]
            have habs1 : s.1 - u.1 ≤ |s.1 - u.1| := le_abs_self _
            have habs2 : u.1 - s.1 ≤ |s.1 - u.1| := by
              rw [← neg_sub]; exact neg_le_abs _
            rcases min_cases (u.1 + t.1) (2 * dsLength - u.1 - t.1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]; exact (min_le_left _ _).trans (by linarith only [habs1])
            · rw [hmin]; exact (min_le_right _ _).trans (by linarith only [habs2])
          · have hbb₂ : b = b₂ := by cases b <;> cases b₁ <;> cases b₂ <;> simp_all
            subst hbb₂
            have hpr : dsDist (.inside k₁ b₁ s) (.inside k₁ b u) =
                min (s.1 + u.1) (2 * dsLength - s.1 - u.1) := by
              dsimp only [dsDist]; exact ite_eq_left ⟨rfl, hb⟩
            have hrq : dsDist (.inside k₁ b u) (.inside k₁ b t) = |u.1 - t.1| := by
              dsimp only [dsDist]
              rw [ite_eq_right (by simp)]
              exact circle_dist_same_edge ⟨u.2.1.le, u.2.2.le⟩ ⟨t.2.1.le, t.2.2.le⟩
            rw [hpr, hrq]
            have habs1 : t.1 - u.1 ≤ |u.1 - t.1| := by
              rw [abs_sub_comm]; exact le_abs_self _
            have habs2 : u.1 - t.1 ≤ |u.1 - t.1| := le_abs_self _
            rcases min_cases (s.1 + u.1) (2 * dsLength - s.1 - u.1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin]; exact (min_le_left _ _).trans (by linarith only [habs1])
            · rw [hmin]; exact (min_le_right _ _).trans (by linarith only [habs2])
        · push Not at hr_on
          obtain ⟨x, hx, hfr⟩ := dsExists_outside_shift k₁ r hr_on
          have h1 := dsFold_nonexpansive_raw (.inside k₁ b₁ s) r
          have h2 := dsFold_nonexpansive_raw r (.inside k₁ b₂ t)
          have hds : dist (dsFold (.inside k₁ b₁ s)) (dsFold r) =
              min (x - s.1) (4 * dsLength - (x - s.1)) := by
            rw [dsFold, hfr, AddCircle.coe_add, AddCircle.coe_add, dist_add_left]
            exact TetrahedralCycle.circle_dist_min four_dsLength_pos
              (by linarith only [s.2.2, hx.1]) (by linarith only [s.2.1, hx.2])
          have hdt : dist (dsFold r) (dsFold (.inside k₁ b₂ t)) =
              min (x - t.1) (4 * dsLength - (x - t.1)) := by
            rw [dist_comm, dsFold, hfr, AddCircle.coe_add, AddCircle.coe_add, dist_add_left]
            exact TetrahedralCycle.circle_dist_min four_dsLength_pos
              (by linarith only [t.2.2, hx.1]) (by linarith only [t.2.1, hx.2])
          rw [hds] at h1; rw [hdt] at h2
          rcases min_cases (x - s.1) (4 * dsLength - (x - s.1)) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
          rcases min_cases (x - t.1) (4 * dsLength - (x - t.1)) with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;>
          rw [hm1] at h1 <;> rw [hm2] at h2
          · exact (min_le_right _ _).trans (by linarith only [h1, h2, hx.1])
          · exact (min_le_right _ _).trans (by linarith only [h1, h2, s.2.2, t.2.1, dsLength_pos])
          · exact (min_le_right _ _).trans (by linarith only [h1, h2, s.2.1, t.2.2, dsLength_pos])
          · exact (min_le_left _ _).trans (by linarith only [h1, h2, hx.2])
      · exact hnonpar (by unfold dsDist; exact ite_eq_right hpar)

noncomputable instance : MetricSpace DoubledSquarePoint where
  dist := dsDist
  dist_self := dsDist_self
  dist_comm := dsDist_comm
  dist_triangle := dsDist_triangle
  eq_of_dist_eq_zero := dsDist_eq_zero

/-- The folding map `dsFold` is 1-Lipschitz (distance-nonincreasing). -/
theorem dsFold_nonexpansive (p q : DoubledSquarePoint) :
    dist (dsFold p) (dsFold q) ≤ dist p q :=
  dsFold_nonexpansive_raw p q

/-- Every choice of one copy per square edge yields an isometric circle of circumference `3π/2`. -/
theorem dsLiftArc_isometry (choice : Fin 4 → Bool) : Isometry (dsLiftArc choice) := by
  apply Isometry.of_dist_eq
  intro u v
  change dsDist (dsLiftArc choice u) (dsLiftArc choice v) = dist u v
  have hnotpar : dsDist (dsLiftArc choice u) (dsLiftArc choice v) =
      dist (dsFold (dsLiftArc choice u)) (dsFold (dsLiftArc choice v)) := by
    cases hu : dsLiftArc choice u with
    | vertex _ => rfl
    | inside k₁ b₁ s =>
      cases hv : dsLiftArc choice v with
      | vertex _ => rfl
      | inside k₂ b₂ t =>
        unfold dsDist
        refine ite_eq_right ?_
        rintro ⟨rfl, hb⟩
        exact hb (dsLiftArc_not_parallel choice u v hu hv)
  rw [hnotpar, dsFold_dsLiftArc, dsFold_dsLiftArc]

/-- The distinguished isometric circle of circumference `3π/2` (`b = false` on all four edges). -/
theorem dsCircleEmbed_isometry : Isometry dsCircleEmbed :=
  dsLiftArc_isometry (fun _ ↦ false)

theorem dsSite_arclength (k : Fin 4) (b : Bool) {s t : ℝ}
    (hs : s ∈ Icc 0 dsLength) (ht : t ∈ Icc 0 dsLength) :
    dist (dsSite k b s) (dsSite k b t) = |s - t| := by
  have hnotpar : dist (dsSite k b s) (dsSite k b t) =
      dist (dsFold (dsSite k b s)) (dsFold (dsSite k b t)) := by
    change dsDist _ _ = _
    unfold dsSite
    split_ifs <;> simp [dsDist]
  rw [hnotpar, dsFold_dsSite k b hs, dsFold_dsSite k b ht, circle_dist_same_edge hs ht]

/-- Distance between two interior points on parallel copies of the same edge `k`. -/
theorem dsDist_parallel (k : Fin 4) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (s t : Ioo (0 : ℝ) dsLength) :
    dist (DoubledSquarePoint.inside k b₁ s) (DoubledSquarePoint.inside k b₂ t) =
      min (s.1 + t.1) (2 * dsLength - s.1 - t.1) := by
  change dsDist _ _ = _
  unfold dsDist
  exact ite_eq_left ⟨rfl, hb⟩

/-- Periodic local isometry wrapping around the two-edge circle `{(k, false), (k, true)}` of
circumference `2 * dsLength = 3π/4`. -/
noncomputable def dsTwoEdgeLoop (k : Fin 4) (s : ℝ) : DoubledSquarePoint :=
  let u := s - (2 * dsLength) * (⌊s / (2 * dsLength)⌋ : ℝ)
  if u ≤ dsLength then dsSite k false u else dsSite k true (2 * dsLength - u)

private theorem dsTwoEdgeLoop_period (k : Fin 4) (s : ℝ) :
    dsTwoEdgeLoop k (s + 2 * dsLength) = dsTwoEdgeLoop k s := by
  have h2l : 0 < 2 * dsLength := by linarith only [dsLength_pos]
  unfold dsTwoEdgeLoop
  have hdiv : (s + 2 * dsLength) / (2 * dsLength) = s / (2 * dsLength) + 1 := by
    rw [add_div, div_self h2l.ne']
  have heq : s + 2 * dsLength - 2 * dsLength * (⌊(s + 2 * dsLength) / (2 * dsLength)⌋ : ℝ) =
      s - 2 * dsLength * (⌊s / (2 * dsLength)⌋ : ℝ) := by
    rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]; ring
  simp only [heq]

private theorem dsTwoEdgeLoop_of_mem {k : Fin 4} {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2 * dsLength) :
    dsTwoEdgeLoop k u = if u ≤ dsLength then dsSite k false u else dsSite k true (2 * dsLength - u) := by
  have h2l : 0 < 2 * dsLength := by linarith only [dsLength_pos]
  have hfl : ⌊u / (2 * dsLength)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hu0 h2l.le, (div_lt_one h2l).mpr hu2⟩
  simp [dsTwoEdgeLoop, hfl]

private theorem dsTwoEdgeLoop_dist_Icc {k : Fin 4} {u v : ℝ}
    (hu : u ∈ Icc 0 (2 * dsLength)) (hv : v ∈ Icc 0 (2 * dsLength))
    (hclose : |u - v| ≤ dsLength) :
    dist (dsTwoEdgeLoop k u) (dsTwoEdgeLoop k v) = |u - v| := by
  have hl := dsLength_pos
  have eval_loop : ∀ w ∈ Icc 0 (2 * dsLength),
      dsTwoEdgeLoop k w = if w ≤ dsLength then dsSite k false w else dsSite k true (2 * dsLength - w) := by
    intro w hw
    rcases hw.2.eq_or_lt with rfl | hlt
    · have := dsTwoEdgeLoop_period k 0
      rw [zero_add, dsTwoEdgeLoop_of_mem le_rfl (by linarith only [hl]),
        ite_eq_left hl.le, dsSite_zero] at this
      rw [this, ite_eq_right (by linarith only [hl]), sub_self, dsSite_zero]
    · exact dsTwoEdgeLoop_of_mem hw.1 hlt
  rw [eval_loop u hu, eval_loop v hv]
  split_ifs with hu1 hv1 hv1
  · exact dsSite_arclength k false ⟨hu.1, hu1⟩ ⟨hv.1, hv1⟩
  · -- `u ≤ l < v`: `dsSite k false u` and `dsSite k true (2l - v)`
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [dsSite_zero, ← dsSite_zero k true,
        dsSite_arclength k true ⟨le_rfl, hl.le⟩ ⟨by linarith only [hv.2], by linarith only [hv1]⟩]
      have : v ≤ dsLength := by linarith only [abs_le.mp hclose]
      linarith only [hv1, this]
    rcases hu1.eq_or_lt with rfl | hu_lt
    · rw [dsSite_end, ← dsSite_end k true,
        dsSite_arclength k true ⟨hl.le, le_rfl⟩ ⟨by linarith only [hv.2], by linarith only [hv1]⟩]
      rw [show dsLength - (2 * dsLength - v) = v - dsLength by ring, abs_sub_comm]
    rcases hv.2.eq_or_lt with rfl | hv_lt
    · rw [sub_self, dsSite_zero, ← dsSite_zero k false,
        dsSite_arclength k false ⟨hu0.le, hu_lt.le⟩ ⟨le_rfl, hl.le⟩]
      have : 2 * dsLength - u ≤ dsLength := by linarith only [abs_le.mp hclose]
      linarith only [hu_lt, this]
    · rw [show dsSite k false u = .inside k false ⟨u, hu0, hu_lt⟩ by simp [dsSite, hu0.not_ge, hu_lt.not_ge],
        show dsSite k true (2 * dsLength - v) = .inside k true ⟨2 * dsLength - v, by linarith only [hv_lt],
          by linarith only [hv1]⟩ by
          simp [dsSite, (show ¬(2 * dsLength - v ≤ 0) by linarith only [hv_lt]),
            (show ¬(dsLength ≤ 2 * dsLength - v) by linarith only [hv1])],
        dsDist_parallel k Bool.false_ne_true]
      have hvu : v - u ≤ dsLength := by linarith only [(abs_le.mp hclose).1]
      have h1 : 2 * dsLength - u - (2 * dsLength - v) = v - u := by ring
      have h2 : u + (2 * dsLength - v) ≥ v - u := by linarith only [hvu]
      rw [h1, min_eq_right h2, abs_of_nonpos (by linarith only [hu1, hv1]), neg_sub]
  · -- `v ≤ l < u`: symmetric
    rw [dist_comm, abs_sub_comm]
    rcases hv.1.eq_or_lt with rfl | hv0
    · rw [dsSite_zero, ← dsSite_zero k true,
        dsSite_arclength k true ⟨le_rfl, hl.le⟩ ⟨by linarith only [hu.2], by linarith only [hu1]⟩]
      have : u ≤ dsLength := by linarith only [(abs_le.mp hclose).2]
      linarith only [hu1, this]
    rcases hv1.eq_or_lt with rfl | hv_lt
    · rw [dsSite_end, ← dsSite_end k true,
        dsSite_arclength k true ⟨hl.le, le_rfl⟩ ⟨by linarith only [hu.2], by linarith only [hu1]⟩]
      rw [show dsLength - (2 * dsLength - u) = u - dsLength by ring, abs_sub_comm]
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [sub_self, dsSite_zero, ← dsSite_zero k false,
        dsSite_arclength k false ⟨hv0.le, hv_lt.le⟩ ⟨le_rfl, hl.le⟩]
      have : 2 * dsLength - v ≤ dsLength := by linarith only [(abs_le.mp hclose).2]
      linarith only [hv_lt, this]
    · rw [show dsSite k false v = .inside k false ⟨v, hv0, hv_lt⟩ by simp [dsSite, hv0.not_ge, hv_lt.not_ge],
        show dsSite k true (2 * dsLength - u) = .inside k true ⟨2 * dsLength - u, by linarith only [hu_lt],
          by linarith only [hu1]⟩ by
          simp [dsSite, (show ¬(2 * dsLength - u ≤ 0) by linarith only [hu_lt]),
            (show ¬(dsLength ≤ 2 * dsLength - u) by linarith only [hu1])],
        dsDist_parallel k Bool.false_ne_true]
      have huv : u - v ≤ dsLength := by linarith only [(abs_le.mp hclose).2]
      have h1 : 2 * dsLength - v - (2 * dsLength - u) = u - v := by ring
      have h2 : v + (2 * dsLength - u) ≥ u - v := by linarith only [huv]
      rw [h1, min_eq_right h2, abs_of_nonpos (by linarith only [hu1, hv1]), neg_sub]
  · rw [dsSite_arclength k true ⟨by linarith only [hu.2], by linarith only [hu1]⟩
      ⟨by linarith only [hv.2], by linarith only [hv1]⟩,
      show 2 * dsLength - u - (2 * dsLength - v) = -(u - v) by ring, abs_neg]

private theorem dsTwoEdgeLoop_shift (k : Fin 4) (n : ℤ) (x : ℝ) :
    dsTwoEdgeLoop k (x + (n : ℝ) * (2 * dsLength)) = dsTwoEdgeLoop k x := by
  have h2l : 0 < 2 * dsLength := by linarith only [dsLength_pos]
  unfold dsTwoEdgeLoop
  have hdiv : (x + (n : ℝ) * (2 * dsLength)) / (2 * dsLength) = x / (2 * dsLength) + n := by
    rw [add_div, mul_div_cancel_right₀ _ h2l.ne']
  have heq : x + (n : ℝ) * (2 * dsLength) -
      2 * dsLength * (⌊(x + (n : ℝ) * (2 * dsLength)) / (2 * dsLength)⌋ : ℝ) =
      x - 2 * dsLength * (⌊x / (2 * dsLength)⌋ : ℝ) := by
    rw [hdiv, Int.floor_add_intCast, Int.cast_add]; ring
  simp only [heq]

private theorem dsTwoEdgeLoop_dist_Ioo_neg {k : Fin 4} {a b : ℝ}
    (ha : a ∈ Ioo (-dsLength) dsLength) (hb : b ∈ Ioo (-dsLength) dsLength)
    (hclose : |a - b| ≤ dsLength) :
    dist (dsTwoEdgeLoop k a) (dsTwoEdgeLoop k b) = |a - b| := by
  have hl := dsLength_pos
  have eval_wide : ∀ w ∈ Ioo (-dsLength) dsLength,
      dsTwoEdgeLoop k w = if 0 ≤ w then dsSite k false w else dsSite k true (-w) := by
    intro w hw
    split_ifs with hw0
    · rw [dsTwoEdgeLoop_of_mem hw0 (by linarith only [hw.2, hl]), ite_eq_left hw.2.le]
    · push Not at hw0
      have := dsTwoEdgeLoop_shift k 1 w
      rw [Int.cast_one, one_mul] at this
      rw [← this, dsTwoEdgeLoop_of_mem (by linarith only [hw.1, hl]) (by linarith only [hw0]),
        ite_eq_right (by linarith only [hw.1, hl]), show 2 * dsLength - (w + 2 * dsLength) = -w by ring]
  rw [eval_wide a ha, eval_wide b hb]
  split_ifs with ha0 hb0 hb0
  · exact dsSite_arclength k false ⟨ha0, ha.2.le⟩ ⟨hb0, hb.2.le⟩
  · push Not at hb0
    rcases ha0.eq_or_lt with rfl | ha_pos
    · rw [dsSite_zero, ← dsSite_zero k true,
        dsSite_arclength k true ⟨le_rfl, hl.le⟩ ⟨by linarith only [hb0], by linarith only [hb.1]⟩,
        zero_sub, zero_sub, abs_neg, abs_neg]
    · rw [show dsSite k false a = .inside k false ⟨a, ha_pos, ha.2⟩ by
          simp [dsSite, ha_pos.not_ge, ha.2.not_ge],
        show dsSite k true (-b) = .inside k true ⟨-b, by linarith only [hb0], by linarith only [hb.1]⟩ by
          simp [dsSite, (show ¬(-b ≤ 0) by linarith only [hb0]),
            (show ¬(dsLength ≤ -b) by linarith only [hb.1])],
        dsDist_parallel k Bool.false_ne_true,
        min_eq_left (by linarith only [(abs_le.mp hclose).2]),
        abs_of_nonneg (by linarith only [ha_pos, hb0])]
      ring
  · push Not at ha0
    rw [dist_comm, abs_sub_comm]
    rcases hb0.eq_or_lt with rfl | hb_pos
    · rw [dsSite_zero, ← dsSite_zero k true,
        dsSite_arclength k true ⟨le_rfl, hl.le⟩ ⟨by linarith only [ha0], by linarith only [ha.1]⟩,
        zero_sub, zero_sub, abs_neg, abs_neg]
    · rw [show dsSite k false b = .inside k false ⟨b, hb_pos, hb.2⟩ by
          simp [dsSite, hb_pos.not_ge, hb.2.not_ge],
        show dsSite k true (-a) = .inside k true ⟨-a, by linarith only [ha0], by linarith only [ha.1]⟩ by
          simp [dsSite, (show ¬(-a ≤ 0) by linarith only [ha0]),
            (show ¬(dsLength ≤ -a) by linarith only [ha.1])],
        dsDist_parallel k Bool.false_ne_true,
        min_eq_left (by linarith only [(abs_le.mp hclose).1]),
        abs_of_nonneg (by linarith only [hb_pos, ha0])]
      ring
  · push Not at ha0 hb0
    rw [dsSite_arclength k true ⟨by linarith only [ha0], by linarith only [ha.1]⟩
      ⟨by linarith only [hb0], by linarith only [hb.1]⟩,
      show -a - -b = -(a - b) by ring, abs_neg]

/-- `dsTwoEdgeLoop k` is a local isometry on the entire real line: any two parameters within
`dsLength / 2` of a base parameter `s₀` have exact distance `|s₁ - s₂|`. -/
theorem dsTwoEdgeLoop_localIsometry (k : Fin 4) (s₀ : ℝ) :
    ∀ s₁ ∈ Ioo (s₀ - dsLength / 2) (s₀ + dsLength / 2),
      ∀ s₂ ∈ Ioo (s₀ - dsLength / 2) (s₀ + dsLength / 2),
        dist (dsTwoEdgeLoop k s₁) (dsTwoEdgeLoop k s₂) = |s₁ - s₂| := by
  have hl := dsLength_pos
  have h2l : 0 < 2 * dsLength := by linarith only [hl]
  intro s₁ hs₁ s₂ hs₂
  have hclose : |s₁ - s₂| ≤ dsLength := (abs_lt.mpr ⟨by linarith only [hs₁.1, hs₂.2],
    by linarith only [hs₁.2, hs₂.1]⟩).le
  set m : ℤ := ⌊s₀ / (2 * dsLength)⌋
  set u₀ := s₀ - (m : ℝ) * (2 * dsLength)
  have hu₀0 : 0 ≤ u₀ := by
    have := (le_div_iff₀ h2l).mp (Int.floor_le (s₀ / (2 * dsLength)))
    linarith only [this]
  have hu₀2 : u₀ < 2 * dsLength := by
    have := (div_lt_iff₀ h2l).mp (Int.lt_floor_add_one (s₀ / (2 * dsLength)))
    linarith only [this]
  set u₁ := s₁ - (m : ℝ) * (2 * dsLength)
  set u₂ := s₂ - (m : ℝ) * (2 * dsLength)
  have heq₁ : dsTwoEdgeLoop k s₁ = dsTwoEdgeLoop k u₁ := by
    have := dsTwoEdgeLoop_shift k m u₁; rwa [show u₁ + (m : ℝ) * (2 * dsLength) = s₁ by ring] at this
  have heq₂ : dsTwoEdgeLoop k s₂ = dsTwoEdgeLoop k u₂ := by
    have := dsTwoEdgeLoop_shift k m u₂; rwa [show u₂ + (m : ℝ) * (2 * dsLength) = s₂ by ring] at this
  rw [heq₁, heq₂, show s₁ - s₂ = u₁ - u₂ by ring]
  have hclose_u : |u₁ - u₂| ≤ dsLength := by rwa [show u₁ - u₂ = s₁ - s₂ by ring]
  by_cases hmid : dsLength / 2 ≤ u₀ ∧ u₀ ≤ 3 * dsLength / 2
  · exact dsTwoEdgeLoop_dist_Icc
      ⟨by linarith only [hs₁.1, hmid.1], by linarith only [hs₁.2, hmid.2]⟩
      ⟨by linarith only [hs₂.1, hmid.1], by linarith only [hs₂.2, hmid.2]⟩
      hclose_u
  · rcases not_and_or.mp hmid with hlo | hhi
    · push Not at hlo
      exact dsTwoEdgeLoop_dist_Ioo_neg
        ⟨by linarith only [hs₁.1, hu₀0, hl], by linarith only [hs₁.2, hlo]⟩
        ⟨by linarith only [hs₂.1, hu₀0, hl], by linarith only [hs₂.2, hlo]⟩
        hclose_u
    · push Not at hhi
      set v₁ := u₁ - 2 * dsLength
      set v₂ := u₂ - 2 * dsLength
      have hv1eq : dsTwoEdgeLoop k u₁ = dsTwoEdgeLoop k v₁ := by
        have := dsTwoEdgeLoop_shift k 1 v₁
        rw [Int.cast_one, one_mul, show v₁ + 2 * dsLength = u₁ by ring] at this
        exact this
      have hv2eq : dsTwoEdgeLoop k u₂ = dsTwoEdgeLoop k v₂ := by
        have := dsTwoEdgeLoop_shift k 1 v₂
        rw [Int.cast_one, one_mul, show v₂ + 2 * dsLength = u₂ by ring] at this
        exact this
      rw [hv1eq, hv2eq, show u₁ - u₂ = v₁ - v₂ by ring]
      exact dsTwoEdgeLoop_dist_Ioo_neg
        ⟨by linarith only [hs₁.1, hhi], by linarith only [hs₁.2, hu₀2, hl]⟩
        ⟨by linarith only [hs₂.1, hhi], by linarith only [hs₂.2, hu₀2, hl]⟩
        (by rwa [show v₁ - v₂ = u₁ - u₂ by ring])

/-- Every point of the doubled square lies on some two-edge circle `dsTwoEdgeLoop k` of
circumference `2 * dsLength = 3π/4`. -/
theorem exists_dsTwoEdgeLoop_mem (p : DoubledSquarePoint) :
    ∃ (k : Fin 4) (s₀ : ℝ), dsTwoEdgeLoop k s₀ = p := by
  have hl := dsLength_pos
  cases p with
  | vertex k =>
    refine ⟨k, 0, ?_⟩
    rw [dsTwoEdgeLoop_of_mem le_rfl (by linarith only [hl]), ite_eq_left hl.le, dsSite_zero]
  | inside k b t =>
    cases b
    · refine ⟨k, t.1, ?_⟩
      rw [dsTwoEdgeLoop_of_mem t.2.1.le (by linarith only [t.2.2, hl]), ite_eq_left t.2.2.le, dsSite_inside]
    · refine ⟨k, 2 * dsLength - t.1, ?_⟩
      rw [dsTwoEdgeLoop_of_mem (by linarith only [t.2.2, hl]) (by linarith only [t.2.1]),
        ite_eq_right (by linarith only [t.2.2]), show 2 * dsLength - (2 * dsLength - t.1) = t.1 by ring,
        dsSite_inside]

/-- `DoubledSquarePoint` is a geodesic metric space. -/
theorem doubledSquare_geodesicSpace : GeodesicSpace DoubledSquarePoint := by
  refine ⟨fun p q ↦ ?_⟩
  -- Helper: geodesic on `AddCircle (4 * dsLength)` lifted by an isometric `dsLiftArc choice`
  have lift_geod : ∀ (choice : Fin 4 → Bool),
      dsLiftArc choice (dsFold p) = p → dsLiftArc choice (dsFold q) = q →
      ∃ γ : ℝ → DoubledSquarePoint, IsGeodesicBetween γ p q := by
    intro choice hp hq
    let u := dsFold p
    let v := dsFold q
    -- Build geodesic in `AddCircle (4 * dsLength)` from `u` to `v`
    have h4l := four_dsLength_pos
    set d := dsCircleRep (v - u)
    have hd : d ∈ Ico 0 (4 * dsLength) := dsCircleRep_mem (v - u)
    have hdu : (d : AddCircle (4 * dsLength)) = v - u := coe_dsCircleRep (v - u)
    have hdist : dist u v = min d (4 * dsLength - d) := by
      have hsub : dist u v = dist (0 : AddCircle (4 * dsLength)) (d : AddCircle (4 * dsLength)) := by
        rw [hdu, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg, show u - v = -(v - u) by abel,
          norm_neg]
      rw [hsub, ← AddCircle.coe_zero]
      simpa only [sub_zero] using
        TetrahedralCycle.circle_dist_min h4l hd.1 (by linarith only [hd.2])
    by_cases hle : d ≤ 2 * dsLength
    · let γ' : ℝ → AddCircle (4 * dsLength) := fun t ↦ u + ((t * d : ℝ) : AddCircle (4 * dsLength))
      refine ⟨fun t ↦ dsLiftArc choice (γ' t), ⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
      · rw [(dsLiftArc_isometry choice).dist_eq, show γ' s = u + _ from rfl,
          show γ' t = u + _ from rfl, dist_add_left]
        have hmin : dist u v = d := by rw [hdist, min_eq_left (by linarith only [hle])]
        rw [show dist (dsLiftArc choice (γ' 0)) (dsLiftArc choice (γ' 1)) = d by
          rw [(dsLiftArc_isometry choice).dist_eq]
          simp only [γ', zero_mul, one_mul, AddCircle.coe_zero, add_zero, hdu, add_sub_cancel]
          exact hmin]
        rcases le_total s t with hst | hts
        · rw [TetrahedralCycle.circle_dist_min h4l
            (mul_le_mul_of_nonneg_right hst hd.1)
            (by nlinarith only [hs.1, ht.2, hle, hd.1]),
            show t * d - s * d = (t - s) * d by ring,
            min_eq_left (by nlinarith only [hs.1, ht.2, hle, hd.1, hst]),
            abs_of_nonneg (sub_nonneg.mpr hst)]
        · rw [dist_comm, TetrahedralCycle.circle_dist_min h4l
            (mul_le_mul_of_nonneg_right hts hd.1)
            (by nlinarith only [ht.1, hs.2, hle, hd.1]),
            show s * d - t * d = (s - t) * d by ring,
            min_eq_left (by nlinarith only [ht.1, hs.2, hle, hd.1, hts]),
            abs_of_nonpos (sub_nonpos.mpr hts)]
          ring
      · simp only [γ', zero_mul, AddCircle.coe_zero, add_zero]; exact hp
      · simp only [γ', one_mul, hdu, add_sub_cancel]; exact hq
    · push Not at hle
      set d' := 4 * dsLength - d
      have hd' : 0 ≤ d' ∧ d' ≤ 2 * dsLength := ⟨by linarith only [hd.2], by linarith only [hle]⟩
      let γ' : ℝ → AddCircle (4 * dsLength) := fun t ↦ u - ((t * d' : ℝ) : AddCircle (4 * dsLength))
      have h1 : γ' 1 = v := by
        simp only [γ', one_mul, d', AddCircle.coe_sub, AddCircle.coe_period, zero_sub, sub_neg_eq_add,
          hdu, add_sub_cancel]
      refine ⟨fun t ↦ dsLiftArc choice (γ' t), ⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
      · rw [(dsLiftArc_isometry choice).dist_eq, show γ' s = u - _ from rfl,
          show γ' t = u - _ from rfl, dist_sub_left]
        have hmin : dist u v = d' := by rw [hdist, min_eq_right (by linarith only [hle])]
        rw [show dist (dsLiftArc choice (γ' 0)) (dsLiftArc choice (γ' 1)) = d' by
          rw [(dsLiftArc_isometry choice).dist_eq, h1]
          simp only [γ', zero_mul, AddCircle.coe_zero, sub_zero]
          exact hmin]
        rcases le_total s t with hst | hts
        · rw [TetrahedralCycle.circle_dist_min h4l
            (mul_le_mul_of_nonneg_right hst hd'.1)
            (by nlinarith only [hs.1, ht.2, hd'.2, hd'.1]),
            show t * d' - s * d' = (t - s) * d' by ring,
            min_eq_left (by nlinarith only [hs.1, ht.2, hd'.2, hd'.1, hst]),
            abs_of_nonneg (sub_nonneg.mpr hst)]
        · rw [dist_comm, TetrahedralCycle.circle_dist_min h4l
            (mul_le_mul_of_nonneg_right hts hd'.1)
            (by nlinarith only [ht.1, hs.2, hd'.2, hd'.1]),
            show s * d' - t * d' = (s - t) * d' by ring,
            min_eq_left (by nlinarith only [ht.1, hs.2, hd'.2, hd'.1, hts]),
            abs_of_nonpos (sub_nonpos.mpr hts)]
          ring
      · simp only [γ', zero_mul, AddCircle.coe_zero, sub_zero]; exact hp
      · dsimp only; rw [h1]; exact hq
  cases p with
  | vertex k₁ =>
    cases q with
    | vertex k₂ =>
      exact lift_geod (fun _ ↦ false) (dsLiftArc_vertex _ k₁) (dsLiftArc_vertex _ k₂)
    | inside k₂ b₂ t =>
      exact lift_geod (fun _ ↦ b₂) (dsLiftArc_vertex _ k₁) (dsLiftArc_inside _ k₂ b₂ t rfl)
  | inside k₁ b₁ s =>
    cases q with
    | vertex k₂ =>
      exact lift_geod (fun _ ↦ b₁) (dsLiftArc_inside _ k₁ b₁ s rfl) (dsLiftArc_vertex _ k₂)
    | inside k₂ b₂ t =>
      by_cases hpar : k₁ = k₂ ∧ b₁ ≠ b₂
      · -- Parallel-edge case: travel along `dsTwoEdgeLoop k₁`!
        obtain ⟨rfl, hb⟩ := hpar
        have hl := dsLength_pos
        -- Parameterize both endpoints on `dsTwoEdgeLoop k₁`
        have par_geod : ∀ (x y : Ioo (0 : ℝ) dsLength),
            ∃ γ : ℝ → DoubledSquarePoint,
              IsGeodesicBetween γ (.inside k₁ false x) (.inside k₁ true y) := by
          intro x y
          by_cases hsum : x.1 + y.1 ≤ 2 * dsLength - x.1 - y.1
          · -- Go through vertex `k₁` (parameter `0` on `dsTwoEdgeLoop k₁`): from `x` to `-y`!
            let γ : ℝ → DoubledSquarePoint := fun r ↦ dsTwoEdgeLoop k₁ ((1 - r) * x.1 + r * (-y.1))
            refine ⟨γ, ⟨fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩, ?_, ?_⟩
            · have hstart : γ 0 = .inside k₁ false x := by
                simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
                rw [dsTwoEdgeLoop_of_mem x.2.1.le (by linarith only [x.2.2, hl]),
                  ite_eq_left x.2.2.le, dsSite_inside]
              have hend : γ 1 = .inside k₁ true y := by
                simp only [γ, sub_self, zero_mul, zero_add, one_mul]
                have hper := dsTwoEdgeLoop_period k₁ (-y.1)
                rw [show -y.1 + 2 * dsLength = 2 * dsLength - y.1 by ring] at hper
                rw [← hper, dsTwoEdgeLoop_of_mem (by linarith only [y.2.2, hl]) (by linarith only [y.2.1]),
                  ite_eq_right (by linarith only [y.2.2]), show 2 * dsLength - (2 * dsLength - y.1) = y.1 by ring,
                  dsSite_inside]
              rw [hstart, hend, dsDist_parallel k₁ Bool.false_ne_true, min_eq_left hsum]
              have hlen : x.1 + y.1 ≤ dsLength := by linarith only [hsum]
              have hd : ((1 - r₁) * x.1 + r₁ * (-y.1)) - ((1 - r₂) * x.1 + r₂ * (-y.1)) =
                  -(r₁ - r₂) * (x.1 + y.1) := by ring
              have habs : |((1 - r₁) * x.1 + r₁ * (-y.1)) - ((1 - r₂) * x.1 + r₂ * (-y.1))| =
                  |r₁ - r₂| * (x.1 + y.1) := by
                rw [hd, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ x.1 + y.1 by linarith only [x.2.1, y.2.1])]
              have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * x.1 + r * (-y.1) ∈ Ioo (-dsLength) dsLength := by
                intro r hr
                have h1 : 0 ≤ (1 - r) * x.1 := mul_nonneg (sub_nonneg.mpr hr.2) x.2.1.le
                have h2 : r * y.1 < dsLength := (mul_le_of_le_one_left y.2.1.le hr.2).trans_lt y.2.2
                have h3 : (1 - r) * x.1 < dsLength :=
                  (mul_le_of_le_one_left x.2.1.le (by linarith only [hr.1])).trans_lt x.2.2
                have h4 : 0 ≤ r * y.1 := mul_nonneg hr.1 y.2.1.le
                exact ⟨by linarith only [h1, h2], by linarith only [h3, h4]⟩
              rw [dsTwoEdgeLoop_dist_Ioo_neg (hmem r₁ hr₁) (hmem r₂ hr₂)
                (by
                  rw [habs]
                  have hr12 : |r₁ - r₂| ≤ 1 := abs_le.mpr ⟨by linarith only [hr₁.1, hr₂.2],
                    by linarith only [hr₁.2, hr₂.1]⟩
                  nlinarith only [hr12, hlen, x.2.1, y.2.1]),
                habs, abs_sub_comm]
            · simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
              rw [dsTwoEdgeLoop_of_mem x.2.1.le (by linarith only [x.2.2, hl]),
                ite_eq_left x.2.2.le, dsSite_inside]
            · simp only [γ, sub_self, zero_mul, zero_add, one_mul]
              have hper := dsTwoEdgeLoop_period k₁ (-y.1)
              rw [show -y.1 + 2 * dsLength = 2 * dsLength - y.1 by ring] at hper
              rw [← hper, dsTwoEdgeLoop_of_mem (by linarith only [y.2.2, hl]) (by linarith only [y.2.1]),
                ite_eq_right (by linarith only [y.2.2]), show 2 * dsLength - (2 * dsLength - y.1) = y.1 by ring,
                dsSite_inside]
          · -- Go through vertex `k₁ + 1` (parameter `dsLength` on `dsTwoEdgeLoop k₁`): from `x` to `2l - y`!
            push Not at hsum
            let γ : ℝ → DoubledSquarePoint := fun r ↦ dsTwoEdgeLoop k₁ ((1 - r) * x.1 + r * (2 * dsLength - y.1))
            refine ⟨γ, ⟨fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩, ?_, ?_⟩
            · have hstart : γ 0 = .inside k₁ false x := by
                simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
                rw [dsTwoEdgeLoop_of_mem x.2.1.le (by linarith only [x.2.2, hl]),
                  ite_eq_left x.2.2.le, dsSite_inside]
              have hend : γ 1 = .inside k₁ true y := by
                simp only [γ, sub_self, zero_mul, zero_add, one_mul]
                rw [dsTwoEdgeLoop_of_mem (by linarith only [y.2.2, hl]) (by linarith only [y.2.1]),
                  ite_eq_right (by linarith only [y.2.2]), show 2 * dsLength - (2 * dsLength - y.1) = y.1 by ring,
                  dsSite_inside]
              rw [hstart, hend, dsDist_parallel k₁ Bool.false_ne_true, min_eq_right hsum.le]
              have hlen : 2 * dsLength - x.1 - y.1 ≤ dsLength := by linarith only [hsum]
              have hd : ((1 - r₁) * x.1 + r₁ * (2 * dsLength - y.1)) -
                  ((1 - r₂) * x.1 + r₂ * (2 * dsLength - y.1)) =
                  (r₁ - r₂) * (2 * dsLength - x.1 - y.1) := by ring
              have habs : |((1 - r₁) * x.1 + r₁ * (2 * dsLength - y.1)) -
                  ((1 - r₂) * x.1 + r₂ * (2 * dsLength - y.1))| =
                  |r₁ - r₂| * (2 * dsLength - x.1 - y.1) := by
                rw [hd, abs_mul, abs_of_nonneg (show 0 ≤ 2 * dsLength - x.1 - y.1 by
                  linarith only [x.2.2, y.2.2])]
              rw [dsTwoEdgeLoop_dist_Icc
                ⟨by nlinarith only [hr₁.1, hr₁.2, x.2.1, y.2.2, hl],
                  by nlinarith only [hr₁.1, hr₁.2, x.2.2, y.2.1, hl]⟩
                ⟨by nlinarith only [hr₂.1, hr₂.2, x.2.1, y.2.2, hl],
                  by nlinarith only [hr₂.1, hr₂.2, x.2.2, y.2.1, hl]⟩
                (by
                  rw [habs]
                  have hr12 : |r₁ - r₂| ≤ 1 := abs_le.mpr ⟨by linarith only [hr₁.1, hr₂.2],
                    by linarith only [hr₁.2, hr₂.1]⟩
                  nlinarith only [hr12, hlen, x.2.2, y.2.2]),
                habs, abs_sub_comm]
            · simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
              rw [dsTwoEdgeLoop_of_mem x.2.1.le (by linarith only [x.2.2, hl]),
                ite_eq_left x.2.2.le, dsSite_inside]
            · simp only [γ, sub_self, zero_mul, zero_add, one_mul]
              rw [dsTwoEdgeLoop_of_mem (by linarith only [y.2.2, hl]) (by linarith only [y.2.1]),
                ite_eq_right (by linarith only [y.2.2]), show 2 * dsLength - (2 * dsLength - y.1) = y.1 by ring,
                dsSite_inside]
        cases b₁ <;> cases b₂
        · exact (hb rfl).elim
        · exact par_geod s t
        · obtain ⟨γ, hγ⟩ := par_geod t s
          exact ⟨fun r ↦ γ (1 - r), hγ.reverse⟩
        · exact (hb rfl).elim
      · -- Non-parallel edges: either `k₁ ≠ k₂` or `b₁ = b₂`
        let choice : Fin 4 → Bool := fun k ↦ if k = k₁ then b₁ else b₂
        have hc1 : choice k₁ = b₁ := by simp [choice]
        have hc2 : choice k₂ = b₂ := by
          by_cases hk : k₂ = k₁
          · subst hk
            have hb : b₁ = b₂ := by tauto
            simp [choice, hb]
          · simp [choice, hk]
        exact lift_geod choice (dsLiftArc_inside choice k₁ b₁ s hc1)
          (dsLiftArc_inside choice k₂ b₂ t hc2)

/-- The finite metric link structure on `DoubledSquarePoint` (4 vertices, 8 edges of length `3π/8`). -/
noncomputable def doubledSquareLink : FiniteMetricLink DoubledSquarePoint where
  Edge := Fin 4 × Bool
  finite := inferInstance
  edge e :=
    { length := dsLength
      positive := dsLength_pos
      arc := dsSite e.1 e.2
      arclength := fun _ hs _ ht ↦ dsSite_arclength e.1 e.2 hs ht }
  vertices := Set.range DoubledSquarePoint.vertex
  vertices_finite := Set.finite_range _
  ends e := ⟨⟨e.1, (dsSite_zero e.1 e.2).symm⟩, ⟨dsNext e.1, (dsSite_end e.1 e.2).symm⟩⟩
  cover z := by
    cases z with
    | vertex k => exact Or.inl ⟨k, rfl⟩
    | inside k b t => exact Or.inr ⟨(k, b), ⟨t.1, t.2, dsSite_inside k b t⟩⟩
  no_vertex e := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨t, ht, heq⟩
    simp [dsSite, ht.1.not_ge, ht.2.not_ge] at heq
  disjoint e₁ e₂ hne := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    simp only [dsSite, ht₁.1.not_ge, ht₁.2.not_ge, ht₂.1.not_ge, ht₂.2.not_ge, dite_false,
      DoubledSquarePoint.inside.injEq] at heq
    exact hne (Prod.ext heq.1.symm heq.2.1.symm)
  geodesic := doubledSquare_geodesicSpace

end CurvatureSign.GraphCone
