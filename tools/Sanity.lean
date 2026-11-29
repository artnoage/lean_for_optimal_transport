/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-!
# Sanity checks for the whole development

Run from the repository root:

    lake env lean tools/Sanity.lean >| logs/hk_sanity.txt 2>&1
    python3 tools/check_sanity.py logs/hk_sanity.txt

**Part A** (no error expected).  The hypotheses and interface structures are satisfiable, so
the theorems relative to them are not vacuous for a contradictory reason:

* the hypotheses of `EVIPaper.Sec2.prelim_eq_MSerror` (\cite[Thm. 5.9]{MuS20}): the zero
  functional on `ℝ`, the identity flow, the constant scheme;
* the interface structure `Exhaustion` of Section 6;
* hypothesis (SL) and the interface structure `SubExhaustion` of Section 8.

**Part B** (exactly seven errors expected, one for each declaration after the line
`PART B`).  Seven false statements, each "proved" by a theorem of the development whose
statement is weaker; each must be rejected.

This file replaces the former `MS59Sanity.lean`, `Sec67Sanity.lean`, `Sec8Sanity.lean` (kept in
`logs/hk_backup/tools/`); their contents are unchanged, each in a section with its own `open`.
-/

/-! ## PART A: satisfiability (no error expected) -/

section MS59
open EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 Set Filter Topology

/-- The zero functional on `ℝ`. -/
noncomputable def phiZero : ℝ → EReal := fun _ => 0

theorem phiZero_sol (x : ℝ) : IsEVISolution phiZero 0 (fun _ : ℝ => x) := by
  refine ⟨fun _ _ => by simp [dom, phiZero], continuousOn_const, fun _ _ _ _ => ?_, ?_, Subset.rfl⟩
  · simp [phiZero]
  · intro w _ s t _ hst
    unfold EVIInequality
    simp [phiZero]

theorem phiZero_hyps :
    NeverBot phiZero ∧ LowerSemicontinuous phiZero ∧ WeaklyGeodesicallyConvex phiZero 0 ∧
      IsEVIFlow phiZero 0 univ (fun _ x => x) ∧
      IsMMScheme phiZero (1 / 2) (fun _ : ℕ => (0 : ℝ)) := by
  refine ⟨fun x => by simp [phiZero], lowerSemicontinuous_const, ?_, ?_, ?_⟩
  · intro x _ y _
    refine ⟨seg x y, ⟨isGeodesic_seg x y, seg_zero x y, seg_one x y⟩, ?_⟩
    intro s _ t _ _ _ θ _
    simp [phiZero]
  · exact ⟨fun _ _ _ hx => hx, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ => continuousOn_id, fun x _ => phiZero_sol x, fun _ _ => tendsto_const_nhds⟩
  · refine ⟨by simp [dom, phiZero], fun n W => ?_⟩
    show (0 : EReal) + ((dist (0 : ℝ) 0 ^ 2 / (2 * (1 / 2)) : ℝ) : EReal)
      ≤ 0 + ((dist (0 : ℝ) W ^ 2 / (2 * (1 / 2)) : ℝ) : EReal)
    rw [zero_add, zero_add, EReal.coe_le_coe_iff, dist_self]
    have h : (0 : ℝ) ≤ dist (0 : ℝ) W ^ 2 / (2 * (1 / 2)) := by positivity
    simpa using h

/-- The theorem applies to this data. -/
example (u₀ t : ℝ) (ht : 0 ≤ t) :
    dist u₀ (piecewiseConstant (1 / 2) (fun _ : ℕ => (0 : ℝ)) t)
      ≤ Real.exp (-0 * t) * dist u₀ 0
        + 10 * (1 / 2 * ((⌈t / (1 / 2)⌉₊ : ℝ) * (1 / 2))) ^ (1 / 4 : ℝ)
          * Real.exp (-6 * 0 * ((⌈t / (1 / 2)⌉₊ : ℝ) * (1 / 2)))
          * Real.sqrt ((phiZero 0).toReal - (moreauYosida phiZero
              (∫ r in (0 : ℝ)..3 * Real.sqrt (1 / 2 * ((⌈t / (1 / 2)⌉₊ : ℝ) * (1 / 2))),
                Real.exp (0 * r)) 0).toReal) :=
  prelim_eq_MSerror phiZero_hyps.1 phiZero_hyps.2.1 le_rfl phiZero_hyps.2.2.1
    phiZero_hyps.2.2.2.1 (subset_univ _) (by norm_num) (by norm_num) phiZero_hyps.2.2.2.2
    (mem_univ u₀) ht

end MS59

section Sec67
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6 Set Filter Topology

noncomputable example : Exhaustion (X := ℝ) (fun _ => (0 : EReal)) 0 where
  XR := fun _ => univ
  S := fun _ _ x => x
  P := fun _ x => x
  tail := fun _ _ => 0
  Rmin := 0
  δ := 0
  K := 0
  K_nonneg := le_rfl
  neverBot := fun x => by simp
  closed := fun _ => isClosed_univ
  mono := fun _ _ _ => subset_rfl
  flow := fun R _ => by
    refine ⟨fun t _ x hx => hx, fun x _ => rfl, fun s t _ _ x _ => rfl,
      fun t _ => continuousOn_id, ?_, ?_⟩
    · intro x _
      refine ⟨fun t _ => ?_, continuousOn_const, fun s t _ _ => ?_, fun w _ s t _ _ => ?_,
        Subset.rfl⟩
      · rw [dom_restrictTo]
        exact ⟨mem_univ _, by simp [dom]⟩
      · simp
      · unfold EVIInequality
        simp [restrictTo]
    · intro x _
      exact tendsto_const_nhds
  P_mem := fun _ _ _ => mem_univ _
  tail_nonneg := fun _ _ => le_rfl
  tail_tendsto := fun _ => tendsto_const_nhds
  trunc_dist := fun _ _ _ => by simp
  trunc_energy := fun _ _ _ _ => by simp
  tight := fun R₀ _ x _ T _ => ⟨0, 0, max R₀ 1, le_rfl, le_rfl, le_max_left _ _,
    le_max_right _ _, fun R _ _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩

end Sec67

section Sec8
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6 EVIPaper.Sec8 Set Filter Topology

theorem sl_zero : SL (X := ℝ) (fun _ => (0 : EReal)) (fun _ => 0) id := by
  refine ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, monotone_id, fun _ => le_rfl,
    fun c γ _ h0 _ s _ => h0, fun c γ _ _ _ s _ t _ _ _ θ _ => ?_⟩
  simp

noncomputable example : SubExhaustion (X := ℝ) (fun _ => (0 : EReal)) (fun _ => 0) where
  XR := fun _ => univ
  S := fun _ _ x => x
  P := fun _ x => x
  tail := fun _ _ => 0
  core := univ
  Rmin := 0
  δ := 0
  Kt := 0
  Kt_nonneg := le_rfl
  nonneg := fun _ => le_rfl
  closed := fun _ => isClosed_univ
  mono := fun _ _ _ => subset_rfl
  flow := fun R _ x _ => by
    refine ⟨rfl, continuousOn_const, ?_, fun _ _ => le_rfl, fun c _ v _ s t _ _ => ?_⟩
    · simp [dom, restrictTo]
    · unfold EVIInequality
      simp [restrictTo]
  P_mem := fun _ _ _ => mem_univ _
  tail_nonneg := fun _ _ => le_rfl
  tail_tendsto := fun _ => tendsto_const_nhds
  trunc_dist := fun _ _ _ => by simp
  trunc_energy := fun _ _ _ _ _ => by simp
  core_dom := fun x _ => by simp [dom]
  core_supp := fun _ _ => ⟨0, le_rfl, mem_univ _⟩
  tight := fun R₀ _ x _ T _ => ⟨0, max R₀ 1, le_rfl, le_max_left _ _, le_max_right _ _,
    fun R _ _ _ _ _ => by simp⟩
  core_recovery := fun x _ => ⟨fun _ => x, fun _ => mem_univ _, tendsto_const_nhds,
    tendsto_const_nhds⟩

end Sec8

/-! ## PART B: false statements (seven errors expected, nowhere else) -/

section MS59
open EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 Set Filter Topology

-- a false statement: must be rejected (the estimate without the envelope term)
theorem bogus_no_envelope {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) {D : Set X} {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {U : ℕ → X} (hU : IsMMScheme φ τ U) {u₀ : X} (hu₀ : u₀ ∈ D)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (S t u₀) (piecewiseConstant τ U t) ≤ Real.exp (-lam * t) * dist u₀ (U 0) :=
  prelim_eq_MSerror hbot hlsc hlam hw hS hD hτ hsmall hU hu₀ ht

end MS59

section Sec67
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6 Set Filter Topology

-- false statements: must be rejected
example (E : Exhaustion (X := ℝ) (fun _ => (0 : EReal)) 0) : E.K < 0 := by
  have := E.K_nonneg
  linarith
theorem bogus_young {x η ν N : ℝ} (hν : ν * N = 1) (hN : 0 < N) :
    (x + η) ^ 2 ≤ (1 + ν) * x ^ 2 + N * η ^ 2 := young_shift hν hN
theorem bogus_G {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    1 / 2 * Real.arccos y ^ 2 - 1 / 2 * Real.arccos x ^ 2 ≤ -2 * (y - x) :=
  EVIPaper.Sec7.shk_eq_G hx hxy hy

end Sec67

section Sec8
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6 EVIPaper.Sec8 Set Filter Topology

-- FALSE STATEMENTS: must be rejected (errors expected from here on)
example : SL (X := ℝ) (fun _ => (0 : EReal)) (fun _ => 1) id := sl_zero
theorem bogus_cut {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    (1 - a) ^ (-p) ≤ 1 + (2 ^ p - 1) * a := cut_factor_le hp ha0 ha
-- codex: at a = 1/4, ε = 1/16, I = 7/8 the hypothesis holds and a = 4ε.
theorem bogus_caseA {a ε I : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hI : 7 / 8 ≤ I)
    (h : a * I < 2 * √(a * ε)) : a < 4 * ε := sub_resolvent_caseA ha hε hI h

end Sec8
