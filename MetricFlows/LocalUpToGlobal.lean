module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   Bounded-interval EVI contraction, energy monotonicity, observer shortening, and global EVI
   flow generation from short-time solutions.
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import MetricFlows.LocalLimit

/-!
# From bounded-interval EVI solutions to global EVI flows

General tools for `IsEVISolutionUpTo`, independent of any comparison or discretization scheme:

* `WeakEVISolUpTo`, `WeakEVISolUpTo.toIsEVISolutionUpTo` — a continuous curve on `[0, T]` with
  values in `dom φ`, integrable energy, and the integrated `EVI_λ` inequality on `(0, T]` satisfies
  `λ`-contraction and energy monotonicity on `[0, T]`, hence is an `IsEVISolutionUpTo`.
* `isEVISolutionUpTo_contraction`, `isEVISolutionUpTo_unique_of_same` — finite-horizon
  `λ`-contraction and direct uniqueness for two `IsEVISolutionUpTo φ lam T` solutions.
* `eviInequality_of_restrictTop_upTo`, `isEVISolutionUpTo_of_restrictTop_interior` — observer
  shortening on a bounded interval `[0, T]` while a solution of `restrictTop φ K` stays in
  `interior K`.
* `evi_flow_of_local_upTo` — global `EVI_λ` flow generation on `closure (dom φ)` from short-time
  `IsEVISolutionUpTo` existence at every point of `dom φ`.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology MeasureTheory
open scoped Interval
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X]

/-! ### Finite-horizon contraction, uniqueness, and energy monotonicity -/

/-- A continuous curve on `[0, T]` with values in `dom φ`, integrable energy on `[0, T]`, and
the integrated `EVI_λ` inequality on `(0, T]` (without assuming energy monotonicity upfront). -/
structure WeakEVISolUpTo (φ : X → EReal) (lam T : ℝ) (u : ℝ → X) : Prop where
  mem_dom : ∀ t ∈ Icc 0 T, u t ∈ dom φ
  continuousOn : ContinuousOn u (Icc 0 T)
  intervalIntegrable : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t
  evi : ∀ w ∈ dom φ, ∀ s t : ℝ, 0 < s → s < t → t ≤ T → EVIInequality φ lam u w s t

namespace WeakEVISolUpTo

variable {φ : X → EReal} {lam T : ℝ} {u v : ℝ → X}

private theorem evi_ge_zero (hu : WeakEVISolUpTo φ lam T u) {w : X} (hw : w ∈ dom φ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) : EVIInequality φ lam u w s t := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact eviInequality_of_tendsto hst (hu.continuousOn.mono (Icc_subset_Icc le_rfl ht))
      (hu.intervalIntegrable 0 t le_rfl hst.le ht)
      (fun s' t' hs' hst' ht' => hu.evi w hw s' t' hs' hst' (ht'.le.trans ht))
  · exact hu.evi w hw s t hpos hst ht

private theorem shift (hu : WeakEVISolUpTo φ lam T u) {a : ℝ} (ha : 0 ≤ a) :
    WeakEVISolUpTo φ lam (T - a) (fun t => u (t + a)) where
  mem_dom := fun t ht => hu.mem_dom (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  continuousOn := hu.continuousOn.comp (by fun_prop) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  intervalIntegrable := fun s t hs hst ht => by
    have h1 := (hu.intervalIntegrable (s + a) (t + a) (by linarith) (by linarith)
      (by linarith)).comp_add_right a
    simpa using h1
  evi := fun w hw s t hs hst ht =>
    eviInequality_shift (hu.evi w hw (s + a) (t + a) (by linarith) (by linarith) (by linarith))

private theorem pair_step (hu : WeakEVISolUpTo φ lam T u) (hv : WeakEVISolUpTo φ lam T v)
    {r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (hrh : r + h ≤ T) :
    1 / 2 * dist (u (r + h)) (v (r + h)) ^ 2 - 1 / 2 * dist (u r) (v r) ^ 2
        + (∫ ρ in r..r + h, (φ (u ρ)).toReal) + (∫ ρ in r..r + h, (φ (v ρ)).toReal)
        + lam / 2 * ∫ ρ in r..r + h, (dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2)
      ≤ h * (φ (v r)).toReal + h * (φ (u (r + h))).toReal := by
  have hlt : r < r + h := by linarith
  have e1 := hu.evi_ge_zero (hv.mem_dom r ⟨hr, by linarith⟩) hr hlt rrh_le
  have e2 := hv.evi_ge_zero (hu.mem_dom (r + h) ⟨by linarith, rrh_le⟩) hr hlt rrh_le
  unfold EVIInequality at e1 e2
  have hsub : uIcc r (r + h) ⊆ Icc 0 T := by
    rw [uIcc_of_le hlt.le]; exact Icc_subset_Icc hr rrh_le
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (v r) ^ 2) (uIcc r (r + h)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have c2 : ContinuousOn (fun ρ : ℝ => dist (u (r + h)) (v ρ) ^ 2) (uIcc r (r + h)) :=
    (continuousOn_dist continuousOn_const (hv.continuousOn.mono hsub)).pow 2
  have e3 : (fun ρ : ℝ => dist (v ρ) (u (r + h)) ^ 2) =
      fun ρ : ℝ => dist (u (r + h)) (v ρ) ^ 2 := funext fun ρ => by rw [dist_comm]
  have c2' : ContinuousOn (fun ρ : ℝ => dist (v ρ) (u (r + h)) ^ 2) (uIcc r (r + h)) := by
    rw [e3]; exact c2
  have i1 := hu.intervalIntegrable r (r + h) hr hlt.le rrh_le
  have i2 := hv.intervalIntegrable r (r + h) hr hlt.le rrh_le
  have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) (v r) ^ 2) volume r (r + h) :=
    c1.intervalIntegrable.const_mul _
  have j2 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (v ρ) (u (r + h)) ^ 2) volume r
      (r + h) := c2'.intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_add i1 j1, intervalIntegral.integral_const_mul] at e1
  rw [intervalIntegral.integral_add i2 j2, intervalIntegral.integral_const_mul, e3] at e2
  rw [intervalIntegral.integral_add c1.intervalIntegrable c2.intervalIntegrable]
  have e4 : dist (v r) (u (r + h)) = dist (u (r + h)) (v r) := dist_comm _ _
  have e5 : dist (v (r + h)) (u (r + h)) = dist (u (r + h)) (v (r + h)) := dist_comm _ _
  have e0 : r + h - r = h := by ring
  rw [e4, e5, e0] at e2
  rw [e0] at e1
  linarith
  where rrh_le : r + h ≤ T := hrh

private theorem pair_integral_le (hu : WeakEVISolUpTo φ lam T u) (hv : WeakEVISolUpTo φ lam T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (htT : t < T) :
    1 / 2 * dist (u t) (v t) ^ 2 - 1 / 2 * dist (u s) (v s) ^ 2
      + 2 * lam * ∫ r in s..t, 1 / 2 * dist (u r) (v r) ^ 2 ≤ 0 := by
  have hsT : s ≤ T := by linarith
  have hst' : s ≤ t := hst.le
  have hKsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs le_rfl
  have hcu : ContinuousOn u (Icc s T) := hu.continuousOn.mono hKsub
  have hcv : ContinuousOn v (Icc s T) := hv.continuousOn.mono hKsub
  set G : ℝ → ℝ := fun r => 1 / 2 * dist (u r) (v r) ^ 2 with hGdef
  set Fu : ℝ → ℝ := fun x => ∫ ρ in s..x, (φ (u ρ)).toReal with hFu
  set Fv : ℝ → ℝ := fun x => ∫ ρ in s..x, (φ (v ρ)).toReal with hFv
  have hG : ContinuousOn G (Icc s T) :=
    continuousOn_const.mul ((continuousOn_dist hcu hcv).pow 2)
  have hprim : ∀ w : ℝ → X, WeakEVISolUpTo φ lam T w →
      ContinuousOn (fun x => ∫ ρ in s..x, (φ (w ρ)).toReal) (Icc s T) := by
    intro w hw
    have hi := hw.intervalIntegrable s T hs hsT le_rfl
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun ρ => (φ (w ρ)).toReal) (a := s) (b := T) (by
        rw [uIcc_of_le hsT]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsT).1 hi)
    rwa [uIcc_of_le hsT] at h1
  have hFuc : ContinuousOn Fu (Icc s T) := hprim u hu
  have hFvc : ContinuousOn Fv (Icc s T) := hprim v hv
  have hFus : Fu s = 0 := intervalIntegral.integral_same
  have hFvs : Fv s = 0 := intervalIntegral.integral_same
  have hincr : ∀ w : ℝ → X, WeakEVISolUpTo φ lam T w → ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ T →
      (∫ ρ in s..b, (φ (w ρ)).toReal) - (∫ ρ in s..a, (φ (w ρ)).toReal)
        = ∫ ρ in a..b, (φ (w ρ)).toReal := fun w hw a b ha hab hb =>
    intervalIntegral.integral_interval_sub_left
      (hw.intervalIntegrable s b hs (ha.trans hab) hb)
      (hw.intervalIntegrable s a hs ha (hab.trans hb))
  have hFuincr : ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ T →
      Fu b - Fu a = ∫ ρ in a..b, (φ (u ρ)).toReal := hincr u hu
  have hFvincr : ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ T →
      Fv b - Fv a = ∫ ρ in a..b, (φ (v ρ)).toReal := hincr v hv
  set K1 : ℝ → ℝ := fun r => G r + Fu r + Fv r with hK1
  have hK1c : ContinuousOn K1 (Icc s T) := (hG.add hFuc).add hFvc
  have hΨ : ContinuousOn (fun p : ℝ × ℝ => dist (u p.1) (v p.2) ^ 2) (Icc s T ×ˢ Icc s T) :=
    (continuousOn_dist (hcu.comp continuousOn_fst fun p hp => hp.1)
      (hcv.comp continuousOn_snd fun p hp => hp.2)).pow 2
  have hΨu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΨ
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hpos : 0 < 4 + |lam| * (t - s) := by
    have : 0 ≤ |lam| * (t - s) := mul_nonneg (abs_nonneg _) (by linarith)
    linarith
  set ε : ℝ := η / (4 + |lam| * (t - s)) with hεdef
  have hε : 0 < ε := div_pos hη hpos
  have hεη : ε * (4 + |lam| * (t - s)) = η := div_mul_cancel₀ η hpos.ne'
  obtain ⟨δ1, hδ1, H1⟩ := Metric.uniformContinuousOn_iff.1 hΨu ε hε
  obtain ⟨δ2, hδ2, H2⟩ := exists_delta_average hK1c hε
  obtain ⟨δ3, hδ3, H3⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFuc) ε hε
  set m : ℝ := min (T - t) (min δ1 (min δ2 δ3)) with hm
  have hm0 : 0 < m := lt_min (by linarith) (lt_min hδ1 (lt_min hδ2 hδ3))
  set h : ℝ := m / 2 with hhdef
  have hh : 0 < h := by positivity
  have hht : h ≤ T - t := by
    have : m ≤ T - t := min_le_left _ _; linarith
  have hhδ1 : h < δ1 := by
    have : m ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hhδ2 : h < δ2 := by
    have : m ≤ δ2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hhδ3 : h < δ3 := by
    have : m ≤ δ3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have htTh : t + h ≤ T := by linarith
  have hpt : ∀ r ∈ Icc s t, K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h
      ≤ h * ((φ (v r)).toReal + (φ (u (r + h))).toReal) := by
    intro r hr
    have hr0 : 0 ≤ r := hs.trans hr.1
    have hrh : r ≤ r + h := by linarith
    have hrT : r + h ≤ T := by linarith [hr.2]
    have hrK : r ∈ Icc s T := ⟨hr.1, by linarith⟩
    have hrhK : r + h ∈ Icc s T := ⟨by linarith [hr.1], hrT⟩
    have step := hu.pair_step hv hr0 hh hrT
    set I : ℝ := ∫ ρ in r..r + h, (dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2) with hIdef
    have hI : |I - h * (2 * dist (u r) (v r) ^ 2)| ≤ 2 * ε * h := by
      have hsubK : uIcc r (r + h) ⊆ Icc s T := by
        rw [uIcc_of_le hrh]; exact Icc_subset_Icc hr.1 hrT
      have c1 : ContinuousOn
          (fun ρ : ℝ => dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2) (uIcc r (r + h)) :=
        ((continuousOn_dist (hcu.mono hsubK) continuousOn_const).pow 2).add
          ((continuousOn_dist continuousOn_const (hcv.mono hsubK)).pow 2)
      have e : I - h * (2 * dist (u r) (v r) ^ 2)
          = ∫ ρ in r..r + h, ((dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2)
              - 2 * dist (u r) (v r) ^ 2) := by
        rw [intervalIntegral.integral_sub c1.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, hIdef]
        ring
      rw [e]
      have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := r + h)
        (C := 2 * ε)
        (f := fun ρ => (dist (u ρ) (v r) ^ 2 + dist (u (r + h)) (v ρ) ^ 2)
              - 2 * dist (u r) (v r) ^ 2) (by
          intro ρ hρ
          rw [uIoc_of_le hrh] at hρ
          have hρK : ρ ∈ Icc s T := hsubK (by rw [uIcc_of_le hrh]; exact ⟨hρ.1.le, hρ.2⟩)
          have a1 := H1 (ρ, r) ⟨hρK, hrK⟩ (r, r) ⟨hrK, hrK⟩ (by
            rw [Prod.dist_eq]; dsimp only
            rw [max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
            constructor <;> constructor <;> linarith [hρ.1, hρ.2])
          have a2 := H1 (r + h, ρ) ⟨hrhK, hρK⟩ (r, r) ⟨hrK, hrK⟩ (by
            rw [Prod.dist_eq]; dsimp only
            rw [max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
            constructor <;> constructor <;> linarith [hρ.1, hρ.2])
          rw [Real.dist_eq] at a1 a2; dsimp only at a1 a2
          have b1 := abs_lt.1 a1; have b2 := abs_lt.1 a2
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [b1.1, b1.2, b2.1, b2.2])
      rw [Real.norm_eq_abs] at key
      calc _ ≤ 2 * ε * |r + h - r| := key
        _ = 2 * ε * h := by rw [add_sub_cancel_left, abs_of_pos hh]
    have hlam : 2 * lam * h * G r - |lam| * ε * h ≤ lam / 2 * I := by
      have h1 : |lam / 2 * (I - h * (2 * dist (u r) (v r) ^ 2))| ≤ |lam| / 2 * (2 * ε * h) := by
        rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
      have h2 := neg_abs_le (lam / 2 * (I - h * (2 * dist (u r) (v r) ^ 2)))
      dsimp only [G]
      linarith
    have a := hFuincr r (r + h) hr.1 hrh hrT
    have b := hFvincr r (r + h) hr.1 hrh hrT
    dsimp only [K1, G] at hlam ⊢
    linarith
  have hshiftc : ∀ {K : ℝ → ℝ}, ContinuousOn K (Icc s T) →
      ContinuousOn (fun r => K (r + h)) (Icc s t) := fun hK =>
    hK.comp (by fun_prop : Continuous fun r : ℝ => r + h).continuousOn
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hsubst : Icc s t ⊆ Icc s T := Icc_subset_Icc le_rfl htT.le
  have ia : IntervalIntegrable (fun r => K1 (r + h)) volume s t :=
    (hshiftc hK1c).intervalIntegrable_of_Icc hst'
  have ib : IntervalIntegrable (fun r => K1 r) volume s t :=
    (hK1c.mono hsubst).intervalIntegrable_of_Icc hst'
  have iG : IntervalIntegrable (fun r => G r) volume s t :=
    (hG.mono hsubst).intervalIntegrable_of_Icc hst'
  have ifv : IntervalIntegrable (fun r => (φ (v r)).toReal) volume s t :=
    hv.intervalIntegrable s t hs hst' htT.le
  have ifu : IntervalIntegrable (fun r => (φ (u (r + h))).toReal) volume s t := by
    have h1 := (hu.intervalIntegrable (s + h) (t + h) (by linarith) (by linarith)
      htTh).comp_add_right h
    simpa using h1
  have iab : IntervalIntegrable (fun r => K1 (r + h) - K1 r) volume s t := ia.sub ib
  have iG' : IntervalIntegrable (fun r => 2 * lam * h * G r) volume s t := iG.const_mul _
  have iabG : IntervalIntegrable (fun r => K1 (r + h) - K1 r + 2 * lam * h * G r) volume s t :=
    iab.add iG'
  have iL : IntervalIntegrable
      (fun r => K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h) volume s t :=
    iabG.sub intervalIntegrable_const
  have iR := (ifv.add ifu).const_mul h
  have hint := intervalIntegral.integral_mono_on hst' iL iR hpt
  have eL : ∫ r in s..t, (K1 (r + h) - K1 r + 2 * lam * h * G r - |lam| * ε * h)
      = ((∫ r in s..t, K1 (r + h)) - ∫ r in s..t, K1 r) + 2 * lam * h * (∫ r in s..t, G r)
        - |lam| * ε * h * (t - s) := by
    rw [intervalIntegral.integral_sub iabG intervalIntegrable_const,
      intervalIntegral.integral_add iab iG', intervalIntegral.integral_sub ia ib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have eR : ∫ r in s..t, h * ((φ (v r)).toReal + (φ (u (r + h))).toReal)
      = h * (Fv t + (Fu (t + h) - Fu (s + h))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ifv ifu]
    have e1 : ∫ r in s..t, (φ (u (r + h))).toReal = ∫ r in s + h..t + h, (φ (u r)).toReal :=
      intervalIntegral.integral_comp_add_right (fun r => (φ (u r)).toReal) h
    have e2 := hFuincr (s + h) (t + h) (by linarith) (by linarith) htTh
    have e3 := hFvincr s t le_rfl hst' htT.le
    rw [hFvs] at e3
    rw [e1, e2, ← e3]
    ring
  have eS := integral_shift_sub (K := K1) hst' hh.le
    ((hK1c.mono (Icc_subset_Icc le_rfl htTh)).intervalIntegrable_of_Icc (by linarith))
  have A1 := abs_le.1 (H2 t ⟨hst', htT.le⟩ h hh hhδ2 htTh)
  have A2 := abs_le.1 (H2 s ⟨le_rfl, hsT⟩ h hh hhδ2 (by linarith))
  have B1 := H3 (t + h) ⟨by linarith, htTh⟩ t ⟨hst', htT.le⟩ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]; exact hhδ3)
  have B2 := H3 (s + h) ⟨by linarith, by linarith⟩ s ⟨le_rfl, hsT⟩ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]; exact hhδ3)
  rw [Real.dist_eq] at B1 B2
  have b1 := abs_lt.1 B1; have b2 := abs_lt.1 B2
  rw [hFus] at b2
  rw [eL, eR, eS] at hint
  have hb : h * (Fv t + (Fu (t + h) - Fu (s + h))) ≤ h * (Fv t + (Fu t + 2 * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith [b1.2, b2.1]) hh.le
  have main : h * (G t - G s + 2 * lam * ∫ r in s..t, G r)
      ≤ h * (ε * (4 + |lam| * (t - s))) := by
    dsimp only [K1] at A1 A2
    rw [hFus, hFvs] at A2
    linarith [A1.1, A2.2]
  have fin := le_of_mul_le_mul_left main hh
  rw [hεη] at fin
  dsimp only [G] at fin
  linarith

private theorem contraction_lt (hu : WeakEVISolUpTo φ lam T u) (hv : WeakEVISolUpTo φ lam T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t < T) :
    dist (u t) (v t) ≤ Real.exp (-lam * (t - s)) * dist (u s) (v s) := by
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT.le
  have hG : ContinuousOn (fun r : ℝ => 1 / 2 * dist (u r) (v r) ^ 2) (Icc s t) :=
    continuousOn_const.mul
      ((continuousOn_dist (hu.continuousOn.mono hsub) (hv.continuousOn.mono hsub)).pow 2)
  have key := le_exp_mul_of_integral_le (G := fun r : ℝ => 1 / 2 * dist (u r) (v r) ^ 2)
    (c := 2 * lam) hst hG
    (fun a b ha hab hb => hu.pair_integral_le hv (hs.trans ha) hab (lt_of_le_of_lt hb htT))
  have e : Real.exp (-(2 * lam) * (t - s)) = Real.exp (-lam * (t - s)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [e] at key
  have h2 : dist (u t) (v t) ^ 2 ≤ (Real.exp (-lam * (t - s)) * dist (u s) (v s)) ^ 2 := by
    rw [mul_pow]; linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.exp_pos _).le dist_nonneg)
    two_ne_zero).1 h2

private theorem contraction (hu : WeakEVISolUpTo φ lam T u) (hv : WeakEVISolUpTo φ lam T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    dist (u t) (v t) ≤ Real.exp (-lam * (t - s)) * dist (u s) (v s) := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · rcases eq_or_lt_of_le hst with rfl | hst'
    · simp
    · have hlu : Tendsto u (𝓝[<] t) (𝓝 (u t)) := by
        have h1 : ContinuousWithinAt u (Icc 0 t) t := hu.continuousOn t ⟨hs.trans hst, le_rfl⟩
        exact (h1.mono Ioo_subset_Icc_self).tendsto.mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsLT (hs.trans_lt hst')))
      have hlv : Tendsto v (𝓝[<] t) (𝓝 (v t)) := by
        have h1 : ContinuousWithinAt v (Icc 0 t) t := hv.continuousOn t ⟨hs.trans hst, le_rfl⟩
        exact (h1.mono Ioo_subset_Icc_self).tendsto.mono_left
          (nhdsWithin_le_iff.2 (Ioo_mem_nhdsLT (hs.trans_lt hst')))
      have hR : Tendsto (fun r => Real.exp (-lam * (r - s)) * dist (u s) (v s)) (𝓝[<] t)
          (𝓝 (Real.exp (-lam * (t - s)) * dist (u s) (v s))) :=
        ((Continuous.tendsto (by fun_prop : Continuous fun r : ℝ =>
          Real.exp (-lam * (r - s)) * dist (u s) (v s)) t)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto (hlu.dist hlv) hR ?_
      filter_upwards [Ioo_mem_nhdsLT hst'] with r hr
      exact hu.contraction_lt hv hs hr.1.le hr.2
  · exact hu.contraction_lt hv hs hst hlt

private theorem integral_energy_le (hu : WeakEVISolUpTo φ lam T u) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hsh : s + h ≤ T) :
    (∫ r in s..s + h, (φ (u r)).toReal)
      ≤ h * (φ (u s)).toReal - 1 / 2 * dist (u (s + h)) (u s) ^ 2
        - lam / 2 * ∫ r in s..s + h, dist (u r) (u s) ^ 2 := by
  have hlt : s < s + h := by linarith
  have e1 := hu.evi_ge_zero (hu.mem_dom s ⟨hs, by linarith⟩) hs hlt hsh
  unfold EVIInequality at e1
  have hsub : uIcc s (s + h) ⊆ Icc 0 T := by rw [uIcc_of_le hlt.le]; exact Icc_subset_Icc hs hsh
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u s) ^ 2) (uIcc s (s + h)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) (u s) ^ 2) volume s (s + h) :=
    c1.intervalIntegrable.const_mul (lam / 2)
  rw [intervalIntegral.integral_add (hu.intervalIntegrable s (s + h) hs hlt.le hsh) j1,
    intervalIntegral.integral_const_mul, dist_self] at e1
  have e0 : s + h - s = h := by ring
  rw [e0] at e1
  linarith

private theorem exists_delta_right (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : WeakEVISolUpTo φ lam T u) {s : ℝ} (hs0 : 0 < s) (hsT : s < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ s + δ ≤ T ∧ ∀ h : ℝ, 0 < h → h < δ →
      h * ((φ (u s)).toReal - ε) ≤ (∫ r in s..s + h, (φ (u r)).toReal) ∧
      (∫ r in s..s + h, (φ (u r)).toReal) ≤ h * ((φ (u s)).toReal + ε) ∧
      dist (u (s + h)) (u s) ^ 2 ≤ 3 * ε * h := by
  have hcont : ContinuousAt u s := hu.continuousOn.continuousAt (Icc_mem_nhds hs0 hsT)
  have h1 : (((φ (u s)).toReal - ε : ℝ) : EReal) < φ (u s) := by
    conv_rhs => rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom s ⟨hs0.le, hsT.le⟩)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hev : ∀ᶠ r in 𝓝 s, (φ (u s)).toReal - ε < (φ (u r)).toReal := by
    filter_upwards [hcont.tendsto.eventually (hlsc (u s) _ h1), Icc_mem_nhds hs0 hsT] with r hr hrI
    rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom r hrI)] at hr
    exact EReal.coe_lt_coe_iff.1 hr
  obtain ⟨δ1, hδ1, H1⟩ := Metric.eventually_nhds_iff.1 hev
  have hpos : 0 < |lam| + 1 := by linarith [abs_nonneg lam]
  set ε' : ℝ := ε / (|lam| + 1) with hε'def
  have hε' : 0 < ε' := div_pos hε hpos
  have hlamε : |lam| * ε' ≤ ε := by
    rw [hε'def, mul_div_assoc', div_le_iff₀ hpos]; nlinarith [abs_nonneg lam]
  have hd : Tendsto (fun r => dist (u r) (u s) ^ 2) (𝓝 s) (𝓝 0) := by
    have h2 := (hcont.tendsto.dist (tendsto_const_nhds (x := u s))).pow 2
    rw [dist_self] at h2; simpa using h2
  obtain ⟨δ2, hδ2, H2⟩ := Metric.eventually_nhds_iff.1 (hd.eventually (gt_mem_nhds hε'))
  set δ := min (T - s) (min δ1 δ2)
  refine ⟨δ, lt_min (by linarith) (lt_min hδ1 hδ2), by linarith [min_le_left (T - s) (min δ1 δ2)],
    fun h hh hhδ => ?_⟩
  have hsh : s ≤ s + h := by linarith
  have hshT : s + h ≤ T := by linarith [min_le_left (T - s) (min δ1 δ2)]
  have hhδ1 : h < δ1 := lt_of_lt_of_le hhδ ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ2 : h < δ2 := lt_of_lt_of_le hhδ ((min_le_right _ _).trans (min_le_right _ _))
  have hhm : h < min δ1 δ2 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hint := hu.intervalIntegrable s (s + h) hs0.le hsh hshT
  have hsub : uIcc s (s + h) ⊆ Icc 0 T := by rw [uIcc_of_le hsh]; exact Icc_subset_Icc hs0.le hshT
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u s) ^ 2) (uIcc s (s + h)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have hnear : ∀ r ∈ Icc s (s + h), dist r s < min δ1 δ2 := fun r hr => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hhm]
  have low : h * ((φ (u s)).toReal - ε) ≤ ∫ r in s..s + h, (φ (u r)).toReal := by
    have h2 : ∫ _r in s..s + h, ((φ (u s)).toReal - ε) ≤ ∫ r in s..s + h, (φ (u r)).toReal :=
      intervalIntegral.integral_mono_on hsh intervalIntegrable_const hint
        (fun r hr => (H1 (lt_of_lt_of_le (hnear r hr) (min_le_left _ _))).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h2
    exact h2
  set J : ℝ := ∫ r in s..s + h, dist (u r) (u s) ^ 2
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hsh fun _ _ => sq_nonneg _
  have hJle : J ≤ h * ε' := by
    have h2 : ∫ r in s..s + h, dist (u r) (u s) ^ 2 ≤ ∫ _r in s..s + h, ε' :=
      intervalIntegral.integral_mono_on hsh c1.intervalIntegrable intervalIntegrable_const
        (fun r hr => (H2 (lt_of_lt_of_le (hnear r hr) (min_le_right _ _))).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h2
    exact h2
  have e1 := hu.integral_energy_le hs0.le hh hshT
  have hlamJ : -(lam / 2 * J) ≤ ε * h / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (neg_le_abs lam) hJ0
    have h2 := mul_le_mul_of_nonneg_left hJle (abs_nonneg lam)
    have h3 := mul_le_mul_of_nonneg_right hlamε hh.le
    linarith
  have hd0 : 0 ≤ dist (u (s + h)) (u s) ^ 2 := sq_nonneg _
  have hεh : 0 < ε * h := mul_pos hε hh
  refine ⟨low, by linarith, by linarith⟩

private theorem exists_delta_uniform (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : WeakEVISolUpTo φ lam T u) {s T' : ℝ} (hs : 0 < s) (hsT' : s ≤ T') (hT'T : T' < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ T' + δ ≤ T ∧ ∀ t ∈ Icc s T', ∀ k : ℝ, 0 < k → k < δ →
      (∫ r in t..t + k, (φ (u r)).toReal) ≤ k * (φ (u t)).toReal + ε * k ^ 2 := by
  set C : ℝ := Real.exp (|lam| * (T' - s)) ^ 2 with hC
  have hCpos : 0 < C := by positivity
  have hpos : 0 < 3 * C * (|lam| + 1) := by have := abs_nonneg lam; positivity
  set ε0 : ℝ := ε / (3 * C * (|lam| + 1)) with hε0def
  have hε0 : 0 < ε0 := div_pos hε hpos
  have hε0C : |lam| / 2 * (C * (3 * ε0)) ≤ ε := by
    have e : |lam| / 2 * (C * (3 * ε0)) = ε * (|lam| / (2 * (|lam| + 1))) := by
      rw [hε0def]; field_simp
    rw [e]
    exact mul_le_of_le_one_right hε.le
      ((div_le_one (by linarith [abs_nonneg lam])).2 (by linarith [abs_nonneg lam]))
  obtain ⟨δ0, hδ0, -, H⟩ := hu.exists_delta_right hbot hlsc hs (lt_of_le_of_lt hsT' hT'T) hε0
  set δ := min (T - T') δ0
  refine ⟨δ, lt_min (by linarith) hδ0, by linarith [min_le_left (T - T') δ0],
    fun t ht k hk hkδ => ?_⟩
  have ht0 : 0 ≤ t := hs.le.trans ht.1
  have htk : t ≤ t + k := by linarith
  have htkT : t + k ≤ T := by linarith [ht.2, min_le_left (T - T') δ0]
  have hkδ0 : k < δ0 := lt_of_lt_of_le hkδ (min_le_right _ _)
  have hold : ∀ h : ℝ, 0 ≤ h → h < δ → dist (u (t + h)) (u t) ^ 2 ≤ C * (3 * ε0 * h) := by
    intro h hh0 hhδ
    rcases eq_or_lt_of_le hh0 with rfl | hpos'
    · simp
    · have hhT : t ≤ T - h := by linarith [ht.2, min_le_left (T - T') δ0]
      have hmon : WeakEVISolUpTo φ lam (T - h) u :=
        ⟨fun r hr => hu.mem_dom r ⟨hr.1, by linarith [hr.2]⟩,
          hu.continuousOn.mono (Icc_subset_Icc le_rfl (by linarith)),
          fun a b ha hab hb => hu.intervalIntegrable a b ha hab (by linarith),
          fun w hw a b ha hab hb => hu.evi w hw a b ha hab (by linarith)⟩
      have hc : dist (u (t + h)) (u t) ≤ Real.exp (-lam * (t - s)) * dist (u (s + h)) (u s) :=
        (hu.shift hpos'.le).contraction hmon hs.le ht.1 hhT
      have hexp : Real.exp (-lam * (t - s)) ≤ Real.exp (|lam| * (T' - s)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_right (neg_le_abs lam) (sub_nonneg.2 ht.1)
        have h2 := mul_le_mul_of_nonneg_left
          (show t - s ≤ T' - s by linarith [ht.2]) (abs_nonneg lam)
        linarith
      have h3 := (H h hpos' (lt_of_lt_of_le hhδ (min_le_right _ _))).2.2
      calc dist (u (t + h)) (u t) ^ 2
          ≤ (Real.exp (-lam * (t - s)) * dist (u (s + h)) (u s)) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hc 2
        _ = Real.exp (-lam * (t - s)) ^ 2 * dist (u (s + h)) (u s) ^ 2 := mul_pow _ _ _
        _ ≤ C * (3 * ε0 * h) := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) h3
            (sq_nonneg _) (sq_nonneg _)
  have e1 := hu.integral_energy_le ht0 hk htkT
  have hsub : uIcc t (t + k) ⊆ Icc 0 T := by rw [uIcc_of_le htk]; exact Icc_subset_Icc ht0 htkT
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u t) ^ 2) (uIcc t (t + k)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  set J : ℝ := ∫ r in t..t + k, dist (u r) (u t) ^ 2
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg htk fun _ _ => sq_nonneg _
  have hJle : J ≤ k * (C * (3 * ε0 * k)) := by
    have h1 : ∫ r in t..t + k, dist (u r) (u t) ^ 2 ≤ ∫ _r in t..t + k, C * (3 * ε0 * k) := by
      refine intervalIntegral.integral_mono_on htk c1.intervalIntegrable intervalIntegrable_const
        fun r hr => ?_
      have h2 := hold (r - t) (by linarith [hr.1]) (by linarith [hr.2])
      rw [add_sub_cancel] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)) hCpos.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    exact h1
  have h1 := mul_le_mul_of_nonneg_right (neg_le_abs lam) hJ0
  have h2 := mul_le_mul_of_nonneg_left hJle (abs_nonneg lam)
  have h3 := mul_le_mul_of_nonneg_right hε0C (sq_nonneg k)
  have hd0 : 0 ≤ dist (u (t + k)) (u t) ^ 2 := sq_nonneg _
  nlinarith

private theorem window_antitone (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : WeakEVISolUpTo φ lam T u) {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hh1 : h ≤ 1) (hbT : b + h < T) :
    (∫ r in b..b + h, (φ (u r)).toReal) ≤ ∫ r in a..a + h, (φ (u r)).toReal := by
  set F : ℝ → ℝ := fun x => ∫ ρ in a..x, (φ (u ρ)).toReal
  have haT : a ≤ T := by linarith
  have hFc : ContinuousOn F (Icc a T) := by
    have hi := hu.intervalIntegrable a T ha.le haT le_rfl
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun ρ => (φ (u ρ)).toReal) (a := a) (b := T) (by
        rw [uIcc_of_le haT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le haT).1 hi)
    rwa [uIcc_of_le haT] at h1
  have hFincr : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ T →
      F y - F x = ∫ ρ in x..y, (φ (u ρ)).toReal := fun x y hx hxy hy =>
    intervalIntegral.integral_interval_sub_left
      (hu.intervalIntegrable a y ha.le (hx.trans hxy) hy)
      (hu.intervalIntegrable a x ha.le hx (hxy.trans hy))
  have iF : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ T → IntervalIntegrable F volume c d :=
    fun c d hc hcd hd => (hFc.mono (Icc_subset_Icc hc hd)).intervalIntegrable_of_Icc hcd
  have hmc : ContinuousOn (fun x => F (x + h) - F x) (Icc a b) :=
    (hFc.comp (by fun_prop : Continuous fun r : ℝ => r + h).continuousOn
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩).sub
      (hFc.mono (Icc_subset_Icc le_rfl (by linarith)))
  have hanti : AntitoneOn (fun x => F (x + h) - F x) (Icc a b) := by
    refine antitoneOn_of_average_le hmc fun ε hε => ?_
    obtain ⟨δ, hδ, hδT, H⟩ := hu.exists_delta_uniform hbot hlsc (T' := b + h) ha (by linarith)
      hbT hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun x hx k hk hkδ hxk => ?_⟩
    have hkδ' : k < δ := lt_of_lt_of_le hkδ (min_le_left _ _)
    have hxh : x ≤ x + h := by linarith
    have hxT : x + h + k ≤ T := by linarith [hx.2, hδT]
    have hpt : ∀ t ∈ Icc x (x + h), F (t + k) - F t ≤ k * (φ (u t)).toReal + ε * k ^ 2 := by
      intro t ht
      rw [hFincr t (t + k) (by linarith [hx.1, ht.1]) (by linarith) (by linarith [ht.2])]
      exact H t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩ k hk hkδ'
    have iFk : IntervalIntegrable (fun t => F (t + k)) volume x (x + h) := by
      simpa using (iF (x + k) (x + h + k) (by linarith [hx.1]) (by linarith) hxT).comp_add_right k
    have iFx := iF x (x + h) hx.1 hxh (by linarith [hx.2])
    have ifx := hu.intervalIntegrable x (x + h) (by linarith [hx.1]) hxh (by linarith [hx.2])
    have hint := intervalIntegral.integral_mono_on hxh (iFk.sub iFx)
      ((ifx.const_mul k).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_sub iFk iFx,
      intervalIntegral.integral_add (ifx.const_mul k) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left] at hint
    have iFh : IntervalIntegrable (fun y => F (y + h)) volume x (x + k) := by
      simpa using (iF (x + h) (x + k + h) (by linarith [hx.1]) (by linarith)
        (by linarith)).comp_add_right h
    have iFxk := iF x (x + k) hx.1 (by linarith) (by linarith [hx.2])
    show ∫ y in x..x + k, (F (y + h) - F y) ≤ k * (F (x + h) - F x) + ε * k ^ 2
    rw [intervalIntegral.integral_sub iFh iFxk]
    have s1 := integral_shift_sub (K := F) (a := x) (b := x + h) (h := k) hxh hk.le
      (iF x (x + h + k) hx.1 (by linarith) hxT)
    have s2 := integral_shift_sub (K := F) (a := x) (b := x + k) (h := h) (by linarith) hh.le
      (iF x (x + k + h) hx.1 (by linarith) (by linarith))
    have e3 : x + k + h = x + h + k := by ring
    rw [e3] at s2
    have e1 := intervalIntegral.integral_add_adjacent_intervals
      (iF x (x + h) hx.1 hxh (by linarith [hx.2]))
      (iF (x + h) (x + h + k) (by linarith [hx.1]) (by linarith) hxT)
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (iF x (x + k) hx.1 (by linarith) (by linarith [hx.2]))
      (iF (x + k) (x + h + k) (by linarith [hx.1]) (by linarith) hxT)
    have e4 := hFincr x (x + h) hx.1 hxh (by linarith [hx.2])
    have h5 : h * (ε * k ^ 2) ≤ ε * k ^ 2 := mul_le_of_le_one_left (by positivity) hh1
    rw [e4]
    linarith
  have key := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have ea := hFincr a (a + h) le_rfl (by linarith) (by linarith)
  have eb := hFincr b (b + h) hab (by linarith) (by linarith)
  have key' : F (b + h) - F b ≤ F (a + h) - F a := key
  linarith

private theorem energy_anti_open (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : WeakEVISolUpTo φ lam T u) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    (φ (u b)).toReal ≤ (φ (u a)).toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δa, hδa, -, Ha⟩ := hu.exists_delta_right hbot hlsc ha (lt_of_le_of_lt hab hbT)
    (ε := η / 2) (by positivity)
  obtain ⟨δb, hδb, -, Hb⟩ := hu.exists_delta_right hbot hlsc (lt_of_lt_of_le ha hab) hbT
    (ε := η / 2) (by positivity)
  set m : ℝ := min 1 (min (T - b) (min δa δb))
  have hm0 : 0 < m := lt_min one_pos (lt_min (by linarith) (lt_min hδa hδb))
  have hh : 0 < m / 2 := by positivity
  have hm1 : m / 2 ≤ 1 := by have : m ≤ 1 := min_le_left _ _; linarith
  have hmT : b + m / 2 < T := by
    have : m ≤ T - b := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hma : m / 2 < δa := by
    have : m ≤ δa := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hmb : m / 2 < δb := by
    have : m ≤ δb := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have h1 := (Hb (m / 2) hh hmb).1
  have h2 := (Ha (m / 2) hh hma).2.1
  have h3 := hu.window_antitone hbot hlsc ha hab hh hm1 hmT
  have h4 : m / 2 * ((φ (u b)).toReal - η / 2) ≤ m / 2 * ((φ (u a)).toReal + η / 2) := by linarith
  have h5 := le_of_mul_le_mul_left h4 hh
  linarith

theorem toIsEVISolutionUpTo (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : WeakEVISolUpTo φ lam T u) (hT : 0 < T)
    (h0 : ∀ t ∈ Icc 0 T, φ (u t) ≤ φ (u 0)) : IsEVISolutionUpTo φ lam T u := by
  have hanti_open : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T → φ (u b) ≤ φ (u a) := by
    intro a b ha hab hbT
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact h0 b ⟨hab, hbT.le⟩
    · rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom a ⟨ha, hab.trans hbT.le⟩),
        ← coe_toReal_of_mem_dom hbot (hu.mem_dom b ⟨ha.trans hab, hbT.le⟩)]
      exact EReal.coe_le_coe_iff.2 (hu.energy_anti_open hbot hlsc ha' hab hbT)
  have hanti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → φ (u b) ≤ φ (u a) := by
    intro a b ha hab hbT
    rcases eq_or_lt_of_le hbT with rfl | hbT'
    · rcases eq_or_lt_of_le hab with rfl | hab'
      · exact le_rfl
      · by_contra hcon
        have hlt : φ (u a) < φ (u b) := not_le.1 hcon
        have hlu : Tendsto u (𝓝[<] b) (𝓝 (u b)) := by
          have h1 : ContinuousWithinAt u (Icc 0 b) b := hu.continuousOn b ⟨hT.le, le_rfl⟩
          exact (h1.mono Ioo_subset_Icc_self).tendsto.mono_left
            (nhdsWithin_le_iff.2 (Ioo_mem_nhdsLT hT))
        obtain ⟨r, hr1, hr2⟩ :=
          ((hlu.eventually (hlsc (u b) _ hlt)).and (Ioo_mem_nhdsLT hab')).exists
        exact absurd (hanti_open a r ha hr2.1.le hr2.2) (not_le.2 hr1)
    · exact hanti_open a b ha hab hbT'
  exact ⟨hu.mem_dom, hu.continuousOn, hanti, fun w hw s t hs hst ht => hu.evi_ge_zero hw hs hst ht⟩

end WeakEVISolUpTo

/-- Project a bounded-interval solution `IsEVISolutionUpTo` to `WeakEVISolUpTo`. -/
private theorem isEVISolutionUpTo_toWeak {φ : X → EReal} {lam T : ℝ} {u : ℝ → X}
    (hbot : NeverBot φ) (hu : IsEVISolutionUpTo φ lam T u) : WeakEVISolUpTo φ lam T u :=
  ⟨hu.mem_dom, hu.continuousOn, fun _ _ hs hst ht => hu.intervalIntegrable_energy hbot hs hst ht,
    fun w hw s t hs hst ht => hu.evi w hw s t hs.le hst ht⟩

/-- **Finite-horizon `λ`-contraction**: two `IsEVISolutionUpTo φ lam T` solutions satisfy
`d(u t, v t) ≤ e^{-λ(t-s)} d(u s, v s)` for `0 ≤ s ≤ t ≤ T`. -/
theorem isEVISolutionUpTo_contraction {φ : X → EReal} {lam T : ℝ} {u v : ℝ → X}
    (hbot : NeverBot φ) (hu : IsEVISolutionUpTo φ lam T u) (hv : IsEVISolutionUpTo φ lam T v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    dist (u t) (v t) ≤ Real.exp (-lam * (t - s)) * dist (u s) (v s) :=
  (isEVISolutionUpTo_toWeak hbot hu).contraction (isEVISolutionUpTo_toWeak hbot hv) hs hst htT

/-- **Direct finite-horizon uniqueness**: two `IsEVISolutionUpTo φ lam T` solutions of the same
functional starting at the same point coincide on `[0, T]`. -/
theorem isEVISolutionUpTo_unique_of_same {φ : X → EReal} {lam T : ℝ} {u v : ℝ → X}
    (hbot : NeverBot φ) (hu : IsEVISolutionUpTo φ lam T u) (hv : IsEVISolutionUpTo φ lam T v)
    (h0 : u 0 = v 0) : ∀ t ∈ Icc 0 T, u t = v t := by
  intro t ht
  have h1 := isEVISolutionUpTo_contraction hbot hu hv le_rfl ht.1 ht.2
  rw [h0, dist_self, mul_zero] at h1
  exact dist_eq_zero.1 (le_antisymm h1 dist_nonneg)

/-! ### Observer shortening on a bounded time interval -/

/-- **Bounded-interval observer shortening**: if `u` is an `IsEVISolutionUpTo` of `restrictTop φ K`
at curvature `lam₁`, stays in `interior K` on `[s, t)`, and its points on `[s, t)` are joined to
`w ∈ dom φ` by geodesics along which `φ` satisfies `EndpointInequality φ lam₂`, then `u` satisfies
`EVIInequality φ lam₂ u w s t`. -/
theorem eviInequality_of_restrictTop_upTo {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {K : Set X} (hK : IsClosed K) {lam₁ lam₂ T : ℝ} {u : ℝ → X}
    (hu : IsEVISolutionUpTo (restrictTop φ K) lam₁ T u) {w : X} (hw : w ∈ dom φ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (htT : t ≤ T) (hin : ∀ x ∈ Ico s t, u x ∈ interior K)
    (hconv : ∀ x ∈ Ico s t,
      ∃ γ : ℝ → X, IsGeodesicBetween γ (u x) w ∧ EndpointInequality φ lam₂ γ) :
    EVIInequality φ lam₂ u w s t := by
  set ψ : X → EReal := restrictTop φ K with hψdef
  have hbotψ : NeverBot ψ := neverBot_restrictTop hbot K
  have hlscψ : LowerSemicontinuous ψ := lowerSemicontinuous_restrictTop hlsc hK
  have hmemK : ∀ r ∈ Icc 0 T, u r ∈ K := fun r hr => by
    have := hu.mem_dom r hr; rw [hψdef, dom_restrictTop] at this; exact this.2
  have hEq : ∀ r ∈ Icc 0 T, ψ (u r) = φ (u r) := fun r hr => restrictTop_of_mem (hmemK r hr)
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs htT
  have hgc : ContinuousOn (fun x : ℝ => dist (u x) w ^ 2) (Icc s t) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have hG : ContinuousOn (fun x : ℝ => 1 / 2 * dist (u x) w ^ 2) (Icc s t) :=
    continuousOn_const.mul hgc
  have hgi : IntervalIntegrable (fun x : ℝ => dist (u x) w ^ 2) volume s t :=
    hgc.intervalIntegrable_of_Icc hst.le
  have hiψ : IntervalIntegrable (fun x : ℝ => (ψ (u x)).toReal) volume s t :=
    hu.intervalIntegrable_energy hbotψ hs hst.le htT
  have hii : IntervalIntegrable
      (fun x : ℝ => (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2) volume s t :=
    (intervalIntegrable_const.sub hiψ).sub (hgi.const_mul _)
  have hint : IntegrableOn
      (fun x : ℝ => (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2) (Icc s t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst.le).1 hii
  -- Right continuity of `ψ ∘ u` on `[s, t)` follows directly from antitonicity and l.s.c.
  have hrc_energy : ∀ x ∈ Ico s t, ContinuousWithinAt (fun r => (ψ (u r)).toReal) (Ioi x) x := by
    intro x hx
    have hxI : x ∈ Icc 0 T := hsub ⟨hx.1, hx.2.le⟩
    have hcx : ContinuousWithinAt u (Ioi x) x := by
      have h1 : ContinuousWithinAt u (Icc 0 T) x := hu.continuousOn x hxI
      exact h1.mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hx.2) fun r hr =>
          ⟨hs.trans (hx.1.trans hr.1.le), hr.2.le.trans htT⟩)
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have h1 : ((c : ℝ) : EReal) < ψ (u x) := by
        rw [← coe_toReal_of_mem_dom hbotψ (hu.mem_dom x hxI)]
        exact EReal.coe_lt_coe_iff.2 hc
      filter_upwards [hcx.tendsto.eventually (hlscψ (u x) _ h1), Ioo_mem_nhdsGT hx.2] with r hr hrI
      rw [← coe_toReal_of_mem_dom hbotψ
        (hu.mem_dom r ⟨hs.trans (hx.1.trans hrI.1.le), hrI.2.le.trans htT⟩)] at hr
      exact EReal.coe_lt_coe_iff.1 hr
    · filter_upwards [Ioo_mem_nhdsGT hx.2] with r hr
      have hanti := hu.energy_anti x r hxI.1 hr.1.le (hr.2.le.trans htT)
      have hle := EReal.toReal_le_toReal hanti (hbotψ _) (mem_dom.1 (hu.mem_dom x hxI)).ne
      exact lt_of_le_of_lt hle hc
  have hrc : ∀ x ∈ Ico s t, ContinuousWithinAt
      (fun x : ℝ => (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2)
      (Ioi x) x := by
    intro x hx
    have hcx : ContinuousWithinAt u (Ioi x) x := by
      have h1 : ContinuousWithinAt u (Icc 0 T) x := hu.continuousOn x (hsub ⟨hx.1, hx.2.le⟩)
      exact h1.mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hx.2) fun r hr =>
          ⟨hs.trans (hx.1.trans hr.1.le), hr.2.le.trans htT⟩)
    have h2 : ContinuousWithinAt (fun x : ℝ => dist (u x) w ^ 2) (Ioi x) x :=
      ((hcx.tendsto.dist tendsto_const_nhds).pow 2)
    exact (continuousWithinAt_const.sub (hrc_energy x hx)).sub (continuousWithinAt_const.mul h2)
  have hdini : ∀ x ∈ Ico s t, ∀ r₀ : ℝ,
      (φ w).toReal - (ψ (u x)).toReal - lam₂ / 2 * dist (u x) w ^ 2 < r₀ →
      ∃ᶠ z in 𝓝[>] x, slope (fun x : ℝ => 1 / 2 * dist (u x) w ^ 2) x z < r₀ := by
    intro x hx r₀ hr₀
    refine Filter.Eventually.frequently ?_
    have hxI : x ∈ Icc 0 T := hsub ⟨hx.1, hx.2.le⟩
    obtain ⟨γ, hγ, hend⟩ := hconv x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds (hin x hx))
    set D : ℝ := dist (u x) w with hD
    have hD0 : 0 ≤ D := dist_nonneg
    have hγD : dist (γ 0) (γ 1) = D := by rw [hγ.2.1, hγ.2.2, hD]
    set fx : ℝ := (ψ (u x)).toReal with hfx
    set fw : ℝ := (φ w).toReal with hfw
    set A : ℝ := |lam₂ - lam₁| * D ^ 2 / 2 + 1 with hA
    have hA0 : 0 < A := by positivity
    set θ : ℝ := min (min 1 ((r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A))) (ρ / (D + 1)) with hθ
    have hθ0 : 0 < θ := lt_min (lt_min one_pos (div_pos (by linarith) (by positivity)))
      (div_pos hρ (by linarith))
    have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hθρ : θ ≤ ρ / (D + 1) := min_le_right _ _
    have hθA : θ * A ≤ (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / 2 := by
      have h1 : θ ≤ (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hA0.le
      have e : (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / (2 * A) * A
          = (r₀ - (fw - fx - lam₂ / 2 * D ^ 2)) / 2 := by field_simp
      rwa [e] at h2
    have hθD : θ * D < ρ := by
      have h1 := mul_le_mul_of_nonneg_right hθρ hD0
      have h2 : ρ / (D + 1) * D < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hθmem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1⟩
    set Rθ : ℝ := fw - fx - lam₂ / 2 * (1 - θ) * D ^ 2 - lam₁ / 2 * θ * D ^ 2 with hRθ
    have hRθlt : Rθ < r₀ := by
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self (lam₂ - lam₁))
        (by positivity : (0 : ℝ) ≤ D ^ 2 / 2)
      have h2 := mul_le_mul_of_nonneg_left h1 hθ0.le
      have h3 : θ * A = θ * (|lam₂ - lam₁| * (D ^ 2 / 2)) + θ := by rw [hA]; ring
      linarith
    set p : X := γ θ with hp
    have hux : u x ∈ dom φ := by
      have := hu.mem_dom x hxI; rw [hψdef, dom_restrictTop] at this; exact this.1
    have hend' := hend (by rw [hγ.2.1]; exact hux) (by rw [hγ.2.2]; exact hw) θ hθmem
    rw [hγD, hγ.2.1, hγ.2.2, ← hp, ← hEq x hxI] at hend'
    have hpdom : p ∈ dom φ := lt_of_le_of_lt hend' (EReal.coe_lt_top _)
    have hpreal : (φ p).toReal ≤ (1 - θ) * fx + θ * fw - lam₂ / 2 * θ * (1 - θ) * D ^ 2 := by
      rw [← coe_toReal_of_mem_dom hbot hpdom] at hend'
      exact EReal.coe_le_coe_iff.1 hend'
    have hdp : dist (u x) p = θ * D := by
      have h1 := hγ.1.dist_zero_left hθmem; rwa [hγD, hγ.2.1, ← hp] at h1
    have hpw : dist p w = (1 - θ) * D := by
      have h1 := hγ.1.dist_one_right hθmem; rwa [hγD, hγ.2.2, ← hp] at h1
    have hpK : p ∈ K := interior_subset (hball (by rw [Metric.mem_ball, dist_comm, hdp]; exact hθD))
    have hpdomψ : p ∈ dom ψ := by rw [hψdef, dom_restrictTop]; exact ⟨hpdom, hpK⟩
    have hψp : ψ p = φ p := restrictTop_of_mem hpK
    have hposε : 0 < 1 + |lam₁| / 2 := by positivity
    set ε : ℝ := θ * (r₀ - Rθ) / 2 / (1 + |lam₁| / 2)
    have hε : 0 < ε := div_pos (by have := mul_pos hθ0 (by linarith : 0 < r₀ - Rθ); linarith) hposε
    have hεeq : ε * (1 + |lam₁| / 2) = θ * (r₀ - Rθ) / 2 := div_mul_cancel₀ _ hposε.ne'
    -- Lower bound for the right average of `ψ ∘ u` directly from right continuity.
    obtain ⟨δ1, hδ1, H1⟩ : ∃ δ1 : ℝ, 0 < δ1 ∧ x + δ1 ≤ t ∧
        ∀ r ∈ Icc x (x + δ1), fx - ε ≤ (ψ (u r)).toReal := by
      have hev := (hrc_energy x hx).eventually (lt_mem_nhds (by linarith : fx - ε < fx))
      obtain ⟨b, hb, hsub_b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      set δ1 := min ((b - x) / 2) (t - x)
      refine ⟨δ1, lt_min (by linarith [show x < b from hb]) (by linarith [hx.2]),
        by linarith [min_le_right ((b - x) / 2) (t - x)], fun r hr => ?_⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hlt
      · linarith
      · exact (hsub_b ⟨hlt, by linarith [hr.2, min_le_left ((b - x) / 2) (t - x)]⟩).le
    have hpc : ContinuousOn (fun r : ℝ => dist (u r) p ^ 2) (Icc x t) :=
      (continuousOn_dist (hu.continuousOn.mono (Icc_subset_Icc hxI.1 htT)) continuousOn_const).pow 2
    obtain ⟨δ2, hδ2, H2⟩ := exists_delta_average hpc hε
    have hδ : x < x + min δ1 (min δ2 (t - x)) := by
      have htx : 0 < t - x := by linarith [hx.2]
      have := lt_min hδ1 (lt_min hδ2 htx); linarith
    filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
    set h : ℝ := z - x
    have hz' : x + h = z := by ring
    have hh0 : 0 < h := by linarith [hz.1]
    have hhm : h < min δ1 (min δ2 (t - x)) := by linarith [hz.2]
    have hhδ1 : h < δ1 := lt_of_lt_of_le hhm (min_le_left _ _)
    have hhδ2 : h < δ2 := lt_of_lt_of_le hhm ((min_le_right _ _).trans (min_le_left _ _))
    have hht : x + h ≤ t := by
      have : h < t - x := lt_of_lt_of_le hhm ((min_le_right _ _).trans (min_le_right _ _)); linarith
    have hxh : x < x + h := by linarith
    have hxhT : x + h ≤ T := hht.trans htT
    have a1 : h * (fx - ε) ≤ ∫ r in x..x + h, (ψ (u r)).toReal := by
      have h1 := intervalIntegral.integral_mono_on hxh.le intervalIntegrable_const
        (hu.intervalIntegrable_energy hbotψ hxI.1 hxh.le hxhT)
        (fun r hr => H1.2 r ⟨hr.1, by linarith [hr.2]⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
      exact h1
    have a2 := abs_le.1 (H2 x ⟨le_rfl, hx.2.le⟩ h hh0 hhδ2 hht)
    have e1 := hu.evi p hpdomψ x (x + h) hxI.1 hxh hxhT
    unfold EVIInequality at e1
    have hsubI : uIcc x (x + h) ⊆ Icc x t := by
      rw [uIcc_of_le hxh.le]; exact Icc_subset_Icc le_rfl hht
    have j1 : IntervalIntegrable (fun ρ : ℝ => lam₁ / 2 * dist (u ρ) p ^ 2) volume x (x + h) :=
      (hpc.mono hsubI).intervalIntegrable.const_mul (lam₁ / 2)
    rw [intervalIntegral.integral_add (hu.intervalIntegrable_energy hbotψ hxI.1 hxh.le hxhT) j1,
      intervalIntegral.integral_const_mul, add_sub_cancel_left, hdp, hψp] at e1
    set J : ℝ := ∫ r in x..x + h, dist (u r) p ^ 2
    rw [hdp] at a2
    rw [hz'] at e1 a1
    set a : ℝ := dist (u z) p
    set b : ℝ := dist (u z) w
    have hab : b ≤ a + (1 - θ) * D := by rw [← hpw]; exact dist_triangle _ _ _
    have key : θ * (b ^ 2 - D ^ 2) ≤ a ^ 2 - θ ^ 2 * D ^ 2 :=
      sq_sub_le_of_intermediate dist_nonneg hθ0.le hθ1 hab
    have h3 : |lam₁ / 2 * (J - h * (θ * D) ^ 2)| ≤ |lam₁| / 2 * (ε * h) := by
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 a2) (by positivity)
    have h4 := neg_abs_le (lam₁ / 2 * (J - h * (θ * D) ^ 2))
    have h5 := mul_le_mul_of_nonneg_left hpreal hh0.le
    have h6 : θ * (1 / 2 * b ^ 2 - 1 / 2 * D ^ 2) ≤ h * (θ * Rθ + ε * (1 + |lam₁| / 2)) := by
      rw [hRθ]; linarith
    rw [hεeq] at h6
    have h7 : θ * (1 / 2 * b ^ 2 - 1 / 2 * D ^ 2) < θ * (r₀ * h) := by
      have h8 : 0 < h * θ * (r₀ - Rθ) := mul_pos (mul_pos hh0 hθ0) (by linarith)
      linarith
    have h9 := lt_of_mul_lt_mul_left h7 hθ0.le
    rw [slope_def_field]
    show (1 / 2 * b ^ 2 - 1 / 2 * D ^ 2) / h < r₀
    rwa [div_lt_iff₀ hh0]
  have key := le_add_integral_of_dini hG hint hrc hdini t (right_mem_Icc.2 hst.le)
  have hiφ : IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t := by
    refine (intervalIntegrable_congr fun r hr => ?_).1 hiψ
    rw [uIoc_of_le hst.le] at hr
    show (ψ (u r)).toReal = (φ (u r)).toReal
    rw [hEq r ⟨hs.trans hr.1.le, hr.2.trans htT⟩]
  have e : ∫ r in s..t, ((φ w).toReal - (ψ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2)
      = (t - s) * (φ w).toReal
        - ∫ r in s..t, ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2) := by
    have e0 : ∫ r in s..t, ((φ w).toReal - (ψ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2)
        = ∫ r in s..t, ((φ w).toReal - ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hst.le] at hr
      show (φ w).toReal - (ψ (u r)).toReal - lam₂ / 2 * dist (u r) w ^ 2
        = (φ w).toReal - ((φ (u r)).toReal + lam₂ / 2 * dist (u r) w ^ 2)
      rw [hEq r (hsub hr)]; ring
    rw [e0, intervalIntegral.integral_sub intervalIntegrable_const
      (hiφ.add (hgi.const_mul _)), intervalIntegral.integral_const, smul_eq_mul]
  rw [e] at key
  unfold EVIInequality
  linarith

/-- If a bounded-interval solution of `restrictTop φ K` at curvature `lam₁` stays inside
`interior K` on `[0, T]` and `φ` is `MSConvex φ lam`, then it is an `IsEVISolutionUpTo φ lam T`. -/
theorem isEVISolutionUpTo_of_restrictTop_interior {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam) {K : Set X} (hK : IsClosed K)
    {lam₁ T : ℝ} {u : ℝ → X} (hu : IsEVISolutionUpTo (restrictTop φ K) lam₁ T u)
    (hin : ∀ t ∈ Icc 0 T, u t ∈ interior K) : IsEVISolutionUpTo φ lam T u := by
  have hmem : ∀ t ∈ Icc 0 T, u t ∈ dom φ := fun t ht => by
    have := hu.mem_dom t ht; rw [dom_restrictTop] at this; exact this.1
  have hEq : ∀ t ∈ Icc 0 T, restrictTop φ K (u t) = φ (u t) :=
    fun t ht => restrictTop_of_mem (interior_subset (hin t ht))
  refine ⟨hmem, hu.continuousOn, fun a b ha hab hb => ?_, fun w hw' s t hs hst ht => ?_⟩
  · rw [← hEq a ⟨ha, hab.trans hb⟩, ← hEq b ⟨ha.trans hab, hb⟩]
    exact hu.energy_anti a b ha hab hb
  · exact eviInequality_of_restrictTop_upTo hbot hlsc hK hu hw' hs hst ht
      (fun x hx => hin x ⟨hs.trans hx.1, hx.2.le.trans ht⟩)
      (fun x hx => hw (u x) (hmem x ⟨hs.trans hx.1, hx.2.le.trans ht⟩) w hw')

/-! ### Global flow from short-time `IsEVISolutionUpTo` existence -/

/-- **Continuation and flow generation from short-time solutions**: if from every `y ∈ dom φ`
there exists a short-time `IsEVISolutionUpTo φ lam δ v` with `δ > 0`, then `φ` generates a
unique `EVI_λ` flow on `closure (dom φ)`. -/
theorem evi_flow_of_local_upTo [CompleteSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hloc : ∀ y ∈ dom φ, ∃ δ : ℝ, 0 < δ ∧ ∃ v : ℝ → X, v 0 = y ∧ IsEVISolutionUpTo φ lam δ v) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  have hsol : ∀ x₀ ∈ dom φ, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x₀ := by
    intro x₀ hx₀
    have : Nonempty X := ⟨x₀⟩
    set G : Set ℝ := {T | 0 ≤ T ∧ ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u} with hG
    have hdown : ∀ T ∈ G, ∀ T' : ℝ, 0 ≤ T' → T' ≤ T → T' ∈ G := by
      rintro T ⟨-, u, hu0, hu⟩ T' hT' hle
      exact ⟨hT', u, hu0, hu.mono hle⟩
    have hcoh : ∀ (U : ℝ → ℝ → X) (τ : ℝ → ℝ) (T : ℝ),
        (∀ r ∈ Icc 0 T, U (τ r) 0 = x₀ ∧ IsEVISolutionUpTo φ lam (τ r) (U (τ r)) ∧ r ≤ τ r) →
        U T 0 = x₀ → IsEVISolutionUpTo φ lam T (U T) →
        IsEVISolutionUpTo φ lam T (fun r => U (τ r) r) := by
      intro U τ T hτ hU0 hUT
      refine hUT.congr fun r hr => ?_
      obtain ⟨h0, hsol_r, hle⟩ := hτ r hr
      exact isEVISolutionUpTo_unique_of_same hbot (hsol_r.mono hle) (hUT.mono hr.2)
        (h0.trans hU0.symm) r ⟨hr.1, le_rfl⟩
    have hall : ∀ T : ℝ, 0 ≤ T → T ∈ G := by
      by_contra hcon
      push Not at hcon
      obtain ⟨T₀, hT₀, hT₀G⟩ := hcon
      have hbdd : ∀ T ∈ G, T < T₀ := fun T hT =>
        lt_of_not_ge fun h => hT₀G (hdown T hT T₀ hT₀ h)
      obtain ⟨δ, hδ, v, hv0, hv⟩ := hloc x₀ hx₀
      have hδG : δ ∈ G := ⟨hδ.le, v, hv0, hv⟩
      have hne : G.Nonempty := ⟨δ, hδG⟩
      have hbddA : BddAbove G := ⟨T₀, fun T hT => (hbdd T hT).le⟩
      set Ts : ℝ := sSup G with hTs
      have hTs0 : 0 < Ts := lt_of_lt_of_le hδ (le_csSup hbddA hδG)
      have hlt : ∀ T : ℝ, 0 ≤ T → T < Ts → T ∈ G := by
        intro T hT hTlt
        obtain ⟨T', hT'G, hTT'⟩ := exists_lt_of_lt_csSup hne hTlt
        exact hdown T' hT'G T hT hTT'.le
      have hGex : ∀ T : ℝ, T ∈ G → ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u :=
        fun _ h => h.2
      choose! U hU0 hU using hGex
      have hu : ∀ T : ℝ, 0 ≤ T → T < Ts →
          IsEVISolutionUpTo φ lam T (fun r => U ((r + Ts) / 2) r) := by
        intro T hT hTlt
        have hTG := hlt T hT hTlt
        refine hcoh U (fun r => (r + Ts) / 2) T (fun r hr => ?_) (hU0 T hTG) (hU T hTG)
        have hrG : (r + Ts) / 2 ∈ G := hlt _ (by linarith [hr.1]) (by linarith [hr.2])
        exact ⟨hU0 _ hrG, hU _ hrG, by linarith [hr.2]⟩
      have hu0 : U ((0 + Ts) / 2) 0 = x₀ := hU0 _ (hlt _ (by linarith) (by linarith))
      obtain ⟨y, hy⟩ := exists_upTo_of_forall_lt hbot hlsc hw
        (u := fun r => U ((r + Ts) / 2) r) (by rw [hu0]; exact hx₀) hTs0 hu
      have hy0 : (fun t => if t < Ts then U ((t + Ts) / 2) t else y) 0 = x₀ := by
        simp only [hTs0, ↓reduceIte]; exact hu0
      obtain ⟨δ', hδ', v', hv'0, hv'⟩ := hloc _ (hy.mem_dom Ts ⟨hTs0.le, le_rfl⟩)
      have hglue := IsEVISolutionUpTo.glue hbot hy hv' hTs0.le hδ'.le hv'0
      have hG' : Ts + δ' ∈ G :=
        ⟨by linarith, _, by simp only [hTs0.le, ↓reduceIte]; exact hy0, hglue⟩
      linarith [le_csSup hbddA hG']
    have hGex : ∀ T : ℝ, 0 ≤ T → ∃ u : ℝ → X, u 0 = x₀ ∧ IsEVISolutionUpTo φ lam T u :=
      fun T hT => (hall T hT).2
    choose! U hU0 hU using hGex
    have hu : ∀ T : ℝ, 0 ≤ T → IsEVISolutionUpTo φ lam T (fun r => U (max r 0) r) :=
      fun T hT => hcoh U (fun r => max r 0) T
        (fun r _ => ⟨hU0 _ (le_max_right _ _), hU _ (le_max_right _ _), le_max_left _ _⟩)
        (hU0 T hT) (hU T hT)
    obtain ⟨hsol_u, hst⟩ := isEVISolution_of_upTo hbot hu
    refine ⟨_, hsol_u, ?_⟩
    have h0 : U (max 0 0) 0 = x₀ := hU0 _ (le_max_right _ _)
    rwa [h0] at hst
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨S, hS⟩ := msCor38 φ lam hbot (dom φ) subset_closure hcomplete hsol
  have hclos : closure (trajSet φ lam (dom φ)) = closure (dom φ) := by
    apply Subset.antisymm
    · apply closure_mono
      rintro y (hy | ⟨x, -, u, hu, -, t, ht, rfl⟩)
      · exact hy
      · exact hu.mem_dom t ht
    · exact closure_mono subset_union_left
  rw [hclos] at hS
  exact ⟨S, hS, fun x hx u hu hst t ht =>
    msUnique φ lam u (fun t => S t x) x hu (hS.solution x hx) hst (hS.startsAt x hx) t ht⟩

end MetricFlows
