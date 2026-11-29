module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.Sublevel
public import EVIPaper.Sec8.Powers

/-! Extension of sublevel flows under a linear bound on the curvature constants.
Proof of E6 Theorem 4.3 by antigravity. Canonical port and energy bound on the closure by codex. -/

@[expose] public section
namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Real EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-- Pointwise energy bound on a ball about a finite-energy observer of energy `e`. -/
noncomputable def linearSublevelEnergyBound (m A B e t : ℝ) : ℝ :=
  let M := 3 / 2 * (e - m) + B / (2 * A)
  if t ≤ 1 / (8 * A * (M + 1)) then m + (1 / (2 * A * t) + 2 * M) else m + (6 * M + 4)

/-- The semigroup on `D` obtained by continuous extension of the finite-energy trajectories.
The energy and stability estimates are local in the initial datum. -/
structure IsLinearSublevelExtensionOn (φ : X → EReal) (S F : ℝ → X → X) (D : Set X)
    (m A B : ℝ) : Prop where
  agrees : ∀ x ∈ dom φ, ∀ t ≥ 0, F t x = S t x
  zero : ∀ x ∈ D, F 0 x = x
  continuous_time : ∀ x ∈ D, ContinuousOn (fun t ↦ F t x) (Ici 0)
  enters : ∀ x ∈ D, ∀ t > 0, F t x ∈ dom φ
  semigroup : ∀ x ∈ D, ∀ s ≥ 0, ∀ t ≥ 0, F (t + s) x = F t (F s x)
  restart : ∀ x ∈ D, ∀ s > 0, ∀ h ≥ 0, F (s + h) x = S h (F s x)
  stability : ∀ w ∈ dom φ, ∃ K : ℝ → ℝ, MonotoneOn K (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ K t) ∧
    ∀ x ∈ D, ∀ y ∈ D, 1 / 2 * dist x w ^ 2 < 1 / (4 * A) →
      1 / 2 * dist y w ^ 2 < 1 / (4 * A) → ∀ t ≥ 0, dist (F t x) (F t y) ≤ K t * dist x y
  unique_curve : ∀ x ∈ D, ∀ v : ℝ → X, ContinuousOn v (Ici 0) → v 0 = x →
    (∀ t > 0, v t ∈ dom φ) → (∀ s > 0, ∀ h ≥ 0, v (s + h) = S h (v s)) →
    ∀ t ≥ 0, v t = F t x
  energy : ∀ w ∈ dom φ, ∀ x ∈ D, 1 / 2 * dist x w ^ 2 < 1 / (4 * A) → ∀ t > 0,
    F t x ∈ sublevel φ (linearSublevelEnergyBound m A B (φ w).toReal t)

/-- **Elementary monotone left-Riemann-sum bound.** If `h ≥ 0` is antitone on `[a, b]` (`a ≤ b`),
then `h` is interval-integrable on `[a, b]` and for every `N ≥ 1` with `δ = (b - a) / N`,
`∑_{k=0}^{N-1} h(a + kδ) δ ≤ h(a) δ + ∫_a^b h(r) dr`. -/
theorem antitone_step_sum_le_integral {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hnn : ∀ r ∈ Icc a b, 0 ≤ h r) (hanti : AntitoneOn h (Icc a b))
    {N : ℕ} (hN : 0 < N) :
    let δ : ℝ := (b - a) / (N : ℝ)
    ∑ k ∈ Finset.range N, h (a + (k : ℝ) * δ) * δ ≤ h a * δ + ∫ r in a..b, h r := by
  intro δ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδnn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hNpos.le
  have hint_all : IntervalIntegrable h volume a b := by
    rw [← uIcc_of_le hab] at hanti
    exact hanti.intervalIntegrable
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [add_comm]
  gcongr
  have hsub_le : ∀ j ∈ Finset.range M,
      h (a + ((j + 1 : ℕ) : ℝ) * δ) * δ ≤ ∫ r in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), h r := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hlo : a ≤ a + (j : ℝ) * δ := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep : a + (j : ℝ) * δ ≤ a + ((j + 1 : ℕ) : ℝ) * δ := by
      push_cast; nlinarith
    have hhi : a + ((j + 1 : ℕ) : ℝ) * δ ≤ b := by
      have hle : ((j + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ hjM.le)
      have hmul : ((j + 1 : ℕ) : ℝ) * δ ≤ ((M + 1 : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hle hδnn
      have hcancel : ((M + 1 : ℕ) : ℝ) * δ = b - a := by
        dsimp only [δ]; exact mul_div_cancel₀ _ hNpos.ne'
      linarith
    have hint_j : IntervalIntegrable h volume (a + (j : ℝ) * δ) (a + ((j + 1 : ℕ) : ℝ) * δ) :=
      hint_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact ⟨hlo, hstep.trans hhi⟩)
        (by rw [uIcc_of_le hab]; exact ⟨hlo.trans hstep, hhi⟩))
    have hmono := intervalIntegral.integral_mono_on hstep intervalIntegrable_const hint_j
      (fun r hr => hanti ⟨hlo.trans hr.1, hr.2.trans hhi⟩ ⟨hlo.trans hstep, hhi⟩ hr.2)
    have hconst : ∫ _r in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), h (a + ((j + 1 : ℕ) : ℝ) * δ)
        = h (a + ((j + 1 : ℕ) : ℝ) * δ) * δ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      push_cast; ring
    exact hconst ▸ hmono
  have hsum_int : ∀ m ≤ M,
      ∑ j ∈ Finset.range m, ∫ r in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), h r
        = ∫ r in a..(a + (m : ℝ) * δ), h r := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hlo : a ≤ a + (k : ℝ) * δ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : a + (k : ℝ) * δ ≤ a + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
      have hhi : a + ((k + 1 : ℕ) : ℝ) * δ ≤ b := by
        have hnat : k + 1 ≤ M + 1 := hm.trans (Nat.le_succ M)
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hcancel : ((M + 1 : ℕ) : ℝ) * δ = b - a := by
          dsimp only [δ]; exact mul_div_cancel₀ _ hNpos.ne'
        nlinarith [mul_le_mul_of_nonneg_right hle hδnn]
      have hi1 := hint_all.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
        (by rw [uIcc_of_le hab]; exact ⟨hlo, hstep.trans hhi⟩))
      have hi2 := hint_all.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hab]; exact ⟨hlo, hstep.trans hhi⟩)
        (by rw [uIcc_of_le hab]; exact ⟨hlo.trans hstep, hhi⟩))
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  calc ∑ j ∈ Finset.range M, h (a + ((j + 1 : ℕ) : ℝ) * δ) * δ
      ≤ ∑ j ∈ Finset.range M, ∫ r in (a + (j : ℝ) * δ)..(a + ((j + 1 : ℕ) : ℝ) * δ), h r :=
        Finset.sum_le_sum hsub_le
    _ = ∫ r in a..(a + (M : ℝ) * δ), h r := hsum_int M le_rfl
    _ ≤ ∫ r in a..b, h r := by
        have hlo : a ≤ a + (M : ℝ) * δ := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
        have hhi : a + (M : ℝ) * δ ≤ b := by
          have hle : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
          have hcancel : ((M + 1 : ℕ) : ℝ) * δ = b - a := by
            dsimp only [δ]; exact mul_div_cancel₀ _ hNpos.ne'
          nlinarith [mul_le_mul_of_nonneg_right hle hδnn]
        have hi1 := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hab]; exact ⟨hlo, hhi⟩))
        have hi2 := hint_all.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hab]; exact ⟨hlo, hhi⟩) right_mem_uIcc)
        have htail : 0 ≤ ∫ r in (a + (M : ℝ) * δ)..b, h r :=
          intervalIntegral.integral_nonneg hhi (fun r hr => hnn r ⟨hlo.trans hr.1, hr.2⟩)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        linarith

/-- The running-sublevel EVI integrated while the trajectory lies in the observer ball.
The initial energy is finite, so the interval can start at zero. — codex -/
private theorem linear_sublevel_observer_integral {φ : X → EReal}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {m A B : ℝ} (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    {S : ℝ → X → X}
    (hS0 : ∀ z ∈ dom φ, S 0 z = z)
    (hS_semi : ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z))
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t => S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ dom φ) :
    let u := fun r ↦ S r x
    let f := fun r ↦ (1 / 2 : ℝ) * dist (u r) w ^ 2
    let Ew := (φ w).toReal - m
    let Mw := (3 / 2 : ℝ) * Ew + B / (2 * A)
    AntitoneOn (fun r ↦ (φ (u r)).toReal) (Ici 0) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ r ∈ Icc a b, f r ≤ 1 / (2 * A)) →
        f b - f a + (1 / 2 : ℝ) * ∫ r in a..b, ((φ (u r)).toReal - m) ≤ Mw * (b - a) := by
  intro u f Ew Mw
  have hsol := hS_sol x hx
  have hwm : m ≤ (φ w).toReal := by
    have h := hm w
    rwa [← coe_toReal_of_mem_dom hbot hw, EReal.coe_le_coe_iff] at h
  have hf_cont : ContinuousOn f (Ici 0) :=
    continuousOn_const.mul ((continuousOn_dist hsol.continuousOn continuousOn_const).pow 2)
  have hφ_ge (r : ℝ) (hr : 0 ≤ r) : m ≤ (φ (u r)).toReal := by
    have h := hm (u r)
    rwa [← coe_toReal_of_mem_dom hbot (hsol.mem_dom hr), EReal.coe_le_coe_iff] at h
  have hφ_anti : AntitoneOn (fun r => (φ (u r)).toReal) (Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have h := hsol.energy_antitone hbot hlsc (mem_Ici.mp hr₁) hle
    have h1 := coe_toReal_of_mem_dom hbot (hsol.mem_dom (mem_Ici.mp hr₁))
    have h2 := coe_toReal_of_mem_dom hbot (hsol.mem_dom (mem_Ici.mp hr₂))
    rw [← h1, ← h2] at h
    exact EReal.coe_le_coe_iff.mp h
  refine ⟨hφ_anti, ?_⟩
  · intro a b ha hab hf_le
    rcases hab.eq_or_lt with rfl | hab_lt
    · simp
    let c : ℝ → ℝ := fun r => max (φ (u r)).toReal (φ w).toReal
    let hlam : ℝ → ℝ := fun r => -lamc (c r)
    have hc_ge_m : ∀ r ≥ 0, m ≤ c r := fun r hr => (hφ_ge r hr).trans (le_max_left _ _)
    have hc_anti : AntitoneOn c (Ici 0) := fun r₁ hr₁ r₂ hr₂ hle =>
      max_le_max (hφ_anti hr₁ hr₂ hle) le_rfl
    have hhlam_anti : AntitoneOn hlam (Icc a b) := fun r₁ hr₁ r₂ hr₂ hle =>
      neg_le_neg (hlam_anti (hc_anti (ha.trans hr₁.1) (ha.trans hr₂.1) hle))
    have hhlam_nn : ∀ r ∈ Icc a b, 0 ≤ hlam r := fun r _ => neg_nonneg.mpr (hlam_nonpos _)
    have hint_φ : IntervalIntegrable (fun r => (φ (u r)).toReal) volume a b := by
      have h1 : AntitoneOn (fun r => (φ (u r)).toReal) (uIcc a b) := by
        rw [uIcc_of_le hab]; exact hφ_anti.mono (fun r hr => ha.trans hr.1)
      exact h1.intervalIntegrable
    have hint_f : IntervalIntegrable f volume a b :=
      (hf_cont.mono (fun r hr => ha.trans hr.1)).intervalIntegrable_of_Icc hab
    have hint_hlam : IntervalIntegrable hlam volume a b := by
      rw [← uIcc_of_le hab] at hhlam_anti
      exact hhlam_anti.intervalIntegrable
    have hN_bound : ∀ N : ℕ, 0 < N →
        f b - f a + ∫ r in a..b, ((φ (u r)).toReal - m) ≤
          (b - a) * Ew + (1 / (2 * A)) * (hlam a * ((b - a) / (N : ℝ)) + ∫ r in a..b, hlam r) := by
      intro N hN
      let δ : ℝ := (b - a) / (N : ℝ)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hδpos : 0 < δ := div_pos (sub_pos.mpr hab_lt) hNpos
      have hstep_evi : ∀ k ∈ Finset.range N,
          f (a + ((k + 1 : ℕ) : ℝ) * δ) - f (a + (k : ℝ) * δ)
            + ∫ r in (a + (k : ℝ) * δ)..(a + ((k + 1 : ℕ) : ℝ) * δ), ((φ (u r)).toReal - m)
          ≤ δ * Ew + (1 / (2 * A)) * (hlam (a + (k : ℝ) * δ) * δ) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        set rk : ℝ := a + (k : ℝ) * δ with hrk_def
        set rk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * δ with hrk1_def
        have hrk_ge : a ≤ rk := by dsimp only [rk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hrk_nn : 0 ≤ rk := ha.trans hrk_ge
        have hrk1_eq : rk1 = rk + δ := by dsimp only [rk, rk1]; push_cast; ring
        have hrk1_le : rk1 ≤ b := by
          have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkN
          have hcancel : (N : ℝ) * δ = b - a := mul_div_cancel₀ _ hNpos.ne'
          dsimp only [rk1]; nlinarith [mul_le_mul_of_nonneg_right hle hδpos.le]
        have hy_dom : u rk ∈ dom φ := hsol.mem_dom hrk_nn
        have hsol_y := hS_sol (u rk) hy_dom
        have hck_y : φ (S 0 (u rk)) ≤ ((c rk : ℝ) : EReal) := by
          rw [hS0 (u rk) hy_dom, ← coe_toReal_of_mem_dom hbot hy_dom]
          exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
        have hck_w : w ∈ sublevel φ (c rk) := by
          show φ w ≤ ((c rk : ℝ) : EReal)
          rw [← coe_toReal_of_mem_dom hbot hw]
          exact EReal.coe_le_coe_iff.mpr (le_max_right _ _)
        have hevi := hsol_y.evi (c rk) hck_y w hck_w 0 δ le_rfl hδpos
        unfold EVIInequality at hevi
        dsimp only at hevi
        have hshift_eq : ∀ s : ℝ, 0 ≤ s → S s (u rk) = u (s + rk) := fun s hs =>
          (hS_semi x hx rk hrk_nn s hs).symm
        have heq_end : S δ (u rk) = u rk1 := by rw [hshift_eq δ hδpos.le, hrk1_eq, add_comm]
        have heq_start : S 0 (u rk) = u rk := hS0 (u rk) hy_dom
        have hint_shift :
            ∫ s in (0 : ℝ)..δ, ((φ (S s (u rk))).toReal + lamc (c rk) / 2 * dist (S s (u rk)) w ^ 2)
            = ∫ r in rk..rk1, ((φ (u r)).toReal + lamc (c rk) / 2 * dist (u r) w ^ 2) := by
          have h1 : ∫ s in (0 : ℝ)..δ, ((φ (S s (u rk))).toReal + lamc (c rk) / 2 * dist (S s (u rk)) w ^ 2)
              = ∫ s in (0 : ℝ)..δ, ((φ (u (s + rk))).toReal + lamc (c rk) / 2 * dist (u (s + rk)) w ^ 2) :=
            intervalIntegral.integral_congr (fun s hs => by
              rw [uIcc_of_le hδpos.le] at hs
              rw [hshift_eq s hs.1])
          rw [h1, intervalIntegral.integral_comp_add_right
            (fun r => (φ (u r)).toReal + lamc (c rk) / 2 * dist (u r) w ^ 2) rk]
          simp only [zero_add, add_comm δ rk, ← hrk1_eq]
        rw [heq_end, heq_start, hint_shift] at hevi
        have hφ_int_k : IntervalIntegrable (fun r => (φ (u r)).toReal) volume rk rk1 :=
          hint_φ.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact ⟨hrk_ge, by linarith⟩)
            (by rw [uIcc_of_le hab]; exact ⟨by linarith, hrk1_le⟩))
        have hf_int_k : IntervalIntegrable f volume rk rk1 :=
          hint_f.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact ⟨hrk_ge, by linarith⟩)
            (by rw [uIcc_of_le hab]; exact ⟨by linarith, hrk1_le⟩))
        have hlamf_int_k : IntervalIntegrable (fun r => lamc (c rk) * f r) volume rk rk1 :=
          hf_int_k.const_mul (lamc (c rk))
        have hrewrite :
            ∫ r in rk..rk1, ((φ (u r)).toReal + lamc (c rk) / 2 * dist (u r) w ^ 2)
            = (∫ r in rk..rk1, (φ (u r)).toReal) + lamc (c rk) * ∫ r in rk..rk1, f r := by
          have hcongr : (fun r => (φ (u r)).toReal + lamc (c rk) / 2 * dist (u r) w ^ 2)
              = (fun r => (φ (u r)).toReal + lamc (c rk) * f r) := by
            ext r; dsimp only [f]; ring
          rw [hcongr, intervalIntegral.integral_add hφ_int_k hlamf_int_k,
            intervalIntegral.integral_const_mul]
        rw [hrewrite] at hevi
        have hsub_m : ∫ r in rk..rk1, ((φ (u r)).toReal - m) = (∫ r in rk..rk1, (φ (u r)).toReal) - m * δ := by
          rw [intervalIntegral.integral_sub hφ_int_k intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, hrk1_eq, add_sub_cancel_left]
          ring
        have hf_bound_k : ∫ r in rk..rk1, f r ≤ (1 / (2 * A)) * δ := by
          have hmono := intervalIntegral.integral_mono_on (by linarith : rk ≤ rk1) hf_int_k
            intervalIntegrable_const (fun r hr => hf_le r ⟨hrk_ge.trans hr.1, hr.2.trans hrk1_le⟩)
          have hsub : rk1 - rk = δ := by linarith
          rw [intervalIntegral.integral_const, smul_eq_mul, hsub] at hmono
          linarith only [hmono]
        have hneg_lam : 0 ≤ hlam rk := neg_nonneg.mpr (hlam_nonpos _)
        have hmul_f : hlam rk * ∫ r in rk..rk1, f r ≤ hlam rk * ((1 / (2 * A)) * δ) :=
          mul_le_mul_of_nonneg_left hf_bound_k hneg_lam
        dsimp only [f, Ew, hlam] at hevi hsub_m hmul_f ⊢
        linarith only [hevi, hsub_m, hmul_f]
      have hsum_f : ∑ k ∈ Finset.range N, (f (a + ((k + 1 : ℕ) : ℝ) * δ) - f (a + (k : ℝ) * δ))
          = f b - f a := by
        rw [Finset.sum_range_sub (fun k => f (a + (k : ℝ) * δ)) N]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hcancel : (N : ℝ) * δ = b - a := mul_div_cancel₀ _ hNpos.ne'
        rw [hcancel, add_sub_cancel]
      have hsum_int : ∀ n ≤ N,
          ∑ k ∈ Finset.range n, ∫ r in (a + (k : ℝ) * δ)..(a + ((k + 1 : ℕ) : ℝ) * δ), ((φ (u r)).toReal - m)
            = ∫ r in a..(a + (n : ℝ) * δ), ((φ (u r)).toReal - m) := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
          have hlo : a ≤ a + (k : ℝ) * δ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hstep : a + (k : ℝ) * δ ≤ a + ((k + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
          have hhi : a + ((k + 1 : ℕ) : ℝ) * δ ≤ b := by
            have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
            have hcancel : (N : ℝ) * δ = b - a := mul_div_cancel₀ _ hNpos.ne'
            nlinarith [mul_le_mul_of_nonneg_right hle hδpos.le]
          have hi_sub : IntervalIntegrable (fun r => (φ (u r)).toReal - m) volume a b :=
            hint_φ.sub intervalIntegrable_const
          have hi1 := hi_sub.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (by rw [uIcc_of_le hab]; exact ⟨hlo, hstep.trans hhi⟩))
          have hi2 := hi_sub.mono_set (uIcc_subset_uIcc
            (by rw [uIcc_of_le hab]; exact ⟨hlo, hstep.trans hhi⟩)
            (by rw [uIcc_of_le hab]; exact ⟨hlo.trans hstep, hhi⟩))
          exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsum_tot := Finset.sum_le_sum hstep_evi
      rw [Finset.sum_add_distrib, hsum_f, hsum_int N le_rfl,
        show (N : ℝ) * δ = b - a by exact mul_div_cancel₀ _ hNpos.ne', add_sub_cancel,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, show (N : ℝ) * δ = b - a by exact mul_div_cancel₀ _ hNpos.ne',
        ← Finset.mul_sum] at hsum_tot
      have hriem := antitone_step_sum_le_integral hab hhlam_nn hhlam_anti hN
      have hriem' : (1 / (2 * A)) * ∑ k ∈ Finset.range N, hlam (a + (k : ℝ) * δ) * δ
          ≤ (1 / (2 * A)) * (hlam a * δ + ∫ r in a..b, hlam r) :=
        mul_le_mul_of_nonneg_left hriem (by positivity)
      exact hsum_tot.trans (by linarith only [hriem'])
    -- Pass `N → ∞` to drop the `O(1/N)` term.
    have hlim : Tendsto (fun N : ℕ =>
        (b - a) * Ew + (1 / (2 * A)) * (hlam a * ((b - a) / ((N : ℝ) + 1)) + ∫ r in a..b, hlam r))
        atTop (𝓝 ((b - a) * Ew + (1 / (2 * A)) * (0 + ∫ r in a..b, hlam r))) := by
      have h0 : Tendsto (fun N : ℕ => (b - a) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
      have h1 : Tendsto (fun N : ℕ => hlam a * ((b - a) / ((N : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul h0
      exact tendsto_const_nhds.add ((h1.add tendsto_const_nhds).const_mul (1 / (2 * A)))
    have h_int_ineq : f b - f a + ∫ r in a..b, ((φ (u r)).toReal - m) ≤
        (b - a) * Ew + (1 / (2 * A)) * ∫ r in a..b, hlam r := by
      have hle := ge_of_tendsto hlim (Eventually.of_forall fun N => by
        have h := hN_bound (N + 1) (Nat.succ_pos N)
        simpa only [Nat.cast_add, Nat.cast_one] using h)
      simpa only [zero_add] using hle
    -- Apply linear growth `hlam r ≤ A * ((φ(u r) - m) + Ew) + B`.
    have hlin_int : ∫ r in a..b, hlam r ≤
        A * (∫ r in a..b, ((φ (u r)).toReal - m)) + (A * Ew + B) * (b - a) := by
      have hpt : ∀ r ∈ Icc a b, hlam r ≤ A * ((φ (u r)).toReal - m) + (A * Ew + B) := by
        intro r hr
        have h1 := hlam_lin (c r) (hc_ge_m r (ha.trans hr.1))
        have hcr : c r - m ≤ ((φ (u r)).toReal - m) + Ew := by
          dsimp only [c, Ew]
          have hφnn : 0 ≤ (φ (u r)).toReal - m := sub_nonneg.mpr (hφ_ge r (ha.trans hr.1))
          exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
        dsimp only [hlam]
        nlinarith
      have hi_rhs : IntervalIntegrable (fun r => A * ((φ (u r)).toReal - m) + (A * Ew + B)) volume a b :=
        ((hint_φ.sub intervalIntegrable_const).const_mul A).add intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on hab hint_hlam hi_rhs hpt
      rw [intervalIntegral.integral_add ((hint_φ.sub intervalIntegrable_const).const_mul A) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith only [hmono]
    have hscaled : (1 / (2 * A)) * ∫ r in a..b, hlam r ≤
        (1 / 2 : ℝ) * (∫ r in a..b, ((φ (u r)).toReal - m)) + ((1 / 2 : ℝ) * Ew + B / (2 * A)) * (b - a) := by
      have h1 := mul_le_mul_of_nonneg_left hlin_int (by positivity : 0 ≤ 1 / (2 * A))
      have h2 : (1 / (2 * A)) * (A * (∫ r in a..b, ((φ (u r)).toReal - m)) + (A * Ew + B) * (b - a))
          = (1 / 2 : ℝ) * (∫ r in a..b, ((φ (u r)).toReal - m)) + ((1 / 2 : ℝ) * Ew + B / (2 * A)) * (b - a) := by
        field_simp [hA.ne']
      linarith only [h1, h2]
    dsimp only [Mw]
    linarith only [h_int_ineq, hscaled]

/-- **Theorem 4.3 (Step 1 — Local `L¹` energy bound & `O(1/t)` energy smoothing for linear sublevel
semiconvexity, formalised outright on canonical `EVIPaper.Sec8.IsSublevelSolution`).**
Under a global lower bound `φ ≥ m` and linear growth `0 ≤ -λ_c ≤ A(c - m) + B` (`A > 0, B ≥ 0`),
on every ball `½ d(x, w)² ≤ 1/(4A)` around any `w ∈ dom φ`, putting
`Ew := φ(w) - m`, `Mw := (3/2) Ew + B/(2A)`, `t0 := 1/(8 A (Mw + 1))`, every trajectory `S_t x`
satisfies on `[0, t0]`:
1. `½ d(S_t x, w)² ≤ 3/(8A)` for all `t ∈ [0, t0]`;
2. `∫_a^b (φ(S_r x) - m) dr ≤ 3/(4A)` for all `0 < a ≤ b ≤ t0`;
3. `φ(S_t x) - m ≤ 1/(2 A t) + 2 Mw` for all `t ∈ (0, t0]`;
4. `S_{t0} x ∈ sublevel φ (m + (6 Mw + 4))`. -/
theorem linear_sublevel_local_energy_bound {φ : X → EReal}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {m A B : ℝ} (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A) (hB : 0 ≤ B)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    {S : ℝ → X → X}
    (hS0 : ∀ z ∈ dom φ, S 0 z = z)
    (hS_semi : ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z))
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t => S t z))
    {w : X} (hw : w ∈ dom φ) :
    let Ew : ℝ := (φ w).toReal - m
    let Mw : ℝ := (3 / 2 : ℝ) * Ew + B / (2 * A)
    let t0 : ℝ := 1 / (8 * A * (Mw + 1))
    0 < t0 ∧ 0 ≤ Mw ∧
    ∀ x ∈ dom φ, (1 / 2 : ℝ) * dist x w ^ 2 ≤ 1 / (4 * A) →
      (∀ t ∈ Icc (0 : ℝ) t0, (1 / 2 : ℝ) * dist (S t x) w ^ 2 ≤ 3 / (8 * A)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ t0 →
        ∫ r in a..b, ((φ (S r x)).toReal - m) ≤ 3 / (4 * A)) ∧
      (∀ t ∈ Ioc (0 : ℝ) t0, (φ (S t x)).toReal - m ≤ 1 / (2 * A * t) + 2 * Mw) ∧
      S t0 x ∈ sublevel φ (m + (6 * Mw + 4)) := by
  intro Ew Mw t0
  have hcoe_le : ∀ {z : X}, z ∈ dom φ → m ≤ (φ z).toReal := fun {z} hz => by
    have h := hm z
    rw [← coe_toReal_of_mem_dom hbot hz, EReal.coe_le_coe_iff] at h
    exact h
  have hEw_nn : 0 ≤ Ew := by
    dsimp only [Ew]
    linarith [hcoe_le hw]
  have hMw_nn : 0 ≤ Mw := by dsimp only [Mw]; positivity
  have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
  refine ⟨ht0_pos, hMw_nn, fun x hx hxw => ?_⟩
  have hsol := hS_sol x hx
  let u : ℝ → X := fun r => S r x
  let f : ℝ → ℝ := fun r => (1 / 2 : ℝ) * dist (u r) w ^ 2
  have hf_cont : ContinuousOn f (Ici 0) :=
    continuousOn_const.mul ((continuousOn_dist hsol.continuousOn continuousOn_const).pow 2)
  have hf0 : f 0 ≤ 1 / (4 * A) := by
    dsimp only [f, u]; rw [hS0 x hx]; exact hxw
  have hφ_ge : ∀ r ≥ 0, m ≤ (φ (u r)).toReal := fun r hr =>
    hcoe_le (hsol.mem_dom hr)
  obtain ⟨hφ_anti, hcore⟩ := linear_sublevel_observer_integral hbot hlsc hm hA
    hlam_anti hlam_nonpos hlam_lin hS0 hS_semi hS_sol hw hx
  change ∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ r ∈ Icc a b, f r ≤ 1 / (2 * A)) →
    f b - f a + (1 / 2 : ℝ) * ∫ r in a..b, ((φ (u r)).toReal - m) ≤ Mw * (b - a) at hcore
  -- Bootstrap: show `f t < 1/(2A)` for ALL `t ∈ [0, t0]`.
  have hf_lt : ∀ t ∈ Icc (0 : ℝ) t0, f t < 1 / (2 * A) := by
    by_contra hnot
    push Not at hnot
    let S_bad : Set ℝ := {t ∈ Icc (0 : ℝ) t0 | 1 / (2 * A) ≤ f t}
    have hS_ne : S_bad.Nonempty := by
      obtain ⟨t, ht, hft⟩ := hnot
      exact ⟨t, ht, hft⟩
    have hS_bdd : BddBelow S_bad := ⟨0, fun t ht => ht.1.1⟩
    let tstar : ℝ := sInf S_bad
    have htstar_mem : tstar ∈ S_bad := by
      have hclosed : IsClosed S_bad := by
        have hsub : S_bad = Icc 0 t0 ∩ f ⁻¹' Ici (1 / (2 * A)) := rfl
        rw [hsub]
        exact (hf_cont.mono (fun r hr => hr.1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact hclosed.csInf_mem hS_ne hS_bdd
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with h0 | hpos
      · exfalso
        have h1 : 1 / (2 * A) ≤ f 0 := by rw [h0]; exact htstar_mem.2
        have h2 : 1 / (4 * A) < 1 / (2 * A) := by
          have : 0 < 1 / (4 * A) := by positivity
          have : 1 / (2 * A) = 2 * (1 / (4 * A)) := by field_simp [hA.ne']; ring
          linarith
        linarith
      · exact hpos
    have hfb_le : ∀ a b : ℝ, 0 < a → a ≤ b → b < tstar → f b ≤ f a + Mw * (b - a) := by
      intro a b ha hab hbt
      have hlt_on : ∀ r ∈ Icc a b, f r ≤ 1 / (2 * A) := by
        intro r hr
        by_contra hgt
        push Not at hgt
        have hr_bad : r ∈ S_bad := ⟨⟨ha.le.trans hr.1, (hr.2.trans hbt.le).trans htstar_mem.1.2⟩, hgt.le⟩
        have hle : tstar ≤ r := csInf_le hS_bdd hr_bad
        linarith [hr.2]
      have hc := hcore a b ha.le hab hlt_on
      have hint_nn : 0 ≤ ∫ r in a..b, ((φ (u r)).toReal - m) :=
        intervalIntegral.integral_nonneg hab (fun r hr => sub_nonneg.mpr (hφ_ge r (ha.le.trans hr.1)))
      linarith
    have hf_le_zero : ∀ b : ℝ, 0 < b → b < tstar → f b ≤ f 0 + Mw * b := by
      intro b hb hbt
      have hlim : Tendsto (fun a : ℝ => f a + Mw * (b - a)) (𝓝[>] 0) (𝓝 (f 0 + Mw * (b - 0))) := by
        have hfa : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
          (hf_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        exact hfa.add ((tendsto_const_nhds.sub hid).const_mul Mw)
      rw [sub_zero] at hlim
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with a ha0 hab
      exact hfb_le a b ha0 hab.le hbt
    have hf_tstar_le : f tstar ≤ f 0 + Mw * tstar := by
      have hlimL' : Tendsto f (𝓝[<] tstar) (𝓝 (f tstar)) := by
        have hmem : Ioo (0 : ℝ) tstar ∈ 𝓝[<] tstar :=
          inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds htstar_pos)) self_mem_nhdsWithin
        exact ((hf_cont tstar (mem_Ici.mpr htstar_pos.le)).mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset hmem (fun r hr => hr.1.le)))))
      have hlimR : Tendsto (fun b : ℝ => f 0 + Mw * b) (𝓝[<] tstar) (𝓝 (f 0 + Mw * tstar)) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul Mw)
      apply le_of_tendsto_of_tendsto hlimL' hlimR
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htstar_pos), self_mem_nhdsWithin] with b hb0 hbt
      exact hf_le_zero b hb0 hbt
    have hMwt0 : Mw * tstar < 1 / (8 * A) := by
      have h1 : Mw * tstar ≤ Mw * t0 := mul_le_mul_of_nonneg_left htstar_mem.1.2 hMw_nn
      have h2 : Mw * t0 < 1 / (8 * A) := by
        dsimp only [t0]
        have hden : 0 < 8 * A * (Mw + 1) := by positivity
        rw [mul_one_div, div_lt_div_iff₀ hden (by positivity : 0 < 8 * A)]
        nlinarith
      linarith
    have hcontra : 1 / (2 * A) < 1 / (2 * A) := by
      have h1 : 1 / (2 * A) ≤ f tstar := htstar_mem.2
      have h2 : 1 / (4 * A) + 1 / (8 * A) < 1 / (2 * A) := by
        have : 0 < 1 / (8 * A) := by positivity
        have : 1 / (4 * A) = 2 * (1 / (8 * A)) := by field_simp [hA.ne']; ring
        have : 1 / (2 * A) = 4 * (1 / (8 * A)) := by field_simp [hA.ne']; ring
        linarith
      linarith
    exact lt_irrefl _ hcontra
  -- Now `f r < 1/(2A)` on ALL of `[0, t0]`, so `hcore` holds on ALL `[a, b] ⊂ (0, t0]`.
  have hfb_t0 : ∀ b ∈ Icc (0 : ℝ) t0, f b ≤ f 0 + Mw * b := by
    intro b hb
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · simp
    have hlim : Tendsto (fun a : ℝ => f a + Mw * (b - a)) (𝓝[>] 0) (𝓝 (f 0 + Mw * (b - 0))) := by
      have hfa : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
        (hf_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hid : Tendsto (fun a : ℝ => a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      exact hfa.add ((tendsto_const_nhds.sub hid).const_mul Mw)
    rw [sub_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb_pos)] with a ha0 hab
    have hc := hcore a b ha0.le hab.le (fun r hr => (hf_lt r ⟨ha0.le.trans hr.1, hr.2.trans hb.2⟩).le)
    have hint_nn : 0 ≤ ∫ r in a..b, ((φ (u r)).toReal - m) :=
      intervalIntegral.integral_nonneg hab.le (fun r hr => sub_nonneg.mpr (hφ_ge r (ha0.le.trans hr.1)))
    linarith
  have h1 : ∀ t ∈ Icc (0 : ℝ) t0, f t ≤ 3 / (8 * A) := by
    intro t ht
    have hle := hfb_t0 t ht
    have hMwt : Mw * t ≤ 1 / (8 * A) := by
      have h1' : Mw * t ≤ Mw * t0 := mul_le_mul_of_nonneg_left ht.2 hMw_nn
      have h2' : Mw * t0 ≤ 1 / (8 * A) := by
        dsimp only [t0]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have heq : 1 / (4 * A) + 1 / (8 * A) = 3 / (8 * A) := by field_simp [hA.ne']; ring
    linarith
  have h2 : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ t0 →
      ∫ r in a..b, ((φ (u r)).toReal - m) ≤ 3 / (4 * A) := by
    intro a b ha hab hbt0
    have hc := hcore a b ha.le hab (fun r hr => (hf_lt r ⟨ha.le.trans hr.1, hr.2.trans hbt0⟩).le)
    have hfa := hfb_t0 a ⟨ha.le, hab.trans hbt0⟩
    have hfb_nn : 0 ≤ f b := by dsimp only [f]; positivity
    have hMwb : Mw * b ≤ 1 / (8 * A) := by
      have h1' : Mw * b ≤ Mw * t0 := mul_le_mul_of_nonneg_left hbt0 hMw_nn
      have h2' : Mw * t0 ≤ 1 / (8 * A) := by
        dsimp only [t0]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have heq : 2 * (1 / (4 * A) + 1 / (8 * A)) = 3 / (4 * A) := by field_simp [hA.ne']; ring
    linarith
  have h3 : ∀ t ∈ Ioc (0 : ℝ) t0, (φ (u t)).toReal - m ≤ 1 / (2 * A * t) + 2 * Mw := by
    intro t ht
    have hbound : ∀ a ∈ Ioo (0 : ℝ) t, (t - a) * ((φ (u t)).toReal - m) ≤ 1 / (2 * A) + 2 * Mw * t := by
      intro a ha
      have hc := hcore a t ha.1.le ha.2.le (fun r hr => (hf_lt r ⟨ha.1.le.trans hr.1, hr.2.trans ht.2⟩).le)
      have hfa := hfb_t0 a ⟨ha.1.le, ha.2.le.trans ht.2⟩
      have hft_nn : 0 ≤ f t := by dsimp only [f]; positivity
      have hint_le : ∫ r in a..t, ((φ (u r)).toReal - m) ≤ 1 / (2 * A) + 2 * Mw * t := by
        have heq : 2 * (1 / (4 * A)) = 1 / (2 * A) := by field_simp [hA.ne']; ring
        linarith
      have hint_φ : IntervalIntegrable (fun r => (φ (u r)).toReal - m) volume a t := by
        have hanti' : AntitoneOn (fun r => (φ (u r)).toReal) (uIcc a t) := by
          rw [uIcc_of_le ha.2.le]; exact hφ_anti.mono (fun r hr => ha.1.le.trans hr.1)
        exact hanti'.intervalIntegrable.sub intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on ha.2.le intervalIntegrable_const hint_φ
        (fun r hr => sub_le_sub_right (hφ_anti (ha.1.le.trans hr.1) ht.1.le hr.2) m)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans hint_le
    have hlimL : Tendsto (fun a : ℝ => (t - a) * ((φ (u t)).toReal - m)) (𝓝[>] 0)
        (𝓝 ((t - 0) * ((φ (u t)).toReal - m))) :=
      ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _)
    rw [sub_zero] at hlimL
    have htle : t * ((φ (u t)).toReal - m) ≤ 1 / (2 * A) + 2 * Mw * t := by
      apply le_of_tendsto hlimL
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with a ha0 hat
      exact hbound a ⟨ha0, hat⟩
    rw [← le_div_iff₀' ht.1] at htle
    have heq : (1 / (2 * A) + 2 * Mw * t) / t = 1 / (2 * A * t) + 2 * Mw := by
      field_simp [hA.ne', ht.1.ne']
    linarith only [htle, heq]
  have h4 : u t0 ∈ sublevel φ (m + (6 * Mw + 4)) := by
    show φ (u t0) ≤ ((m + (6 * Mw + 4) : ℝ) : EReal)
    rw [← coe_toReal_of_mem_dom hbot (hsol.mem_dom ht0_pos.le), EReal.coe_le_coe_iff]
    have h := h3 t0 ⟨ht0_pos, le_rfl⟩
    have hinv : 1 / (2 * A * t0) = 4 * (Mw + 1) := by
      dsimp only [t0]; field_simp [hA.ne', (show Mw + 1 ≠ 0 by linarith)]; ring
    linarith only [h, hinv]
  exact ⟨h1, h2, h3, h4⟩

/-- While the terminal energy exceeds the observer threshold, the excess is paid for by
a decrease in squared distance to the observer. — codex -/
theorem linear_sublevel_observer_descent {φ : X → EReal}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {m A B : ℝ} (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B) {S : ℝ → X → X}
    (hS0 : ∀ z ∈ dom φ, S 0 z = z)
    (hS_semi : ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z))
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ dom φ) (hxw : dist x w ^ 2 < 1 / A)
    {t : ℝ} (ht : 0 < t)
    (hhigh : 2 * (3 / 2 * ((φ w).toReal - m) + B / (2 * A)) < (φ (S t x)).toReal - m) :
    dist (S t x) w ^ 2 + t * ((φ (S t x)).toReal - m -
      2 * (3 / 2 * ((φ w).toReal - m) + B / (2 * A))) ≤ dist x w ^ 2 := by
  let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
  let e := (φ (S t x)).toReal - m
  change 2 * M < e at hhigh
  let f := fun r ↦ (1 / 2 : ℝ) * dist (S r x) w ^ 2
  let R := 1 / (2 * A)
  have hf : ContinuousOn f (Ici 0) :=
    continuousOn_const.mul ((continuousOn_dist (hS_sol x hx).continuousOn continuousOn_const).pow 2)
  have hf0 : f 0 = (1 / 2 : ℝ) * dist x w ^ 2 := by simp only [f, hS0 x hx]
  have hstart : f 0 < R := by
    rw [hf0]
    calc 1 / 2 * dist x w ^ 2 < 1 / 2 * (1 / A) := by linarith
      _ = R := by dsimp only [R]; ring
  obtain ⟨hanti, hcore⟩ := linear_sublevel_observer_integral hbot hlsc hm hA
    hlam_anti hlam_nonpos hlam_lin hS0 hS_semi hS_sol hw hx
  -- While the distance stays below the threshold, the terminal energy bounds the integral below.
  have hbound {b : ℝ} (hb : b ∈ Icc 0 t) (hr : ∀ r ∈ Icc 0 b, f r ≤ R) :
      f b - f 0 + (1 / 2 : ℝ) * (b * e) ≤ M * b := by
    have h := hcore 0 b le_rfl hb.1 hr
    have hanti' : AntitoneOn (fun r ↦ (φ (S r x)).toReal) (uIcc 0 b) := by
      rw [uIcc_of_le hb.1]
      exact hanti.mono fun r hr ↦ hr.1
    have hi : IntervalIntegrable (fun r ↦ (φ (S r x)).toReal - m) volume 0 b :=
      hanti'.intervalIntegrable.sub intervalIntegrable_const
    have hlo := intervalIntegral.integral_mono_on hb.1 (intervalIntegrable_const (c := e)) hi
      (fun r hr ↦ sub_le_sub_right (hanti hr.1 ht.le (hr.2.trans hb.2)) m)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo
    change f b - f 0 + 1 / 2 * ∫ r in (0 : ℝ)..b, ((φ (S r x)).toReal - m) ≤ M * (b - 0) at h
    linarith only [hlo, h]
  -- A first crossing would imply that the half squared distance had already fallen.
  have hstay : ∀ r ∈ Icc 0 t, f r ≤ R := by
    by_contra! hbad
    obtain ⟨r, hr, hgt⟩ := hbad
    have crossing {b : ℝ} (hb : 0 ≤ b) (hfb : R ≤ f b) : ∃ s ∈ Icc 0 b, f s = R :=
      intermediate_value_Icc hb (hf.mono fun _ hs ↦ hs.1) ⟨hstart.le, hfb⟩
    obtain ⟨s, hs, hsR⟩ := crossing hr.1 hgt.le
    let hits := Icc 0 t ∩ f ⁻¹' ({R} : Set ℝ)
    have hn : hits.Nonempty := ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, hsR⟩
    have hlo : BddBelow hits := ⟨0, fun _ h ↦ h.1.1⟩
    have hclosed : IsClosed hits :=
      (hf.mono fun _ hs ↦ hs.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hfirst := hclosed.csInf_mem hn hlo
    have heq : f (sInf hits) = R := hfirst.2
    have hbefore : ∀ u ∈ Icc 0 (sInf hits), f u ≤ R := by
      intro u hu
      by_contra! hgu
      obtain ⟨v, hv, hvR⟩ := crossing hu.1 hgu.le
      have hvhits : v ∈ hits := ⟨⟨hv.1, hv.2.trans (hu.2.trans hfirst.1.2)⟩, hvR⟩
      have hequal : v = u := le_antisymm hv.2 (hu.2.trans (csInf_le hlo hvhits))
      exact hgu.ne' (hequal ▸ hvR)
    have hle := hbound hfirst.1 hbefore
    rw [heq] at hle
    nlinarith only [hle, hstart, mul_nonneg hfirst.1.1 (sub_nonneg.mpr hhigh.le)]
  have hle := hbound ⟨ht.le, le_rfl⟩ hstay
  rw [hf0] at hle
  change (1 / 2 : ℝ) * dist (S t x) w ^ 2 - 1 / 2 * dist x w ^ 2 +
    1 / 2 * (t * e) ≤ M * t at hle
  change dist (S t x) w ^ 2 + t * (e - 2 * M) ≤ dist x w ^ 2
  linarith only [hle]

/-- For finite-energy data, the distance to the observer controls the energy at every positive
time on the open ball of squared radius `1 / A`. — codex -/
theorem linear_sublevel_all_time_energy_bound {φ : X → EReal}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {m A B : ℝ} (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B) {S : ℝ → X → X}
    (hS0 : ∀ z ∈ dom φ, S 0 z = z)
    (hS_semi : ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z))
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ dom φ) (hxw : dist x w ^ 2 < 1 / A)
    {t : ℝ} (ht : 0 < t) :
    (φ (S t x)).toReal - m ≤
      2 * (3 / 2 * ((φ w).toReal - m) + B / (2 * A)) + dist x w ^ 2 / t := by
  let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
  let e := (φ (S t x)).toReal - m
  change e ≤ 2 * M + dist x w ^ 2 / t
  by_cases hlow : e ≤ 2 * M
  · exact hlow.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ht.le))
  have h := linear_sublevel_observer_descent hbot hlsc hm hA hlam_anti hlam_nonpos
    hlam_lin hS0 hS_semi hS_sol hw hx hxw ht (lt_of_not_ge hlow)
  change dist (S t x) w ^ 2 + t * (e - 2 * M) ≤ dist x w ^ 2 at h
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ ht).2 (by nlinarith [sq_nonneg (dist (S t x) w)]))

/-- **Theorem 4.3 (Step 2 — Uniform local Lipschitz stability on balls around any `w ∈ dom φ`,
independent of initial energies).** -/
theorem linear_sublevel_local_lipschitz {φ : X → EReal}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {m A B : ℝ} (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A) (hB : 0 ≤ B)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    {S : ℝ → X → X}
    (hS0 : ∀ z ∈ dom φ, S 0 z = z)
    (hS_semi : ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z))
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t => S t z))
    {w : X} (hw : w ∈ dom φ) :
    let Ew : ℝ := (φ w).toReal - m
    let Mw : ℝ := (3 / 2 : ℝ) * Ew + B / (2 * A)
    let t0 : ℝ := 1 / (8 * A * (Mw + 1))
    let Kw : ℝ → ℝ := fun t => Real.exp (7 / 4 + (-lamc (m + (6 * Mw + 4))) * max (t - t0) 0)
    MonotoneOn Kw (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ Kw t) ∧
    ∀ x ∈ dom φ, ∀ y ∈ dom φ,
      (1 / 2 : ℝ) * dist x w ^ 2 ≤ 1 / (4 * A) →
      (1 / 2 : ℝ) * dist y w ^ 2 ≤ 1 / (4 * A) →
      ∀ t ≥ 0, dist (S t x) (S t y) ≤ Kw t * dist x y := by
  intro Ew Mw t0 Kw
  have hloc := linear_sublevel_local_energy_bound hbot hlsc hm hA hB hlam_anti hlam_nonpos
    hlam_lin hS0 hS_semi hS_sol hw
  rcases hloc with ⟨ht0_pos, hMw_nn, hball⟩
  have hlamC_nn : 0 ≤ -lamc (m + (6 * Mw + 4)) := neg_nonneg.mpr (hlam_nonpos _)
  have hKw_mono : MonotoneOn Kw (Ici 0) := by
    intro t₁ _ t₂ _ hle
    dsimp only [Kw]
    apply Real.exp_le_exp.mpr
    have hmax : max (t₁ - t0) 0 ≤ max (t₂ - t0) 0 := max_le_max (by linarith) le_rfl
    nlinarith
  have hKw_nn : ∀ t ≥ 0, 0 ≤ Kw t := fun t _ => (Real.exp_pos _).le
  refine ⟨hKw_mono, hKw_nn, fun x hx y hy hxw hyw t ht => ?_⟩
  have hx_est := hball x hx hxw
  have hy_est := hball y hy hyw
  have hsol_x := hS_sol x hx
  have hsol_y := hS_sol y hy
  -- First prove `dist (S t x) (S t y) ≤ exp(7/4) * dist x y` for all `t ∈ [0, t0]`.
  have hshort : ∀ s ∈ Icc (0 : ℝ) t0, dist (S s x) (S s y) ≤ Real.exp (7 / 4) * dist x y := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hS0 x hx, hS0 y hy]
      have h1 : (1 : ℝ) ≤ Real.exp (7 / 4) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
      nlinarith [dist_nonneg (x := x) (y := y)]
    -- For any `0 < a < s`, partition `[a, s]` into `N` steps.
    have has_bound : ∀ a ∈ Ioo (0 : ℝ) s,
        dist (S s x) (S s y) ≤ Real.exp (7 / 4) * dist (S a x) (S a y) := by
      intro a ha
      let c : ℝ → ℝ := fun r => max (φ (S r x)).toReal (φ (S r y)).toReal
      let hlam : ℝ → ℝ := fun r => -lamc (c r)
      have hcoe_le : ∀ {z : X}, z ∈ dom φ → m ≤ (φ z).toReal := fun {z} hz => by
        have h := hm z
        rw [← coe_toReal_of_mem_dom hbot hz, EReal.coe_le_coe_iff] at h
        exact h
      have hφx_ge : ∀ r ≥ 0, m ≤ (φ (S r x)).toReal := fun r hr =>
        hcoe_le (hsol_x.mem_dom hr)
      have hφy_ge : ∀ r ≥ 0, m ≤ (φ (S r y)).toReal := fun r hr =>
        hcoe_le (hsol_y.mem_dom hr)
      have hφx_anti : AntitoneOn (fun r => (φ (S r x)).toReal) (Ici 0) := by
        intro r₁ hr₁ r₂ hr₂ hle
        have h := hsol_x.energy_antitone hbot hlsc (mem_Ici.mp hr₁) hle
        rw [← coe_toReal_of_mem_dom hbot (hsol_x.mem_dom (mem_Ici.mp hr₁)),
          ← coe_toReal_of_mem_dom hbot (hsol_x.mem_dom (mem_Ici.mp hr₂)), EReal.coe_le_coe_iff] at h
        exact h
      have hφy_anti : AntitoneOn (fun r => (φ (S r y)).toReal) (Ici 0) := by
        intro r₁ hr₁ r₂ hr₂ hle
        have h := hsol_y.energy_antitone hbot hlsc (mem_Ici.mp hr₁) hle
        rw [← coe_toReal_of_mem_dom hbot (hsol_y.mem_dom (mem_Ici.mp hr₁)),
          ← coe_toReal_of_mem_dom hbot (hsol_y.mem_dom (mem_Ici.mp hr₂)), EReal.coe_le_coe_iff] at h
        exact h
      have hhlam_anti : AntitoneOn hlam (Icc a s) := fun r₁ hr₁ r₂ hr₂ hle =>
        neg_le_neg (hlam_anti (max_le_max
          (hφx_anti (ha.1.le.trans hr₁.1) (ha.1.le.trans hr₂.1) hle)
          (hφy_anti (ha.1.le.trans hr₁.1) (ha.1.le.trans hr₂.1) hle)))
      have hhlam_nn : ∀ r ∈ Icc a s, 0 ≤ hlam r := fun _ _ => neg_nonneg.mpr (hlam_nonpos _)
      have hN_contr : ∀ N : ℕ, 0 < N →
          dist (S s x) (S s y) ≤
            Real.exp (hlam a * ((s - a) / (N : ℝ)) + ∫ r in a..s, hlam r) * dist (S a x) (S a y) := by
        intro N hN
        let δ : ℝ := (s - a) / (N : ℝ)
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hδpos : 0 < δ := div_pos (sub_pos.mpr ha.2) hNpos
        have hind : ∀ k ≤ N,
            dist (S (a + (k : ℝ) * δ) x) (S (a + (k : ℝ) * δ) y) ≤
              Real.exp (∑ j ∈ Finset.range k, hlam (a + (j : ℝ) * δ) * δ) * dist (S a x) (S a y) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            set rk : ℝ := a + (k : ℝ) * δ with hrk_def
            have hrk_nn : 0 ≤ rk := by dsimp only [rk]; nlinarith [ha.1, Nat.cast_nonneg (α := ℝ) k]
            have hxk : S rk x ∈ dom φ := hsol_x.mem_dom hrk_nn
            have hyk : S rk y ∈ dom φ := hsol_y.mem_dom hrk_nn
            have hcx : φ (S 0 (S rk x)) ≤ ((c rk : ℝ) : EReal) := by
              rw [hS0 _ hxk, ← coe_toReal_of_mem_dom hbot hxk]
              exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
            have hcy : φ (S 0 (S rk y)) ≤ ((c rk : ℝ) : EReal) := by
              rw [hS0 _ hyk, ← coe_toReal_of_mem_dom hbot hyk]
              exact EReal.coe_le_coe_iff.mpr (le_max_right _ _)
            have hstep := (hS_sol (S rk x) hxk).dist_le hbot hlsc (hS_sol (S rk y) hyk)
              hcx hcy le_rfl hδpos.le
            rw [hS0 _ hxk, hS0 _ hyk, ← hS_semi x hx rk hrk_nn δ hδpos.le,
              ← hS_semi y hy rk hrk_nn δ hδpos.le, sub_zero] at hstep
            have heq_t : δ + rk = a + ((k + 1 : ℕ) : ℝ) * δ := by
              dsimp only [rk]; push_cast; ring
            rw [heq_t] at hstep
            have hprev := ih (Nat.le_of_succ_le hk)
            rw [Finset.sum_range_succ, Real.exp_add]
            calc dist (S (a + ((k + 1 : ℕ) : ℝ) * δ) x) (S (a + ((k + 1 : ℕ) : ℝ) * δ) y)
                ≤ Real.exp (hlam rk * δ) * dist (S rk x) (S rk y) := hstep
              _ ≤ Real.exp (hlam rk * δ) *
                  (Real.exp (∑ j ∈ Finset.range k, hlam (a + (j : ℝ) * δ) * δ) * dist (S a x) (S a y)) :=
                  mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
              _ = Real.exp (∑ j ∈ Finset.range k, hlam (a + (j : ℝ) * δ) * δ) *
                  Real.exp (hlam rk * δ) * dist (S a x) (S a y) := by ring
        have htop := hind N le_rfl
        have hcancel : a + (N : ℝ) * δ = s := by
          dsimp only [δ]; rw [mul_div_cancel₀ _ hNpos.ne', add_sub_cancel]
        rw [hcancel] at htop
        have hriem := antitone_step_sum_le_integral ha.2.le hhlam_nn hhlam_anti hN
        exact htop.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hriem) dist_nonneg)
      have hint_hlam : IntervalIntegrable hlam volume a s := by
        rw [← uIcc_of_le ha.2.le] at hhlam_anti
        exact hhlam_anti.intervalIntegrable
      have hlimN : Tendsto (fun N : ℕ =>
          Real.exp (hlam a * ((s - a) / ((N : ℝ) + 1)) + ∫ r in a..s, hlam r) * dist (S a x) (S a y))
          atTop (𝓝 (Real.exp (0 + ∫ r in a..s, hlam r) * dist (S a x) (S a y))) := by
        have h0 : Tendsto (fun N : ℕ => (s - a) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hinv
        have h1 : Tendsto (fun N : ℕ => hlam a * ((s - a) / ((N : ℝ) + 1))) atTop (𝓝 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul h0
        exact ((Real.continuous_exp.tendsto _).comp (h1.add tendsto_const_nhds)).mul_const _
      have hle_int : dist (S s x) (S s y) ≤ Real.exp (∫ r in a..s, hlam r) * dist (S a x) (S a y) := by
        have h := ge_of_tendsto hlimN (Eventually.of_forall fun N => by
          have h' := hN_contr (N + 1) (Nat.succ_pos N)
          simpa only [Nat.cast_add, Nat.cast_one] using h')
        simpa only [zero_add] using h
      -- Bound `∫_a^s hlam r dr ≤ 7/4`.
      have hix : IntervalIntegrable (fun r => (φ (S r x)).toReal - m) volume a s := by
        have h1 : AntitoneOn (fun r => (φ (S r x)).toReal) (uIcc a s) := by
          rw [uIcc_of_le ha.2.le]; exact hφx_anti.mono (fun r hr => ha.1.le.trans hr.1)
        exact h1.intervalIntegrable.sub intervalIntegrable_const
      have hiy : IntervalIntegrable (fun r => (φ (S r y)).toReal - m) volume a s := by
        have h1 : AntitoneOn (fun r => (φ (S r y)).toReal) (uIcc a s) := by
          rw [uIcc_of_le ha.2.le]; exact hφy_anti.mono (fun r hr => ha.1.le.trans hr.1)
        exact h1.intervalIntegrable.sub intervalIntegrable_const
      have hint_le : ∫ r in a..s, hlam r ≤ 7 / 4 := by
        have hpt : ∀ r ∈ Icc a s,
            hlam r ≤ A * ((φ (S r x)).toReal - m) + A * ((φ (S r y)).toReal - m) + B := by
          intro r hr
          have h1 := hlam_lin (c r) ((hφx_ge r (ha.1.le.trans hr.1)).trans (le_max_left _ _))
          have hcx_nn : 0 ≤ (φ (S r x)).toReal - m := sub_nonneg.mpr (hφx_ge r (ha.1.le.trans hr.1))
          have hcy_nn : 0 ≤ (φ (S r y)).toReal - m := sub_nonneg.mpr (hφy_ge r (ha.1.le.trans hr.1))
          have hmax : c r - m ≤ ((φ (S r x)).toReal - m) + ((φ (S r y)).toReal - m) := by
            dsimp only [c]
            exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
          dsimp only [hlam]
          nlinarith
        have hmono := intervalIntegral.integral_mono_on ha.2.le hint_hlam
          (((hix.const_mul A).add (hiy.const_mul A)).add intervalIntegrable_const) hpt
        rw [intervalIntegral.integral_add ((hix.const_mul A).add (hiy.const_mul A)) intervalIntegrable_const,
          intervalIntegral.integral_add (hix.const_mul A) (hiy.const_mul A),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hxI := hx_est.2.1 a s ha.1 ha.2.le hs.2
        have hyI := hy_est.2.1 a s ha.1 ha.2.le hs.2
        have hBt0 : B * (s - a) ≤ 1 / 4 := by
          have h1' : B * (s - a) ≤ B * t0 := mul_le_mul_of_nonneg_left (by linarith [ha.1, hs.2]) hB
          have h2' : B * t0 ≤ 1 / 4 := by
            dsimp only [t0]
            have hB_le : B ≤ 2 * A * (Mw + 1) := by
              have hEw_nn : 0 ≤ Ew := by
                dsimp only [Ew]
                linarith [hcoe_le hw]
              have hMw_ge : B / (2 * A) ≤ Mw := by dsimp only [Mw]; linarith
              have hmul := mul_le_mul_of_nonneg_left hMw_ge (by positivity : 0 ≤ 2 * A)
              rw [mul_div_cancel₀ B (by positivity : 2 * A ≠ 0)] at hmul
              nlinarith
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith
          linarith
        have hA_x : A * ∫ r in a..s, ((φ (S r x)).toReal - m) ≤ 3 / 4 := by
          have h1' := mul_le_mul_of_nonneg_left hxI hA.le
          have h2' : A * (3 / (4 * A)) = 3 / 4 := by field_simp [hA.ne']
          linarith
        have hA_y : A * ∫ r in a..s, ((φ (S r y)).toReal - m) ≤ 3 / 4 := by
          have h1' := mul_le_mul_of_nonneg_left hyI hA.le
          have h2' : A * (3 / (4 * A)) = 3 / 4 := by field_simp [hA.ne']
          linarith
        linarith only [hmono, hA_x, hA_y, hBt0]
      exact hle_int.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_le) dist_nonneg)
    have hlim_a : Tendsto (fun a : ℝ => Real.exp (7 / 4) * dist (S a x) (S a y)) (𝓝[>] 0)
        (𝓝 (Real.exp (7 / 4) * dist x y)) := by
      have hx0 : Tendsto (fun a : ℝ => S a x) (𝓝[>] 0) (𝓝 x) := by
        simpa only [hS0 x hx] using
          (hsol_x.continuousOn 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hy0 : Tendsto (fun a : ℝ => S a y) (𝓝[>] 0) (𝓝 y) := by
        simpa only [hS0 y hy] using
          (hsol_y.continuousOn 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      exact tendsto_const_nhds.mul (hx0.dist hy0)
    apply ge_of_tendsto hlim_a
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs_pos)] with a ha0 has
    exact has_bound a ⟨ha0, has⟩
  -- Combine `[0, t0]` and `[t0, ∞)`.
  by_cases hle : t ≤ t0
  · have hmax : max (t - t0) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
    dsimp only [Kw]; rw [hmax, mul_zero, add_zero]
    exact hshort t ⟨ht, hle⟩
  · push Not at hle
    have hmax : max (t - t0) 0 = t - t0 := max_eq_left (sub_nonneg.mpr hle.le)
    have hsub : 0 ≤ t - t0 := sub_nonneg.mpr hle.le
    have hxt0_dom : S t0 x ∈ dom φ := hsol_x.mem_dom ht0_pos.le
    have hyt0_dom : S t0 y ∈ dom φ := hsol_y.mem_dom ht0_pos.le
    have hcx : φ (S 0 (S t0 x)) ≤ ((m + (6 * Mw + 4) : ℝ) : EReal) := by
      rw [hS0 _ hxt0_dom]; exact hx_est.2.2.2
    have hcy : φ (S 0 (S t0 y)) ≤ ((m + (6 * Mw + 4) : ℝ) : EReal) := by
      rw [hS0 _ hyt0_dom]; exact hy_est.2.2.2
    have htail := (hS_sol (S t0 x) hxt0_dom).dist_le hbot hlsc (hS_sol (S t0 y) hyt0_dom)
      hcx hcy le_rfl hsub
    rw [hS0 _ hxt0_dom, hS0 _ hyt0_dom, ← hS_semi x hx t0 ht0_pos.le (t - t0) hsub,
      ← hS_semi y hy t0 ht0_pos.le (t - t0) hsub, sub_add_cancel, sub_zero] at htail
    have hhead := hshort t0 ⟨ht0_pos.le, le_rfl⟩
    dsimp only [Kw]; rw [hmax, Real.exp_add]
    calc dist (S t x) (S t y)
        ≤ Real.exp (-lamc (m + (6 * Mw + 4)) * (t - t0)) * dist (S t0 x) (S t0 y) := htail
      _ ≤ Real.exp (-lamc (m + (6 * Mw + 4)) * (t - t0)) * (Real.exp (7 / 4) * dist x y) :=
          mul_le_mul_of_nonneg_left hhead (Real.exp_pos _).le
      _ = Real.exp (7 / 4) * Real.exp (-lamc (m + (6 * Mw + 4)) * (t - t0)) * dist x y := by ring

/-- E6 Theorem 4.3. A complete metric space and a linear bound on the sublevel
curvature constants suffice to extend a finite-energy semigroup to the closure
of its domain. The energy estimate holds throughout each open observer ball. -/
theorem linear_sublevel_extension_unique [CompleteSpace X] {φ : X → EReal}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {m A B : ℝ} (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A) (hB : 0 ≤ B)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    {S : ℝ → X → X}
    (hS0 : ∀ z ∈ dom φ, S 0 z = z)
    (hS_semi : ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z))
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t => S t z)) :
    ∃ F : ℝ → X → X, IsLinearSublevelExtensionOn φ S F (closure (dom φ)) m A B := by
  classical
  have hS_dom : ∀ z ∈ dom φ, ∀ t ≥ 0, S t z ∈ dom φ := fun z hz t ht =>
    (hS_sol z hz).mem_dom ht
  let R : ℝ := Real.sqrt (1 / (2 * A))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : (1 / 2 : ℝ) * R ^ 2 = 1 / (4 * A) := by
    dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; ring
  have hdist_iff : ∀ x w : X, dist x w ≤ R → (1 / 2 : ℝ) * dist x w ^ 2 ≤ 1 / (4 * A) := by
    intro x w hle
    have hsq : dist x w ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := w)]) hle
    linarith [hR_sq]
  have hdist_lt_iff : ∀ x w : X, (1 / 2 : ℝ) * dist x w ^ 2 < 1 / (4 * A) → dist x w < R := by
    intro x w hlt
    have hsq : dist x w ^ 2 < R ^ 2 := by linarith [hR_sq]
    nlinarith [dist_nonneg (x := x) (y := w), hR_pos]
  have hcenter : ∀ x ∈ closure (dom φ), ∃ w ∈ dom φ, dist x w < R / 2 := by
    intro x hx
    obtain ⟨w, hw_dom, hwx⟩ := Metric.mem_closure_iff.mp hx (R / 2) (half_pos hR_pos)
    exact ⟨w, hw_dom, hwx⟩
  have hseq_exists (x : X) (hx : x ∈ closure (dom φ)) :
      ∃ u : ℕ → X, (∀ n, u n ∈ dom φ) ∧ Tendsto u atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp hx
  have hlim_exists (t : ℝ) (ht : 0 ≤ t) (x : X) (hx : x ∈ closure (dom φ)) :
      ∃ y : X, ∀ u : ℕ → X, (∀ n, u n ∈ dom φ) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun n => S t (u n)) atTop (𝓝 y) := by
    obtain ⟨w, hw, hxw⟩ := hcenter x hx
    obtain ⟨hKw_mono, hKw_nn, hKw_lip⟩ := linear_sublevel_local_lipschitz hbot hlsc hm hA hB
      hlam_anti hlam_nonpos hlam_lin hS0 hS_semi hS_sol hw
    set Kw : ℝ → ℝ := fun r =>
      Real.exp (7 / 4 + (-lamc (m + (6 * ((3 / 2 : ℝ) * ((φ w).toReal - m) + B / (2 * A)) + 4))) *
        max (r - 1 / (8 * A * (((3 / 2 : ℝ) * ((φ w).toReal - m) + B / (2 * A)) + 1))) 0)
    obtain ⟨u₀, hu₀_dom, hu₀_lim⟩ := hseq_exists x hx
    have hu₀_ball : ∃ N₀, ∀ n ≥ N₀, dist (u₀ n) w ≤ R := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu₀_lim (R / 2) (half_pos hR_pos)
      exact ⟨N₀, fun n hn => by
        have := dist_triangle (u₀ n) x w
        linarith [hN₀ n hn]⟩
    have hcauchy : CauchySeq (fun n => S t (u₀ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let M : ℝ := Kw t + 1
      have hM : 0 < M := by linarith [hKw_nn t ht]
      obtain ⟨N₀, hN₀⟩ := hu₀_ball
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu₀_lim.cauchySeq (ε / M) (div_pos hε hM)
      refine ⟨max N₀ N₁, fun m₁ hm₁ n₁ hn₁ => ?_⟩
      have h1 := hKw_lip (u₀ m₁) (hu₀_dom m₁) (u₀ n₁) (hu₀_dom n₁)
        (hdist_iff _ _ (hN₀ m₁ ((le_max_left _ _).trans hm₁)))
        (hdist_iff _ _ (hN₀ n₁ ((le_max_left _ _).trans hn₁))) t ht
      have h2 := hN₁ m₁ ((le_max_right _ _).trans hm₁) n₁ ((le_max_right _ _).trans hn₁)
      have h3 : Kw t * dist (u₀ m₁) (u₀ n₁) < ε := by
        calc Kw t * dist (u₀ m₁) (u₀ n₁) ≤ M * dist (u₀ m₁) (u₀ n₁) :=
              mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) dist_nonneg
          _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
          _ = ε := mul_div_cancel₀ ε hM.ne'
      exact lt_of_le_of_lt h1 h3
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, fun u hu_dom hu_lim => ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := Kw t + 1
    have hM : 0 < M := by linarith [hKw_nn t ht]
    obtain ⟨N₀, hN₀⟩ := hu₀_ball
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu₀_lim (min (R / 2) (ε / (4 * M))) (lt_min (half_pos hR_pos) (by positivity))
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hu_lim (min (R / 2) (ε / (4 * M))) (lt_min (half_pos hR_pos) (by positivity))
    refine ⟨max (max N₀ N₁) (max N₂ N₃), fun n hn => ?_⟩
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn1 : N₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hn2 : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hu_ball : dist (u n) w ≤ R := by
      have := dist_triangle (u n) x w
      linarith [(hN₃ n hn3).trans_le (min_le_left _ _)]
    have hd1 := hKw_lip (u n) (hu_dom n) (u₀ n) (hu₀_dom n)
      (hdist_iff _ _ hu_ball) (hdist_iff _ _ (hN₀ n hn0)) t ht
    have hd2 : dist (u n) (u₀ n) < ε / (2 * M) := by
      have htr := dist_triangle_right (u n) (u₀ n) x
      have ha := (hN₃ n hn3).trans_le (min_le_right _ _)
      have hb := (hN₂ n hn2).trans_le (min_le_right _ _)
      have hhalf : ε / (4 * M) + ε / (4 * M) = ε / (2 * M) := by field_simp [hM.ne']; ring
      linarith only [htr, ha, hb, hhalf]
    have hd3 : Kw t * dist (u n) (u₀ n) < ε / 2 := by
      calc Kw t * dist (u n) (u₀ n) ≤ M * dist (u n) (u₀ n) :=
            mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) dist_nonneg
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hd2 hM
        _ = ε / 2 := by field_simp [hM.ne']
    have htri := dist_triangle (S t (u n)) (S t (u₀ n)) y
    linarith only [htri, hd1, hd3, hN₁ n hn1]
  let Sbar : ℝ → X → X := fun t x =>
    if h : 0 ≤ t ∧ x ∈ closure (dom φ) then Classical.choose (hlim_exists t h.1 x h.2) else x
  have hSbar_lim {t : ℝ} (ht : 0 ≤ t) {x : X} (hx : x ∈ closure (dom φ))
      {u : ℕ → X} (hu_dom : ∀ n, u n ∈ dom φ) (hu_lim : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n => S t (u n)) atTop (𝓝 (Sbar t x)) := by
    simp only [Sbar, ht, hx, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hlim_exists t ht x hx) u hu_dom hu_lim
  have h1_ext : ∀ x ∈ dom φ, ∀ t ≥ 0, Sbar t x = S t x := fun x hx t ht =>
    tendsto_nhds_unique (hSbar_lim ht (subset_closure hx) (u := fun _ => x) (fun _ => hx) tendsto_const_nhds)
      tendsto_const_nhds
  have h2_zero : ∀ x ∈ closure (dom φ), Sbar 0 x = x := by
    intro x hx
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    have hlim := hSbar_lim le_rfl hx hu_dom hu_lim
    have hconst : (fun n => S 0 (u n)) = u := funext fun n => hS0 (u n) (hu_dom n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim hu_lim
  have h7_loclip : ∀ w ∈ dom φ, ∃ Kw : ℝ → ℝ, MonotoneOn Kw (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ Kw t) ∧
      ∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ),
        (1 / 2 : ℝ) * dist x w ^ 2 < 1 / (4 * A) →
        (1 / 2 : ℝ) * dist y w ^ 2 < 1 / (4 * A) →
        ∀ t ≥ 0, dist (Sbar t x) (Sbar t y) ≤ Kw t * dist x y := by
    intro w hw
    obtain ⟨hKw_mono, hKw_nn, hKw_lip⟩ := linear_sublevel_local_lipschitz hbot hlsc hm hA hB
      hlam_anti hlam_nonpos hlam_lin hS0 hS_semi hS_sol hw
    set Kw : ℝ → ℝ := fun r =>
      Real.exp (7 / 4 + (-lamc (m + (6 * ((3 / 2 : ℝ) * ((φ w).toReal - m) + B / (2 * A)) + 4))) *
        max (r - 1 / (8 * A * (((3 / 2 : ℝ) * ((φ w).toReal - m) + B / (2 * A)) + 1))) 0)
    refine ⟨Kw, hKw_mono, hKw_nn, fun x hx y hy hxw hyw t ht => ?_⟩
    have hxR : dist x w < R := hdist_lt_iff x w hxw
    have hyR : dist y w < R := hdist_lt_iff y w hyw
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    obtain ⟨v, hv_dom, hv_lim⟩ := hseq_exists y hy
    have hL := (hSbar_lim ht hx hu_dom hu_lim).dist (hSbar_lim ht hy hv_dom hv_lim)
    have hR' : Tendsto (fun n => Kw t * dist (u n) (v n)) atTop (𝓝 (Kw t * dist x y)) :=
      tendsto_const_nhds.mul (hu_lim.dist hv_lim)
    apply le_of_tendsto_of_tendsto hL hR'
    filter_upwards [Metric.tendsto_nhds.mp hu_lim (R - dist x w) (sub_pos.mpr hxR),
      Metric.tendsto_nhds.mp hv_lim (R - dist y w) (sub_pos.mpr hyR)] with n hun hvn
    have huw : dist (u n) w ≤ R := by linarith [dist_triangle (u n) x w]
    have hvw : dist (v n) w ≤ R := by linarith [dist_triangle (v n) y w]
    exact hKw_lip (u n) (hu_dom n) (v n) (hv_dom n) (hdist_iff _ _ huw) (hdist_iff _ _ hvw) t ht
  have h3_cont : ∀ x ∈ closure (dom φ), ContinuousOn (fun t => Sbar t x) (Ici 0) := by
    intro x hx t ht
    obtain ⟨w, hw, hxw⟩ := hcenter x hx
    obtain ⟨Kw, hKw_mono, hKw_nn, hKw_lip⟩ := h7_loclip w hw
    have hxw_sq : (1 / 2 : ℝ) * dist x w ^ 2 < 1 / (4 * A) := by
      have h1 : dist x w < R := lt_trans hxw (half_lt_self hR_pos)
      have hsq : dist x w ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := w)]) h1
      linarith [hR_sq]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let T : ℝ := t + 1
    have hT0 : 0 ≤ T := by linarith [mem_Ici.mp ht]
    let M : ℝ := Kw T + 1
    have hM : 0 < M := by linarith [hKw_nn T hT0]
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim (min (R / 2) (ε / (3 * M)))
      (lt_min (half_pos hR_pos) (by positivity))
    have huN_sq : (1 / 2 : ℝ) * dist (u N) w ^ 2 < 1 / (4 * A) := by
      have h1 : dist (u N) w < R := by
        have := dist_triangle (u N) x w
        linarith [(hN N le_rfl).trans_le (min_le_left _ _)]
      have hsq : dist (u N) w ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := u N) (y := w)]) h1
      linarith [hR_sq]
    have hcu := Metric.continuousWithinAt_iff.mp ((hS_sol (u N) (hu_dom N)).continuousOn t ht) (ε / 3) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcu
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun s hs hst => ?_⟩
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hsT : s ≤ T := by
      have h1 : |s - t| < 1 := (Real.dist_eq s t ▸ hst).trans_le (min_le_right _ _)
      linarith [(abs_lt.mp h1).2]
    have hdist_u : dist x (u N) < ε / (3 * M) := by
      rw [dist_comm]; exact (hN N le_rfl).trans_le (min_le_right _ _)
    have h1 : dist (Sbar s x) (S s (u N)) < ε / 3 := by
      rw [← h1_ext (u N) (hu_dom N) s hs0]
      have hlip := hKw_lip x hx (u N) (subset_closure (hu_dom N)) hxw_sq huN_sq s hs0
      have hKs : Kw s ≤ M := (hKw_mono hs0 hT0 hsT).trans (by dsimp only [M]; linarith)
      calc dist (Sbar s x) (Sbar s (u N)) ≤ Kw s * dist x (u N) := hlip
        _ ≤ M * dist x (u N) := mul_le_mul_of_nonneg_right hKs dist_nonneg
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hdist_u hM
        _ = ε / 3 := by field_simp [hM.ne']
    have h2 : dist (S s (u N)) (S t (u N)) < ε / 3 := hδ hs (hst.trans_le (min_le_left _ _))
    have h3 : dist (S t (u N)) (Sbar t x) < ε / 3 := by
      rw [dist_comm, ← h1_ext (u N) (hu_dom N) t ht0]
      have hlip := hKw_lip x hx (u N) (subset_closure (hu_dom N)) hxw_sq huN_sq t ht0
      have hKt : Kw t ≤ M := (hKw_mono ht0 hT0 (by dsimp only [T]; linarith)).trans (by dsimp only [M]; linarith)
      calc dist (Sbar t x) (Sbar t (u N)) ≤ Kw t * dist x (u N) := hlip
        _ ≤ M * dist x (u N) := mul_le_mul_of_nonneg_right hKt dist_nonneg
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hdist_u hM
        _ = ε / 3 := by field_simp [hM.ne']
    have htri1 := dist_triangle (Sbar s x) (S s (u N)) (Sbar t x)
    have htri2 := dist_triangle (S s (u N)) (S t (u N)) (Sbar t x)
    linarith only [htri1, htri2, h1, h2, h3]
  have henergy : ∀ w ∈ dom φ, ∀ x ∈ closure (dom φ),
      1 / 2 * dist x w ^ 2 < 1 / (4 * A) → ∀ t > 0,
      Sbar t x ∈ sublevel φ (linearSublevelEnergyBound m A B (φ w).toReal t) := by
    intro w hw x hx hballx t ht
    have hxw := hdist_lt_iff x w hballx
    obtain ⟨ht0_pos, hMw_nn, hball⟩ := linear_sublevel_local_energy_bound hbot hlsc hm hA hB
      hlam_anti hlam_nonpos hlam_lin hS0 hS_semi hS_sol hw
    set Mw : ℝ := (3 / 2 : ℝ) * ((φ w).toReal - m) + B / (2 * A)
    set t0 : ℝ := 1 / (8 * A * (Mw + 1))
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    have hlim := hSbar_lim ht.le hx hu_dom hu_lim
    let E_bd : ℝ := if t ≤ t0 then m + (1 / (2 * A * t) + 2 * Mw) else m + (6 * Mw + 4)
    change Sbar t x ∈ sublevel φ E_bd
    apply (isClosed_sublevel hlsc E_bd).mem_of_tendsto hlim
    filter_upwards [Metric.tendsto_nhds.mp hu_lim (R - dist x w) (sub_pos.mpr hxw)] with n hn
    have huw : dist (u n) w ≤ R := by linarith [dist_triangle (u n) x w]
    have hest := hball (u n) (hu_dom n) (hdist_iff _ _ huw)
    by_cases hle : t ≤ t0
    · dsimp only [E_bd]; simp only [hle, ↓reduceIte]
      show φ (S t (u n)) ≤ ((m + (1 / (2 * A * t) + 2 * Mw) : ℝ) : EReal)
      rw [← coe_toReal_of_mem_dom hbot (hS_dom (u n) (hu_dom n) t ht.le), EReal.coe_le_coe_iff]
      linarith [hest.2.2.1 t ⟨ht, hle⟩]
    · push Not at hle
      have hnot : ¬ t ≤ t0 := not_le.mpr hle
      dsimp only [E_bd]; simp only [hnot, ↓reduceIte]
      exact ((hS_sol (u n) (hu_dom n)).energy_antitone hbot hlsc ht0_pos.le hle.le).trans hest.2.2.2
  have h4_dom : ∀ x ∈ closure (dom φ), ∀ t > 0, Sbar t x ∈ dom φ := by
    intro x hx t ht
    obtain ⟨w, hw, hxw⟩ := hcenter x hx
    have hd := hxw.trans (half_lt_self hR_pos)
    have hs := sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := w)]) hd
    apply sublevel_subset_dom φ _ (henergy w hw x hx _ t ht)
    linarith [hR_sq]
  have h5_semi : ∀ x ∈ closure (dom φ), ∀ s ≥ 0, ∀ t ≥ 0, Sbar (t + s) x = Sbar t (Sbar s x) := by
    intro x hx s hs t ht
    obtain ⟨u, hu_dom, hu_lim⟩ := hseq_exists x hx
    have hlimL := hSbar_lim (add_nonneg ht hs) hx hu_dom hu_lim
    have hlimS := hSbar_lim hs hx hu_dom hu_lim
    have hs_clos : Sbar s x ∈ closure (dom φ) :=
      mem_closure_of_tendsto hlimS (Eventually.of_forall fun n => hS_dom (u n) (hu_dom n) s hs)
    have hlimR := hSbar_lim ht hs_clos (u := fun n => S s (u n))
      (fun n => hS_dom (u n) (hu_dom n) s hs) hlimS
    have heq : (fun n => S (t + s) (u n)) = fun n => S t (S s (u n)) :=
      funext fun n => hS_semi (u n) (hu_dom n) s hs t ht
    rw [heq] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  have h6_shift : ∀ x ∈ closure (dom φ), ∀ t0 > 0, ∀ h ≥ 0, Sbar (t0 + h) x = S h (Sbar t0 x) := by
    intro x hx t0 ht0 h hh
    rw [add_comm, h5_semi x hx t0 ht0.le h hh, h1_ext (Sbar t0 x) (h4_dom x hx t0 ht0) h hh]
  have h8_uniq : ∀ x ∈ closure (dom φ), ∀ v : ℝ → X,
      ContinuousOn v (Ici 0) → v 0 = x → (∀ t > 0, v t ∈ dom φ) →
      (∀ s > 0, ∀ h ≥ 0, v (s + h) = S h (v s)) →
      ∀ t ≥ 0, v t = Sbar t x := by
    intro x hx v hv_cont hv0 hv_dom hv_shift t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hv0, h2_zero x hx]
    obtain ⟨w, hw, hxw⟩ := hcenter x hx
    obtain ⟨Kw, hKw_mono, _, hKw_lip⟩ := h7_loclip w hw
    apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    have hlim_v : Tendsto v (𝓝[>] 0) (𝓝 x) := by
      rw [← hv0]
      exact (hv_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim_S : Tendsto (fun s => Sbar s x) (𝓝[>] 0) (𝓝 x) := by
      simpa only [h2_zero x hx] using
        (h3_cont x hx 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim0 : Tendsto (fun s => Kw t * dist (v s) (Sbar s x)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [dist_self, mul_zero] using tendsto_const_nhds.mul (hlim_v.dist hlim_S)
    apply ge_of_tendsto hlim0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_pos),
      Metric.tendsto_nhds.mp hlim_v (R / 2) (half_pos hR_pos),
      Metric.tendsto_nhds.mp hlim_S (R / 2) (half_pos hR_pos)] with s hs0 hst hvs hSs
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
    have hv_eq : v t = Sbar (t - s) (v s) := by
      have h1 := hv_shift s hs0 (t - s) hts
      rw [add_sub_cancel] at h1
      rw [h1, h1_ext (v s) (hv_dom s hs0) (t - s) hts]
    have hS_eq : Sbar t x = Sbar (t - s) (Sbar s x) := by
      have h1 := h6_shift x hx s hs0 (t - s) hts
      rw [add_sub_cancel] at h1
      rw [h1, h1_ext (Sbar s x) (h4_dom x hx s hs0) (t - s) hts]
    have hvw_sq : (1 / 2 : ℝ) * dist (v s) w ^ 2 < 1 / (4 * A) := by
      have h1 : dist (v s) w < R := by linarith [dist_triangle (v s) x w]
      have hsq : dist (v s) w ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := v s) (y := w)]) h1
      linarith [hR_sq]
    have hSw_sq : (1 / 2 : ℝ) * dist (Sbar s x) w ^ 2 < 1 / (4 * A) := by
      have h1 : dist (Sbar s x) w < R := by linarith [dist_triangle (Sbar s x) x w]
      have hsq : dist (Sbar s x) w ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [dist_nonneg (x := Sbar s x) (y := w)]) h1
      linarith [hR_sq]
    rw [hv_eq, hS_eq]
    calc dist (Sbar (t - s) (v s)) (Sbar (t - s) (Sbar s x))
        ≤ Kw (t - s) * dist (v s) (Sbar s x) :=
          hKw_lip (v s) (subset_closure (hv_dom s hs0)) (Sbar s x) (subset_closure (h4_dom x hx s hs0))
            hvw_sq hSw_sq (t - s) hts
      _ ≤ Kw t * dist (v s) (Sbar s x) :=
          mul_le_mul_of_nonneg_right (hKw_mono hts ht_pos.le (by linarith [mem_Ioi.mp hs0])) dist_nonneg
  exact ⟨Sbar, h1_ext, h2_zero, h3_cont, h4_dom, h5_semi, h6_shift, h7_loclip, h8_uniq, henergy⟩


private theorem IsLinearSublevelExtensionOn.finite_time_laws {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (hF : IsLinearSublevelExtensionOn φ S F D m A B)
    {lamc : ℝ → ℝ} (hD : dom φ ⊆ D)
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z)) :
    (∀ z ∈ dom φ, S 0 z = z) ∧
      ∀ z ∈ dom φ, ∀ s ≥ 0, ∀ t ≥ 0, S (t + s) z = S t (S s z) := by
  have hS0 (z : X) (hz : z ∈ dom φ) : S 0 z = z :=
    (hF.agrees z hz 0 le_rfl).symm.trans (hF.zero z (hD hz))
  have hS_semi (z : X) (hz : z ∈ dom φ) (s : ℝ) (hs : 0 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
      S (r + s) z = S r (S s z) := calc
    _ = F (r + s) z := (hF.agrees z hz _ (add_nonneg hr hs)).symm
    _ = F r (F s z) := hF.semigroup z (hD hz) s hs r hr
    _ = S r (S s z) := by rw [hF.agrees z hz s hs, hF.agrees _ ((hS_sol z hz).mem_dom hs) r hr]
  exact ⟨hS0, hS_semi⟩

/-- Positive-time restart preserves the distance decrease for high terminal energy, including
when the initial energy is infinite. — codex -/
theorem IsLinearSublevelExtensionOn.observer_descent {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (hF : IsLinearSublevelExtensionOn φ S F D m A B)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    (hD : dom φ ⊆ D)
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ D) (hxw : dist x w ^ 2 < 1 / A)
    {t : ℝ} (ht : 0 < t)
    (hhigh : 2 * (3 / 2 * ((φ w).toReal - m) + B / (2 * A)) < (φ (F t x)).toReal - m) :
    dist (F t x) w ^ 2 + t * ((φ (F t x)).toReal - m -
      2 * (3 / 2 * ((φ w).toReal - m) + B / (2 * A))) ≤ dist x w ^ 2 := by
  obtain ⟨hS0, hS_semi⟩ := hF.finite_time_laws hD hS_sol
  let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
  have hu : Tendsto (fun s ↦ F s x) (𝓝[>] 0) (𝓝 x) := by
    simpa only [hF.zero x hx] using
      ((hF.continuous_time x hx 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have hd : Tendsto (fun s ↦ dist (F s x) w ^ 2) (𝓝[>] 0) (𝓝 (dist x w ^ 2)) :=
    (hu.dist (tendsto_const_nhds (x := w))).pow 2
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun s : ℝ ↦ t - s) (𝓝[>] 0) (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hid
  let c := (φ (F t x)).toReal - m - 2 * M
  have hlim := (tendsto_const_nhds (x := dist (F t x) w ^ 2)).add (hden.mul_const c)
  apply le_of_tendsto_of_tendsto hlim hd
  filter_upwards [self_mem_nhdsWithin, hd.eventually_lt_const hxw, hid.eventually_lt_const ht]
    with s hs hsw hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrestart := hF.restart x hx s hs (t - s) hts.le
  rw [add_sub_cancel] at hrestart
  have h := linear_sublevel_observer_descent hbot hlsc hm hA hlam_anti hlam_nonpos
    hlam_lin hS0 hS_semi hS_sol hw (hF.enters x hx s hs) hsw hts (by rwa [← hrestart])
  rwa [← hrestart] at h

/-- The all-time observer bound extends to every initial point of the extension, even when its
initial energy is infinite. The strict radius here includes the closed ball of squared radius
`1 / (2 * A)`. — codex -/
theorem IsLinearSublevelExtensionOn.energy_all_time {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (hF : IsLinearSublevelExtensionOn φ S F D m A B)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    (hD : dom φ ⊆ D)
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ D) (hxw : dist x w ^ 2 < 1 / A)
    {t : ℝ} (ht : 0 < t) :
    F t x ∈ sublevel φ
      (m + 2 * (3 / 2 * ((φ w).toReal - m) + B / (2 * A)) + dist x w ^ 2 / t) := by
  let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
  let e := (φ (F t x)).toReal - m
  change φ (F t x) ≤ ((m + 2 * M + dist x w ^ 2 / t : ℝ) : EReal)
  rw [← coe_toReal_of_mem_dom hbot (hF.enters x hx t ht), EReal.coe_le_coe_iff]
  have hn : 0 ≤ dist x w ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  by_cases hlow : e ≤ 2 * M
  · dsimp only [e] at hlow
    linarith
  have h := hF.observer_descent hbot hlsc hm hA hlam_anti hlam_nonpos hlam_lin hD hS_sol
    hw hx hxw ht (lt_of_not_ge hlow)
  change dist (F t x) w ^ 2 + t * (e - 2 * M) ≤ dist x w ^ 2 at h
  have hle : e - 2 * M ≤ dist x w ^ 2 / t :=
    (le_div_iff₀ ht).2 (by nlinarith [sq_nonneg (dist (F t x) w)])
  dsimp only [e] at hle
  linarith only [hle]

/-- An infinite-energy initial point moves toward each nearby finite-energy observer.
The decrease in squared distance dominates every fixed linear rate near time zero. — codex -/
theorem IsLinearSublevelExtensionOn.initial_observer_descent {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (hF : IsLinearSublevelExtensionOn φ S F D m A B)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    (hD : dom φ ⊆ D)
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ D) (hxw : dist x w ^ 2 < 1 / A)
    (htop : φ x = ⊤) (k : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (F t x) w ^ 2 + k * t ≤ dist x w ^ 2 := by
  let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
  let c := m + 2 * M + max k 0
  have hu : Tendsto (fun t ↦ F t x) (𝓝[>] 0) (𝓝 x) := by
    simpa only [hF.zero x hx] using
      ((hF.continuous_time x hx 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have hc : (c : EReal) < φ x := htop ▸ EReal.coe_lt_top c
  filter_upwards [self_mem_nhdsWithin, hu.eventually (hlsc x c hc)] with t ht henergy
  change (c : EReal) < φ (F t x) at henergy
  have he : c < (φ (F t x)).toReal := by
    rwa [← coe_toReal_of_mem_dom hbot (hF.enters x hx t ht), EReal.coe_lt_coe_iff] at henergy
  change m + 2 * M + max k 0 < _ at he
  have hh : 2 * M < (φ (F t x)).toReal - m := by linarith [le_max_right k 0]
  have hd := hF.observer_descent hbot hlsc hm hA hlam_anti hlam_nonpos hlam_lin hD hS_sol
    hw hx hxw ht hh
  have hk : k ≤ (φ (F t x)).toReal - m - 2 * M := by linarith [le_max_left k 0]
  rw [mul_comm k t]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk ht.le)).trans hd

/-- The explicit finite-data Lipschitz factor holds on the whole smaller closed observer
ball, including initial points of infinite energy on its boundary. — codex -/
theorem IsLinearSublevelExtensionOn.stability_closed_ball {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (hF : IsLinearSublevelExtensionOn φ S F D m A B)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A) (hB : 0 ≤ B)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    (hD : dom φ ⊆ D)
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x y : X} (hw : w ∈ dom φ) (hx : x ∈ D) (hy : y ∈ D)
    (hxw : dist x w ^ 2 ≤ 1 / (2 * A)) (hyw : dist y w ^ 2 ≤ 1 / (2 * A))
    {t : ℝ} (ht : 0 ≤ t) :
    let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
    let t₀ := 1 / (8 * A * (M + 1))
    dist (F t x) (F t y) ≤ Real.exp (7 / 4 + (-lamc (m + (6 * M + 4))) *
      max (t - t₀) 0) * dist x y := by
  classical
  intro M t₀
  let K := Real.exp (7 / 4 + (-lamc (m + (6 * M + 4))) * max (t - t₀) 0)
  obtain ⟨hS0, hS_semi⟩ := hF.finite_time_laws hD hS_sol
  have hfinite := (linear_sublevel_local_lipschitz hbot hlsc hm hA hB hlam_anti
    hlam_nonpos hlam_lin hS0 hS_semi hS_sol hw).2.2
  have hradius : 1 / (2 * A) < 1 / A := one_div_lt_one_div_of_lt hA (by linarith)
  have half_bound {a : ℝ} (ha : a ≤ 1 / (2 * A)) : 1 / 2 * a ≤ 1 / (4 * A) := calc
    _ ≤ 1 / 2 * (1 / (2 * A)) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = _ := by ring
  let u := fun (z : X) (s : ℝ) ↦ if z ∈ dom φ then z else F s z
  have approx (z : X) (hz : z ∈ D) (hzw : dist z w ^ 2 ≤ 1 / (2 * A)) :
      (∀ᶠ s in 𝓝[>] (0 : ℝ), u z s ∈ dom φ ∧ 1 / 2 * dist (u z s) w ^ 2 ≤ 1 / (4 * A)) ∧
      Tendsto (u z) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun s ↦ S t (u z s)) (𝓝[>] 0) (𝓝 (F t z)) := by
    by_cases hzfin : z ∈ dom φ
    · simp only [u, ite_eq_left hzfin, hF.agrees z hzfin t ht]
      exact ⟨Eventually.of_forall fun _ ↦ ⟨hzfin, half_bound hzw⟩,
        tendsto_const_nhds, tendsto_const_nhds⟩
    simp only [u, ite_eq_right hzfin]
    have htop : φ z = ⊤ := top_unique (not_lt.mp hzfin)
    have hstay := hF.initial_observer_descent hbot hlsc hm hA hlam_anti hlam_nonpos
      hlam_lin hD hS_sol hw hz (hzw.trans_lt hradius) htop 0
    have hu : Tendsto (fun s ↦ F s z) (𝓝[>] 0) (𝓝 z) := by
      simpa only [hF.zero z hz] using
        ((hF.continuous_time z hz 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    refine ⟨?_, hu, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, hstay] with s hs hsw
      rw [zero_mul, add_zero] at hsw
      exact ⟨hF.enters z hz s hs, half_bound (hsw.trans hzw)⟩
    · have hshift : Tendsto (fun s : ℝ ↦ s + t) (𝓝[>] 0) (𝓝[Ici 0] t) := by
        apply tendsto_nhdsWithin_iff.mpr
        have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        refine ⟨by simpa only [zero_add] using hid.add_const t, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs using add_nonneg hs.le ht
      apply ((hF.continuous_time z hz t ht).tendsto.comp hshift).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using hF.restart z hz s hs t ht
  obtain ⟨hxb, hxl, hxF⟩ := approx x hx hxw
  obtain ⟨hyb, hyl, hyF⟩ := approx y hy hyw
  apply le_of_tendsto_of_tendsto (hxF.dist hyF) ((hxl.dist hyl).const_mul K)
  filter_upwards [hxb, hyb] with s hxs hys using
    hfinite (u x s) hxs.1 (u y s) hys.1 hxs.2 hys.2 t ht

/-- On the smaller closed observer ball, the original two-branch estimate holds up to and
including the boundary, for arbitrary initial energy. — codex -/
theorem IsLinearSublevelExtensionOn.energy_closed_ball {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (hF : IsLinearSublevelExtensionOn φ S F D m A B)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hm : ∀ z : X, (m : EReal) ≤ φ z) (hA : 0 < A) (hB : 0 ≤ B)
    {lamc : ℝ → ℝ} (hlam_anti : Antitone lamc) (hlam_nonpos : ∀ c, lamc c ≤ 0)
    (hlam_lin : ∀ c ≥ m, -lamc c ≤ A * (c - m) + B)
    (hD : dom φ ⊆ D)
    (hS_sol : ∀ z ∈ dom φ, IsSublevelSolution φ lamc (fun t ↦ S t z))
    {w x : X} (hw : w ∈ dom φ) (hx : x ∈ D) (hxw : dist x w ^ 2 ≤ 1 / (2 * A))
    {t : ℝ} (ht : 0 < t) : F t x ∈ sublevel φ (linearSublevelEnergyBound m A B (φ w).toReal t) := by
  have hradius : 1 / (2 * A) < 1 / A := one_div_lt_one_div_of_lt hA (by linarith)
  have h := hF.energy_all_time hbot hlsc hm hA hlam_anti hlam_nonpos hlam_lin
    hD hS_sol hw hx (hxw.trans_lt hradius) ht
  let M := 3 / 2 * ((φ w).toReal - m) + B / (2 * A)
  have he : m ≤ (φ w).toReal := by
    have he' := hm w
    rwa [← coe_toReal_of_mem_dom hbot hw, EReal.coe_le_coe_iff] at he'
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he)) (by positivity)
  change φ (F t x) ≤ ((m + 2 * M + dist x w ^ 2 / t : ℝ) : EReal) at h
  refine h.trans (EReal.coe_le_coe_iff.mpr ?_)
  change m + 2 * M + dist x w ^ 2 / t ≤
    if t ≤ 1 / (8 * A * (M + 1)) then m + (1 / (2 * A * t) + 2 * M) else m + (6 * M + 4)
  have hdist : dist x w ^ 2 / t ≤ 1 / (2 * A * t) := by
    simpa only [div_div] using div_le_div_of_nonneg_right hxw ht.le
  split_ifs with htime
  · linarith only [hdist]
  · have hcut : 0 < 1 / (8 * A * (M + 1)) := by positivity
    have hinv : 1 / (2 * A * t) ≤ 4 * (M + 1) := calc
      _ ≤ 1 / (2 * A * (1 / (8 * A * (M + 1)))) :=
        one_div_le_one_div_of_le (mul_pos (by positivity) hcut)
          (mul_le_mul_of_nonneg_left (le_of_not_ge htime) (by positivity))
      _ = _ := by field_simp [hA.ne', (show M + 1 ≠ 0 by linarith)]; ring
    linarith only [hdist, hinv]

/-- Every positive-time shift of the extension solves the original sublevel EVI. -/
theorem IsLinearSublevelExtensionOn.shift_solution {φ : X → EReal} {S F : ℝ → X → X}
    {D : Set X} {m A B : ℝ} (h : IsLinearSublevelExtensionOn φ S F D m A B) {lamc : ℝ → ℝ}
    (hS : ∀ y ∈ dom φ, IsSublevelSolution φ lamc (fun r ↦ S r y)) {x : X} (hx : x ∈ D)
    {s : ℝ} (hs : 0 < s) : IsSublevelSolution φ lamc (fun r ↦ F (s + r) x) := by
  have hsol := hS (F s x) (h.enters x hx s hs)
  have heq := h.restart x hx s hs
  refine ⟨hsol.continuousOn.congr (fun r hr ↦ heq r hr), ?_, ?_, ?_⟩
  · simpa only [add_zero] using h.enters x hx s hs
  · intro r hr
    simpa only [heq r hr, heq 0 le_rfl] using hsol.energy_le r hr
  · intro c hc
    exact ((hsol.isBaseSolution (by rwa [← heq 0 le_rfl])).congr heq).evi

/-- Theorem `sub:linear-extension`. At each nonnegative time, the extension is continuous
on the closure of the finite-energy domain. Agreement there is determined by agreement on
finite-energy data. — codex -/
theorem IsLinearSublevelExtensionOn.continuousOn_unique_map {φ : X → EReal} {S F : ℝ → X → X}
    {m A B : ℝ} (h : IsLinearSublevelExtensionOn φ S F (closure (dom φ)) m A B)
    (hA : 0 < A) {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (F t) (closure (dom φ)) ∧
    ∀ G : X → X, ContinuousOn G (closure (dom φ)) → (∀ y ∈ dom φ, G y = S t y) →
      EqOn G (F t) (closure (dom φ)) := by
  have hcont : ContinuousOn (F t) (closure (dom φ)) := by
    intro x hx
    let R := Real.sqrt (1 / (2 * A))
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨w, hw, hxw⟩ := Metric.mem_closure_iff.mp hx R hR
    have hxball : 1 / 2 * dist x w ^ 2 < 1 / (4 * A) := by
      have hs := sq_lt_sq' (by linarith [dist_nonneg (x := x) (y := w)]) hxw
      calc 1 / 2 * dist x w ^ 2 < 1 / 2 * R ^ 2 := mul_lt_mul_of_pos_left hs (by norm_num)
        _ = 1 / (4 * A) := by dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; ring
    have near : ∀ᶠ y in 𝓝[closure (dom φ)] x, 1 / 2 * dist y w ^ 2 < 1 / (4 * A) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hxball)
    obtain ⟨K, _, _, hK⟩ := h.stability w hw
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((near.and self_mem_nhdsWithin).mono fun y hy ↦ hK y hy.2 x hx hy.1 hxball t ht) ?_
    have hid : Tendsto (fun y : X ↦ y) (𝓝[closure (dom φ)] x) (𝓝 x) := nhdsWithin_le_nhds
    simpa only [dist_self, mul_zero] using
      (tendsto_const_nhds (x := K t)).mul (hid.dist (tendsto_const_nhds (x := x)))
  refine ⟨hcont, fun G hG hagree ↦ ?_⟩
  have heq : EqOn G (F t) (dom φ) := fun y hy ↦ (hagree y hy).trans (h.agrees y hy t ht).symm
  exact heq.of_subset_closure hG hcont subset_closure (Subset.rfl)

/-- At each nonnegative time the local stability estimate gives a continuous map on a dense
domain's completion, uniquely specified by its values on finite-energy points. -/
theorem IsLinearSublevelExtensionOn.continuous_unique_map {φ : X → EReal} {S F : ℝ → X → X}
    {m A B : ℝ} (h : IsLinearSublevelExtensionOn φ S F univ m A B) (hdense : Dense (dom φ))
    (hA : 0 < A) {t : ℝ} (ht : 0 ≤ t) : Continuous (F t) ∧
    ∀ G : X → X, Continuous G → (∀ y ∈ dom φ, G y = S t y) → G = F t := by
  rw [← hdense.closure_eq] at h
  simpa only [hdense.closure_eq, continuousOn_univ, eqOn_univ] using
    h.continuousOn_unique_map hA ht

private theorem powerLam_rate_bounds {P : ℝ} (hP : 0 < P) :
    Antitone (powerLam P) ∧ (∀ c, powerLam P c ≤ 0) ∧
      ∀ c ≥ 0, -powerLam P c ≤ P * 2 ^ (P + 1) * (c - 0) + 0 := by
  have hA : 0 < P * 2 ^ (P + 1) := by positivity
  exact ⟨fun _ _ hcd ↦ neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max hcd le_rfl) hA.le),
    fun c ↦ neg_nonpos.mpr (mul_nonneg hA.le (le_max_right c 0)),
    fun c hc ↦ by simp [powerLam_of_nonneg P hc]⟩

/-- The observer estimate for the nonnegative power-energy flows from 4df. — codex -/
theorem IsLinearSublevelExtensionOn.power_energy_all_time {φ : X → EReal} {S F : ℝ → X → X}
    {P : ℝ} (hF : IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0)
    (hP : 0 < P) (hlsc : LowerSemicontinuous φ) (hn : ∀ y, 0 ≤ φ y)
    (hS : ∀ y ∈ dom φ, IsSublevelSolution φ (powerLam P) (fun t ↦ S t y))
    {w x : X} (hw : w ∈ dom φ) (hxw : dist x w ^ 2 < 1 / (P * 2 ^ (P + 1)))
    {t : ℝ} (ht : 0 < t) : F t x ∈ sublevel φ (3 * (φ w).toReal + dist x w ^ 2 / t) := by
  obtain ⟨hanti, hnonpos, hlin⟩ := powerLam_rate_bounds hP
  have hbot : NeverBot φ := fun y ↦ (EReal.bot_lt_zero.trans_le (hn y)).ne'
  have h := hF.energy_all_time hbot hlsc (by simpa only [EReal.coe_zero] using hn)
    (by positivity) hanti hnonpos hlin (subset_univ _) hS hw (mem_univ x) hxw ht
  convert h using 2
  ring

/-- For the power curvature law the closed-ball stability factor depends only on the exponent,
the observer energy and elapsed time. — codex -/
theorem IsLinearSublevelExtensionOn.power_stability_closed_ball {φ : X → EReal} {S F : ℝ → X → X}
    {P : ℝ} (hF : IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0)
    (hP : 0 < P) (hlsc : LowerSemicontinuous φ) (hn : ∀ y, 0 ≤ φ y)
    (hS : ∀ y ∈ dom φ, IsSublevelSolution φ (powerLam P) (fun t ↦ S t y))
    {w x y : X} (hw : w ∈ dom φ) (hxw : dist x w ^ 2 ≤ 1 / (2 * (P * 2 ^ (P + 1))))
    (hyw : dist y w ^ 2 ≤ 1 / (2 * (P * 2 ^ (P + 1)))) {t : ℝ} (ht : 0 ≤ t) :
    let A := P * 2 ^ (P + 1)
    let M := 3 / 2 * (φ w).toReal
    let t₀ := 1 / (8 * A * (M + 1))
    dist (F t x) (F t y) ≤ Real.exp (7 / 4 + A * (6 * M + 4) * max (t - t₀) 0) * dist x y := by
  intro A M t₀
  obtain ⟨hanti, hnonpos, hlin⟩ := powerLam_rate_bounds hP
  have hbot : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le (hn z)).ne'
  have he := EReal.toReal_nonneg (hn w)
  have hc : 0 ≤ 6 * M + 4 := by dsimp only [M]; positivity
  have h := hF.stability_closed_ball hbot hlsc (by simpa only [EReal.coe_zero] using hn)
    (by positivity) le_rfl hanti hnonpos hlin (subset_univ _) hS hw (mem_univ x) (mem_univ y)
    hxw hyw ht
  simp only [sub_zero, zero_div, add_zero, zero_add] at h
  change dist (F t x) (F t y) ≤ Real.exp (7 / 4 + (-powerLam P (6 * M + 4)) *
    max (t - t₀) 0) * dist x y at h
  rwa [powerLam_of_nonneg P hc, neg_neg] at h

/-- The power-energy curvature constant has linear growth with slope `P * 2 ^ (P + 1)`.
For a nonnegative energy with dense finite-energy domain the extension therefore acts on all data. -/
theorem linear_sublevel_extension_of_powerLam [CompleteSpace X] {φ : X → EReal} {P : ℝ}
    (hP : 0 < P) (hlsc : LowerSemicontinuous φ) (hn : ∀ y, 0 ≤ φ y) (hdense : Dense (dom φ))
    {S : ℝ → X → X} (hS : ∀ y ∈ dom φ, S 0 y = y ∧ IsSublevelSolution φ (powerLam P) (fun r ↦ S r y))
    (hsemi : ∀ y ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) y = S t (S s y)) :
    ∃ F : ℝ → X → X, IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ t ≥ 0, Continuous (F t) ∧ ∀ G : X → X, Continuous G → (∀ y ∈ dom φ, G y = S t y) → G = F t := by
  have hA : 0 < P * 2 ^ (P + 1) := by positivity
  obtain ⟨hanti, hnonpos, hlin⟩ := powerLam_rate_bounds hP
  have hbot : NeverBot φ := fun y ↦ (EReal.bot_lt_zero.trans_le (hn y)).ne'
  obtain ⟨F, hF⟩ := linear_sublevel_extension_unique hbot hlsc (m := 0) (B := 0)
    (by simpa only [EReal.coe_zero] using hn) hA le_rfl hanti hnonpos hlin
    (fun y hy ↦ (hS y hy).1) (fun y hy s hs t ht ↦ hsemi y hy s t hs ht) (fun y hy ↦ (hS y hy).2)
  rw [hdense.closure_eq] at hF
  exact ⟨F, hF, fun _ ht ↦ hF.continuous_unique_map hdense hA ht⟩

end EVIPaper.Sec8
