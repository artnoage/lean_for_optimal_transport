module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.SublevelSchemeNodeLimit
public import EVIPaper.Sec8.PowerExtension
import Mathlib.Tactic

/-! Smoothing of sublevel flows from a superquadratic metric-slope estimate. Exact
minimizing steps suffice. No differentiability of energy along the flow is assumed.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open Sec2 Set Filter Topology

/-- The slope-squared estimate above a threshold. A finite real upper bound on the slope
also covers a zero slope, while the claimed lower bound is automatic at infinite slope. -/
def HasPowerDissipation {X : Type*} [MetricSpace X] (φ : X → EReal) (A C k : ℝ) : Prop :=
  ∀ x ∈ dom φ, A ≤ (φ x).toReal → ∀ s : ℝ, metricSlope φ x ≤ (s : EReal) →
    C * (φ x).toReal ^ (k + 1) ≤ s ^ 2

private theorem inverse_power_step {x y k a τ : ℝ} (hy : 0 < y) (hk : 1 ≤ k)
    (ha : 0 < a) (hτ : 0 < τ) (hsmall : a * τ * y ^ k ≤ 1)
    (hdrop : a * τ * y ^ (k + 1) ≤ x - y) :
    a * τ / 2 ≤ 1 / y ^ k - 1 / x ^ k := by
  let b := a * τ * y ^ k
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h1 : 0 < 1 + b := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + b by linarith) hk
  rw [Real.rpow_one] at hpow
  have hxy : y * (1 + b) ≤ x := by
    rw [Real.rpow_add_one hy.ne'] at hdrop
    dsimp [b]
    linarith only [hdrop]
  have hr : y ^ k * (1 + b) ≤ x ^ k := calc
    _ ≤ y ^ k * (1 + b) ^ k := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hy.le _)
    _ = (y * (1 + b)) ^ k := (Real.mul_rpow hy.le h1.le).symm
    _ ≤ x ^ k := Real.rpow_le_rpow (mul_nonneg hy.le h1.le) hxy (by linarith)
  have hyk : 0 < y ^ k := Real.rpow_pos_of_pos hy _
  calc
    a * τ / 2 ≤ a * τ / (1 + b) :=
      div_le_div_of_nonneg_left (mul_pos ha hτ).le h1 (by change b ≤ 1 at hsmall; linarith)
    _ = 1 / y ^ k - 1 / (y ^ k * (1 + b)) := by
      field_simp [hyk.ne', h1.ne']
      dsimp [b]
      ring
    _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le (mul_pos hyk h1) hr) _

variable {X : Type*} [MetricSpace X] {φ : X → EReal}

/-- The inverse power grows by a fixed amount per step as long as the terminal energy
is above the threshold. The power is the dissipation exponent minus one. -/
theorem mm_inverse_energy_bound {A C k τ : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hk : 1 ≤ k)
    (hn : ∀ x, 0 ≤ φ x) (hd : HasPowerDissipation φ A C k) {U : ℕ → X}
    (hτ : 0 < τ) (hU : IsMMScheme φ τ U)
    (hsmall : C / 2 * τ * (φ (U 0)).toReal ^ k ≤ 1) (n : ℕ) (hhigh : A < (φ (U n)).toReal) :
    C / 4 * ((n : ℝ) * τ) ≤ 1 / (φ (U n)).toReal ^ k := by
  let e (j : ℕ) := (φ (U j)).toReal
  have hbot : NeverBot φ := fun x ↦ (EReal.bot_lt_zero.trans_le (hn x)).ne'
  have he (j : ℕ) : (e j : EReal) = φ (U j) := coe_toReal_of_mem_dom hbot (hU.mem_dom hτ j)
  have hmono : Antitone e := by
    intro i j hij
    exact EReal.coe_le_coe_iff.mp (by rw [he, he]; exact hU.energy_antitone hτ hij)
  change C / 4 * ((n : ℝ) * τ) ≤ 1 / (e n) ^ k
  change A < e n at hhigh
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity [hA.trans_lt hhigh]
  | succ j ih =>
    have hy := hA.trans_lt hhigh
    have hx := hmono (Nat.le_succ j)
    have hpow := Real.rpow_le_rpow hy.le (hmono (Nat.zero_le _)) (by linarith : 0 ≤ k)
    have hbounded := (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ C / 2 * τ)).trans hsmall
    have hs := hd _ (hU.mem_dom hτ _) hhigh.le _ (ms_step_slope_le hbot hτ (hU.step j) (hU.mem_dom hτ j))
    have hdrop : C / 2 * τ * e (j + 1) ^ (k + 1) ≤ e j - e (j + 1) := calc
      _ = (C * e (j + 1) ^ (k + 1)) * (τ / 2) := by ring
      _ ≤ (dist (U j) (U (j + 1)) / τ) ^ 2 * (τ / 2) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = dist (U j) (U (j + 1)) ^ 2 / (2 * τ) := by field_simp
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by
        simpa only [e, mul_comm] using hU.dist_sq_le hτ hbot j)
    have hgain := inverse_power_step hy hk (by positivity) hτ hbounded hdrop
    have hprev := ih (hhigh.trans_le hx)
    push_cast
    linarith only [hgain, hprev]

variable [GeodesicSpace X] {lamc g : ℝ → ℝ} {S : ℝ → X → X}

/-- Uniform energy bound for every positive time on the finite-energy domain.
The prefactor comes from the exact minimizing-movement inequality. -/
theorem sublevel_smoothing_of_power_dissipation (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    (hn : ∀ x, 0 ≤ φ x) {A C k : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hk : 1 ≤ k)
    (hd : HasPowerDissipation φ A C k)
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x))
    (hsemi : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    {x : X} (hx : x ∈ dom φ) {δ : ℝ} (hδ : 0 < δ)
    (hex : ∀ τ : ℝ, 0 < τ → τ ≤ δ → ∃ U, U 0 = x ∧ IsMMScheme φ τ U)
    {t : ℝ} (ht : 0 < t) :
    S t x ∈ sublevel φ (max A ((4 / C) ^ (1 / k) * t ^ (-(1 / k)))) := by
  have hk0 : 0 < k := by linarith
  have hbot : NeverBot φ := fun y ↦ (EReal.bot_lt_zero.trans_le (hn y)).ne'
  let D := C / 2 * (φ x).toReal ^ k
  have he0 := EReal.toReal_nonneg (hn x)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD1 : 0 < D + 1 := by linarith
  let τstar := min δ (1 / (D + 1))
  have hstar : 0 < τstar := lt_min hδ (by positivity)
  apply sublevel_mem_closed_of_terminal_nodes hlsc hSL hn hS hsemi hx hstar
    (fun τ hτ hτs ↦ hex τ hτ (hτs.trans (min_le_left _ _)))
    (isClosed_sublevel hlsc _) _ (T := t) ⟨ht.le, le_rfl⟩
  intro τ hτ hs U h₀ hU n htime
  have hsmall : C / 2 * τ * (φ (U 0)).toReal ^ k ≤ 1 := by
    have h := (le_div_iff₀ hD1).mp (hs.trans (min_le_right _ _))
    rw [h₀]
    change C / 2 * τ * (φ x).toReal ^ k ≤ 1
    dsimp [D] at h
    linarith only [h, hτ.le]
  let y := (φ (U n)).toReal
  have hf : (y : EReal) = φ (U n) := coe_toReal_of_mem_dom hbot (hU.mem_dom hτ n)
  change φ (U n) ≤ _
  rw [← hf, EReal.coe_le_coe_iff]
  by_cases hlow : y ≤ A
  · exact hlow.trans (le_max_left _ _)
  have hy := hA.trans_lt (lt_of_not_ge hlow)
  have hbound := mm_inverse_energy_bound hA hC hk hn hd hτ hU hsmall n (lt_of_not_ge hlow)
  rw [htime] at hbound
  change C / 4 * t ≤ 1 / y ^ k at hbound
  have hpow : y ^ k ≤ 4 / (C * t) := by
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hy k)).mp hbound
    apply (le_div_iff₀ (mul_pos hC ht)).mpr
    linarith only [h]
  apply le_trans _ (le_max_right _ _)
  calc
    y = (y ^ k) ^ (1 / k) := by rw [← Real.rpow_mul hy.le, mul_one_div_cancel hk0.ne', Real.rpow_one]
    _ ≤ (4 / (C * t)) ^ (1 / k) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hy.le _) hpow (by positivity)
    _ = (4 / C) ^ (1 / k) * t ^ (-(1 / k)) := by
      rw [show 4 / (C * t) = 4 / C * t⁻¹ by ring, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow ht.le, Real.rpow_neg ht.le]

/-- A continuous semigroup on the whole space extending the finite-energy flow, with
instant energy smoothing and stability independent of the initial energies. -/
structure IsRegularizingExtension (φ : X → EReal) (S F : ℝ → X → X)
    (bound factor : ℝ → ℝ) : Prop where
  agrees : ∀ x ∈ dom φ, ∀ t ≥ 0, F t x = S t x
  zero : ∀ x, F 0 x = x
  continuous_time : ∀ x, ContinuousOn (fun t ↦ F t x) (Ici 0)
  stability : ∀ x y, ∀ t ≥ 0, dist (F t x) (F t y) ≤ factor t * dist x y
  semigroup : ∀ x, ∀ s ≥ 0, ∀ t ≥ 0, F (t + s) x = F t (F s x)
  energy : ∀ x, ∀ t > 0, F t x ∈ sublevel φ (bound t)
  restart : ∀ x, ∀ s > 0, ∀ h ≥ 0, F (s + h) x = S h (F s x)
  unique_curve : ∀ x (v : ℝ → X), ContinuousOn v (Ici 0) → v 0 = x →
    (∀ t > 0, v t ∈ dom φ) → (∀ s > 0, ∀ h ≥ 0, v (s + h) = S h (v s)) →
    ∀ t ≥ 0, v t = F t x

omit [GeodesicSpace X] in
/-- A regularizing extension is unique among continuous spatial extensions at each time. -/
theorem IsRegularizingExtension.unique_map {F : ℝ → X → X} {B K : ℝ → ℝ}
    (h : IsRegularizingExtension φ S F B K) (hdense : Dense (dom φ)) {t : ℝ} (ht : 0 ≤ t)
    {G : X → X} (hG : Continuous G) (hagrees : ∀ x ∈ dom φ, G x = S t x) : G = F t := by
  have hLip : LipschitzWith (K t).toNNReal (F t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ (h.stability x y t ht).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact Continuous.ext_on hdense hG hLip.continuous (fun x hx ↦ (hagrees x hx).trans
    (h.agrees x hx t ht).symm)

omit [GeodesicSpace X] in
/-- A uniform finite-energy bound and contraction on each sublevel give the regularizing
extension with the same energy bound on the whole space. Author: codex. -/
theorem sublevel_extension_of_energy_bound [CompleteSpace X]
    (hlsc : LowerSemicontinuous φ) (hdense : Dense (dom φ))
    {A M α L : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hα : 0 < α) (hα1 : α < 1) (hL : 0 ≤ L)
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x))
    (hsemi : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    (hsm : ∀ x ∈ dom φ, ∀ t > 0, S t x ∈ sublevel φ (max A (M * t ^ (-α))))
    (hcon : ∀ a ≥ 0, ∀ x ∈ sublevel φ a, ∀ y ∈ sublevel φ a, ∀ t ≥ 0,
      dist (S t x) (S t y) ≤ Real.exp (L * a * t) * dist x y) :
    ∃ F, IsRegularizingExtension φ S F (fun t ↦ max A (M * t ^ (-α)))
      (PowerExtension.contractionFactor L A M α) := by
  have h0 (x : X) (hx : x ∈ dom φ) : S 0 x = x := (hS x hx).1
  have hcont (x : X) (hx : x ∈ dom φ) := (hS x hx).2.continuousOn
  have ht0 (x : X) (hx : x ∈ dom φ) : Tendsto (S · x) (𝓝[>] 0) (𝓝 x) := by
    have h : Tendsto (S · x) (𝓝[>] 0) (𝓝 (S 0 x)) :=
      (hcont x hx 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa only [h0 x hx] using h
  have hlip (x : X) (hx : x ∈ dom φ) (y : X) (hy : y ∈ dom φ) (t : ℝ) (ht : 0 ≤ t) :=
    PowerExtension.integrable_sublevel_contraction hL hA hM hα hα1 h0
      (fun z hz s hs r hr ↦ hsemi z hz s r hs hr) ht0 hsm hcon hx hy ht
  have hext := PowerExtension.sublevel_flow_extension_unique hlsc
    (PowerExtension.contractionFactor_mono hL hA hM hα1)
    (fun t _ ↦ (Real.exp_pos _).le) h0 (fun x hx t ht ↦ (hS x hx).2.mem_dom ht) hcont
    (fun x hx s hs t ht ↦ hsemi x hx s t hs ht) hsm hlip
  rw [hdense.closure_eq] at hext
  obtain ⟨F, he, hz, ht, _, hl, hs, hb, hr, hu⟩ := hext
  exact ⟨F, he, fun x ↦ hz x trivial, fun x ↦ ht x trivial,
    fun x y ↦ hl x trivial y trivial, fun x ↦ hs x trivial, fun x ↦ hb x trivial,
    fun x ↦ hr x trivial, fun x ↦ hu x trivial⟩

/-- Slope dissipation, a linear sublevel contraction constant, and dense finite-energy
data imply a unique positive-time regularizing extension. The discrete argument supplies
the energy estimate used by antigravity's extension theorem. -/
theorem sublevel_extension_of_power_dissipation [CompleteSpace X]
    (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g) (hn : ∀ x, 0 ≤ φ x)
    (hdense : Dense (dom φ)) {A C k L : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hk : 1 < k)
    (hL : 0 ≤ L) (hd : HasPowerDissipation φ A C k)
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x))
    (hsemi : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    (hex : ∀ x ∈ dom φ, ∃ δ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ δ →
      ∃ U, U 0 = x ∧ IsMMScheme φ τ U)
    (hcon : ∀ a ≥ 0, ∀ x ∈ sublevel φ a, ∀ y ∈ sublevel φ a, ∀ t ≥ 0,
      dist (S t x) (S t y) ≤ Real.exp (L * a * t) * dist x y) :
    ∃ F, IsRegularizingExtension φ S F
      (fun t ↦ max A ((4 / C) ^ (1 / k) * t ^ (-(1 / k))))
      (PowerExtension.contractionFactor L A ((4 / C) ^ (1 / k)) (1 / k)) := by
  let α := 1 / k
  let M := (4 / C) ^ α
  have hα : 0 < α := one_div_pos.mpr (zero_lt_one.trans hk)
  have hα1 : α < 1 := (div_lt_one (zero_lt_one.trans hk)).mpr hk
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hsm (x : X) (hx : x ∈ dom φ) (t : ℝ) (ht : 0 < t) :
      S t x ∈ sublevel φ (max A (M * t ^ (-α))) := by
    obtain ⟨δ, hδ, hex'⟩ := hex x hx
    exact sublevel_smoothing_of_power_dissipation hlsc hSL hn hA hC hk.le hd hS hsemi hx hδ hex' ht
  exact sublevel_extension_of_energy_bound hlsc hdense hA hM hα hα1 hL hS hsemi hsm hcon

end EVIPaper.Sec8
