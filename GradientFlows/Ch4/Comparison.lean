module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Interpolation
public import GradientFlows.Ch4.Gronwall

/-!
# AGS Section 4.1.2: comparison between discrete solutions (Corollaries 4.1.5, 4.1.7; Lemma 4.1.6)

Formalises `AGS-4.1.5` (Corollary 4.1.5, pp. 86–87), `AGS-4.1.6` (Lemma 4.1.6, pp. 87–88), and
`AGS-4.1.7` (Corollary 4.1.7, p. 88).

## Main definitions
* `GradientFlows.bilinearDistSq` — the piecewise bilinear squared distance `d²_{τη}(t, s)`
  (AGS (4.1.14), (4.1.18)).
* `GradientFlows.interpStepDist` — the interpolation defect `𝒟_τ(t) = (1 − ℓ_τ(t)) d(Ū_τ(t), U̲_τ(t))`
  (AGS (4.1.22)).
* `GradientFlows.residualSup` — the weighted residual supremum `R_τ(T)` (AGS (4.1.27)).

## Main theorems
* `GradientFlows.bilinearDistSq_symm` — symmetry `d²_{τη}(t, s) = d²_{ητ}(s, t)` (AGS (4.1.19)).
* `GradientFlows.IsDiscreteSolution.deriv_bilinearDistSq_diag_le_zero`,
  `GradientFlows.IsDiscreteSolution.bilinearDistSq_diag_le_zero` — **Corollary 4.1.5** (`λ = 0`,
  AGS (4.1.15)–(4.1.16)).
* `GradientFlows.affineInterp_dist_le_sqrt`, `GradientFlows.affineInterp_sqrt_le_sqrt_bilinearDistSq`
  — concavity inequalities (AGS (4.1.20)–(4.1.21)).
* `GradientFlows.dist_interp_sq_sub_affineInterp_le` — AGS (4.1.24).
* `GradientFlows.IsDiscreteSolution.interp_variational_ineq_dist_of_nonpos`,
  `GradientFlows.IsDiscreteSolution.interp_variational_ineq_dist` — **Lemma 4.1.6** (AGS (4.1.23)
  for `λ ≤ 0`, and with the additional `(λ⁺ / 2) (1 − ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t))` term for `λ > 0`).
* `GradientFlows.IsDiscreteSolution.deriv_bilinearDistSq_diag_le_of_nonpos`,
  `GradientFlows.IsDiscreteSolution.deriv_bilinearDistSq_diag_le`,
  `GradientFlows.IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_nonpos`,
  `GradientFlows.IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_le`,
  `GradientFlows.IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le` — **Corollary 4.1.7**
  (AGS (4.1.25)–(4.1.27) for `λ ≤ 0`, and the general-`λ` form, parameterised by `μ ≤ λ`).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-! ### Piecewise-affine regularity and cell-wise integrability -/

namespace Partition

/-- For `s > 0`, `s` lies in the half-open cell `(t_{index s - 1}, t_{index s}]`. -/
theorem mem_Ioc_index_of_pos (P : Partition) {s : ℝ} (hs : 0 < s) :
    s ∈ Ioc (P.t (P.index s - 1)) (P.t (P.index s)) := by
  have hpos : 0 < P.index s := Nat.pos_of_ne_zero fun h =>
    not_le.2 hs (P.index_eq_zero_iff.1 h)
  exact (P.index_eq_iff hpos).1 rfl

/-- For `s > 0`, `P.index s = (P.index s - 1) + 1`. -/
theorem index_eq_sub_one_add_one (P : Partition) {s : ℝ} (hs : 0 < s) :
    P.index s = (P.index s - 1) + 1 := by
  have hpos : 0 < P.index s := Nat.pos_of_ne_zero fun h =>
    not_le.2 hs (P.index_eq_zero_iff.1 h)
  omega

/-- For `s ≤ 0`, `P.ell s = 0`. -/
theorem ell_of_nonpos (P : Partition) {s : ℝ} (hs : s ≤ 0) : P.ell s = 0 := by
  simp [ell, P.index_eq_zero_iff.2 hs]

/-- Everywhere on `ℝ`, `ℓ_τ(s) ∈ [0, 1]`. -/
theorem ell_mem_Icc_all (P : Partition) (s : ℝ) : P.ell s ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [P.ell_of_nonpos hs]; exact ⟨le_rfl, zero_le_one⟩
  · have hmem := P.mem_Ioc_index_of_pos hs
    have hidx := P.index_eq_sub_one_add_one hs
    rw [hidx] at hmem
    exact P.ell_mem_Icc hmem

/-- `P.affineInterp f` agrees with `f` at every node `P.t n`. -/
@[simp] theorem affineInterp_t (P : Partition) (f : ℕ → ℝ) (n : ℕ) :
    P.affineInterp f (P.t n) = f n := by
  have hmem : P.t n ∈ Icc (P.t n) (P.t (n + 1)) :=
    ⟨le_rfl, (P.t_strictMono (Nat.lt_succ_self n)).le⟩
  rw [P.affineInterp_of_mem_Icc f hmem]
  simp

/-- `P.affineInterp f 0 = f 0`. -/
@[simp] theorem affineInterp_zero (P : Partition) (f : ℕ → ℝ) :
    P.affineInterp f 0 = f 0 := by
  simpa [P.t_zero] using P.affineInterp_t f 0

/-- `P.affineInterp f s = f 0` for `s ≤ 0`. -/
theorem affineInterp_of_nonpos (P : Partition) (f : ℕ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    P.affineInterp f s = f 0 := by
  simp [affineInterp, P.index_eq_zero_iff.2 hs]

/-- Nonnegativity of `P.affineInterp f` when `f ≥ 0`. -/
theorem affineInterp_nonneg (P : Partition) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (s : ℝ) :
    0 ≤ P.affineInterp f s := by
  unfold affineInterp
  split_ifs with h
  · exact hf 0
  · have hℓ := P.ell_mem_Icc_all s
    nlinarith [hf (P.index s - 1), hf (P.index s), hℓ.1, hℓ.2]

/-- Additivity of `P.affineInterp`. -/
theorem affineInterp_add (P : Partition) (f g : ℕ → ℝ) (s : ℝ) :
    P.affineInterp (fun n => f n + g n) s = P.affineInterp f s + P.affineInterp g s := by
  unfold affineInterp
  split_ifs <;> ring

/-- Scalar multiplication commutes with `P.affineInterp`. -/
theorem affineInterp_const_mul (P : Partition) (c : ℝ) (f : ℕ → ℝ) (s : ℝ) :
    P.affineInterp (fun n => c * f n) s = c * P.affineInterp f s := by
  unfold affineInterp
  split_ifs <;> ring

/-- Constant sequences interpolate to themselves. -/
theorem affineInterp_const (P : Partition) (c : ℝ) (s : ℝ) :
    P.affineInterp (fun _ => c) s = c := by
  unfold affineInterp
  split_ifs <;> ring

/-- Pointwise monotonicity of `P.affineInterp`. -/
theorem affineInterp_mono (P : Partition) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (s : ℝ) :
    P.affineInterp f s ≤ P.affineInterp g s := by
  unfold affineInterp
  split_ifs with hz
  · exact h 0
  · have hℓ := P.ell_mem_Icc_all s
    nlinarith [h (P.index s - 1), h (P.index s), hℓ.1, hℓ.2]

/-- Concavity of `Real.sqrt` along `P.affineInterp` (basis for AGS (4.1.20)–(4.1.21)). -/
theorem affineInterp_sqrt_le_sqrt_affineInterp (P : Partition) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (s : ℝ) :
    P.affineInterp (fun n => Real.sqrt (f n)) s ≤ Real.sqrt (P.affineInterp f s) := by
  unfold affineInterp
  split_ifs with hz
  · exact le_rfl
  · dsimp only
    have hℓ := P.ell_mem_Icc_all s
    set a := Real.sqrt (f (P.index s - 1))
    set b := Real.sqrt (f (P.index s))
    have ha : a ^ 2 = f (P.index s - 1) := Real.sq_sqrt (hf _)
    have hb : b ^ 2 = f (P.index s) := Real.sq_sqrt (hf _)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    rw [Real.le_sqrt (by nlinarith [hℓ.1, hℓ.2]) (by nlinarith [hf (P.index s - 1), hf (P.index s), hℓ.1, hℓ.2])]
    rw [← ha, ← hb]
    have hdiff : (1 - P.ell s) * a ^ 2 + P.ell s * b ^ 2 -
        ((1 - P.ell s) * a + P.ell s * b) ^ 2 = P.ell s * (1 - P.ell s) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ P.ell s * (1 - P.ell s) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hℓ.1 (by linarith [hℓ.2])) (sq_nonneg _)
    linarith

/-- Difference bound on `(-∞, P.t M]`: `|P.affineInterp f s - P.affineInterp g s|` is bounded by
the maximum discrepancy over `k ≤ M`. -/
theorem abs_affineInterp_sub_le (P : Partition) (f g : ℕ → ℝ) {M : ℕ} {C : ℝ}
    (hC : ∀ k ≤ M, |f k - g k| ≤ C) {s : ℝ} (hs : s ≤ P.t M) :
    |P.affineInterp f s - P.affineInterp g s| ≤ C := by
  have hidx : P.index s ≤ M := P.index_le_of_le_t hs
  unfold affineInterp
  split_ifs with hz
  · exact hC 0 (Nat.zero_le M)
  · have hℓ := P.ell_mem_Icc_all s
    have h1 : |f (P.index s - 1) - g (P.index s - 1)| ≤ C := hC _ (by omega)
    have h2 : |f (P.index s) - g (P.index s)| ≤ C := hC _ hidx
    have heq : (1 - P.ell s) * f (P.index s - 1) + P.ell s * f (P.index s) -
        ((1 - P.ell s) * g (P.index s - 1) + P.ell s * g (P.index s)) =
        (1 - P.ell s) * (f (P.index s - 1) - g (P.index s - 1)) +
          P.ell s * (f (P.index s) - g (P.index s)) := by ring
    rw [heq]
    calc |(1 - P.ell s) * (f (P.index s - 1) - g (P.index s - 1)) +
            P.ell s * (f (P.index s) - g (P.index s))|
        ≤ |(1 - P.ell s) * (f (P.index s - 1) - g (P.index s - 1))| +
            |P.ell s * (f (P.index s) - g (P.index s))| := abs_add_le _ _
      _ = (1 - P.ell s) * |f (P.index s - 1) - g (P.index s - 1)| +
            P.ell s * |f (P.index s) - g (P.index s)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hℓ.2]), abs_of_nonneg hℓ.1]
      _ ≤ (1 - P.ell s) * C + P.ell s * C := by nlinarith [hℓ.1, hℓ.2]
      _ = C := by ring

/-- Gluing `LipschitzOnWith` across two adjacent closed intervals `[a, b]` and `[b, c]`. -/
private theorem lipschitzOnWith_Icc_union {g : ℝ → ℝ} {a b c : ℝ} {K₁ K₂ : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : LipschitzOnWith K₁ g (Icc a b)) (h₂ : LipschitzOnWith K₂ g (Icc b c)) :
    LipschitzOnWith (max K₁ K₂) g (Icc a c) := by
  have h₁' : LipschitzOnWith (max K₁ K₂) g (Icc a b) := h₁.weaken (le_max_left _ _)
  have h₂' : LipschitzOnWith (max K₁ K₂) g (Icc b c) := h₂.weaken (le_max_right _ _)
  rw [lipschitzOnWith_iff_dist_le_mul] at h₁' h₂' ⊢
  intro x hx y hy
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · exact h₁' x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
  · have h1 := h₁' x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
    have h2 := h₂' b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩
    have hdist : dist x b + dist b y = dist x y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    calc dist (g x) (g y) ≤ dist (g x) (g b) + dist (g b) (g y) := dist_triangle _ _ _
      _ ≤ ↑(max K₁ K₂) * dist x b + ↑(max K₁ K₂) * dist b y := add_le_add h1 h2
      _ = ↑(max K₁ K₂) * dist x y := by rw [← mul_add, hdist]
  · have h1 := h₂' x ⟨hbx, hx.2⟩ b ⟨le_rfl, hbc⟩
    have h2 := h₁' b ⟨hab, le_rfl⟩ y ⟨hy.1, hyb⟩
    have hdist : dist x b + dist b y = dist x y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    calc dist (g x) (g y) ≤ dist (g x) (g b) + dist (g b) (g y) := dist_triangle _ _ _
      _ ≤ ↑(max K₁ K₂) * dist x b + ↑(max K₁ K₂) * dist b y := add_le_add h1 h2
      _ = ↑(max K₁ K₂) * dist x y := by rw [← mul_add, hdist]
  · exact h₂' x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

/-- `P.affineInterp f` is Lipschitz on `[0, P.t N]` for every `N`. -/
theorem exists_lipschitzOnWith_affineInterp_t (P : Partition) (f : ℕ → ℝ) (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (P.affineInterp f) (Icc 0 (P.t N)) := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    rw [P.t_zero, Icc_self, lipschitzOnWith_iff_dist_le_mul]
    rintro x rfl y rfl
    simp
  | succ N ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    let sN : ℝ := |f (N + 1) - f N| / P.step N
    have hsN : 0 ≤ sN := div_nonneg (abs_nonneg _) (P.step_pos N).le
    let K₂ : ℝ≥0 := ⟨sN, hsN⟩
    refine ⟨max K₁ K₂, lipschitzOnWith_Icc_union (P.t_nonneg N)
      (P.t_strictMono (Nat.lt_succ_self N)).le hK₁ ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [P.affineInterp_of_mem_Icc f hx, P.affineInterp_of_mem_Icc f hy, Real.dist_eq, Real.dist_eq]
    have hτ := P.step_pos N
    have hsub : f N + (x - P.t N) / P.step N * (f (N + 1) - f N) -
        (f N + (y - P.t N) / P.step N * (f (N + 1) - f N)) =
        ((f (N + 1) - f N) / P.step N) * (x - y) := by
      field_simp; ring
    rw [hsub, abs_mul, abs_div, abs_of_pos hτ]
    exact le_rfl

/-- `P.affineInterp f` is Lipschitz on `[0, T]` for every `T`. -/
theorem exists_lipschitzOnWith_affineInterp (P : Partition) (f : ℕ → ℝ) (T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (P.affineInterp f) (Icc 0 T) := by
  obtain ⟨K, hK⟩ := P.exists_lipschitzOnWith_affineInterp_t f (P.index T)
  exact ⟨K, hK.mono (Icc_subset_Icc_right (P.le_t_index T))⟩

/-- A function agreeing on each half-open cell `(t_n, t_{n+1}]` with a function continuous on the
closed cell `[t_n, t_{n+1}]` is interval-integrable on `[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_of_eqOn_continuousOn (P : Partition) {f : ℝ → ℝ}
    (hf : ∀ n, ∃ g : ℝ → ℝ, ContinuousOn g (Icc (P.t n) (P.t (n + 1))) ∧
      EqOn f g (Ioc (P.t n) (P.t (n + 1)))) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable f volume 0 T := by
  have hnode : ∀ N : ℕ, IntervalIntegrable f volume 0 (P.t N) := by
    intro N
    induction N with
    | zero =>
      rw [P.t_zero]
    | succ N ih =>
      refine ih.trans ?_
      obtain ⟨g, hg, heq⟩ := hf N
      have hle : P.t N ≤ P.t (N + 1) := (P.t_strictMono (Nat.lt_succ_self N)).le
      have hg_int : IntervalIntegrable g volume (P.t N) (P.t (N + 1)) :=
        hg.intervalIntegrable_of_Icc hle
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hg_int ⊢
      exact hg_int.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioc
  have hsub : uIcc 0 T ⊆ uIcc 0 (P.t (P.index T)) := by
    rw [uIcc_of_le hT, uIcc_of_le (P.t_nonneg _)]
    exact Icc_subset_Icc_right (P.le_t_index T)
  exact (hnode (P.index T)).mono_set hsub

end Partition

/-! ### Bilinear squared distance `d²_{τη}(t, s)` and its regularity -/

section BilinearDistSq

variable {X : Type*} [MetricSpace X]

/-- **The piecewise bilinear squared distance `d²_{τη}(t, s)`** (AGS (4.1.14), (4.1.18)):
for two partitions `P, Q` and sequences `U, V`, the affine interpolation in `s` (along `Q`) of
`m ↦ d²_τ(t; V m)`. -/
noncomputable def bilinearDistSq (P Q : Partition) (U V : ℕ → X) (t s : ℝ) : ℝ :=
  Q.affineInterp (fun m => P.affineInterp (fun n => dist (U n) (V m) ^ 2) t) s

theorem bilinearDistSq_nonneg (P Q : Partition) (U V : ℕ → X) (t s : ℝ) :
    0 ≤ bilinearDistSq P Q U V t s :=
  Q.affineInterp_nonneg (fun _ => P.affineInterp_nonneg (fun _ => sq_nonneg _) t) s

@[simp] theorem bilinearDistSq_zero (P Q : Partition) (U V : ℕ → X) :
    bilinearDistSq P Q U V 0 0 = dist (U 0) (V 0) ^ 2 := by
  simp [bilinearDistSq]

theorem bilinearDistSq_t (P Q : Partition) (U V : ℕ → X) (n m : ℕ) :
    bilinearDistSq P Q U V (P.t n) (Q.t m) = dist (U n) (V m) ^ 2 := by
  simp [bilinearDistSq]

/-- **AGS (4.1.19):** symmetry `d²_{τη}(t, s) = d²_{ητ}(s, t)`. -/
theorem bilinearDistSq_symm (P Q : Partition) (U V : ℕ → X) (t s : ℝ) :
    bilinearDistSq P Q U V t s = bilinearDistSq Q P V U s t := by
  unfold bilinearDistSq Partition.affineInterp
  split_ifs with hQ hP hP'
  · simp [dist_comm]
  · simp [dist_comm]
  · simp [dist_comm]
  · simp only [dist_comm (U _) (V _)]
    ring

/-- The diagonal `t ↦ d²_{τη}(t, t)` is Lipschitz on `[0, T]`. -/
theorem exists_lipschitzOnWith_bilinearDistSq_diag (P Q : Partition) (U V : ℕ → X) (T : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => bilinearDistSq P Q U V t t) (Icc 0 T) := by
  set M := Q.index T
  set N := P.index T
  have hL : ∀ m ≤ M, ∃ K : ℝ≥0,
      LipschitzOnWith K (P.affineInterp (fun n => dist (U n) (V m) ^ 2)) (Icc 0 T) :=
    fun m _ => P.exists_lipschitzOnWith_affineInterp _ T
  have hR : ∀ n ≤ N, ∃ K : ℝ≥0,
      LipschitzOnWith K (Q.affineInterp (fun m => dist (V m) (U n) ^ 2)) (Icc 0 T) :=
    fun n _ => Q.exists_lipschitzOnWith_affineInterp _ T
  choose KL hKL using hL
  choose KR hKR using hR
  let L : ℝ≥0 := (Finset.range (M + 1)).sup fun m => if h : m ≤ M then KL m h else 0
  let R : ℝ≥0 := (Finset.range (N + 1)).sup fun n => if h : n ≤ N then KR n h else 0
  refine ⟨L + R, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t₁ ht₁ t₂ ht₂
  have h1 : |bilinearDistSq P Q U V t₁ t₁ - bilinearDistSq P Q U V t₂ t₁| ≤
      (L : ℝ) * |t₁ - t₂| := by
    refine Q.abs_affineInterp_sub_le _ _ (M := M) (fun m hm => ?_)
      (ht₁.2.trans (Q.le_t_index T))
    have hKLm := lipschitzOnWith_iff_dist_le_mul.1 (hKL m hm) t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq, Real.dist_eq] at hKLm
    have hle : (KL m hm : ℝ) ≤ (L : ℝ) := by
      have : KL m hm ≤ L := by
        have hmem : m ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hm)
        simpa [hm] using Finset.le_sup (f := fun k => if h : k ≤ M then KL k h else 0) hmem
      exact_mod_cast this
    exact hKLm.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  have h2 : |bilinearDistSq P Q U V t₂ t₁ - bilinearDistSq P Q U V t₂ t₂| ≤
      (R : ℝ) * |t₁ - t₂| := by
    rw [bilinearDistSq_symm P Q U V t₂ t₁, bilinearDistSq_symm P Q U V t₂ t₂]
    refine P.abs_affineInterp_sub_le _ _ (M := N) (fun n hn => ?_)
      (ht₂.2.trans (P.le_t_index T))
    have hKRn := lipschitzOnWith_iff_dist_le_mul.1 (hKR n hn) t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq, Real.dist_eq] at hKRn
    have hle : (KR n hn : ℝ) ≤ (R : ℝ) := by
      have : KR n hn ≤ R := by
        have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hn)
        simpa [hn] using Finset.le_sup (f := fun k => if h : k ≤ N then KR k h else 0) hmem
      exact_mod_cast this
    exact hKRn.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  rw [Real.dist_eq, Real.dist_eq]
  calc |bilinearDistSq P Q U V t₁ t₁ - bilinearDistSq P Q U V t₂ t₂|
      = |(bilinearDistSq P Q U V t₁ t₁ - bilinearDistSq P Q U V t₂ t₁) +
          (bilinearDistSq P Q U V t₂ t₁ - bilinearDistSq P Q U V t₂ t₂)| := by ring_nf
    _ ≤ |bilinearDistSq P Q U V t₁ t₁ - bilinearDistSq P Q U V t₂ t₁| +
          |bilinearDistSq P Q U V t₂ t₁ - bilinearDistSq P Q U V t₂ t₂| := abs_add_le _ _
    _ ≤ (L : ℝ) * |t₁ - t₂| + (R : ℝ) * |t₁ - t₂| := add_le_add h1 h2
    _ = ↑(L + R) * |t₁ - t₂| := by push_cast; ring

theorem continuousOn_bilinearDistSq_diag (P Q : Partition) (U V : ℕ → X) (T : ℝ) :
    ContinuousOn (fun t => bilinearDistSq P Q U V t t) (Icc 0 T) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_bilinearDistSq_diag P Q U V T
  exact hK.continuousOn

theorem absolutelyContinuousOnInterval_bilinearDistSq_diag (P Q : Partition) (U V : ℕ → X)
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => bilinearDistSq P Q U V t t) 0 T := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_bilinearDistSq_diag P Q U V T
  rw [← uIcc_of_le hT] at hK
  exact hK.absolutelyContinuousOnInterval

/-- Exact derivative of the diagonal `t ↦ d²_{τη}(t, t)` at any `t` lying simultaneously in the
open cells `(P.t n, P.t (n+1))` and `(Q.t m, Q.t (m+1))`. -/
theorem hasDerivAt_bilinearDistSq_diag (P Q : Partition) (U V : ℕ → X) {n m : ℕ} {t : ℝ}
    (htP : t ∈ Ioo (P.t n) (P.t (n + 1))) (htQ : t ∈ Ioo (Q.t m) (Q.t (m + 1))) :
    HasDerivAt (fun r => bilinearDistSq P Q U V r r)
      ((1 - Q.ell t) * ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) / P.step n) +
        Q.ell t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) / P.step n) +
        (1 - P.ell t) * ((dist (U n) (V (m + 1)) ^ 2 - dist (U n) (V m) ^ 2) / Q.step m) +
        P.ell t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U (n + 1)) (V m) ^ 2) / Q.step m))
      t := by
  let f₀ : ℝ → ℝ := P.affineInterp (fun k => dist (U k) (V m) ^ 2)
  let f₁ : ℝ → ℝ := P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2)
  let ℓQ : ℝ → ℝ := fun r => (r - Q.t m) / Q.step m
  have hf₀ : HasDerivAt f₀ ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) / P.step n) t :=
    P.hasDerivAt_affineInterp _ htP
  have hf₁ : HasDerivAt f₁
      ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) / P.step n) t :=
    P.hasDerivAt_affineInterp _ htP
  have hℓQ : HasDerivAt ℓQ (1 / Q.step m) t := by
    simpa [ℓQ] using ((hasDerivAt_id t).sub_const (Q.t m)).div_const (Q.step m)
  have hcomb : HasDerivAt (fun r => (1 - ℓQ r) * f₀ r + ℓQ r * f₁ r)
      ((-(1 / Q.step m)) * f₀ t +
          (1 - ℓQ t) * ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) / P.step n) +
        ((1 / Q.step m) * f₁ t +
          ℓQ t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) / P.step n)))
      t :=
    ((hℓQ.const_sub 1).mul hf₀).add (hℓQ.mul hf₁)
  have hcongr : (fun r => bilinearDistSq P Q U V r r) =ᶠ[𝓝 t]
      (fun r => (1 - ℓQ r) * f₀ r + ℓQ r * f₁ r) := by
    filter_upwards [Ioo_mem_nhds htQ.1 htQ.2] with r hr
    have hrQ : r ∈ Ioc (Q.t m) (Q.t (m + 1)) := ⟨hr.1, hr.2.le⟩
    simp only [bilinearDistSq, Partition.affineInterp_of_mem_Ioc _ hrQ, f₀, f₁, ℓQ]
    ring
  refine (hcomb.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have htP' : t ∈ Ioc (P.t n) (P.t (n + 1)) := ⟨htP.1, htP.2.le⟩
  have htQ' : t ∈ Ioc (Q.t m) (Q.t (m + 1)) := ⟨htQ.1, htQ.2.le⟩
  have hf₀t : f₀ t = (1 - P.ell t) * dist (U n) (V m) ^ 2 + P.ell t * dist (U (n + 1)) (V m) ^ 2 := by
    simp only [f₀, Partition.affineInterp_of_mem_Ioc _ htP', Partition.ell_of_mem_Ioc htP']; ring
  have hf₁t : f₁ t = (1 - P.ell t) * dist (U n) (V (m + 1)) ^ 2 +
      P.ell t * dist (U (n + 1)) (V (m + 1)) ^ 2 := by
    simp only [f₁, Partition.affineInterp_of_mem_Ioc _ htP', Partition.ell_of_mem_Ioc htP']; ring
  have hℓQt : ℓQ t = Q.ell t := (Q.ell_of_mem_Ioc htQ').symm
  rw [hf₀t, hf₁t, hℓQt]
  ring

/-- A positive time off `range P.t` lies in the open cell `(P.t (P.index t - 1), P.t (P.index t))`. -/
private theorem mem_Ioo_of_not_mem_range (P : Partition) {t : ℝ} (ht : 0 < t)
    (htP : t ∉ range P.t) :
    t ∈ Ioo (P.t (P.index t - 1)) (P.t ((P.index t - 1) + 1)) := by
  have hmem := P.mem_Ioc_index_of_pos ht
  have hidx := P.index_eq_sub_one_add_one ht
  rw [hidx] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h => htP ⟨_, h.symm⟩⟩

end BilinearDistSq

/-! ### Integrability of residuals and interpolation defects -/

section Integrability

variable {X : Type*} [MetricSpace X]

/-- **The interpolation defect `𝒟_τ`** (AGS (4.1.22)) is non-negative everywhere. -/
theorem interpStepDist_nonneg (P : Partition) (U : ℕ → X) (t : ℝ) :
    0 ≤ interpStepDist P U t :=
  mul_nonneg (by linarith [(P.ell_mem_Icc_all t).2]) dist_nonneg

theorem interpStepDist_of_nonpos (P : Partition) (U : ℕ → X) {t : ℝ} (ht : t ≤ 0) :
    interpStepDist P U t = 0 := by
  have h0 : P.index t = 0 := P.index_eq_zero_iff.2 ht
  simp [interpStepDist, Partition.interp, Partition.delayed, h0]

theorem interpStepDist_of_mem_Ioc (P : Partition) (U : ℕ → X) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    interpStepDist P U t = (1 - P.ell t) * dist (U (n + 1)) (U n) := by
  simp [interpStepDist, P.interp_of_mem_Ioc U ht, P.delayed_of_mem_Ioc U ht]

/-- Second equality of AGS (4.1.22): `𝒟_τ(t) = τ_{n+1} (1 − ℓ_τ(t)) √(D_τ^{n+1})` on
`(t_n, t_{n+1}]`. -/
theorem interpStepDist_eq_step_mul_sqrt_discreteDerivSq (P : Partition) (U : ℕ → X) {n : ℕ}
    {t : ℝ} (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    interpStepDist P U t =
      P.step n * (1 - P.ell t) * Real.sqrt (discreteDerivSq P U n) := by
  rw [interpStepDist_of_mem_Ioc P U ht, discreteDerivSq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg, Real.sqrt_sq (P.step_pos n).le,
    dist_comm (U (n + 1)) (U n)]
  have hτ : P.step n ≠ 0 := (P.step_pos n).ne'
  field_simp

/-- The residual `R_τ` is interval-integrable on `[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_residual (P : Partition) (φ : X → EReal) (U : ℕ → X) {T : ℝ}
    (hT : 0 ≤ T) : IntervalIntegrable (residual P φ U) volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => 2 * (1 - (s - P.t n) / P.step n) *
      ((φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n) -
      (s - P.t n) / P.step n * P.step n * discreteDerivSq P U n, ?_, ?_⟩
  · fun_prop
  · intro s hs
    rw [residual_of_mem_Ioc P φ U hs, P.ell_of_mem_Ioc hs]

/-- Weighted residual `t ↦ exp (c * t) * R_τ(t)` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_exp_mul_residual (P : Partition) (φ : X → EReal) (U : ℕ → X) (c : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => Real.exp (c * t) * residual P φ U t) volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => Real.exp (c * s) * (2 * (1 - (s - P.t n) / P.step n) *
      ((φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n) -
      (s - P.t n) / P.step n * P.step n * discreteDerivSq P U n), ?_, ?_⟩
  · fun_prop
  · intro s hs
    dsimp only
    rw [residual_of_mem_Ioc P φ U hs, P.ell_of_mem_Ioc hs]

/-- The interpolation defect `𝒟_τ` is interval-integrable on `[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_interpStepDist (P : Partition) (U : ℕ → X) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (interpStepDist P U) volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => (1 - (s - P.t n) / P.step n) * dist (U (n + 1)) (U n), by fun_prop, ?_⟩
  intro s hs
  dsimp only
  rw [interpStepDist_of_mem_Ioc P U hs, P.ell_of_mem_Ioc hs]

/-- Weighted interpolation defect `t ↦ exp (c * t) * 𝒟_τ(t)` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_exp_mul_interpStepDist (P : Partition) (U : ℕ → X) (c : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => Real.exp (c * t) * interpStepDist P U t) volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => Real.exp (c * s) * ((1 - (s - P.t n) / P.step n) * dist (U (n + 1)) (U n)),
    by fun_prop, ?_⟩
  intro s hs
  dsimp only
  rw [interpStepDist_of_mem_Ioc P U hs, P.ell_of_mem_Ioc hs]

/-- Squared interpolation defect `𝒟_τ²` is interval-integrable on `[0, T]` for every `T ≥ 0`. -/
theorem intervalIntegrable_interpStepDist_sq (P : Partition) (U : ℕ → X) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => interpStepDist P U t ^ 2) volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => ((1 - (s - P.t n) / P.step n) * dist (U (n + 1)) (U n)) ^ 2, by fun_prop, ?_⟩
  intro s hs
  dsimp only
  rw [interpStepDist_of_mem_Ioc P U hs, P.ell_of_mem_Ioc hs]

/-- Weighted squared defect `t ↦ exp (c * t) * 𝒟_τ(t)²` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_exp_mul_interpStepDist_sq (P : Partition) (U : ℕ → X) (c : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => Real.exp (c * t) * interpStepDist P U t ^ 2) volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => Real.exp (c * s) *
      ((1 - (s - P.t n) / P.step n) * dist (U (n + 1)) (U n)) ^ 2, by fun_prop, ?_⟩
  intro s hs
  dsimp only
  rw [interpStepDist_of_mem_Ioc P U hs, P.ell_of_mem_Ioc hs]

/-- `t ↦ (1 - ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t))` is interval-integrable on `[0, T]` for `T ≥ 0`. -/
theorem intervalIntegrable_one_sub_ell_mul_dist_sq (P : Partition) (U : ℕ → X) {T : ℝ}
    (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
      volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => (1 - (s - P.t n) / P.step n) * dist (U (n + 1)) (U n) ^ 2, by fun_prop, ?_⟩
  intro s hs
  dsimp only
  rw [P.ell_of_mem_Ioc hs, P.interp_of_mem_Ioc U hs, P.delayed_of_mem_Ioc U hs]

/-- Weighted `t ↦ exp (c * t) * ((1 - ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t)))` is interval-integrable on
`[0, T]`. -/
theorem intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq (P : Partition) (U : ℕ → X) (c : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t => Real.exp (c * t) * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2))
      volume 0 T := by
  refine P.intervalIntegrable_of_eqOn_continuousOn (fun n => ?_) hT
  refine ⟨fun s => Real.exp (c * s) * ((1 - (s - P.t n) / P.step n) * dist (U (n + 1)) (U n) ^ 2),
    by fun_prop, ?_⟩
  intro s hs
  dsimp only
  rw [P.ell_of_mem_Ioc hs, P.interp_of_mem_Ioc U hs, P.delayed_of_mem_Ioc U hs]

end Integrability

/-! ### AGS Corollary 4.1.5: comparison for `λ = 0` -/

section Corollary415

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

omit [CompleteSpace X] in
/-- All points of a discrete solution lie in `D(φ)` when `U 0 ∈ D(φ)` and every step is admissible. -/
private theorem isDiscreteSolution_mem_dom {lam : ℝ} {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) (n : ℕ) : U n ∈ dom φ := by
  cases n with
  | zero => exact hU0
  | succ k => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU (subset_closure hU0) k).2

/-- **AGS Corollary 4.1.5, (4.1.15).** Under Assumption 4.0.1 with `λ = 0`, for two discrete
solutions `U, V` starting in `D(φ)` on partitions `P, Q`, the diagonal `t ↦ d²_{τη}(t, t)` is
differentiable at every `t ∈ (0, ∞) \ (range P.t ∪ range Q.t)` with derivative bounded by
`R_τ(t) + R_η(t)`. -/
theorem IsDiscreteSolution.deriv_bilinearDistSq_diag_le_zero {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {t : ℝ} (ht : 0 < t) (htP : t ∉ range P.t) (htQ : t ∉ range Q.t) :
    ∃ d : ℝ, HasDerivAt (fun r => bilinearDistSq P Q U V r r) d t ∧
      d ≤ residual P φ U t + residual Q φ V t := by
  have hP : ∀ n, 0 < 1 + (0 : ℝ) * P.step n := fun _ => by norm_num
  have hQ : ∀ m, 0 < 1 + (0 : ℝ) * Q.step m := fun _ => by norm_num
  set n := P.index t - 1
  set m := Q.index t - 1
  have htP_oo : t ∈ Ioo (P.t n) (P.t (n + 1)) := mem_Ioo_of_not_mem_range P ht htP
  have htQ_oo : t ∈ Ioo (Q.t m) (Q.t (m + 1)) := mem_Ioo_of_not_mem_range Q ht htQ
  have htP_oc : t ∈ Ioc (P.t n) (P.t (n + 1)) := ⟨htP_oo.1, htP_oo.2.le⟩
  have htQ_oc : t ∈ Ioc (Q.t m) (Q.t (m + 1)) := ⟨htQ_oo.1, htQ_oo.2.le⟩
  refine ⟨_, hasDerivAt_bilinearDistSq_diag P Q U V htP_oo htQ_oo, ?_⟩
  have hUdom : ∀ k, U k ∈ dom φ := isDiscreteSolution_mem_dom hlsc hnb hconv hP hU hU0
  have hVdom : ∀ k, V k ∈ dom φ := isDiscreteSolution_mem_dom hlsc hnb hconv hQ hV hV0
  have hUm0 := (IsDiscreteSolution.interp_variational_ineq hlsc hnb hconv hP hU
    (subset_closure hU0) (hVdom m) n).2 t htP_oc
  have hUm1 := (IsDiscreteSolution.interp_variational_ineq hlsc hnb hconv hP hU
    (subset_closure hU0) (hVdom (m + 1)) n).2 t htP_oc
  have hVn0 := (IsDiscreteSolution.interp_variational_ineq hlsc hnb hconv hQ hV
    (subset_closure hV0) (hUdom n) m).2 t htQ_oc
  have hVn1 := (IsDiscreteSolution.interp_variational_ineq hlsc hnb hconv hQ hV
    (subset_closure hV0) (hUdom (n + 1)) m).2 t htQ_oc
  simp only [zero_div, zero_mul, add_zero] at hUm0 hUm1 hVn0 hVn1
  have hℓP := P.ell_mem_Icc htP_oc
  have hℓQ := Q.ell_mem_Icc htQ_oc
  have hφU : P.affineInterp (fun k => (φ (U k)).toReal) t =
      (1 - P.ell t) * (φ (U n)).toReal + P.ell t * (φ (U (n + 1))).toReal := by
    rw [P.affineInterp_of_mem_Ioc _ htP_oc, P.ell_of_mem_Ioc htP_oc]; ring
  have hφV : Q.affineInterp (fun k => (φ (V k)).toReal) t =
      (1 - Q.ell t) * (φ (V m)).toReal + Q.ell t * (φ (V (m + 1))).toReal := by
    rw [Q.affineInterp_of_mem_Ioc _ htQ_oc, Q.ell_of_mem_Ioc htQ_oc]; ring
  rw [hφU] at hUm0 hUm1
  rw [hφV] at hVn0 hVn1
  simp only [dist_comm (V _) (U _)] at hVn0 hVn1
  nlinarith [hℓP.1, hℓP.2, hℓQ.1, hℓQ.2]

/-- **AGS Corollary 4.1.5, (4.1.16).** Under Assumption 4.0.1 with `λ = 0`, for every `T ≥ 0`,
`d²_{τη}(T, T) ≤ d²(U⁰, V⁰) + ∫_0^T (R_τ(t) + R_η(t)) dt`. -/
theorem IsDiscreteSolution.bilinearDistSq_diag_le_zero {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    bilinearDistSq P Q U V T T ≤
      dist (U 0) (V 0) ^ 2 + ∫ t in (0 : ℝ)..T, (residual P φ U t + residual Q φ V t) := by
  let g : ℝ → ℝ := fun t => bilinearDistSq P Q U V t t
  have hac : AbsolutelyContinuousOnInterval g 0 T :=
    absolutelyContinuousOnInterval_bilinearDistSq_diag P Q U V hT
  have hftc : ∫ t in (0 : ℝ)..T, deriv g t = g T - g 0 :=
    hac.integral_deriv_eq_sub
  have hg0 : g 0 = dist (U 0) (V 0) ^ 2 := bilinearDistSq_zero P Q U V
  have hnull : volume (range P.t ∪ range Q.t) = 0 :=
    ((countable_range P.t).union (countable_range Q.t)).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv g t ≤ residual P φ U t + residual Q φ V t := by
    have hnot : ∀ᵐ t ∂volume, t ∉ range P.t ∪ range Q.t :=
      compl_mem_ae_iff.2 (by simpa using hnull)
    filter_upwards [hnot] with t htnot htIcc
    have htP : t ∉ range P.t := fun h => htnot (Or.inl h)
    have htQ : t ∉ range Q.t := fun h => htnot (Or.inr h)
    have ht_pos : 0 < t := lt_of_le_of_ne htIcc.1 fun h => htP ⟨0, by rw [P.t_zero, h]⟩
    obtain ⟨d, hd, hle⟩ :=
      IsDiscreteSolution.deriv_bilinearDistSq_diag_le_zero hlsc hnb hconv hU hU0 hV hV0
        ht_pos htP htQ
    rwa [hd.deriv]
  have hint_rhs : IntervalIntegrable (fun t => residual P φ U t + residual Q φ V t) volume 0 T :=
    (intervalIntegrable_residual P φ U hT).add (intervalIntegrable_residual Q φ V hT)
  have hle_int : ∫ t in (0 : ℝ)..T, deriv g t ≤
      ∫ t in (0 : ℝ)..T, (residual P φ U t + residual Q φ V t) :=
    intervalIntegral.integral_mono_ae_restrict hT hac.intervalIntegrable_deriv hint_rhs
      ((ae_restrict_iff' measurableSet_Icc).2 hae)
  linarith

end Corollary415

/-! ### AGS Lemma 4.1.6: concavity inequalities and comparison variational inequality -/

section Lemma416

variable {X : Type*} [MetricSpace X]

/-- **AGS (4.1.20):** `(1 − ℓ_τ(t)) d(U̲_τ(t), V) + ℓ_τ(t) d(Ū_τ(t), V) ≤ d_τ(t; V)`. -/
theorem affineInterp_dist_le_sqrt (P : Partition) (U : ℕ → X) (V : X) (t : ℝ) :
    P.affineInterp (fun n => dist (U n) V) t ≤
      Real.sqrt (P.affineInterp (fun n => dist (U n) V ^ 2) t) := by
  have h := P.affineInterp_sqrt_le_sqrt_affineInterp (f := fun n => dist (U n) V ^ 2)
    (fun _ => sq_nonneg _) t
  simpa [Real.sqrt_sq dist_nonneg] using h

/-- **AGS (4.1.21):** `(1 − ℓ_η(s)) d_τ(t; U̲_η(s)) + ℓ_η(s) d_τ(t; Ū_η(s)) ≤ d_{τη}(t, s)`. -/
theorem affineInterp_sqrt_le_sqrt_bilinearDistSq (P Q : Partition) (U V : ℕ → X) (t s : ℝ) :
    Q.affineInterp (fun m => Real.sqrt (P.affineInterp (fun n => dist (U n) (V m) ^ 2) t)) s ≤
      Real.sqrt (bilinearDistSq P Q U V t s) :=
  Q.affineInterp_sqrt_le_sqrt_affineInterp
    (fun _ => P.affineInterp_nonneg (fun _ => sq_nonneg _) t) s

/-- **AGS (4.1.24):** on `(t_n, t_{n+1}]`,
`d²(Ū_τ(t), V) − d²_τ(t; V) ≤ 2 d_τ(t; V) 𝒟_τ(t) + 𝒟_τ(t)²`. -/
theorem dist_interp_sq_sub_affineInterp_le (P : Partition) (U : ℕ → X) (V : X) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    dist (P.interp U t) V ^ 2 - P.affineInterp (fun k => dist (U k) V ^ 2) t ≤
      2 * Real.sqrt (P.affineInterp (fun k => dist (U k) V ^ 2) t) * interpStepDist P U t +
        interpStepDist P U t ^ 2 := by
  set dsq := P.affineInterp (fun k => dist (U k) V ^ 2) t
  set d := Real.sqrt dsq
  set b := dist (P.interp U t) V
  set D := interpStepDist P U t
  have hdsq_nn : 0 ≤ dsq := P.affineInterp_nonneg (fun _ => sq_nonneg _) t
  have hd_sq : d ^ 2 = dsq := Real.sq_sqrt hdsq_nn
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hD_nn : 0 ≤ D := interpStepDist_nonneg P U t
  rcases le_or_gt b d with hbd | hdb
  · have : b ^ 2 - dsq ≤ 0 := by nlinarith [dist_nonneg (x := P.interp U t) (y := V)]
    nlinarith [mul_nonneg hd_nn hD_nn, sq_nonneg D]
  · have hconc := affineInterp_dist_le_sqrt P U V t
    have haff : P.affineInterp (fun k => dist (U k) V) t =
        (1 - P.ell t) * dist (U n) V + P.ell t * dist (U (n + 1)) V := by
      rw [P.affineInterp_of_mem_Ioc _ ht, P.ell_of_mem_Ioc ht]; ring
    have htri : dist (U (n + 1)) V - dist (U n) V ≤ dist (U (n + 1)) (U n) := by
      linarith [dist_triangle (U (n + 1)) (U n) V]
    have hℓ := P.ell_mem_Icc ht
    have hb_eq : b = dist (U (n + 1)) V := by simp [b, P.interp_of_mem_Ioc U ht]
    have hD_eq : D = (1 - P.ell t) * dist (U (n + 1)) (U n) := interpStepDist_of_mem_Ioc P U ht
    have hdiff : b - d ≤ D := by
      rw [haff] at hconc
      rw [hb_eq, hD_eq]
      nlinarith [hℓ.1, hℓ.2]
    have hid : b ^ 2 - dsq = 2 * d * (b - d) + (b - d) ^ 2 := by
      rw [← hd_sq]; ring
    rw [hid]
    nlinarith [hdb, hd_nn, hdiff]

/-- Reverse-sign comparison bound on `(t_n, t_{n+1}]` for the case `λ > 0`:
`d²_τ(t; V) − d²(Ū_τ(t), V) ≤ 2 d_τ(t; V) 𝒟_τ(t) + (1 − ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t))`. -/
theorem affineInterp_sub_dist_interp_sq_le (P : Partition) (U : ℕ → X) (V : X) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    P.affineInterp (fun k => dist (U k) V ^ 2) t - dist (P.interp U t) V ^ 2 ≤
      2 * Real.sqrt (P.affineInterp (fun k => dist (U k) V ^ 2) t) * interpStepDist P U t +
        (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 := by
  set a := dist (U n) V
  set b := dist (U (n + 1)) V
  set δ := dist (U (n + 1)) (U n)
  set c := 1 - P.ell t
  have hℓ := P.ell_mem_Icc ht
  have hc_nn : 0 ≤ c := by linarith [hℓ.2]
  have hc_le : c ≤ 1 := by linarith [hℓ.1]
  have hdsq : P.affineInterp (fun k => dist (U k) V ^ 2) t = c * a ^ 2 + (1 - c) * b ^ 2 := by
    rw [P.affineInterp_of_mem_Ioc _ ht, ← P.ell_of_mem_Ioc ht]
    dsimp only [c, a, b]; ring
  rw [P.interp_of_mem_Ioc U ht, P.delayed_of_mem_Ioc U ht, interpStepDist_of_mem_Ioc P U ht, hdsq]
  set d := Real.sqrt (c * a ^ 2 + (1 - c) * b ^ 2)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  rcases le_or_gt a b with hab | hba
  · have hsub : c * a ^ 2 + (1 - c) * b ^ 2 - b ^ 2 ≤ 0 := by
      have : a ^ 2 ≤ b ^ 2 := by nlinarith [dist_nonneg (x := U n) (y := V)]
      nlinarith
    have hrhs : 0 ≤ 2 * d * (c * δ) + c * δ ^ 2 := by
      positivity
    linarith
  · have hbd : b ≤ d := by
      rw [Real.le_sqrt dist_nonneg (by positivity)]
      have : b ^ 2 ≤ a ^ 2 := by nlinarith [dist_nonneg (x := U (n + 1)) (y := V)]
      nlinarith
    have hu_nn : 0 ≤ a - b := by linarith
    have hu_le : a - b ≤ δ := by
      have := dist_triangle (U n) (U (n + 1)) V
      rw [dist_comm (U n) (U (n + 1))] at this
      linarith
    have hid : c * a ^ 2 + (1 - c) * b ^ 2 - b ^ 2 =
        2 * b * (c * (a - b)) + c * (a - b) ^ 2 := by ring
    rw [hid]
    have h1 : 2 * b * (c * (a - b)) ≤ 2 * d * (c * δ) := by
      have hcu : c * (a - b) ≤ c * δ := mul_le_mul_of_nonneg_left hu_le hc_nn
      nlinarith [dist_nonneg (x := U (n + 1)) (y := V), mul_nonneg hc_nn hu_nn]
    have h2 : c * (a - b) ^ 2 ≤ c * δ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc_nn
    linarith

/-- **AGS Lemma 4.1.6, general-`λ` form.** On every half-open cell `(t_n, t_{n+1}]`, for any
`lam : ℝ`, discrete solution `U` with `U 0 ∈ cl D(φ)`, and `V ∈ D(φ)`,
`½ (d²(Uⁿ⁺¹, V) − d²(Uⁿ, V)) / τ_{n+1} + (λ/2) d²_τ(t; V) − |λ| 𝒟_τ(t) d_τ(t; V) + φ_τ(t) − φ(V)`
`≤ ½ R_τ(t) + (λ⁻ / 2) 𝒟_τ(t)² + (λ⁺ / 2) (1 − ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t))`.
For `λ ≤ 0` the `λ⁺` term vanishes and this reduces to AGS (4.1.23). -/
theorem IsDiscreteSolution.interp_variational_ineq_dist [CompleteSpace X] {φ : X → EReal}
    {lam : ℝ} {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ closure (dom φ)) {V : X} (hV : V ∈ dom φ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    1 / 2 * ((dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / P.step n) +
        lam / 2 * P.affineInterp (fun k => dist (U k) V ^ 2) t -
        |lam| * interpStepDist P U t *
          Real.sqrt (P.affineInterp (fun k => dist (U k) V ^ 2) t) +
        P.affineInterp (fun k => (φ (U k)).toReal) t - (φ V).toReal ≤
      1 / 2 * residual P φ U t +
        max (-lam) 0 / 2 * interpStepDist P U t ^ 2 +
        max lam 0 / 2 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) := by
  have h414 := (IsDiscreteSolution.interp_variational_ineq hlsc hnb hconv hP hU hU0 hV n).2 t ht
  rcases le_or_gt lam 0 with hlam | hlam
  · have hpos : max lam 0 = 0 := max_eq_right hlam
    have hneg : max (-lam) 0 = -lam := max_eq_left (by linarith)
    have habs : |lam| = -lam := abs_of_nonpos hlam
    have h424 := dist_interp_sq_sub_affineInterp_le P U V ht
    rw [hpos, hneg, habs]
    nlinarith
  · have hpos : max lam 0 = lam := max_eq_left hlam.le
    have hneg : max (-lam) 0 = 0 := max_eq_right (by linarith)
    have habs : |lam| = lam := abs_of_pos hlam
    have hrev := affineInterp_sub_dist_interp_sq_le P U V ht
    rw [hpos, hneg, habs]
    nlinarith

/-- **AGS Lemma 4.1.6, (4.1.23) for `λ ≤ 0`.** -/
theorem IsDiscreteSolution.interp_variational_ineq_dist_of_nonpos [CompleteSpace X] {φ : X → EReal}
    {lam : ℝ} (hlam : lam ≤ 0) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ closure (dom φ)) {V : X} (hV : V ∈ dom φ) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (P.t n) (P.t (n + 1))) :
    1 / 2 * ((dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / P.step n) +
        lam / 2 * P.affineInterp (fun k => dist (U k) V ^ 2) t -
        |lam| * interpStepDist P U t *
          Real.sqrt (P.affineInterp (fun k => dist (U k) V ^ 2) t) +
        P.affineInterp (fun k => (φ (U k)).toReal) t - (φ V).toReal ≤
      1 / 2 * residual P φ U t + max (-lam) 0 / 2 * interpStepDist P U t ^ 2 := by
  have h := IsDiscreteSolution.interp_variational_ineq_dist hlsc hnb hconv hP hU hU0 hV ht
  rwa [max_eq_right hlam, zero_div, zero_mul, add_zero] at h

end Lemma416

/-! ### AGS Corollary 4.1.7: comparison for `λ ≠ 0` -/

section Corollary417

variable {X : Type*} [MetricSpace X]

/-- **The weighted residual supremum `R_τ(T)`** (AGS (4.1.27)):
`sup_{t ∈ [0, T]} ∫_0^t e^{2 μ r} R_τ(r) dr`. -/
noncomputable def residualSup (P : Partition) (φ : X → EReal) (U : ℕ → X) (mu T : ℝ) : ℝ :=
  sSup ((fun t : ℝ => ∫ r in (0 : ℝ)..t, Real.exp (2 * mu * r) * residual P φ U r) '' Icc 0 T)

theorem residualSup_nonneg (P : Partition) (φ : X → EReal) (U : ℕ → X) (mu : ℝ) {T : ℝ}
    (hT : 0 ≤ T) : 0 ≤ residualSup P φ U mu T :=
  nonneg_sSup_image_integral_Icc hT (intervalIntegrable_exp_mul_residual P φ U (2 * mu) hT)

/-- **AGS (4.1.27):** `R_τ(T) ≤ ∫_0^T e^{2 μ r} (R_τ(r))⁺ dr`. -/
theorem residualSup_le_integral_posPart (P : Partition) (φ : X → EReal) (U : ℕ → X) (mu : ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    residualSup P φ U mu T ≤
      ∫ r in (0 : ℝ)..T, Real.exp (2 * mu * r) * max (residual P φ U r) 0 := by
  have h := sSup_integral_le_integral_posPart hT
    (intervalIntegrable_exp_mul_residual P φ U (2 * mu) hT)
  refine h.trans_eq ?_
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]

/-- **AGS Corollary 4.1.7, general-`λ` differential inequality.** Off `range P.t ∪ range Q.t`,
the diagonal `t ↦ d²_{τη}(t, t)` satisfies (4.1.25) with the additional `λ⁺` term for `λ > 0`. -/
theorem IsDiscreteSolution.deriv_bilinearDistSq_diag_le [CompleteSpace X] {φ : X → EReal}
    {lam : ℝ} {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) (hQ : ∀ m, 0 < 1 + lam * Q.step m)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {t : ℝ} (ht : 0 < t) (htP : t ∉ range P.t) (htQ : t ∉ range Q.t) :
    ∃ d : ℝ, HasDerivAt (fun r => bilinearDistSq P Q U V r r) d t ∧
      d + 2 * lam * bilinearDistSq P Q U V t t ≤
        2 * |lam| * (interpStepDist P U t + interpStepDist Q V t) *
            Real.sqrt (bilinearDistSq P Q U V t t) +
          (residual P φ U t + residual Q φ V t) +
          max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) +
          max lam 0 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 +
            (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2) := by
  set n := P.index t - 1
  set m := Q.index t - 1
  have htP_oo : t ∈ Ioo (P.t n) (P.t (n + 1)) := mem_Ioo_of_not_mem_range P ht htP
  have htQ_oo : t ∈ Ioo (Q.t m) (Q.t (m + 1)) := mem_Ioo_of_not_mem_range Q ht htQ
  have htP_oc : t ∈ Ioc (P.t n) (P.t (n + 1)) := ⟨htP_oo.1, htP_oo.2.le⟩
  have htQ_oc : t ∈ Ioc (Q.t m) (Q.t (m + 1)) := ⟨htQ_oo.1, htQ_oo.2.le⟩
  refine ⟨_, hasDerivAt_bilinearDistSq_diag P Q U V htP_oo htQ_oo, ?_⟩
  have hUdom : ∀ k, U k ∈ dom φ := isDiscreteSolution_mem_dom hlsc hnb hconv hP hU hU0
  have hVdom : ∀ k, V k ∈ dom φ := isDiscreteSolution_mem_dom hlsc hnb hconv hQ hV hV0
  have hUm0 := IsDiscreteSolution.interp_variational_ineq_dist hlsc hnb hconv hP hU
    (subset_closure hU0) (hVdom m) htP_oc
  have hUm1 := IsDiscreteSolution.interp_variational_ineq_dist hlsc hnb hconv hP hU
    (subset_closure hU0) (hVdom (m + 1)) htP_oc
  have hVn0 := IsDiscreteSolution.interp_variational_ineq_dist hlsc hnb hconv hQ hV
    (subset_closure hV0) (hUdom n) htQ_oc
  have hVn1 := IsDiscreteSolution.interp_variational_ineq_dist hlsc hnb hconv hQ hV
    (subset_closure hV0) (hUdom (n + 1)) htQ_oc
  have hℓP := P.ell_mem_Icc htP_oc
  have hℓQ := Q.ell_mem_Icc htQ_oc
  -- Concavity (4.1.21) in both directions:
  have hconcQ : (1 - Q.ell t) * Real.sqrt (P.affineInterp (fun k => dist (U k) (V m) ^ 2) t) +
      Q.ell t * Real.sqrt (P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t) ≤
      Real.sqrt (bilinearDistSq P Q U V t t) := by
    have h := affineInterp_sqrt_le_sqrt_bilinearDistSq P Q U V t t
    rw [Q.affineInterp_of_mem_Ioc _ htQ_oc, ← Q.ell_of_mem_Ioc htQ_oc] at h
    linarith
  have hconcP : (1 - P.ell t) * Real.sqrt (Q.affineInterp (fun k => dist (V k) (U n) ^ 2) t) +
      P.ell t * Real.sqrt (Q.affineInterp (fun k => dist (V k) (U (n + 1)) ^ 2) t) ≤
      Real.sqrt (bilinearDistSq P Q U V t t) := by
    have h := affineInterp_sqrt_le_sqrt_bilinearDistSq Q P V U t t
    rw [bilinearDistSq_symm Q P V U t t, P.affineInterp_of_mem_Ioc _ htP_oc,
      ← P.ell_of_mem_Ioc htP_oc] at h
    linarith
  -- Expand bilinearDistSq and φ interpolations on the cells:
  have hbiQ : bilinearDistSq P Q U V t t =
      (1 - Q.ell t) * P.affineInterp (fun k => dist (U k) (V m) ^ 2) t +
        Q.ell t * P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t := by
    rw [bilinearDistSq, Q.affineInterp_of_mem_Ioc _ htQ_oc, ← Q.ell_of_mem_Ioc htQ_oc]; ring
  have hbiP : bilinearDistSq P Q U V t t =
      (1 - P.ell t) * Q.affineInterp (fun k => dist (V k) (U n) ^ 2) t +
        P.ell t * Q.affineInterp (fun k => dist (V k) (U (n + 1)) ^ 2) t := by
    rw [bilinearDistSq_symm, bilinearDistSq, P.affineInterp_of_mem_Ioc _ htP_oc,
      ← P.ell_of_mem_Ioc htP_oc]; ring
  have hφU : P.affineInterp (fun k => (φ (U k)).toReal) t =
      (1 - P.ell t) * (φ (U n)).toReal + P.ell t * (φ (U (n + 1))).toReal := by
    rw [P.affineInterp_of_mem_Ioc _ htP_oc, ← P.ell_of_mem_Ioc htP_oc]; ring
  have hφV : Q.affineInterp (fun k => (φ (V k)).toReal) t =
      (1 - Q.ell t) * (φ (V m)).toReal + Q.ell t * (φ (V (m + 1))).toReal := by
    rw [Q.affineInterp_of_mem_Ioc _ htQ_oc, ← Q.ell_of_mem_Ioc htQ_oc]; ring
  rw [hφU] at hUm0 hUm1
  rw [hφV] at hVn0 hVn1
  simp only [dist_comm (V _) (U _)] at hVn0 hVn1
  have hDU : 0 ≤ |lam| * interpStepDist P U t :=
    mul_nonneg (abs_nonneg _) (interpStepDist_nonneg P U t)
  have hDV : 0 ≤ |lam| * interpStepDist Q V t :=
    mul_nonneg (abs_nonneg _) (interpStepDist_nonneg Q V t)
  have h1Q : 0 ≤ 1 - Q.ell t := by linarith [hℓQ.2]
  have h1P : 0 ≤ 1 - P.ell t := by linarith [hℓP.2]
  have hQ_comb := add_le_add (mul_le_mul_of_nonneg_left hUm0 h1Q)
    (mul_le_mul_of_nonneg_left hUm1 hℓQ.1)
  have hP_comb := add_le_add (mul_le_mul_of_nonneg_left hVn0 h1P)
    (mul_le_mul_of_nonneg_left hVn1 hℓP.1)
  have hbiP' : bilinearDistSq P Q U V t t =
      (1 - P.ell t) * Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t +
        P.ell t * Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t := by
    simpa only [dist_comm (V _) (U _)] using hbiP
  have hconcP' : (1 - P.ell t) * Real.sqrt (Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t) +
      P.ell t * Real.sqrt (Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t) ≤
      Real.sqrt (bilinearDistSq P Q U V t t) := by
    simpa only [dist_comm (V _) (U _)] using hconcP
  have hDU_mul := mul_le_mul_of_nonneg_left hconcQ hDU
  have hDV_mul := mul_le_mul_of_nonneg_left hconcP' hDV
  have hsum := add_le_add hQ_comb hP_comb
  have hL : (1 - Q.ell t) * ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) / P.step n) +
        Q.ell t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) / P.step n) +
        (1 - P.ell t) * ((dist (U n) (V (m + 1)) ^ 2 - dist (U n) (V m) ^ 2) / Q.step m) +
        P.ell t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U (n + 1)) (V m) ^ 2) / Q.step m) +
      2 * lam * bilinearDistSq P Q U V t t -
      2 * (|lam| * interpStepDist P U t *
          ((1 - Q.ell t) * Real.sqrt (P.affineInterp (fun k => dist (U k) (V m) ^ 2) t) +
            Q.ell t * Real.sqrt (P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t))) -
      2 * (|lam| * interpStepDist Q V t *
          ((1 - P.ell t) * Real.sqrt (Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t) +
            P.ell t * Real.sqrt (Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t))) ≤
      (residual P φ U t + residual Q φ V t) +
        max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) +
        max lam 0 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 +
          (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2) := by
    have hmul : 2 * ((1 - Q.ell t) * (1 / 2 * ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) /
          P.step n) + lam / 2 * P.affineInterp (fun k => dist (U k) (V m) ^ 2) t -
        |lam| * interpStepDist P U t *
          Real.sqrt (P.affineInterp (fun k => dist (U k) (V m) ^ 2) t) +
        ((1 - P.ell t) * (φ (U n)).toReal + P.ell t * (φ (U (n + 1))).toReal) - (φ (V m)).toReal) +
      Q.ell t * (1 / 2 * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) /
          P.step n) + lam / 2 * P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t -
        |lam| * interpStepDist P U t *
          Real.sqrt (P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t) +
        ((1 - P.ell t) * (φ (U n)).toReal + P.ell t * (φ (U (n + 1))).toReal) -
          (φ (V (m + 1))).toReal) +
      ((1 - P.ell t) * (1 / 2 * ((dist (U n) (V (m + 1)) ^ 2 - dist (U n) (V m) ^ 2) /
          Q.step m) + lam / 2 * Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t -
        |lam| * interpStepDist Q V t *
          Real.sqrt (Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t) +
        ((1 - Q.ell t) * (φ (V m)).toReal + Q.ell t * (φ (V (m + 1))).toReal) - (φ (U n)).toReal) +
      P.ell t * (1 / 2 * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U (n + 1)) (V m) ^ 2) /
          Q.step m) + lam / 2 * Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t -
        |lam| * interpStepDist Q V t *
          Real.sqrt (Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t) +
        ((1 - Q.ell t) * (φ (V m)).toReal + Q.ell t * (φ (V (m + 1))).toReal) -
          (φ (U (n + 1))).toReal))) ≤
      2 * ((1 - Q.ell t) * (1 / 2 * residual P φ U t + max (-lam) 0 / 2 * interpStepDist P U t ^ 2 +
        max lam 0 / 2 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
      Q.ell t * (1 / 2 * residual P φ U t + max (-lam) 0 / 2 * interpStepDist P U t ^ 2 +
        max lam 0 / 2 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
      ((1 - P.ell t) * (1 / 2 * residual Q φ V t + max (-lam) 0 / 2 * interpStepDist Q V t ^ 2 +
        max lam 0 / 2 * ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) +
      P.ell t * (1 / 2 * residual Q φ V t + max (-lam) 0 / 2 * interpStepDist Q V t ^ 2 +
        max lam 0 / 2 * ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hL_eq : 2 * ((1 - Q.ell t) * (1 / 2 * ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) /
          P.step n) + lam / 2 * P.affineInterp (fun k => dist (U k) (V m) ^ 2) t -
        |lam| * interpStepDist P U t *
          Real.sqrt (P.affineInterp (fun k => dist (U k) (V m) ^ 2) t) +
        ((1 - P.ell t) * (φ (U n)).toReal + P.ell t * (φ (U (n + 1))).toReal) - (φ (V m)).toReal) +
      Q.ell t * (1 / 2 * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) /
          P.step n) + lam / 2 * P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t -
        |lam| * interpStepDist P U t *
          Real.sqrt (P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t) +
        ((1 - P.ell t) * (φ (U n)).toReal + P.ell t * (φ (U (n + 1))).toReal) -
          (φ (V (m + 1))).toReal) +
      ((1 - P.ell t) * (1 / 2 * ((dist (U n) (V (m + 1)) ^ 2 - dist (U n) (V m) ^ 2) /
          Q.step m) + lam / 2 * Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t -
        |lam| * interpStepDist Q V t *
          Real.sqrt (Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t) +
        ((1 - Q.ell t) * (φ (V m)).toReal + Q.ell t * (φ (V (m + 1))).toReal) - (φ (U n)).toReal) +
      P.ell t * (1 / 2 * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U (n + 1)) (V m) ^ 2) /
          Q.step m) + lam / 2 * Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t -
        |lam| * interpStepDist Q V t *
          Real.sqrt (Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t) +
        ((1 - Q.ell t) * (φ (V m)).toReal + Q.ell t * (φ (V (m + 1))).toReal) -
          (φ (U (n + 1))).toReal))) =
      (1 - Q.ell t) * ((dist (U (n + 1)) (V m) ^ 2 - dist (U n) (V m) ^ 2) / P.step n) +
        Q.ell t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U n) (V (m + 1)) ^ 2) / P.step n) +
        (1 - P.ell t) * ((dist (U n) (V (m + 1)) ^ 2 - dist (U n) (V m) ^ 2) / Q.step m) +
        P.ell t * ((dist (U (n + 1)) (V (m + 1)) ^ 2 - dist (U (n + 1)) (V m) ^ 2) / Q.step m) +
      lam * bilinearDistSq P Q U V t t + lam * bilinearDistSq P Q U V t t -
      2 * (|lam| * interpStepDist P U t *
          ((1 - Q.ell t) * Real.sqrt (P.affineInterp (fun k => dist (U k) (V m) ^ 2) t) +
            Q.ell t * Real.sqrt (P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t))) -
      2 * (|lam| * interpStepDist Q V t *
          ((1 - P.ell t) * Real.sqrt (Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t) +
            P.ell t * Real.sqrt (Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t))) := by
      nth_rw 1 [hbiQ]
      rw [hbiP']
      ring
    have hR_eq : 2 * ((1 - Q.ell t) * (1 / 2 * residual P φ U t + max (-lam) 0 / 2 * interpStepDist P U t ^ 2 +
        max lam 0 / 2 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
      Q.ell t * (1 / 2 * residual P φ U t + max (-lam) 0 / 2 * interpStepDist P U t ^ 2 +
        max lam 0 / 2 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
      ((1 - P.ell t) * (1 / 2 * residual Q φ V t + max (-lam) 0 / 2 * interpStepDist Q V t ^ 2 +
        max lam 0 / 2 * ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) +
      P.ell t * (1 / 2 * residual Q φ V t + max (-lam) 0 / 2 * interpStepDist Q V t ^ 2 +
        max lam 0 / 2 * ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)))) =
      (residual P φ U t + residual Q φ V t) +
        max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) +
        max lam 0 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 +
          (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2) := by ring
    rw [hL_eq, hR_eq] at hmul
    linarith
  have hD_comb : 2 * (|lam| * interpStepDist P U t *
        ((1 - Q.ell t) * Real.sqrt (P.affineInterp (fun k => dist (U k) (V m) ^ 2) t) +
          Q.ell t * Real.sqrt (P.affineInterp (fun k => dist (U k) (V (m + 1)) ^ 2) t))) +
      2 * (|lam| * interpStepDist Q V t *
        ((1 - P.ell t) * Real.sqrt (Q.affineInterp (fun k => dist (U n) (V k) ^ 2) t) +
          P.ell t * Real.sqrt (Q.affineInterp (fun k => dist (U (n + 1)) (V k) ^ 2) t))) ≤
      2 * |lam| * (interpStepDist P U t + interpStepDist Q V t) *
        Real.sqrt (bilinearDistSq P Q U V t t) := by
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hDU_mul (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hDV_mul (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  linarith

/-- **AGS Corollary 4.1.7, (4.1.25) for `λ ≤ 0`.** -/
theorem IsDiscreteSolution.deriv_bilinearDistSq_diag_le_of_nonpos [CompleteSpace X] {φ : X → EReal}
    {lam : ℝ} (hlam : lam ≤ 0) {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) (hQ : ∀ m, 0 < 1 + lam * Q.step m)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {t : ℝ} (ht : 0 < t) (htP : t ∉ range P.t) (htQ : t ∉ range Q.t) :
    ∃ d : ℝ, HasDerivAt (fun r => bilinearDistSq P Q U V r r) d t ∧
      d + 2 * lam * bilinearDistSq P Q U V t t ≤
        2 * |lam| * (interpStepDist P U t + interpStepDist Q V t) *
            Real.sqrt (bilinearDistSq P Q U V t t) +
          (residual P φ U t + residual Q φ V t) +
          max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) := by
  obtain ⟨d, hd, hle⟩ :=
    IsDiscreteSolution.deriv_bilinearDistSq_diag_le hlsc hnb hconv hP hQ hU hU0 hV hV0 ht htP htQ
  rw [max_eq_right hlam, zero_mul, add_zero] at hle
  exact ⟨d, hd, hle⟩

/-- **AGS Corollary 4.1.7, general-`λ` Gronwall estimate (4.1.26) / (4.4.12), parameterised by
`μ ≤ λ`.** For `λ ≤ 0` the `λ⁺` term vanishes; taking `μ = λ` gives (4.1.26), and taking
`μ = λ_τ ≤ λ` gives (4.4.12). -/
theorem IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_le [CompleteSpace X] {φ : X → EReal}
    {lam mu : ℝ} (hmu : mu ≤ lam) {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) (hQ : ∀ m, 0 < 1 + lam * Q.step m)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (mu * T) * Real.sqrt (bilinearDistSq P Q U V T T) ≤
      Real.sqrt (dist (U 0) (V 0) ^ 2 + residualSup P φ U mu T + residualSup Q φ V mu T +
        ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) *
          (max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) +
            max lam 0 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 +
              (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2))) +
      2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) *
        (interpStepDist P U t + interpStepDist Q V t) := by
  let x : ℝ → ℝ := fun t => Real.sqrt (bilinearDistSq P Q U V t t)
  let qterm : ℝ → ℝ := fun t =>
    max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) +
      max lam 0 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 +
        (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)
  let a : ℝ → ℝ := fun t => (residual P φ U t + residual Q φ V t) + qterm t
  let b : ℝ → ℝ := fun t => |lam| * (interpStepDist P U t + interpStepDist Q V t)
  have hx_sq : ∀ t, x t ^ 2 = bilinearDistSq P Q U V t t := fun t =>
    Real.sq_sqrt (bilinearDistSq_nonneg P Q U V t t)
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_bilinearDistSq_diag P Q U V T)
  have hx2_ac : AbsolutelyContinuousOnInterval (fun t => x t ^ 2) 0 T :=
    (absolutelyContinuousOnInterval_bilinearDistSq_diag P Q U V hT).congr fun t _ => (hx_sq t).symm
  have hq_int : IntervalIntegrable qterm volume 0 T :=
    (((intervalIntegrable_interpStepDist_sq P U hT).add
        (intervalIntegrable_interpStepDist_sq Q V hT)).const_mul _).add
      (((intervalIntegrable_one_sub_ell_mul_dist_sq P U hT).add
        (intervalIntegrable_one_sub_ell_mul_dist_sq Q V hT)).const_mul _)
  have ha_int : IntervalIntegrable a volume 0 T :=
    ((intervalIntegrable_residual P φ U hT).add (intervalIntegrable_residual Q φ V hT)).add hq_int
  have hb_int : IntervalIntegrable b volume 0 T :=
    ((intervalIntegrable_interpStepDist P U hT).add
      (intervalIntegrable_interpStepDist Q V hT)).const_mul _
  have hnull : volume (range P.t ∪ range Q.t) = 0 :=
    ((countable_range P.t).union (countable_range Q.t)).measure_zero volume
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      deriv (fun s => x s ^ 2) t + 2 * mu * x t ^ 2 ≤ a t + 2 * b t * x t := by
    have hnot : ∀ᵐ t ∂volume, t ∉ range P.t ∪ range Q.t :=
      compl_mem_ae_iff.2 (by simpa using hnull)
    filter_upwards [hnot] with t htnot htIoo
    have htP : t ∉ range P.t := fun h => htnot (Or.inl h)
    have htQ : t ∉ range Q.t := fun h => htnot (Or.inr h)
    obtain ⟨d, hd, hle⟩ :=
      IsDiscreteSolution.deriv_bilinearDistSq_diag_le hlsc hnb hconv hP hQ hU hU0 hV hV0
        htIoo.1 htP htQ
    have hderiv_eq : deriv (fun s => x s ^ 2) t = d := by
      have : (fun s => x s ^ 2) = fun s => bilinearDistSq P Q U V s s := funext hx_sq
      rw [this, hd.deriv]
    rw [hderiv_eq, hx_sq t]
    have hmu_le : 2 * mu * bilinearDistSq P Q U V t t ≤ 2 * lam * bilinearDistSq P Q U V t t :=
      mul_le_mul_of_nonneg_right (by linarith) (bilinearDistSq_nonneg P Q U V t t)
    dsimp only [a, b, qterm, x]
    linarith
  have hgron := gronwall_sq_le hT hx_cont hx2_ac ha_int hb_int hdiff
  -- Simplify LHS: `|x T| = x T` and `x 0 ^ 2 = dist (U 0) (V 0) ^ 2`.
  have hxT_abs : |x T| = x T := abs_of_nonneg (Real.sqrt_nonneg _)
  have hx0_sq : x 0 ^ 2 = dist (U 0) (V 0) ^ 2 := by
    rw [hx_sq 0, bilinearDistSq_zero]
  rw [hxT_abs, hx0_sq] at hgron
  -- Simplify the B integral: `|b r| = b r` and reorder `exp (mu * r) * (|lam| * ...)`.
  have hB_eq : ∫ r in (0 : ℝ)..T, Real.exp (mu * r) * |b r| =
      ∫ r in (0 : ℝ)..T, |lam| * Real.exp (mu * r) *
        (interpStepDist P U r + interpStepDist Q V r) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hb_nn : 0 ≤ b r := mul_nonneg (abs_nonneg _)
      (add_nonneg (interpStepDist_nonneg P U r) (interpStepDist_nonneg Q V r))
    rw [abs_of_nonneg hb_nn]
    dsimp only [b]
    ring
  rw [hB_eq] at hgron
  -- Split `sSup ∫_0^t e^{2 mu r} a(r) dr` into `R_τ(T) + R_η(T) + ∫_0^T e^{2 mu r} qterm(r) dr`.
  have hRU_int := intervalIntegrable_exp_mul_residual P φ U (2 * mu) hT
  have hRV_int := intervalIntegrable_exp_mul_residual Q φ V (2 * mu) hT
  have hq_exp_int : IntervalIntegrable (fun r => Real.exp (2 * mu * r) * qterm r) volume 0 T := by
    have h1 : IntervalIntegrable
        (fun r => max (-lam) 0 * (Real.exp (2 * mu * r) * interpStepDist P U r ^ 2 +
          Real.exp (2 * mu * r) * interpStepDist Q V r ^ 2)) volume 0 T :=
      ((intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * mu) hT).add
        (intervalIntegrable_exp_mul_interpStepDist_sq Q V (2 * mu) hT)).const_mul _
    have h2 : IntervalIntegrable
        (fun r => max lam 0 *
          (Real.exp (2 * mu * r) * ((1 - P.ell r) * dist (P.interp U r) (P.delayed U r) ^ 2) +
            Real.exp (2 * mu * r) * ((1 - Q.ell r) * dist (Q.interp V r) (Q.delayed V r) ^ 2)))
        volume 0 T :=
      ((intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq P U (2 * mu) hT).add
        (intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq Q V (2 * mu) hT)).const_mul _
    refine (h1.add h2).congr fun r _ => ?_
    dsimp only [qterm]
    ring
  have hq_nn : ∀ r ∈ Ioc 0 T, 0 ≤ Real.exp (2 * mu * r) * qterm r := fun r _ => by
    have h1 : 0 ≤ 1 - P.ell r := by linarith [(P.ell_mem_Icc_all r).2]
    have h2 : 0 ≤ 1 - Q.ell r := by linarith [(Q.ell_mem_Icc_all r).2]
    have h3 : 0 ≤ max (-lam) 0 := le_max_right _ _
    have h4 : 0 ≤ max lam 0 := le_max_right _ _
    dsimp only [qterm]
    positivity
  have hsup_eq : sSup ((fun t : ℝ => ∫ r in (0 : ℝ)..t, Real.exp (2 * mu * r) * a r) '' Icc 0 T) =
      sSup ((fun t : ℝ => ∫ r in (0 : ℝ)..t,
        ((Real.exp (2 * mu * r) * residual P φ U r + Real.exp (2 * mu * r) * residual Q φ V r) +
          Real.exp (2 * mu * r) * qterm r)) '' Icc 0 T) := by
    congr 1
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      exact intervalIntegral.integral_congr fun r _ => by dsimp only [a]; ring
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      exact intervalIntegral.integral_congr fun r _ => by dsimp only [a]; ring
  have hsup_le : sSup ((fun t : ℝ => ∫ r in (0 : ℝ)..t, Real.exp (2 * mu * r) * a r) '' Icc 0 T) ≤
      residualSup P φ U mu T + residualSup Q φ V mu T +
        ∫ r in (0 : ℝ)..T, Real.exp (2 * mu * r) * qterm r := by
    rw [hsup_eq]
    have h1 := sSup_integral_add_le hT (hRU_int.add hRV_int) hq_exp_int
    have h2 := sSup_integral_add_le hT hRU_int hRV_int
    have h3 := sSup_integral_eq_of_nonneg hT hq_exp_int hq_nn
    rw [h3] at h1
    exact h1.trans (add_le_add h2 le_rfl)
  refine hgron.trans ?_
  refine add_le_add (Real.sqrt_le_sqrt ?_) le_rfl
  dsimp only [qterm] at hsup_le
  linarith

/-- **AGS Corollary 4.1.7, (4.1.26) / (4.4.12) for `λ ≤ 0` and `μ ≤ λ`.** -/
theorem IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_nonpos [CompleteSpace X]
    {φ : X → EReal} {lam mu : ℝ} (hlam : lam ≤ 0) (hmu : mu ≤ lam) {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) (hQ : ∀ m, 0 < 1 + lam * Q.step m)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (mu * T) * Real.sqrt (bilinearDistSq P Q U V T T) ≤
      Real.sqrt (dist (U 0) (V 0) ^ 2 + residualSup P φ U mu T + residualSup Q φ V mu T +
        ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 *
          (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2)) +
      2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) *
        (interpStepDist P U t + interpStepDist Q V t) := by
  have h := IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_le hmu hlsc hnb hconv hP hQ
    hU hU0 hV hV0 hT
  have hpos : max lam 0 = 0 := max_eq_right hlam
  simpa [hpos, mul_assoc] using h

/-- **AGS Corollary 4.1.7, (4.1.26) for `λ ≤ 0` (`μ = λ`).** -/
theorem IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le [CompleteSpace X]
    {φ : X → EReal} {lam : ℝ} (hlam : lam ≤ 0) {P Q : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) (hQ : ∀ m, 0 < 1 + lam * Q.step m)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (lam * T) * Real.sqrt (bilinearDistSq P Q U V T T) ≤
      Real.sqrt (dist (U 0) (V 0) ^ 2 + residualSup P φ U lam T + residualSup Q φ V lam T +
        ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) * max (-lam) 0 *
          (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2)) +
      2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) *
        (interpStepDist P U t + interpStepDist Q V t) :=
  IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_nonpos hlam le_rfl hlsc hnb hconv hP hQ
    hU hU0 hV hV0 hT

end Corollary417

end GradientFlows
