module

/- Part of the shared library `MetricGeometry` (first written for the CurvatureSign project):
   The pointed metric ultrapower of a metric space along an ultrafilter on `ℕ`: its metric,
   completeness along nonprincipal ultrafilters, geodesics, and `CBB(0)`.
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import MetricGeometry.CBB0

/-!
# Metric ultrapowers

* `ulim 𝓤 f` — the real ultralimit along an ultrafilter `𝓤` on `ℕ`, with its algebra for
  bounded sequences.
* `nonprincU` — a fixed nonprincipal ultrafilter on `ℕ` (finer than `cofinite`).
* `BddSeq X o`, `Ultrapower 𝓤 X o` — bounded sequences in `(X, o)` and the pointed metric
  ultrapower, with the diagonal isometric embedding `Ultrapower.diag`.
* `Ultrapower.completeSpace` — completeness for every `X` when `𝓤 ≤ cofinite`
  (Alexander–Kapovitch–Petrunin, Observation 4.8).
* `Ultrapower.geodesicSpace`, `Ultrapower.cbb0` — geodesic spaces and `CBB(0)` pass to the
  ultrapower (Alexander–Kapovitch–Petrunin, Observation 4.9 and Proposition 8.4).
-/

@[expose] public section

namespace MetricGeometry

universe u

open Set Filter Topology
open EVIPaper.Sec2


/-- Fixed nonprincipal ultrafilter on `ℕ`, extending `Filter.cofinite`. -/
noncomputable def nonprincU : Ultrafilter ℕ :=
  Ultrafilter.of Filter.cofinite

lemma nonprincU_le_cofinite : (nonprincU : Filter ℕ) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

/-- Along an ultrafilter finer than `cofinite` (a nonprincipal one), eventually `m ≤ k`. -/
lemma eventually_ge_of_le_cofinite {𝓤 : Ultrafilter ℕ} (h : (𝓤 : Filter ℕ) ≤ Filter.cofinite)
    (m : ℕ) : ∀ᶠ k in (𝓤 : Filter ℕ), m ≤ k := by
  refine h ?_
  rw [Filter.mem_cofinite]
  exact (Set.finite_lt_nat m).subset fun k hk => by simpa using hk

instance : Fact ((nonprincU : Filter ℕ) ≤ Filter.cofinite) := ⟨nonprincU_le_cofinite⟩

lemma nonprincU_eventually_ge (m : ℕ) : ∀ᶠ k in (nonprincU : Filter ℕ), m ≤ k := by
  refine nonprincU_le_cofinite ?_
  rw [Filter.mem_cofinite]
  exact (Set.finite_lt_nat m).subset fun k hk => by simpa using hk

/-- Real ultralimit along an ultrafilter `𝓤` on `ℕ`. -/
noncomputable def ulim (𝓤 : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  limUnder (𝓤 : Filter ℕ) f

lemma ulim_tendsto_Icc (𝓤 : Ultrafilter ℕ) {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ k, f k ∈ Icc a b) : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)) := by
  have hle : (𝓤.map f : Filter ℝ) ≤ 𝓟 (Icc a b) := by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall h
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝓤.map f) hle
  have ht : Tendsto f (𝓤 : Filter ℕ) (𝓝 x) := hx
  have heq : ulim 𝓤 f = x := ht.limUnder_eq
  rwa [heq]

lemma ulim_tendsto_abs (𝓤 : Ultrafilter ℕ) {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ k, |f k| ≤ C) : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)) :=
  ulim_tendsto_Icc 𝓤 (a := -C) (b := C) fun k => abs_le.1 (h k)

lemma ulim_tendsto_nonneg (𝓤 : Ultrafilter ℕ) {f : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hC : ∀ k, f k ≤ C) : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)) :=
  ulim_tendsto_Icc 𝓤 (a := 0) (b := C) fun k => ⟨h0 k, hC k⟩

lemma ulim_const (𝓤 : Ultrafilter ℕ) (c : ℝ) : ulim 𝓤 (fun _ => c) = c :=
  tendsto_const_nhds.limUnder_eq

lemma ulim_le_of_eventually_le (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g)))
    (hle : ∀ᶠ k in (𝓤 : Filter ℕ), f k ≤ g k) : ulim 𝓤 f ≤ ulim 𝓤 g :=
  le_of_tendsto_of_tendsto hf hg hle

lemma ulim_eq_of_eventually_eq (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (heq : ∀ᶠ k in (𝓤 : Filter ℕ), f k = g k) : ulim 𝓤 f = ulim 𝓤 g :=
  ((hf.congr' heq).limUnder_eq).symm

lemma ulim_add (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g))) :
    ulim 𝓤 (fun k => f k + g k) = ulim 𝓤 f + ulim 𝓤 g :=
  (hf.add hg).limUnder_eq

lemma ulim_sub (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g))) :
    ulim 𝓤 (fun k => f k - g k) = ulim 𝓤 f - ulim 𝓤 g :=
  (hf.sub hg).limUnder_eq

lemma ulim_mul (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g))) :
    ulim 𝓤 (fun k => f k * g k) = ulim 𝓤 f * ulim 𝓤 g :=
  (hf.mul hg).limUnder_eq

lemma ulim_finset_sum {ι : Type*} (𝓤 : Ultrafilter ℕ) (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 (f i)))) :
    ulim 𝓤 (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, ulim 𝓤 (f i) :=
  (tendsto_finsetSum s fun i hi => hf i hi).limUnder_eq

/-- Bounded sequences in `(X, o)` used to build the pointed metric ultrapower. -/
structure BddSeq (X : Type u) [MetricSpace X] (o : X) where
  seq : ℕ → X
  bdd : ∃ C : ℝ, ∀ k, dist (seq k) o ≤ C

namespace BddSeq

variable {X : Type u} [MetricSpace X] {o : X}

lemma dist_tendsto (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) :
    Tendsto (fun k => dist (x.seq k) (y.seq k)) (𝓤 : Filter ℕ)
      (𝓝 (ulim 𝓤 (fun k => dist (x.seq k) (y.seq k)))) := by
  obtain ⟨Cx, hCx⟩ := x.bdd
  obtain ⟨Cy, hCy⟩ := y.bdd
  exact ulim_tendsto_nonneg 𝓤 (C := Cx + Cy) (fun _ => dist_nonneg) fun k => by
    have := dist_triangle (x.seq k) o (y.seq k)
    rw [dist_comm o (y.seq k)] at this
    linarith [hCx k, hCy k]

noncomputable def udist (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) : ℝ :=
  ulim 𝓤 (fun k => dist (x.seq k) (y.seq k))

lemma udist_nonneg (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) : 0 ≤ udist 𝓤 x y :=
  ge_of_tendsto (dist_tendsto 𝓤 x y) (Filter.Eventually.of_forall fun _ => dist_nonneg)

lemma udist_self (𝓤 : Ultrafilter ℕ) (x : BddSeq X o) : udist 𝓤 x x = 0 := by
  unfold udist; simp only [dist_self]; exact ulim_const 𝓤 0

lemma udist_comm (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) :
    udist 𝓤 x y = udist 𝓤 y x := by
  unfold udist; simp only [dist_comm]

lemma udist_triangle (𝓤 : Ultrafilter ℕ) (x y z : BddSeq X o) :
    udist 𝓤 x z ≤ udist 𝓤 x y + udist 𝓤 y z := by
  have h1 := dist_tendsto 𝓤 x z
  have h2 := (dist_tendsto 𝓤 x y).add (dist_tendsto 𝓤 y z)
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => dist_triangle _ _ _)

def setoid (𝓤 : Ultrafilter ℕ) : Setoid (BddSeq X o) where
  r x y := udist 𝓤 x y = 0
  iseqv :=
    ⟨fun x => udist_self 𝓤 x,
     fun h => by rw [udist_comm, h],
     fun {x y z} (hxy : udist 𝓤 x y = 0) (hyz : udist 𝓤 y z = 0) => le_antisymm
       ((udist_triangle 𝓤 x y z).trans (by rw [hxy, hyz, add_zero]))
       (udist_nonneg 𝓤 _ _)⟩

end BddSeq

/-- Pointed metric ultrapower of `(X, o)` along an ultrafilter `𝓤` on `ℕ`. -/
def Ultrapower (𝓤 : Ultrafilter ℕ) (X : Type u) [MetricSpace X] (o : X) : Type u :=
  Quotient (BddSeq.setoid (X := X) (o := o) 𝓤)

namespace Ultrapower

variable {𝓤 : Ultrafilter ℕ} {X : Type u} [MetricSpace X] {o : X}

noncomputable abbrev mk (x : BddSeq X o) : Ultrapower 𝓤 X o :=
  Quotient.mk (BddSeq.setoid 𝓤) x

lemma udist_eq_of_rel {x₁ x₂ y₁ y₂ : BddSeq X o}
    (hx : BddSeq.udist 𝓤 x₁ x₂ = 0) (hy : BddSeq.udist 𝓤 y₁ y₂ = 0) :
    BddSeq.udist 𝓤 x₁ y₁ = BddSeq.udist 𝓤 x₂ y₂ := by
  have h1 : BddSeq.udist 𝓤 x₁ y₁ ≤ BddSeq.udist 𝓤 x₂ y₂ := by
    have a := BddSeq.udist_triangle 𝓤 x₁ x₂ y₁
    have b := BddSeq.udist_triangle 𝓤 x₂ y₂ y₁
    rw [BddSeq.udist_comm 𝓤 y₂ y₁] at b
    linarith
  have h2 : BddSeq.udist 𝓤 x₂ y₂ ≤ BddSeq.udist 𝓤 x₁ y₁ := by
    have a := BddSeq.udist_triangle 𝓤 x₂ x₁ y₂
    have b := BddSeq.udist_triangle 𝓤 x₁ y₁ y₂
    rw [BddSeq.udist_comm 𝓤 x₂ x₁] at a
    linarith
  exact le_antisymm h1 h2

noncomputable instance instMetricSpace : MetricSpace (Ultrapower 𝓤 X o) where
  dist := Quotient.lift₂ (BddSeq.udist 𝓤) fun _ _ _ _ hx hy => udist_eq_of_rel (𝓤 := 𝓤) hx hy
  dist_self := Quotient.ind fun x => BddSeq.udist_self 𝓤 x
  dist_comm := Quotient.ind₂ fun x y => BddSeq.udist_comm 𝓤 x y
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun a b c =>
    BddSeq.udist_triangle 𝓤 a b c
  eq_of_dist_eq_zero {x y} := Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound h

lemma dist_mk (x y : BddSeq X o) :
    dist (mk (𝓤 := 𝓤) x) (mk y) = BddSeq.udist 𝓤 x y := rfl

/-- Diagonal isometric embedding `ι : X → Ultrapower 𝓤 X o`. -/
noncomputable def diag (x : X) : Ultrapower 𝓤 X o :=
  mk ⟨fun _ => x, ⟨dist x o, fun _ => le_rfl⟩⟩

lemma dist_diag (x y : X) : dist (diag (𝓤 := 𝓤) (o := o) x) (diag y) = dist x y := by
  change ulim 𝓤 (fun _ => dist x y) = dist x y
  exact ulim_const 𝓤 _

/-- Completeness of the metric ultrapower along a nonprincipal ultrafilter
(Alexander–Kapovitch–Petrunin, Observation 4.8). -/
instance completeSpace [Fact ((𝓤 : Filter ℕ) ≤ Filter.cofinite)] :
    CompleteSpace (Ultrapower 𝓤 X o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- Extract a fast Cauchy subsequence `u (φ n)` with `dist (u (φ n)) (u (φ (n + 1))) < (1/2)^n`.
  have hex : ∀ n : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, dist (u p) (u q) < (1 / 2 : ℝ) ^ n :=
    fun n => Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ n) (by positivity)
  let N₀ : ℕ → ℕ := fun n => Classical.choose (hex n)
  have hN₀ : ∀ n p q, N₀ n ≤ p → N₀ n ≤ q → dist (u p) (u q) < (1 / 2 : ℝ) ^ n :=
    fun n p q hp hq => Classical.choose_spec (hex n) p hp q hq
  let φ : ℕ → ℕ := Nat.rec (N₀ 0) (fun n prev => max (prev + 1) (N₀ (n + 1)))
  have hφ_ge : ∀ n, N₀ n ≤ φ n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hstep : ∀ n : ℕ, dist (u (φ n)) (u (φ (n + 1))) < (1 / 2 : ℝ) ^ n := fun n =>
    hN₀ n (φ n) (φ (n + 1)) (hφ_ge n) ((hφ_ge n).trans (hφ_mono.monotone (Nat.le_succ n)))
  -- Choose bounded representatives `f n` for `u (φ n)`.
  let f : ℕ → BddSeq X o := fun n => Quotient.out (u (φ n))
  have hf_mk : ∀ n, mk (f n) = u (φ n) := fun n => Quotient.out_eq (u (φ n))
  -- For each `m`, let `S m` be the set of `k` where all steps `i < m` satisfy `< (1/2)^i`.
  let S : ℕ → Set ℕ := fun m =>
    {k | ∀ i < m, dist ((f i).seq k) ((f (i + 1)).seq k) < (1 / 2 : ℝ) ^ i}
  have hS_mem : ∀ m, S m ∈ (𝓤 : Filter ℕ) := by
    intro m
    induction m with
    | zero =>
      exact Filter.Eventually.of_forall fun k i hi => absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
      have hlt : BddSeq.udist 𝓤 (f m) (f (m + 1)) < (1 / 2 : ℝ) ^ m := by
        rw [← dist_mk, hf_mk m, hf_mk (m + 1)]; exact hstep m
      have hev : ∀ᶠ k in (𝓤 : Filter ℕ),
          dist ((f m).seq k) ((f (m + 1)).seq k) < (1 / 2 : ℝ) ^ m :=
        (BddSeq.dist_tendsto 𝓤 (f m) (f (m + 1))).eventually (Iio_mem_nhds hlt)
      filter_upwards [ih, hev] with k hkm hm i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact hkm i h
      · exact hm
  -- Diagonal index `idx k = max {m ≤ k | k ∈ S m}`.
  classical
  let idx : ℕ → ℕ := fun k =>
    ((Finset.range (k + 1)).filter (fun m => k ∈ S m)).max'
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos k),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  have hidx_mem : ∀ k, k ∈ S (idx k) := fun k =>
    (Finset.mem_filter.1
      (Finset.max'_mem ((Finset.range (k + 1)).filter (fun m => k ∈ S m)) _)).2
  have hidx_ge : ∀ n k, k ∈ S n → n ≤ k → n ≤ idx k := fun n k hkn hnk =>
    Finset.le_max' _ n (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hnk), hkn⟩)
  -- Telescoping distance bound for `p ≤ q` when `k ∈ S q`.
  have htel : ∀ k p q, p ≤ q → k ∈ S q →
      dist ((f p).seq k) ((f q).seq k) ≤ 2 * (1 / 2 : ℝ) ^ p := by
    intro k p q hpq hkq
    have hsum_tri : dist ((f p).seq k) ((f q).seq k) ≤
        ∑ i ∈ Finset.Ico p q, dist ((f i).seq k) ((f (i + 1)).seq k) := by
      induction q, hpq using Nat.le_induction with
      | base => simp
      | succ m hpm ih =>
        rw [Finset.sum_Ico_succ_top hpm]
        have htri := dist_triangle ((f p).seq k) ((f m).seq k) ((f (m + 1)).seq k)
        have hkm : k ∈ S m := fun i hi => hkq i (Nat.lt_succ_of_lt hi)
        linarith [ih hkm]
    have hgeom : ∑ i ∈ Finset.Ico p q, dist ((f i).seq k) ((f (i + 1)).seq k) ≤
        ∑ i ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i hi => (hkq i (Finset.mem_Ico.1 hi).2).le
    have hgeom_le : ∑ i ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ p := by
      have h1 : ∀ a b : ℕ, a ≤ b →
          ∑ i ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ i = 2 * ((1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b) := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m ham ih =>
          rw [Finset.sum_Ico_succ_top ham, ih, pow_succ]; ring
      rw [h1 p q hpq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q]
    exact hsum_tri.trans (hgeom.trans hgeom_le)
  -- Define diagonal limit sequence `z k = (f (idx k)).seq k`.
  obtain ⟨C0, hC0⟩ := (f 0).bdd
  let z : BddSeq X o :=
    ⟨fun k => (f (idx k)).seq k,
     ⟨2 + C0, fun k => by
       have h1 := dist_triangle ((f (idx k)).seq k) ((f 0).seq k) o
       have h2 := htel k 0 (idx k) (Nat.zero_le _) (hidx_mem k)
       rw [dist_comm] at h2
       simp only [pow_zero, mul_one] at h2
       linarith [hC0 k]⟩⟩
  refine ⟨mk z, ?_⟩
  -- First show `u (φ n) → mk z`, then upgrade to full Cauchy sequence `u`.
  have hsub : Tendsto (fun n => u (φ n)) atTop (𝓝 (mk z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * (1 / 2 : ℝ) ^ M < ε := by
      have ht : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).const_mul 2
      exact (ht.eventually (Iio_mem_nhds hε)).exists
    refine ⟨M, fun n hn => ?_⟩
    rw [← hf_mk n, dist_mk]
    have hbd : BddSeq.udist 𝓤 (f n) z ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [← ulim_const 𝓤 (2 * (1 / 2 : ℝ) ^ n)]
      refine ulim_le_of_eventually_le 𝓤 (BddSeq.dist_tendsto 𝓤 (f n) z)
        (by rw [ulim_const]; exact tendsto_const_nhds (x := 2 * (1 / 2 : ℝ) ^ n)) ?_
      filter_upwards [hS_mem n, eventually_ge_of_le_cofinite (Fact.out) n] with k hkn hnk
      exact htel k n (idx k) (hidx_ge n k hkn hnk) (hidx_mem k)
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hsub

/-- Geodesic space structure on `Ultrapower 𝓤 X o` (AKP, Observation 4.9). -/
instance geodesicSpace [GeodesicSpace X] : GeodesicSpace (Ultrapower 𝓤 X o) := by
  refine ⟨Quotient.ind₂ fun x y => ?_⟩
  let γk : ℕ → ℝ → X := fun k =>
    Classical.choose (GeodesicSpace.exists_geodesic (x.seq k) (y.seq k))
  have hγk : ∀ k, IsGeodesicBetween (γk k) (x.seq k) (y.seq k) :=
    fun k => Classical.choose_spec (GeodesicSpace.exists_geodesic (x.seq k) (y.seq k))
  obtain ⟨Cx, hCx⟩ := x.bdd
  obtain ⟨Cy, hCy⟩ := y.bdd
  let γ : ℝ → Ultrapower 𝓤 X o := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      mk ⟨fun k => γk k t, ⟨2 * Cx + Cy, fun k => by
        have h1 := dist_triangle (γk k t) (x.seq k) o
        have h2 := (hγk k).1.dist_eq t ht 0 zero_mem_unit
        rw [(hγk k).2.1, (hγk k).2.2, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
        have h3 := dist_triangle (x.seq k) o (y.seq k)
        rw [dist_comm o (y.seq k)] at h3
        have h4 : t * dist (x.seq k) (y.seq k) ≤ dist (x.seq k) (y.seq k) :=
          mul_le_of_le_one_left dist_nonneg ht.2
        linarith [hCx k, hCy k]⟩⟩
    else mk x
  have hγ0 : γ 0 = mk x := by
    simp only [γ, dite_eq_left zero_mem_unit]
    exact Quotient.sound (by
      change ulim 𝓤 (fun k => dist (γk k 0) (x.seq k)) = 0
      simp only [(hγk _).2.1, dist_self]; exact ulim_const 𝓤 0)
  have hγ1 : γ 1 = mk y := by
    simp only [γ, dite_eq_left one_mem_unit]
    exact Quotient.sound (by
      change ulim 𝓤 (fun k => dist (γk k 1) (y.seq k)) = 0
      simp only [(hγk _).2.2, dist_self]; exact ulim_const 𝓤 0)
  refine ⟨γ, ⟨fun s hs t ht => ?_⟩, hγ0, hγ1⟩
  rw [hγ0, hγ1]
  simp only [γ, dite_eq_left hs, dite_eq_left ht, dist_mk]
  change ulim 𝓤 (fun k => dist (γk k s) (γk k t)) =
    |t - s| * ulim 𝓤 (fun k => dist (x.seq k) (y.seq k))
  have hfun : (fun k => dist (γk k s) (γk k t)) =
      fun k => |t - s| * dist (x.seq k) (y.seq k) := by
    ext k; have h := (hγk k).1.dist_eq s hs t ht
    rw [(hγk k).2.1, (hγk k).2.2] at h; exact h
  rw [hfun]
  exact ((BddSeq.dist_tendsto 𝓤 x y).const_mul |t - s|).limUnder_eq

/-- `CBB(0)` passes to the metric ultrapower (AKP, Proposition 8.4), via `cbb0_iff_quadForm`. -/
theorem cbb0 (hcbb : CBB0 X) : CBB0 (Ultrapower 𝓤 X o) := by
  rw [cbb0_iff_quadForm]
  have hq := cbb0_iff_quadForm.1 hcbb
  refine Quotient.ind fun m => Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c => ?_
  intro ta tb tc hta htb htc
  have hma := BddSeq.dist_tendsto 𝓤 m a
  have hmb := BddSeq.dist_tendsto 𝓤 m b
  have hmc := BddSeq.dist_tendsto 𝓤 m c
  have hab := BddSeq.dist_tendsto 𝓤 a b
  have hbc := BddSeq.dist_tendsto 𝓤 b c
  have hca := BddSeq.dist_tendsto 𝓤 c a
  have hlim : Tendsto (fun k =>
      ta ^ 2 * dist (m.seq k) (a.seq k) ^ 2 + tb ^ 2 * dist (m.seq k) (b.seq k) ^ 2 +
      tc ^ 2 * dist (m.seq k) (c.seq k) ^ 2 +
      ta * tb * (dist (m.seq k) (a.seq k) ^ 2 + dist (m.seq k) (b.seq k) ^ 2 -
        dist (a.seq k) (b.seq k) ^ 2) +
      tb * tc * (dist (m.seq k) (b.seq k) ^ 2 + dist (m.seq k) (c.seq k) ^ 2 -
        dist (b.seq k) (c.seq k) ^ 2) +
      tc * ta * (dist (m.seq k) (c.seq k) ^ 2 + dist (m.seq k) (a.seq k) ^ 2 -
        dist (c.seq k) (a.seq k) ^ 2))
      (𝓤 : Filter ℕ)
      (𝓝 (ta ^ 2 * BddSeq.udist 𝓤 m a ^ 2 + tb ^ 2 * BddSeq.udist 𝓤 m b ^ 2 +
        tc ^ 2 * BddSeq.udist 𝓤 m c ^ 2 +
        ta * tb * (BddSeq.udist 𝓤 m a ^ 2 + BddSeq.udist 𝓤 m b ^ 2 -
          BddSeq.udist 𝓤 a b ^ 2) +
        tb * tc * (BddSeq.udist 𝓤 m b ^ 2 + BddSeq.udist 𝓤 m c ^ 2 -
          BddSeq.udist 𝓤 b c ^ 2) +
        tc * ta * (BddSeq.udist 𝓤 m c ^ 2 + BddSeq.udist 𝓤 m a ^ 2 -
          BddSeq.udist 𝓤 c a ^ 2))) := by
    have p1 := (hma.pow 2).const_mul (ta ^ 2)
    have p2 := (hmb.pow 2).const_mul (tb ^ 2)
    have p3 := (hmc.pow 2).const_mul (tc ^ 2)
    have p4 := (((hma.pow 2).add (hmb.pow 2)).sub (hab.pow 2)).const_mul (ta * tb)
    have p5 := (((hmb.pow 2).add (hmc.pow 2)).sub (hbc.pow 2)).const_mul (tb * tc)
    have p6 := (((hmc.pow 2).add (hma.pow 2)).sub (hca.pow 2)).const_mul (tc * ta)
    exact ((((p1.add p2).add p3).add p4).add p5).add p6
  exact ge_of_tendsto hlim
    (Filter.Eventually.of_forall fun k => hq (m.seq k) (a.seq k) (b.seq k) (c.seq k)
      ta tb tc hta htb htc)

end Ultrapower

end MetricGeometry
