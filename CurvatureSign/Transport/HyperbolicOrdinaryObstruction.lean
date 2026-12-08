module

public import CurvatureSign.Transport.HyperbolicTrainMatching
public import CurvatureSign.Transport.HyperbolicTrainObserver
public import CurvatureSign.Transport.HyperbolicTrainScales
public import CurvatureSign.Metric.SpatialChain

/-!
# Failure of the ordinary-chord split near every hyperbolic Dirac mass

For any positive radius and length cutoff, choose a moving train and a single
observer in that ball. The unique short ordinary geodesic has the switching
profile. Pulling a proposed spatial decomposition back along it contradicts the
one-dimensional bound on downward jumps. The argument works for every energy
and every choice of designated backward chords.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2 MetricFlows
open scoped UpperHalfPlane NNReal

private theorem div_time_mem {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    t/T ∈ Icc 0 1 := ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩

private theorem convex_div_time {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc 0 1) f) : ConvexOn ℝ (Icc 0 T) (fun t ↦ f (t/T)) := by
  refine ⟨convex_Icc 0 T,?_⟩
  intro x hx y hy a b ha hb hab
  have H := hf.2 (div_time_mem hT hx) (div_time_mem hT hy) ha hb hab
  simpa only [smul_eq_mul,add_div,mul_div_assoc] using H

private theorem concave_div_time {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) : ConcaveOn ℝ (Icc 0 T) (fun t ↦ f (t/T)) :=
  neg_convexOn_iff.mp (convex_div_time hT (neg_convexOn_iff.mpr hf))

/-- The spatial hypotheses on a chord only use its values on the unit interval. -/
private theorem spatialChord_congr_on {X : Type*} [MetricSpace X] {w : X}
    {A G : X → ℝ} {L KA KG : ℝ} {η γ : ℝ → X} (H : SpatialChord w A G L KA KG η)
    (eq : EqOn η γ (Icc (0:ℝ) 1)) : SpatialChord w A G L KA KG γ := by
  have coeff (K : ℝ) : chordQuadratic K η = chordQuadratic K γ := by
    simp only [chordQuadratic,eq zero_mem_unit,eq one_mem_unit]
  refine ⟨fun t ht ↦ ?_,fun s hs t ht ↦ ?_,H.incoming.congr ?_,H.outgoing.congr ?_⟩
  · simpa only [eq ht] using H.split t ht
  · simpa only [eq hs,eq ht] using H.lip s hs t ht
  · intro t ht
    simp only [eq ht,coeff]
  · intro t ht
    simp only [eq ht,coeff]

/-- Every Dirac ball contains an observer and an arbitrarily short, uniquely
minimizing ordinary geodesic on which every split with the prescribed uniform
Lipschitz and semiconcavity constants fails, for every semiconvexity constant. -/
theorem exists_hyperbolic_obstructed_chord (z : ℍ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (L KG : ℝ≥0) :
    ∃ (w : Wasserstein ℍ 2) (γ : ℝ → Wasserstein ℍ 2),
      w ∈ Metric.ball (Wasserstein.dirac 2 z) ρ ∧
      (∀ u ∈ Icc (0:ℝ) 1, γ u ∈ Metric.ball (Wasserstein.dirac 2 z) ρ) ∧
      IsGeodesicBetween γ (γ 0) (γ 1) ∧ dist (γ 0) (γ 1) ≤ ρ/24 ∧ dist (γ 0) (γ 1) < r ∧
      (∀ η, IsGeodesicBetween η (γ 0) (γ 1) → EqOn η γ (Icc (0:ℝ) 1)) ∧
      ∀ (A G : Wasserstein ℍ 2 → ℝ) (KA : ℝ), ¬ SpatialChord w A G L KA KG γ := by
  obtain ⟨n,Z,E,q,hn,hZ,hq,hq',hE,moving,observer,short,cutoff,impossible⟩ :=
    exists_trainProfile_without_split hρ hr L KG
  obtain ⟨e,center⟩ := exists_trainAnchor z Z
  let T := 2*(n:ℝ)
  have hT : 0 < T := by dsimp [T]; exact mul_pos (by norm_num) (by exact_mod_cast (show 0 < n by omega))
  have hz : 1 ≤ Z := by rw [hZ]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hze : Z ≤ E := by linarith only [hz,hE]
  have mass : q^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hq.le (show q ≤ 1 by linarith only [hq']) 2
  let μ := trainLaw n mass e Z
  let w := trainObserver n mass e Z E
  let γ := fun u : ℝ ↦ μ (u*T)
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have h₁ : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have speed {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      dist (μ s) (μ t) = q*|t-s| := trainLaw_dist mass hq.le e hZ hs ht
  have length : dist (γ 0) (γ 1) = q*T := by
    simp only [γ,zero_mul,one_mul,speed h₀ h₁,sub_zero,abs_of_pos hT]
  have undo (t : ℝ) : γ (t/T) = μ t := by simp [γ,div_mul_cancel₀ _ hT.ne']
  refine ⟨w,γ,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Metric.mem_ball,← center]
    apply (sq_lt_sq₀ dist_nonneg hρ.le).mp
    rw [trainObserver_dirac_sq mass e (by linarith only [hz]) (by linarith only [hz,hze])]
    exact observer
  · intro u hu
    rw [Metric.mem_ball,← center]
    have ht : u*T ∈ Icc 0 T := ⟨mul_nonneg hu.1 hT.le, mul_le_of_le_one_left hT.le hu.2⟩
    exact (trainLaw_dirac_bound mass hq.le e (by linarith only [hz]) ht).trans_lt moving
  · simpa [γ,μ] using trainLaw_between mass hq.le e hZ h₀ h₁
  · rw [length,mul_comm q]; exact short
  · rw [length,mul_comm q]; exact cutoff
  · intro η hη u hu
    have H : IsGeodesicBetween η (μ 0) (μ T) := by simpa [γ] using hη
    simpa [γ,μ] using trainLaw_unique_chord mass hq.le e hZ h₀ h₁ H ⟨u,hu⟩
  · intro A G KA H
    apply impossible
    refine ⟨fun t ↦ A (μ t),fun t ↦ G (μ t),KA*q^2,?_,?_,?_,?_⟩
    · intro t ht
      have split := H.split (t/T) (div_time_mem hT ht)
      rw [undo] at split
      change A (μ t) + G (μ t) = trainProfile n Z E (trainWeight n q) t
      rw [← split,Fsq,← trainLaw_observer_cost mass e hz hze ht]
      ring
    · rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      have bound := (H.lip (s/T) (div_time_mem hT hs) (t/T) (div_time_mem hT ht)).2
      rw [undo,undo,speed hs ht,abs_sub_comm t s] at bound
      simp only [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ hq.le,mul_assoc]
      exact bound
    · apply (convex_div_time hT H.incoming).congr
      intro t ht
      dsimp only
      rw [undo,chordQuadratic,length]
      field_simp
    · apply (concave_div_time hT H.outgoing).congr
      intro t ht
      dsimp only
      rw [undo,chordQuadratic,length]
      field_simp

/-- An endpoint set containing a positive-radius Dirac ball cannot carry ordinary-chord
hypothesis (H), for any energy, designated backward chords or finite split constants. -/
theorem hyperbolic_no_spatialSplitData_of_ball_subset {s : Set (Wasserstein ℍ 2)} (z : ℍ)
    {ρ : ℝ} (hρ : 0 < ρ) (cover : Metric.ball (Wasserstein.dirac 2 z) ρ ⊆ s)
    (φ : Wasserstein ℍ 2 → EReal) (lam : ℝ)
    (back : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ → Wasserstein ℍ 2)
    (A G : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ) (r L KA KG : ℝ) :
    ¬ SpatialSplitData s φ lam back A G r L KA KG := by
  intro H
  obtain ⟨w,γ,hw,hγ,_,_,short,unique,obstruction⟩ :=
    exists_hyperbolic_obstructed_chord z hρ H.r_pos ⟨L,H.L_nonneg⟩ ⟨KG,H.KG_nonneg⟩
  have hx := cover (hγ 0 zero_mem_unit)
  have hy := cover (hγ 1 one_mem_unit)
  have designated := H.back_between _ hx _ hy short.le
  exact obstruction (A w) (G w) KA (spatialChord_congr_on
    (H.chord _ hx _ hy w (cover hw) short.le _ designated (Or.inl rfl)) (unique _ designated))

/-- The ordinary-chord split fails on every positive-radius ball about every Dirac law in
the quadratic Wasserstein space of the Poincaré upper half-plane. -/
theorem hyperbolic_no_spatialSplitData (z : ℍ) {ρ : ℝ} (hρ : 0 < ρ)
    (φ : Wasserstein ℍ 2 → EReal) (lam : ℝ)
    (back : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ → Wasserstein ℍ 2)
    (A G : Wasserstein ℍ 2 → Wasserstein ℍ 2 → ℝ) (r L KA KG : ℝ) :
    ¬ SpatialSplitData (Metric.ball (Wasserstein.dirac 2 z) ρ) φ lam back A G r L KA KG :=
  hyperbolic_no_spatialSplitData_of_ball_subset z hρ Subset.rfl φ lam back A G r L KA KG

end CurvatureSign.Transport
