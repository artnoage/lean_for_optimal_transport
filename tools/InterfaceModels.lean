/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Nonempty toy models for the interfaces identified in Antigravity D2.
The cone is the nonnegative real ray, with mass equal to squared radius and a
one-point unit sphere. Energies and tails in these models are zero. This checks
satisfiability of the interfaces, not their instantiation by measures on ℝᵈ. -/

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.Sec6
open EVIPaper.Sec7 EVIPaper.Sec8

namespace InterfaceModels

abbrev Ray := {r : ℝ // 0 ≤ r}

noncomputable def rayHK : HKSpace Ray where
  mass x := (x : ℝ) ^ 2
  zero := ⟨0, le_rfl⟩
  scale r x := ⟨max r 0 * (x : ℝ), mul_nonneg (le_max_right _ _) x.property⟩
  scale_one x := by ext; simp
  dist_sq_zero x := by change |(x : ℝ) - 0| ^ 2 = (x : ℝ) ^ 2; simp
  dist_sq_le_mass_add x y := by
    change |(x : ℝ) - (y : ℝ)| ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2
    rw [sq_abs]
    nlinarith [mul_nonneg x.property y.property]
  scaling r s x y hr hs := by
    change |max r 0 * (x : ℝ) - max s 0 * (y : ℝ)| ^ 2 =
      r * s * |(x : ℝ) - (y : ℝ)| ^ 2 + (r ^ 2 - r * s) * (x : ℝ) ^ 2 +
        (s ^ 2 - r * s) * (y : ℝ) ^ 2
    rw [max_eq_left hr, max_eq_left hs, sq_abs, sq_abs]
    ring

noncomputable def raySphere : rayHK.Sphere Unit where
  toM _ := ⟨1, zero_le_one⟩
  mass_toM _ := by norm_num [rayHK]
  surj x hx := by
    refine ⟨(), ?_⟩
    apply Subtype.ext
    change 1 = (x : ℝ)
    change (x : ℝ) ^ 2 = 1 at hx
    nlinarith [x.property]
  dist_eq x y := by cases x; cases y; simp

noncomputable def rayCone : MetricCone Unit Ray := raySphere.toMetricCone

theorem zero_convex {X : Type*} [PseudoMetricSpace X] :
    StronglyGeodesicallyConvex (fun _ : X => (0 : EReal)) 0 := by
  intro γ _ s _ t _ _ _ θ _
  simp

theorem zero_slope {X : Type*} [MetricSpace X] (x : X) :
    metricSlope (fun _ : X => (0 : EReal)) x = 0 := by
  apply le_antisymm _ (metricSlope_nonneg _ _)
  refine metricSlope_le_of_eventually_le (fun _ => by simp) (by simp [dom]) le_rfl ?_
  intro ε hε
  exact Filter.Eventually.of_forall fun z _ => by
    simpa using mul_nonneg hε.le (dist_nonneg (x := x) (y := z))

theorem zero_flow {X : Type*} [MetricSpace X] :
    IsEVIFlow (fun _ : X => (0 : EReal)) 0 univ (fun _ x => x) := by
  refine ⟨fun _ _ _ hx => hx, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ _ => continuousOn_id, ?_, fun _ _ => tendsto_const_nhds⟩
  intro x _
  refine ⟨fun _ _ => by simp [dom], continuousOn_const, fun _ _ _ _ => ?_, ?_, Subset.rfl⟩
  · simp
  · intro w _ s t _ _
    simp [EVIInequality]

theorem zero_internal : IsInternalEnergy raySphere 1 (fun _ => 0) (fun _ => 0) where
  density := ⟨convexOn_const 0 (convex_Ici 0), rfl, continuousWithinAt_const⟩
  dimension_pos := le_rfl
  lsc := lowerSemicontinuous_const
  neverBot := fun _ => by simp
  lms := by
    intro lam _ _ h
    have ht := ((ex_reduced_iff (d := 1) (E1 := fun _ => 0) (E2 := fun _ => 0)
      (by decide) (fun u _ => hasDerivAt_const u 0) (fun u _ => hasDerivAt_const u 0)).1 h).2
      1 zero_lt_one
    have hlam : lam ≤ 0 := by
      have h := ht.2.2
      simp only [Tq, Aq, mul_zero, zero_add, zero_sub, one_mul] at h
      linarith
    exact zero_convex.mono hlam
  growth := by
    intro L hL ν s r hs hsr
    have h0 : (0 : EReal) ≤ slopeInf (fun _ => 0) := by simp [slopeInf]
    have hL0 : 0 ≤ L := EReal.coe_nonneg.mp (h0.trans hL)
    simpa using EReal.coe_nonneg.mpr
      (mul_nonneg hL0 (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hsr 2)))

theorem zero_power : PowerSphere raySphere (fun _ => 0) 2 where
  p_nonneg := by norm_num
  lsc := lowerSemicontinuous_const
  nonneg := fun _ => le_rfl
  convex := zero_convex
  dilation := by intros; simp
  radial := by
    intro ν _
    change liminf (fun h : ℝ => ((h⁻¹ : ℝ) : EReal) * ((0 : EReal) - 0))
      (𝓝[>] (0 : ℝ)) ≤ ((2 * 2 * (0 : EReal).toReal : ℝ) : EReal)
    simp

noncomputable def unitMeasure : MeasureInterface (fun _ : Unit => (0 : EReal)) where
  dens := fun _ => univ
  κ := fun _ => 0
  neverBot := fun _ => by simp
  lsc := lowerSemicontinuous_const
  dom_dense := by simp [dom]
  dens_mono := fun _ _ _ => Subset.rfl
  dens_subset_dom := fun _ _ _ => by simp [dom]
  semiconc := by
    intro j
    refine ⟨le_rfl, ?_, ?_⟩
    · intro x _
      simp [LAC]
    · intro γ _ _ _ v _
      simpa using concaveOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
  exist := by
    refine ⟨1, zero_lt_one, fun τ hτ _ y _ => ⟨y, ?_⟩⟩
    intro w
    cases y
    cases w
    simp [mmFunctional]
  density := by
    intro j T _
    exact ⟨j, 1, zero_lt_one, fun _ _ _ _ _ _ _ _ => mem_univ _⟩
  recovery := by
    intro x _
    refine ⟨fun _ => x, fun _ => ⟨⟨0, mem_univ _⟩, ?_⟩, tendsto_const_nhds,
      tendsto_const_nhds⟩
    rw [zero_slope]
    simp

noncomputable def rayExhaustion : HKExhaustion rayHK (fun _ => 0) 0 0 where
  XR := fun _ => univ
  S := fun _ _ x => x
  P := fun _ x => x
  tail := fun _ _ => 0
  Rmin := 1
  energy_ge := fun _ => by simp
  mono := fun _ _ _ => Subset.rfl
  closed := fun _ => isClosed_univ
  flow := fun _ _ => by
    have h : restrictTo (fun _ : Ray => (0 : EReal)) univ = (fun _ => 0) :=
      funext fun x => restrictTo_of_mem (mem_univ x)
    rw [h]
    exact zero_flow
  P_mem := fun _ _ _ => mem_univ _
  tail_nonneg := fun _ _ => le_rfl
  tail_tendsto := fun _ => tendsto_const_nhds
  trunc_dist := fun _ _ _ => by simp
  trunc_energy := fun _ _ _ _ => by simp
  tight := by
    intro R₀ _ x _ T _
    exact ⟨rayHK.mass x, 0, max R₀ 1, le_rfl, le_max_left _ _, le_max_right _ _,
      fun _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => by simp⟩

noncomputable def sphereExhaustion : SHKExhaustion raySphere (fun _ => 0) 0 0 0 where
  XR := fun _ => univ
  flowS := fun _ _ x => x
  trunc := fun _ x => x
  cutM := fun _ x => raySphere.toM x
  tail := fun _ _ => 0
  Rmin := 1
  slopes := le_rfl
  energy_ge := fun _ => by simp
  energy_le := fun _ => by simp
  mono := fun _ _ _ => Subset.rfl
  closed := fun _ => isClosed_univ
  flow := fun _ _ => by
    have h : restrictTo (fun _ : Unit => (0 : EReal)) univ = (fun _ => 0) :=
      funext fun x => restrictTo_of_mem (mem_univ x)
    rw [h]
    exact zero_flow
  trunc_mem := fun _ _ _ => mem_univ _
  tail_nonneg := fun _ _ => le_rfl
  tail_le_one := fun _ _ => zero_le_one
  tail_tendsto := fun _ => tendsto_const_nhds
  cut_mass := fun _ x => by simpa using raySphere.mass_toM x
  cut_dist := fun _ _ _ => by simp
  trunc_eq := by
    intro R _ x _
    rw [HKSpace.normalise, raySphere.mass_toM]
    simp [rayHK.scale_one]
  trunc_energy := fun _ _ _ _ => by simp
  tight := by
    intro R₀ _ x _ T _
    exact ⟨0, max R₀ 1, le_rfl, le_max_left _ _, le_max_right _ _,
      fun _ _ _ _ _ _ => by simp⟩

#print axioms rayHK
#print axioms raySphere
#print axioms rayCone
#print axioms zero_internal
#print axioms zero_power
#print axioms unitMeasure
#print axioms rayExhaustion
#print axioms sphereExhaustion

end InterfaceModels
