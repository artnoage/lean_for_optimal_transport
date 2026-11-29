/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.ConeTangentChord
import EVIPaper.Found.G.ComparisonAngles
import EVIPaper.Found.G.SingleActiveAngles
import EVIPaper.Inst.Sec5.HKAngles
import EVIPaper.Found.G.GramAngleScalar
import Mathlib.Tactic

/-! codex. Angle and tangent regressions at equality, at the cone apex, and at
the angular cutoff, with independent changes of the two time variables. -/

namespace AngleBoundaryChecks

open EVIPaper EVIPaper.PhysicalCone EVIPaper.Sec2 EVIPaper.Sec5 Filter Real Set Topology

/-- Two antipodal comparisons and one coincident direction attain 2π. -/
theorem antipodal_gram_triple :
    π + π + 0 ≤ 2*π ∧ π + π + 0 = 2*π := by
  refine ⟨GramAngleScalar.sum_le_two_pi_of_positive_gram ⟨pi_pos.le, le_rfl⟩
    ⟨pi_pos.le, le_rfl⟩ ⟨le_rfl, pi_pos.le⟩ ?_, by ring⟩
  intro a b c _ _ _
  rw [cos_pi, cos_zero]
  nlinarith only [sq_nonneg (a-b+c)]

private noncomputable def born (t : ℝ) : PhysicalCone ℝ := scale t (unitLift 0)
private noncomputable def dies (t : ℝ) : PhysicalCone ℝ := scale (1-t) (unitLift 0)

private theorem born_geo : IsGeodesic born := by
  constructor
  intro s hs t ht
  simpa [born, dist_scale_same_point hs.1 ht.1] using abs_sub_comm s t

private theorem dies_geo : IsGeodesic dies := by
  constructor
  intro s hs t ht
  simp [dies, dist_scale_same_point (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2),
    show 1-s-(1-t)=t-s by ring]

/-- On a creation label one path grows from the apex and another stays there.
Their mixed product vanishes; the moving diagonal has value one. -/
theorem creation_and_stationary :
    let Z : Fin 2 → ℝ → PhysicalCone ℝ := fun i ↦ if i=0 then born else fun _ ↦ apex
    Tendsto (fun t : ℝ × ℝ ↦ Theta (Z 0) (Z 1) t.1 t.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (upProd (Z 0) (Z 1))) ∧ upProd (Z 0) (Z 1) = 0 ∧ upProd (Z 0) (Z 0) = 1 := by
  intro Z
  have hg (i : Fin 2) : IsGeodesic (Z i) := by
    by_cases e : i = 0 <;> simp [Z, e, born_geo, isGeodesic_const]
  have h₀ (i : Fin 2) : Z i 0 = apex := by by_cases e : i = 0 <;> simp [Z, e, born]
  have hstop (i : Fin 2) (hi : i ≠ 0) : dist (Z i 0) (Z i 1) = 0 := by simp [Z, hi]
  have hlimit := single_active_angle_products Z hg (fun i j ↦ (h₀ i).trans (h₀ j).symm)
    0 hstop 0 1
  have heq := Theta_eventuallyEq_zero_of_zero_speed (hg 0) (hg 1) ((h₀ 0).trans (h₀ 1).symm)
    (.inr (hstop 1 (by decide)))
  refine ⟨hlimit.1, ?_, ?_⟩
  · unfold upProd
    rw [liminf_congr heq, liminf_const]
  · rw [upProd_self_eq_sq (hg 0)]
    simp [Z, born]

/-- Both the empty family at positive radius and every finite family at the
zero HK measure satisfy the indexed Gram condition. -/
theorem empty_family_and_zero_measure :
    GramLAC 0 (unitLift (0 : ℝ)) ∧
      (∀ m : ℕ, GramLAC m (⟨0⟩ : HKMeasure ℝ)) ∧ LAC (⟨0⟩ : HKMeasure ℝ) :=
  ⟨gramLAC_of_radius_pos _ (by simp) 0, fun m ↦ gramLAC_at_zero_measure m, lac_at_zero_measure⟩

/-- The geodesic from the unit atom to the apex has speed one and self-product one. -/
theorem terminal_apex :
    dies 0 = unitLift (0 : ℝ) ∧ dies 1 = apex ∧ IsGeodesic dies ∧
    Tendsto (fun p : ℝ × ℝ ↦ Theta dies dies p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 1) := by
  refine ⟨by simp [dies], by simp [dies], dies_geo, ?_⟩
  have h := tendsto_Theta_upProd_of_radius_pos dies_geo dies_geo rfl (by simp [dies])
  rw [upProd_self_eq_sq dies_geo] at h
  simpa [dies] using h

private theorem distance_opposite_rays {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (scale a (unitLift (0 : ℝ))) (scale b (unitLift π)) = a + b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [radius_scale hb]
  rcases hb.eq_or_lt with rfl | hb
  · simp [radius_scale ha.le]
  rw [unitLift, unitLift, scale_positive ha, scale_positive hb, dist_positive_of_pi_le]
  · simp
  · simp [Real.dist_eq, abs_of_pos pi_pos]

/-- Signed radial coordinate on the two rays based at zero and π. -/
private noncomputable def oppositeRays (a : ℝ) : PhysicalCone ℝ :=
  if a ≤ 0 then scale (-a) (unitLift 0) else scale a (unitLift π)

private theorem oppositeRays_dist (a b : ℝ) : dist (oppositeRays a) (oppositeRays b) = |a-b| := by
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · simp [oppositeRays, ha, hb, dist_scale_same_point (neg_nonneg.mpr ha) (neg_nonneg.mpr hb),
      show -a - -b = -(a-b) by ring]
    exact abs_sub_comm b a
  · rw [oppositeRays, ite_eq_left ha, oppositeRays, ite_eq_right hb,
      distance_opposite_rays (neg_nonneg.mpr ha) (le_of_not_ge hb), abs_of_nonpos (by linarith)]
    ring
  · rw [dist_comm, oppositeRays, ite_eq_left hb, oppositeRays, ite_eq_right ha,
      distance_opposite_rays (neg_nonneg.mpr hb) (le_of_not_ge ha), abs_of_nonneg (by linarith)]
    ring
  · simp [oppositeRays, ha, hb, dist_scale_same_point (le_of_not_ge ha) (le_of_not_ge hb)]

/-- The explicit length-two geodesic from [0,1] to [π,1] passes through the
apex at half-time. Its joint self-product tends to four. -/
theorem terminal_angle_pi :
    let γ := fun t : ℝ ↦ oppositeRays (2*t-1)
    γ 0 = unitLift (0 : ℝ) ∧ γ (1/2) = apex ∧ γ 1 = unitLift π ∧ IsGeodesic γ ∧
    Tendsto (fun p : ℝ × ℝ ↦ Theta γ γ p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 4) := by
  intro γ
  have hspeed : dist (γ 0) (γ 1) = 2 := by
    dsimp only [γ]
    rw [oppositeRays_dist]
    norm_num
  have hg : IsGeodesic γ := by
    constructor
    intro s _ t _
    rw [hspeed]
    change dist (oppositeRays (2*s-1)) (oppositeRays (2*t-1)) = _
    rw [oppositeRays_dist, show 2*s-1-(2*t-1) = 2*(s-t) by ring, abs_mul, abs_sub_comm s t]
    norm_num [mul_comm]
  have h₀ : γ 0 = unitLift (0 : ℝ) := by norm_num [γ, oppositeRays]
  refine ⟨h₀, by norm_num [γ, oppositeRays], by norm_num [γ, oppositeRays], hg, ?_⟩
  have h := tendsto_Theta_upProd_of_radius_pos hg hg rfl (by simp [h₀])
  rw [upProd_self_eq_sq hg, hspeed] at h
  norm_num at h
  exact h

/-- Independent rescaling of two unequal times preserves the full product filter
and the comparison-cosine lower limit. -/
theorem independent_rescaling {X : Type*} [PseudoMetricSpace X] (γ η : ℝ → X) :
    map (fun z : ℝ × ℝ ↦ (2*z.1, (3/7)*z.2)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) = 𝓝[>] 0 ×ˢ 𝓝[>] 0 ∧
    liminf (comparisonCosine (fun s ↦ γ (2*s)) (fun t ↦ η ((3/7)*t)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) = liminf (comparisonCosine γ η) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
  ⟨map_positive_times (by norm_num) (by norm_num), liminf_comparisonCosine_reparam γ η
    (by norm_num) (by norm_num)⟩

/-- Along (s,s²) the relative time tends to zero, with the same tangent product. -/
theorem quadratic_approach :
    Tendsto (fun s : ℝ ↦ Theta dies dies s (s^2)) (𝓝[>] 0) (𝓝 1) := by
  have hpow : Tendsto (fun s : ℝ ↦ s^2) (𝓝[>] 0) (𝓝[>] 0) := by
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 (0 : ℝ)) := nhdsWithin_le_nhds
    have hreal : Tendsto (fun s : ℝ ↦ s^2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hid.pow 2
    have hh : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_iff.mpr ⟨hreal, hh.mono (fun s hs ↦ pow_pos hs 2)⟩
  have hi : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hj : Tendsto (fun s : ℝ ↦ (s,s^2)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) := hi.prodMk hpow
  exact (terminal_apex.2.2.2.comp hj :
    Tendsto ((fun p : ℝ × ℝ ↦ Theta dies dies p.1 p.2) ∘ fun s : ℝ ↦ (s, s^2))
      (𝓝[>] 0) (𝓝 1))

#print axioms antipodal_gram_triple
#print axioms creation_and_stationary
#print axioms empty_family_and_zero_measure
#print axioms terminal_apex
#print axioms terminal_angle_pi
#print axioms independent_rescaling
#print axioms quadratic_approach

end AngleBoundaryChecks
