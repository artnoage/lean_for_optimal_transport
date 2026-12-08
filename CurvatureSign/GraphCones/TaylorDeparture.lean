module

public import CurvatureSign.GraphCones.TaylorTerminal

/-!
# Straight departure through the terminal ray on the Taylor cone

The incoming point is in the physical added sector 23. The outgoing point
and the observer are in the two different original arcs. All three are
measured in the common tangential and inward coordinates at vertex 2.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone TetrahedralCycle MetricFlows

variable (E : TaylorPotential)

noncomputable abbrev speed := sqrt (1+E.n^2)
noncomputable abbrev departureAnchor (d τ : ℝ) := E.highPoint (⟨d-τ,τ*E.n⟩ : ℂ)
noncomputable abbrev departureForward (d τ : ℝ) := E.cycleChart true (E.book.terminalVector (d+τ) (τ*E.n))

theorem speed_pos : 0 < E.speed := sqrt_pos.2 (by linarith only [sq_nonneg E.n])
theorem speed_sq : E.speed^2 = 1+E.n^2 := sq_sqrt (by linarith only [sq_nonneg E.n])

theorem departure_anchor_added_interior {d τ : ℝ} (hτ : 0 < τ) (hsmall : τ*(1+E.n) < d) :
    ∃ s ∈ Ioo 0 E.l, ∃ r > 0, E.departureAnchor d τ = rayPoint (E.G.site e23 s) r := by
  let z : ℂ := ⟨d-τ,τ*E.n⟩
  have hv : 0 < z.im := mul_pos hτ (E.slope_pos 2)
  have hback : z.im < z.re := by change τ*E.n < d-τ; linarith only [hsmall]
  have hz := quarter_arg hv.le hback
  have hs : 0 < z.arg := hz.1.lt_of_ne (by
    intro he
    have h := Complex.norm_mul_sin_arg z
    rw [← he,sin_zero,mul_zero] at h
    exact hv.ne' h.symm)
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr (fun he ↦ hv.ne' (congrArg Complex.im he))
  exact ⟨z.arg,⟨hs,by linarith only [hz.2,E.obtuse,pi_pos]⟩,‖z‖,hr,rfl⟩

theorem quarter_mem {z : ℂ} (ha : z.arg ∈ Icc 0 (π/4)) : z ∈ closedSector E.l := by
  have h := polar_mem_closedSector E.lt_pi.le (norm_nonneg z)
    (show z.arg ∈ Icc 0 E.l from ⟨ha.1,by linarith only [ha.2,E.obtuse,pi_pos]⟩)
  rwa [← eq_polar_arg_norm z] at h

theorem high_energy {z : ℂ} (hz : z ∈ closedSector E.l) : E.energy (E.highPoint z) = -z.re+E.n*z.im := by
  rw [highPoint,E.energy_chart_added e23 (by decide) hz]
  change E.g 2*z.re+_ = _
  rw [E.g_pole,neg_one_mul]

theorem high_sq {z v : ℂ} (hz : z ∈ closedSector E.l) (hv : v ∈ closedSector E.l) :
    dist (E.highPoint z) (E.highPoint v)^2 = (z.re-v.re)^2 + (z.im-v.im)^2 := by
  rw [highPoint,highPoint,(E.G.linkEdge e23).dist_chart E.lt_pi.le hz hv,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,pow_two]

theorem intoTheta_foot {d : ℝ} (hd : 0 ≤ d) : E.intoTheta (E.foot d) = E.book.foot d := by
  unfold intoTheta foot
  rw [coneLift_ray _ _ hd,coneLift_ray _ _ hd,show E.pole = embedding E.pos (↑(E.l/2+E.book.β) : AddCircle (3*E.l)) from
    (triangle_coordinates E.pos).2.symm,phase_embedding,E.book.lowEmbedding_terminal]
  rfl

theorem foot_on_cycle {d : ℝ} (hd : 0 ≤ d) : E.onCycle (E.foot d) := E.ray_onCycle
  (E.old_vertex_mem (i := 2) (by decide)) hd

private theorem plus_angle {s : ℝ} (hs : s ∈ Icc 0 E.book.β) :
    dist E.pole (embedding E.pos (↑(E.l/2+s) : AddCircle (3*E.l))) = E.book.β-s := by
  let L := E.book.lowEmbedding (cycle_period E.obtuse E.short) (E.l/2)
  rw [show E.pole = embedding E.pos (↑(E.l/2+E.book.β) : AddCircle (3*E.l)) from (triangle_coordinates E.pos).2.symm,
    (embedding_isometry E.pos).dist_eq,← (E.book.lowEmbedding_isometry (cycle_period E.obtuse E.short) (E.l/2)).dist_eq,
    E.book.lowEmbedding_terminal,E.book.lowEmbedding_plus _ _ hs,dist_comm]
  exact (E.book.graph.dist_to_vertex _ true).trans (E.book.graph.toVertex_site_right _ hs)

theorem high_forward_sq {z v : ℂ} (hz : z.arg ∈ Icc 0 (π/4)) (hv : v ∈ closedSector E.book.β)
    (hhalf : E.book.β/2 ≤ v.arg) :
    dist (E.highPoint z) (E.cycleChart true v)^2 =
      (z.re-component E.book.β v)^2 + (z.im+E.book.inward v)^2 := by
  let u := embedding E.pos (↑(E.l/2+v.arg) : AddCircle (3*E.l))
  have hh : dist E.pole u = E.book.β-v.arg := E.plus_angle (arg_mem_of_mem_closedSector E.book.positive hv)
  have hu : dist E.pole u ≤ π/2 := by linarith only [hh,hhalf,E.book.short]
  have he : E.cycleChart true v = rayPoint u ‖v‖ := coneLift_ray _ _ (norm_nonneg _)
  rw [he,E.high_old_sq (show u ∈ range (embedding E.pos) from ⟨_,rfl⟩) hu hz (norm_nonneg _),
    hh,(E.book.polar_components v).1,(E.book.polar_components v).2]

theorem departure_lengths {d τ : ℝ} (hτ : 0 < τ) (hsmall : τ*(1+E.n) < d) :
    dist (E.foot d) (E.departureAnchor d τ) = τ*E.speed ∧
    dist (E.foot d) (E.departureForward d τ) = τ*E.speed ∧
    dist (E.departureAnchor d τ) (E.departureForward d τ) = 2*(τ*E.speed) := by
  let n := E.n
  have hv : 0 ≤ τ*n := mul_nonneg hτ.le (E.slope_pos 2).le
  have hback : τ*n < d-τ := by dsimp only [n]; linarith only [hsmall]
  have hfor : τ*n < d+τ := by linarith only [hback,hτ]
  have hd : 0 ≤ d := by linarith only [hback,hv,hτ]
  let z : ℂ := ⟨d-τ,τ*n⟩
  let v := E.book.terminalVector (d+τ) (τ*n)
  have hz : z.arg ∈ Icc 0 (π/4) := quarter_arg hv hback
  have hmem : v ∈ closedSector E.book.β := E.book.terminal_mem (hv.trans hfor.le) hv
  have ht := E.book.terminal_components (d+τ) (τ*n)
  have hk := mul_nonneg hτ.le E.speed_pos.le
  refine ⟨(sq_eq_sq₀ dist_nonneg hk).mp ?_,(sq_eq_sq₀ dist_nonneg hk).mp ?_,
    (sq_eq_sq₀ dist_nonneg (by linarith only [hk] : 0 ≤ 2*(τ*E.speed))).mp ?_⟩
  · rw [dist_comm]
    have h := E.high_old_sq (E.old_vertex_mem (i := 2) (by decide)) (by rw [dist_self]; linarith only [pi_pos]) hz hd
    change dist (E.highPoint z) (rayPoint E.pole d)^2 = _
    rw [h,dist_self,cos_zero,sin_zero,mul_one,mul_zero,add_zero,mul_pow τ E.speed,E.speed_sq]
    change (d-τ-d)^2+(τ*n)^2=τ^2*(1+n^2)
    ring
  · rw [E.dist_onCycle (E.foot_on_cycle hd) (E.cycleChart_mem _ _),E.intoTheta_foot hd,E.intoTheta_chart true hmem]
    rw [E.book.foot_dist_sq_page _ hd hmem,ht.1,ht.2,mul_pow τ E.speed,E.speed_sq]
    ring
  · change dist (E.highPoint z) (E.cycleChart true v)^2 = _
    rw [E.high_forward_sq hz hmem (E.book.terminal_half hv hfor).le,ht.1,ht.2,mul_pow,mul_pow,E.speed_sq]
    change (d-τ-(d+τ))^2+(τ*n+τ*n)^2=2^2*(τ^2*(1+n^2))
    ring

theorem departure_increment_exact {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hsmall : τ*(1+E.n) < σ*E.book.tangentFactor) :
    let d := σ*E.book.tangentFactor
    let v := σ*E.book.normalFactor
    let w := E.arrivalPoint false σ
    Fsq w (E.foot d) = v^2/2 ∧ E.energy w = E.energy (E.foot d) ∧
      observedIncrement (E.foot d) (E.departureForward d τ) w = τ*E.n*v+τ^2*(1+E.n^2)/2 := by
  let d := σ*E.book.tangentFactor
  let n := E.n
  let v := σ*E.book.normalFactor
  let w := E.arrivalPoint false σ
  let z := E.book.terminalVector (d+τ) (τ*n)
  have hd : 0 ≤ d := (mul_pos hσ E.book.factors_pos.1).le
  have hv : 0 ≤ τ*n := mul_nonneg hτ.le (E.slope_pos 2).le
  have hf : τ*n < d+τ := by change τ*(1+n)<d at hsmall; linarith only [hsmall,hτ]
  have hz : z ∈ closedSector E.book.β := E.book.terminal_mem (hv.trans hf.le) hv
  have hw : E.onCycle w := E.cycleChart_mem _ _
  have hF : Fsq w (E.foot d) = v^2/2 := by
    change 1/2*dist (E.foot d) w^2 = _
    rw [E.dist_onCycle (E.foot_on_cycle hd) hw,E.intoTheta_foot hd,E.intoTheta_arrival false hσ.le,
      ThetaBook.arrivalPoint,E.book.foot_dist_sq_page _ hd (E.book.arrival_mem hσ.le),
      (E.book.arrival_components σ).1,(E.book.arrival_components σ).2]
    dsimp only [d,v]
    ring
  refine ⟨hF,?_,?_⟩
  · change E.energy w = E.energy (E.foot d)
    rw [show E.energy w = E.book.energy (E.intoTheta w) from E.energy_of_onCycle hw,
      E.intoTheta_arrival false hσ.le,E.book.arrival_energy (by change (1:ℕ)<2; decide) hσ,E.foot_energy hd]
  · change Fsq w (E.cycleChart true z)-Fsq w (E.foot d) = _
    rw [hF,Fsq,E.dist_onCycle (E.cycleChart_mem _ _) hw,E.intoTheta_chart true hz,E.intoTheta_arrival false hσ.le,
      ThetaBook.arrivalPoint]
    change 1/2*dist ((E.book.edge E.book.firstPage).chart z) ((E.book.edge E.book.observerPage).chart _)^2-v^2/2 = _
    rw [E.book.dist_sq_across_terminal (i := E.book.firstPage) (j := E.book.observerPage)
      (fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)) hz (E.book.arrival_mem hσ.le)
        (by linarith only [E.book.terminal_half hv hf,(E.book.arrival_angle hσ).2]),
      (E.book.terminal_components _ _).1,(E.book.terminal_components _ _).2,
      (E.book.arrival_components σ).1,(E.book.arrival_components σ).2]
    dsimp only [v,d,n]
    ring

end CurvatureSign.GraphCone.TaylorPotential
