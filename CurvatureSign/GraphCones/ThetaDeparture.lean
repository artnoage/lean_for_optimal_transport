module

public import CurvatureSign.GraphCones.ThetaArrivalTest

/-!
# The theta departure node at the foot of the arrival observer

The incoming anchor is on a third page. The outgoing test point and the
observer are on two different low pages. Tangential and inward coordinates
give the two arm lengths and the increment of the observed squared distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ThetaBook

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

variable (T : ThetaBook)

noncomputable def departureSlope : ℝ := (T.C+cos T.β)/sin T.β
noncomputable def departureSpeed : ℝ := sqrt (1+T.departureSlope^2)
noncomputable def terminalPoint (i : Fin T.m) (u v : ℝ) : T.Cone := (T.edge i).chart (T.terminalVector u v)
noncomputable def foot (d : ℝ) : T.Cone := rayPoint (.vertex true : T.graph.Point) d
noncomputable def departureAnchor (d τ : ℝ) : T.Cone := T.terminalPoint T.thirdPage (d-τ) (τ*T.departureSlope)
noncomputable def departureForward (d τ : ℝ) : T.Cone := T.terminalPoint T.firstPage (d+τ) (τ*T.departureSlope)

theorem departureSlope_pos : 0 < T.departureSlope := div_pos T.boundary_gap T.sin_pos
theorem departureSpeed_pos : 0 < T.departureSpeed := sqrt_pos.2 (by linarith only [sq_nonneg T.departureSlope])
theorem departureSpeed_sq : T.departureSpeed^2 = 1+T.departureSlope^2 :=
  sq_sqrt (by linarith only [sq_nonneg T.departureSlope])

theorem foot_on_page (i : Fin T.m) {d : ℝ} (hd : 0 ≤ d) : T.terminalPoint i d 0 = T.foot d := by
  have he : T.terminalVector d 0 = polar T.β d := by
    apply Complex.ext <;> simp [terminalVector,mul_comm]
  rw [terminalPoint,he,(T.edge i).chart_polar hd ⟨T.positive.le,T.short.le⟩]
  exact congrArg (fun u ↦ rayPoint u d) (T.graph.site_end i)

theorem foot_energy {d : ℝ} (hd : 0 ≤ d) : T.energy (T.foot d) = -d := by
  rw [foot,energy,homogeneousExtension_ray _ _ hd]
  change d * (-1) = -d
  ring

theorem high_page_energy (z : ℂ) : T.planarEnergy T.thirdPage z =
    -component T.β z + T.departureSlope * T.inward z := by
  have h₁ : T.departureSlope * sin T.β = T.C+cos T.β := div_mul_cancel₀ _ T.sin_pos.ne'
  have h₂ : T.departureSlope * cos T.β = -(sin T.β + T.normalSlope) := by
    apply mul_right_cancel₀ T.sin_pos.ne'
    linear_combination cos T.β * h₁ + T.C_cos + T.slope_sin + sin_sq_add_cos_sq T.β
  rw [planarEnergy,ite_eq_right (by change ¬2 < 2; decide)]
  unfold component inward
  linear_combination -z.re*h₁ + z.im*h₂

theorem foot_dist_sq_page (i : Fin T.m) {d : ℝ} (hd : 0 ≤ d) {z : ℂ} (hz : z ∈ closedSector T.β) :
    dist (T.foot d) ((T.edge i).chart z)^2 = (d-component T.β z)^2 + T.inward z^2 := by
  rw [← T.foot_on_page i hd,terminalPoint,T.dist_sq_same i (T.terminal_mem hd le_rfl) hz,
    (T.terminal_components d 0).1,(T.terminal_components d 0).2,zero_sub,neg_sq]

theorem arrivalPoint_terminal (i : Fin T.m) (s : ℝ) :
    T.arrivalPoint i s = T.terminalPoint i (s*T.tangentFactor) (s*T.normalFactor) := by
  apply congrArg (T.edge i).chart
  rw [← (T.arrival_components s).1,← (T.arrival_components s).2,T.terminal_reconstruct]

private theorem offset_length {d τ : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (i : Fin T.m)
    {u : ℝ} (hu : 0 ≤ u) (hoff : (d-u)^2 = τ^2) :
    dist (T.foot d) (T.terminalPoint i u (τ*T.departureSlope)) = τ*T.departureSpeed := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hτ.le T.departureSpeed_pos.le)).mp
  rw [terminalPoint,T.foot_dist_sq_page i hd (T.terminal_mem hu (mul_nonneg hτ.le T.departureSlope_pos.le)),
    (T.terminal_components _ _).1,(T.terminal_components _ _).2,hoff,mul_pow,mul_pow,T.departureSpeed_sq]
  ring

theorem departure_lengths {d τ : ℝ} (hτ : 0 < τ) (hsmall : τ*(1+T.departureSlope) < d) :
    dist (T.foot d) (T.departureAnchor d τ) = τ*T.departureSpeed ∧
    dist (T.foot d) (T.departureForward d τ) = τ*T.departureSpeed ∧
    dist (T.departureAnchor d τ) (T.departureForward d τ) = 2*(τ*T.departureSpeed) := by
  let n := T.departureSlope
  have hn : 0 ≤ τ*n := mul_nonneg hτ.le T.departureSlope_pos.le
  have hback : τ*n < d-τ := by dsimp [n]; linarith only [hsmall]
  have hforward : τ*n < d+τ := by linarith only [hback,hτ]
  have hd : 0 ≤ d := by linarith only [hn,hback,hτ]
  refine ⟨T.offset_length hd hτ T.thirdPage (hn.trans hback.le) (by ring),
    T.offset_length hd hτ T.firstPage (hn.trans hforward.le) (by ring),?_⟩
  have h₁ := T.terminal_half hn hback
  have h₂ := T.terminal_half hn hforward
  have hij : T.thirdPage ≠ T.firstPage := fun he ↦ (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val he)
  have he := T.dist_sq_across_terminal hij (T.terminal_mem (hn.trans hback.le) hn)
    (T.terminal_mem (hn.trans hforward.le) hn) (by linarith only [h₁,h₂])
  apply (sq_eq_sq₀ dist_nonneg (by have := T.departureSpeed_pos; positivity : 0 ≤ 2*(τ*T.departureSpeed))).mp
  change dist ((T.edge T.thirdPage).chart _) ((T.edge T.firstPage).chart _)^2 = _
  rw [he,(T.terminal_components _ _).1,(T.terminal_components _ _).1,
    (T.terminal_components _ _).2,(T.terminal_components _ _).2,mul_pow,mul_pow,T.departureSpeed_sq]
  dsimp only [n]
  ring

/-- The observer is exactly the same point as for pure arrival. Its perpendicular
distance to the terminal ray is σ times the normal factor. -/
theorem departure_increment_exact {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hsmall : τ*(1+T.departureSlope) < σ*T.tangentFactor) :
    let d := σ*T.tangentFactor
    let v := σ*T.normalFactor
    let w := T.arrivalPoint T.observerPage σ
    Fsq w (T.foot d) = v^2/2 ∧ T.energy w = T.energy (T.foot d) ∧
      observedIncrement (T.foot d) (T.departureForward d τ) w =
        τ*T.departureSlope*v + τ^2*(1+T.departureSlope^2)/2 := by
  let d := σ*T.tangentFactor
  let v := σ*T.normalFactor
  let n := T.departureSlope
  let w := T.arrivalPoint T.observerPage σ
  have hd : 0 < d := mul_pos hσ T.factors_pos.1
  have hn : 0 ≤ τ*n := mul_nonneg hτ.le T.departureSlope_pos.le
  have hf : τ*n < d+τ := by change τ*(1+n)<d at hsmall; linarith only [hsmall,hτ]
  have hw : Fsq w (T.foot d) = v^2/2 := by
    change 1/2*dist (T.foot d) ((T.edge T.observerPage).chart (T.arrivalVector σ))^2 = _
    rw [T.foot_dist_sq_page _ hd.le (T.arrival_mem hσ.le),(T.arrival_components σ).1,(T.arrival_components σ).2]
    dsimp only [d,v]
    ring
  refine ⟨hw,(T.arrival_energy (i := T.observerPage) (by change 1 < 2; decide) hσ).trans (T.foot_energy hd.le).symm,?_⟩
  have hij : T.firstPage ≠ T.observerPage := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
  have h₁ := T.terminal_half hn hf
  have h₂ := (T.arrival_angle hσ).2
  have hz := T.dist_sq_across_terminal hij (T.terminal_mem (hn.trans hf.le) hn) (T.arrival_mem hσ.le)
    (by linarith only [h₁,h₂])
  change Fsq w (T.departureForward d τ) - Fsq w (T.foot d) = _
  rw [hw]
  change 1/2*dist ((T.edge T.firstPage).chart (T.terminalVector (d+τ) (τ*n)))
    ((T.edge T.observerPage).chart (T.arrivalVector σ))^2 - v^2/2 = _
  rw [hz,(T.terminal_components _ _).1,(T.terminal_components _ _).2,
    (T.arrival_components σ).1,(T.arrival_components σ).2]
  dsimp only [d,n,v]
  ring

end CurvatureSign.GraphCone.ThetaBook
