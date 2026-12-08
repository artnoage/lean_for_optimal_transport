module

public import CurvatureSign.Rates.GirthGoodRun
public import CurvatureSign.Rates.GirthRadialBlock
public import CurvatureSign.Rates.GirthJump

/-!
# Bad cells in the graph-cone first-order estimate

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows EVIPaper.PhysicalCone
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ] {φ : PhysicalCone Γ → EReal} {ell h M : ℝ}
  {U : ℕ → PhysicalCone Γ} {u : ℝ → PhysicalCone Γ}

/-- Confinement at a bad time transfers the energy lower bound to the
two preceding grid-time endpoints by monotonicity of both energies. -/
theorem ArclengthGraph.bad_cell_witness (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    (P : ExactFlowComparison φ ell h U u) {j : ℕ} (hbad : ¬ GoodCell φ ell h U u j) :
    ∃ t ∈ Ioo ((j : ℝ)*h) (((j+1 : ℕ) : ℝ)*h), apex ∈ dom φ ∧
      max (radius (U j)) (radius (u t)) ≤ 2*(dist (U j) (U (j+1)) + dist (U (j+1)) (u t)) ∧
      (φ apex).toReal ≤ max (φ (U j)).toReal (φ (u ((j : ℝ)*h))).toReal +
        2*ell*(dist (U j) (U (j+1)) + dist (U (j+1)) (u t))^2 := by
  classical
  unfold GoodCell at hbad
  push Not at hbad
  obtain ⟨t, ht, hfail⟩ := hbad
  have hh := P.step_pos
  have ht0 : 0 ≤ (j : ℝ)*h := by positivity
  have hw := P.mem_flow (ht0.trans ht.1.le)
  obtain ⟨γ,hγ,hadm⟩ := P.convex _ (P.mem_node (j+1)) _ hw
  obtain ⟨_, _, _, _, _, _, _, _, _, hr, hE⟩ := G.confinement_of_positive_defect hg P.neverBot
    P.lsc P.convex P.ell_nonneg (by ring_nf; exact le_rfl) (P.mem_node j) (P.mem_node (j+1))
    hw hγ hadm (hfail γ hγ hadm)
  have ho : (apex : PhysicalCone Γ) ∈ dom φ := hE.trans_lt (EReal.coe_lt_top _)
  rw [← coe_toReal_of_mem_dom P.neverBot ho, EReal.coe_le_coe_iff] at hE
  have he := (P.scheme.step j).energy_le hh
  rw [← coe_toReal_of_mem_dom P.neverBot (P.mem_node (j+1)),
    ← coe_toReal_of_mem_dom P.neverBot (P.mem_node j), EReal.coe_le_coe_iff] at he
  rw [max_eq_left he] at hE
  refine ⟨t, ht, ho, (max_le_max (le_max_left _ _) le_rfl).trans hr, ?_⟩
  have huE := P.flow_energy_antitone ht0 (ht0.trans ht.1.le) ht.1.le
  exact hE.trans (add_le_add (max_le_max le_rfl huE) le_rfl)

private theorem next_cell_distances (P : ExactFlowComparison φ ell h U u) {N j : ℕ}
    (H : GridSpeedBounds φ h M U u N) (hj : j < N) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ)*h) (((j+1 : ℕ) : ℝ)*h)) :
    dist (U (j+1)) (u t) ≤ gridFlowError h U u j + 2*M*h ∧
    gridFlowError h U u (j+1) ≤ dist (U (j+1)) (u t) + M*h := by
  obtain ⟨h0,h1⟩ := H.cell_displacements P.step_pos hj ht
  have hgrid := H.step j hj
  have htri := dist_triangle (u t) (u ((j : ℝ)*h)) (U j)
  have htri' := dist_triangle (u t) (U j) (U (j+1))
  have hend := dist_triangle (U (j+1)) (u t) (u (((j+1 : ℕ) : ℝ)*h))
  unfold gridFlowError
  rw [dist_comm (U (j+1)) (u t)]
  rw [dist_comm (U (j+1)) (u t), dist_comm (U (j+1)) (u (((j+1 : ℕ) : ℝ)*h))] at hend
  constructor <;> linarith only [h0,h1,hgrid,htri,htri',hend]

private theorem next_node_error (P : ExactFlowComparison φ ell h U u) {N j : ℕ}
    (H : GridSpeedBounds φ h M U u N) (hj : j < N) :
    gridFlowError h U u (j+1) ≤ gridFlowError h U u j + 2*M*h := by
  have hh := P.step_pos
  have hab : (j : ℝ)*h ≤ ((j+1 : ℕ) : ℝ)*h := by rw [Nat.cast_succ]; linarith
  have Ht := (next_cell_distances P H hj (right_mem_Icc.mpr hab)).1
  simpa only [gridFlowError, dist_comm (U (j+1))] using Ht

private theorem node_error_le_radii (j : ℕ) :
    gridFlowError h U u j ≤ radius (U j) + radius (u ((j : ℝ)*h)) := by
  simpa only [gridFlowError, dist_apex_right, dist_apex_left, add_comm] using
    dist_triangle (u ((j : ℝ)*h)) apex (U j)

/-- Initial radii at the entrance to a bad cell are controlled by the
error at that node and seven step-speed allowances. -/
theorem ArclengthGraph.bad_entry_radii (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    (P : ExactFlowComparison φ ell h U u) {N j : ℕ} (H : GridSpeedBounds φ h M U u N) (hj : j < N)
    (hbad : ¬ GoodCell φ ell h U u j) :
    max (radius (U j)) (radius (u ((j : ℝ)*h))) ≤ 2*gridFlowError h U u j + 7*M*h := by
  obtain ⟨t, ht, _, hr, _⟩ := G.bad_cell_witness hg P hbad
  have he := (next_cell_distances P H hj (Ioo_subset_Icc_self ht)).1
  have hs := H.step j hj
  have hf := (H.cell_displacements P.step_pos hj (Ioo_subset_Icc_self ht)).1
  have htR := dist_triangle apex (u t) (u ((j : ℝ)*h))
  simp only [dist_apex_left] at htR
  have hQ := mul_nonneg H.nonneg P.step_pos.le
  exact max_le (by linarith only [(le_max_left _ _).trans hr, hs, he, hQ])
    (by linarith only [(le_max_right _ _).trans hr, hs, he, hf, htR])

/-- Once a block has entered a bad cell with both radii at most r₀, every
later bad cell has a uniformly bounded terminal error. For ell = 0 the
bound is independent of the block duration. -/
theorem ArclengthGraph.bad_cell_end (G : ArclengthGraph Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    (P : ExactFlowComparison φ ell h U u) {N i j : ℕ} (H : GridSpeedBounds φ h M U u N)
    (hij : i ≤ j) (hj : j < N) {r₀ : ℝ} (hr : max (radius (U i)) (radius (u ((i : ℝ)*h))) ≤ r₀)
    (hbad : ¬ GoodCell φ ell h U u j) :
    (ell = 0 → gridFlowError h U u (j+1) ≤ max (24*r₀ + 2*M*h) (2*r₀ + 4*M*h)) ∧
    (ell*(((j : ℝ)-(i : ℝ))*h) ≤ 1/10000 → gridFlowError h U u (j+1) ≤ 48*r₀ + 6*M*h) := by
  have hh := P.step_pos
  have he := P.ell_nonneg
  have hQ := mul_nonneg H.nonneg hh.le
  obtain ⟨hxi,hui⟩ := max_le_iff.mp hr
  have hr0 := (radius_nonneg (U i)).trans hxi
  by_cases htwo : 2 ≤ j-i
  · obtain ⟨t, ht, ho, _, hE⟩ := G.bad_cell_witness hg P hbad
    let a := dist (U j) (U (j+1))
    let b := dist (U (j+1)) (u t)
    let δ := ((j : ℝ)-(i : ℝ))*h
    let ε := 2*ell*(a+b)^2
    let B := sqrt (r₀^2 + 2*δ*ε)
    have hδeq : δ = ((j-i : ℕ) : ℝ)*h := by rw [Nat.cast_sub hij]
    have hδ : 0 ≤ δ := by rw [hδeq]; positivity
    have hε : 0 ≤ ε := by dsimp [ε]; positivity
    have hB : 0 ≤ B := sqrt_nonneg _
    have hBsq : B^2 = r₀^2 + 2*δ*ε := Real.sq_sqrt (by positivity)
    have hsum (hsm : ell*δ ≤ 1/32) : radius (U j) + radius (u ((j : ℝ)*h)) ≤ 24*B := by
      have hind : i+(j-i) = j := by omega
      have hin : i+(j-i) ≤ N := by omega
      apply hind ▸ radial_block_at_nodes P.neverBot P.lsc P.convex P.flow P.starts ho he le_rfl
        hh (isMMSchemeUpTo_of_scheme P.scheme N) hin htwo hδeq hsm hxi hui hε hB hBsq
      change (φ apex).toReal - 2*ell*(a+b)^2 ≤ _
      linarith only [hE]
    obtain ⟨hob,hendobs⟩ := next_cell_distances P H hj (Ioo_subset_Icc_self ht)
    change b ≤ _ at hob
    change _ ≤ b + _ at hendobs
    have hend := next_node_error P H hj
    have hdist := node_error_le_radii (U := U) (u := u) (h := h) j
    have ha : a ≤ M*h := H.step j hj
    have ha0 : 0 ≤ a := dist_nonneg
    have hb0 : 0 ≤ b := dist_nonneg
    constructor
    · intro hz
      have hsm : ell*δ ≤ 1/32 := by rw [hz]; norm_num
      have hB0 : B = r₀ := by simp [B, ε, hz, Real.sqrt_sq hr0]
      apply le_trans _ (le_max_left _ _)
      linarith only [hend, hdist, hsum hsm, hB0]
    · intro hsm
      change ell*δ ≤ 1/10000 at hsm
      have hs := hsum (by linarith)
      have hroot : B ≤ r₀ + (a+b)/48 := by
        apply (sq_le_sq₀ hB (by positivity)).mp
        have hprod := mul_le_mul_of_nonneg_right hsm (sq_nonneg (a+b))
        dsimp only [ε] at hBsq
        nlinarith only [hBsq, hprod, mul_nonneg hr0 (add_nonneg ha0 hb0), sq_nonneg (a+b)]
      linarith only [hob, hendobs, hs, hroot, hdist, ha]
  · have hi : gridFlowError h U u i ≤ 2*r₀ :=
      (node_error_le_radii i).trans (by linarith only [hxi,hui])
    have hd : gridFlowError h U u (j+1) ≤ 2*r₀+4*M*h := by
      have hj' : j = i ∨ j = i+1 := by omega
      rcases hj' with rfl | rfl
      · linarith only [hi, next_node_error P H hj, hQ]
      · linarith only [hi, next_node_error P H (by omega : i < N), next_node_error P H hj]
    constructor
    · intro _
      exact hd.trans (le_max_right _ _)
    · intro _
      linarith only [hd, hr0, hQ]

end CurvatureSign.GraphCone
