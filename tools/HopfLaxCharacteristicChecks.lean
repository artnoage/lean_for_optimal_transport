/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxCharacteristicEarlier
import EVIPaper.Found.E.HopfLaxCharacteristicStatic
import EVIPaper.Found.E.HopfLaxCutoffGradient
import Mathlib.Tactic

/-! codex. Concrete characteristic regressions for the two cutoff sites of LMS23 Example 4.5. -/

namespace EVIPaper.HopfLaxCharacteristicChecks

open Real Set HopfLaxCutoff

/-- Using the positive elapsed time in the signed formula of the printed proof of
(4.49) sends the midpoint to the other site. Its actual minimizing set is the origin. -/
theorem elapsed_time_sign_in_printed_proof :
    let σ : ℝ := 1 / 2
    let x : ℝ := π / 4
    let b := (forwardHopfLax σ initial x).toReal
    let p := hopfLaxContactGradient σ initial x
    x ∈ hopfLaxContactSet σ initial terminal ∧ b = 0 ∧ p = 2 ∧
    forwardHopfLaxArgmin σ initial x = {0} ∧
      x + radialArctan ((σ / (1 + 2 * σ * b)) • p) ∉ forwardHopfLaxArgmin σ initial x := by
  dsimp only
  have hx : π / 4 ∈ Icc (0 : ℝ) (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have ht : 0 < (1 / 2 : ℝ) := by norm_num
  have ht' : (1 / 2 : ℝ) < 1 := by norm_num
  have hw := (contact_profiles_on_segment ht ht' hx).1
  have hsin : sin (π / 4) ^ 2 = 1 / 2 := by
    rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [hsin] at hw
  norm_num at hw
  have hp := contactGradient_on_segment ht ht' hx
  rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, sin_pi_div_two] at hp
  norm_num at hp
  obtain ⟨⟨y, hy⟩, -, -⟩ := forwardHopfLaxArgmin_nonempty_isCompact_subset_ball ht ht'
    endpoint_semicontinuity.1 (fun z ↦ (endpoint_bounds z).1) (π / 4) (by rw [hw]; norm_num)
  have hsingle (y : ℝ) (hy : y ∈ forwardHopfLaxArgmin (1 / 2) initial (π / 4)) : y = 0 := by
    have hwe : forwardHopfLax (1 / 2) initial (π / 4) = ((0 : ℝ) : EReal) := by simpa using hw
    obtain ⟨v, hv, -⟩ := forwardHopfLaxArgmin_regular_of_slack ht hwe (by norm_num) hy
    by_contra hn
    rw [initial, well, ite_eq_right hn] at hv
    exact EReal.coe_ne_top _ hv.symm
  have hset : forwardHopfLaxArgmin (1 / 2) initial (π / 4) = {0} := by
    ext z
    rw [mem_singleton_iff]
    exact ⟨hsingle z, fun hz ↦ (hz.trans (hsingle y hy).symm) ▸ hy⟩
  refine ⟨segment_subset_contactSet ht ht' hx, by rw [hw, EReal.toReal_zero], hp, hset, ?_⟩
  rw [hset, hw, hp]
  norm_num [radialArctan, smul_eq_mul, arctan_one]


/-- At half time the moving midpoint reaches the two different sites with the same radius. -/
theorem midpoint_endpoint_maps_and_radii :
    hopfLaxCharacteristicMap (1 / 2) 0 initial (π / 4) = 0 ∧
    hopfLaxCharacteristicGrowth (1 / 2) 0 initial (π / 4) = √2 ∧
    hopfLaxCharacteristicMap (1 / 2) 1 initial (π / 4) = π / 2 ∧
    hopfLaxCharacteristicGrowth (1 / 2) 1 initial (π / 4) = √2 := by
  obtain ⟨_, hw, hp, _, _⟩ := elapsed_time_sign_in_printed_proof
  simp only [hopfLaxCharacteristicMap, hopfLaxCharacteristicGrowth, hopfLaxCharTarget,
    hopfLaxCharGrowth, hopfLaxCharFactor, hw, hp]
  norm_num [radialArctan, smul_eq_mul, arctan_one]
  ring

/-- The source site collapses at terminal time and the terminal site collapses at initial time. -/
theorem opposite_static_collapses {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (hopfLaxCharacteristicMap s 1 initial 0 = 0 ∧ hopfLaxCharacteristicGrowth s 1 initial 0 = 0) ∧
    (hopfLaxCharacteristicMap s 0 initial (π / 2) = π / 2 ∧
      hopfLaxCharacteristicGrowth s 0 initial (π / 2) = 0) := by
  have h0 := (hopfLaxCharacteristic_static_fibres hs hs' (t := 1) (by constructor <;> norm_num)
    (fun z ↦ (endpoint_bounds z).1) endpoint_semicontinuity.2 endpoint_admissible 0).2
    (by simp [hopfLaxAnnihilationSet, initial, well])
  have h1 := (hopfLaxCharacteristic_static_fibres hs hs' (t := 0) (by constructor <;> norm_num)
    (fun z ↦ (endpoint_bounds z).1) endpoint_semicontinuity.2 endpoint_admissible (π / 2)).1
    (by simp [hopfLaxCreationSet, terminal])
  simpa using And.intro h0 h1

/-- Positive radii multiply to one on a round trip between two interior times. -/
theorem interior_static_round_trip :
    let y := hopfLaxCharacteristicMap (1 / 2) (1 / 4) initial 0
    y = 0 ∧ hopfLaxCharacteristicGrowth (1 / 2) (1 / 4) initial 0 = 3 / 2 ∧
    hopfLaxCharacteristicMap (1 / 4) (1 / 2) initial y = 0 ∧
    hopfLaxCharacteristicGrowth (1 / 4) (1 / 2) initial y *
      hopfLaxCharacteristicGrowth (1 / 2) (1 / 4) initial 0 = 1 := by
  dsimp only
  have h (s t : ℝ) (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) :=
    (hopfLaxCharacteristic_static_fibres hs hs' ht (fun z ↦ (endpoint_bounds z).1)
      endpoint_semicontinuity.2 endpoint_admissible 0).2
      (by simp [hopfLaxAnnihilationSet, initial, well])
  have h₁ := h (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by constructor <;> norm_num)
  have h₂ := h (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by constructor <;> norm_num)
  rw [h₁.1, h₂.1, h₁.2, h₂.2]
  norm_num

/-- At the two collapsed endpoints, every point attains the angular kernel. The
choice of the static base point therefore does not assert optimizer uniqueness. -/
theorem collapsed_optimizer_sets :
    forwardHopfLaxArgmin (1 / 2) initial (π / 2) = univ ∧
    backwardHopfLaxArgmax (1 / 2) terminal 0 = univ := by
  have hw (z x : ℝ) (hfar : π / 2 ≤ dist x z) : forwardHopfLaxArgmin (1 / 2) (well z) x = univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    rw [mem_forwardHopfLaxArgmin_of_pos (by norm_num)]
    have hb := forward_well_subcritical (t := 1 / 2) (by norm_num) (by norm_num) z x
    rw [hopfLaxCos_of_far hfar] at hb
    norm_num at hb
    rw [hb]
    by_cases hy : y = z
    · subst y
      rw [well, ite_eq_left rfl, hopfLaxCos_of_far hfar,
        hopfLaxKernel_regular (by norm_num)]
      norm_num
    · rw [well, ite_eq_right hy, hopfLaxKernel_top]
      norm_num
  constructor
  · exact hw 0 (π / 2) (by simp)
  · rw [backwardHopfLaxArgmax, neg_terminal_eq_well]
    exact hw (π / 2) 0 (by simp)

#print axioms elapsed_time_sign_in_printed_proof
#print axioms midpoint_endpoint_maps_and_radii
#print axioms opposite_static_collapses
#print axioms interior_static_round_trip
#print axioms collapsed_optimizer_sets

end EVIPaper.HopfLaxCharacteristicChecks
