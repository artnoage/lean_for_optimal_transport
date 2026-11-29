module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicLater
public import EVIPaper.Found.E.HopfLaxCharacteristicStatic
public import EVIPaper.Found.E.HopfLaxCutoffProfiles
import Mathlib.Tactic

/-!
# Endpoint characteristics of the two-site cutoff example

codex, 2026-11-21. For the data of LMS23 Example 4.5, the characteristic to each
endpoint time has a spatial jump of size π/2 on the contact set at every interior
source time. This gives the endpoint counterexample in erratum 3.17.
-/

@[expose] public section

namespace EVIPaper.HopfLaxCutoff

open Filter Real Set
open scoped Topology

/-- At time zero every contact point reaches the initial site except the static creation site. -/
theorem characteristic_to_zero_on_contact {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : x ∈ hopfLaxContactSet s initial terminal) :
    hopfLaxCharacteristicMap s 0 initial x = if x = π / 2 then π / 2 else 0 := by
  have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hu := fun z ↦ (endpoint_bounds z).1
  by_cases hsite : x = π / 2
  · subst x
    rw [ite_eq_left rfl]
    exact ((hopfLaxCharacteristic_static_fibres hs hs' ht hu endpoint_semicontinuity.2
        endpoint_admissible (π / 2)).1 (by simp [hopfLaxCreationSet, terminal])).1
  rw [ite_eq_right hsite]
  have hfactor := hopfLaxCharFactor_forward_nonneg hs hs' ht hu x
  have hne : hopfLaxCharFactor (0 - s) (forwardHopfLax s initial x).toReal ≠ 0 := by
    rw [ne_eq, hopfLaxCharFactor_zero_iff_static hs hs' ht hu endpoint_semicontinuity.1
      endpoint_semicontinuity.2 endpoint_admissible hx]
    simp [hopfLaxCreationSet, terminal, hsite]
  have h := hopfLaxCharacteristic_earlier ht.1 hs hs' hu (fun _ ↦ endpoint_semicontinuity.1)
    endpoint_admissible hx (hfactor.lt_of_ne hne.symm)
  have hf := h.finite
  simp only [forwardHopfLax_zero] at hf
  by_contra hy
  rw [show initial (hopfLaxCharacteristicMap s 0 initial x) = ⊤ from ite_eq_right hy] at hf
  exact EReal.coe_ne_top _ hf.symm

/-- At time one every contact point reaches the terminal site except the static annihilation site. -/
theorem characteristic_to_one_on_contact {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : x ∈ hopfLaxContactSet s initial terminal) :
    hopfLaxCharacteristicMap s 1 initial x = if x = 0 then 0 else π / 2 := by
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hu := fun z ↦ (endpoint_bounds z).1
  by_cases hsite : x = 0
  · subst x
    rw [ite_eq_left rfl]
    exact ((hopfLaxCharacteristic_static_fibres hs hs' ht hu endpoint_semicontinuity.2
        endpoint_admissible 0).2 (by simp [hopfLaxAnnihilationSet, initial, well])).1
  rw [ite_eq_right hsite]
  have hfactor := hopfLaxCharFactor_forward_nonneg hs hs' ht hu x
  have hne : hopfLaxCharFactor (1 - s) (forwardHopfLax s initial x).toReal ≠ 0 := by
    rw [ne_eq, hopfLaxCharFactor_zero_iff_static hs hs' ht hu endpoint_semicontinuity.1
      endpoint_semicontinuity.2 endpoint_admissible hx]
    simp [hopfLaxAnnihilationSet, initial, well, hsite]
  have h := hopfLaxCharacteristic_later hs hs' ht.2 hu (fun _ ↦ endpoint_semicontinuity.2)
    endpoint_admissible hx (hfactor.lt_of_ne hne.symm)
  have hf := h.finite
  have hc := mem_hopfLaxContactSet.mp h.contact
  simp only [sub_self, backwardHopfLax_zero] at hc
  rw [← hc] at hf
  by_contra hy
  simp [terminal, hy] at hf

/-- Throughout the open segment the two endpoint characteristics take their respective site values. -/
theorem characteristic_endpoints_on_open_segment {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : x ∈ Ioo 0 (π / 2)) :
    hopfLaxCharacteristicMap s 0 initial x = 0 ∧
      hopfLaxCharacteristicMap s 1 initial x = π / 2 := by
  have hc := segment_subset_contactSet hs hs' (Ioo_subset_Icc_self hx)
  exact ⟨(characteristic_to_zero_on_contact hs hs' hc).trans (ite_eq_right hx.2.ne),
    (characteristic_to_one_on_contact hs hs' hc).trans (ite_eq_right hx.1.ne')⟩

/-- Each endpoint map is discontinuous at the opposite site within the full source contact set. -/
theorem characteristic_endpoint_discontinuities {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ¬ContinuousWithinAt (hopfLaxCharacteristicMap s 0 initial)
        (hopfLaxContactSet s initial terminal) (π / 2) ∧
      ¬ContinuousWithinAt (hopfLaxCharacteristicMap s 1 initial)
        (hopfLaxContactSet s initial terminal) 0 := by
  have hp : 0 < π / 2 := by positivity
  have hi := segment_subset_contactSet hs hs'
  have extend {f : ℝ → ℝ} {c z : ℝ} (hz : z ∈ Icc 0 (π / 2))
      (heq : EqOn f (fun _ ↦ c) (Ioo 0 (π / 2)))
      (hc : ContinuousWithinAt f (hopfLaxContactSet s initial terminal) z) : f z = c := by
    have : (𝓝[Ioo 0 (π / 2)] z).NeBot :=
      mem_closure_iff_clusterPt.mp (by rwa [closure_Ioo hp.ne])
    exact tendsto_nhds_unique_of_eventuallyEq (hc.mono (Ioo_subset_Icc_self.trans hi))
      tendsto_const_nhds (heq.eventuallyEq_of_mem self_mem_nhdsWithin)
  constructor
  · intro hc
    have hz : π / 2 ∈ Icc (0 : ℝ) (π / 2) := right_mem_Icc.mpr hp.le
    have h := extend hz (fun _ hx ↦ (characteristic_endpoints_on_open_segment hs hs' hx).1) hc
    rw [characteristic_to_zero_on_contact hs hs' (hi hz), ite_eq_left rfl] at h
    exact hp.ne' h
  · intro hc
    have hz : (0 : ℝ) ∈ Icc 0 (π / 2) := left_mem_Icc.mpr hp.le
    have h := extend hz (fun _ hx ↦ (characteristic_endpoints_on_open_segment hs hs' hx).2) hc
    rw [characteristic_to_one_on_contact hs hs' (hi hz), ite_eq_left rfl] at h
    exact hp.ne h

/-- For either endpoint target, every Lipschitz constant in LMS23 Theorem 4.3(7) fails. -/
theorem characteristic_endpoints_not_lipschitzOnWith {s : ℝ} (hs : 0 < s)
    (hs' : s < 1) (K : NNReal) :
    ¬LipschitzOnWith K (hopfLaxCharacteristicMap s 0 initial)
        (hopfLaxContactSet s initial terminal) ∧
      ¬LipschitzOnWith K (hopfLaxCharacteristicMap s 1 initial)
        (hopfLaxContactSet s initial terminal) := by
  obtain ⟨h₀, h₁⟩ := characteristic_endpoint_discontinuities hs hs'
  have hi := segment_subset_contactSet hs hs'
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  exact ⟨fun h ↦ h₀ (h.continuousOn _ (hi (right_mem_Icc.mpr hp))),
    fun h ↦ h₁ (h.continuousOn _ (hi (left_mem_Icc.mpr hp)))⟩

end EVIPaper.HopfLaxCutoff
