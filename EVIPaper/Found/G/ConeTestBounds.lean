module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.LinearConeTest
public import EVIPaper.Found.G.PhysicalTopology

/-! Author: codex. Lipschitz bounds for degree-one lifts on the physical cone. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set
open scoped NNReal

variable {X : Type*} {f : X → ℝ}

theorem measurable_linearTest [MeasurableSpace X] (hf : Measurable f) : Measurable (linearTest f) :=
  (measurable_const.sumElim ((measurable_subtype_coe.comp measurable_snd).mul
    (hf.comp measurable_fst))).comp measurableEquiv.measurable

theorem linearTest_mem (hf : ∀ x, f x ∈ Icc 0 1) (p : PhysicalCone X) :
    linearTest f p ∈ Icc 0 (radius p) := by
  rcases p with ⟨u | ⟨x, r⟩⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨mul_nonneg r.2.le (hf x).1, mul_le_of_le_one_right r.2.le (hf x).2⟩

variable [MetricSpace X] {K : ℝ≥0}

private theorem positive_linearTest_bound (hK : LipschitzWith K f) (hf : ∀ x, f x ∈ Icc 0 1)
    (p q : X × Ioi (0 : ℝ)) :
    |(p.2 : ℝ) * f p.1 - (q.2 : ℝ) * f q.1| ≤
      (1 + Real.pi / 2 * K) * dist (positive p) (positive q) := by
  let D := dist (positive p) (positive q)
  have hD : 0 ≤ D := dist_nonneg
  have hC : 1 ≤ 1 + Real.pi / 2 * (K : ℝ) := le_add_of_nonneg_right (by positivity)
  have hrad : |(p.2 : ℝ) - q.2| ≤ D := by
    simpa only [dist_apex_right, radius_positive] using abs_dist_sub_le (positive p) (positive q) apex
  have hq := dist_positive_lower p q
  by_cases hd : dist p.1 q.1 ≤ Real.pi / 2
  · rw [min_eq_left hd] at hq
    have hsin := Real.mul_le_sin (dist_nonneg (x := p.1) (y := q.1)) hd
    have hangle : (q.2 : ℝ) * dist p.1 q.1 ≤ Real.pi / 2 * D := by
      have ht : dist p.1 q.1 ≤ Real.pi / 2 * Real.sin (dist p.1 q.1) := by
        field_simp [Real.pi_pos] at hsin
        linarith
      calc
        _ ≤ (q.2 : ℝ) * (Real.pi / 2 * Real.sin (dist p.1 q.1)) :=
          mul_le_mul_of_nonneg_left ht q.2.2.le
        _ = Real.pi / 2 * ((q.2 : ℝ) * Real.sin (dist p.1 q.1)) := by ring
        _ ≤ Real.pi / 2 * D := mul_le_mul_of_nonneg_left hq (by positivity)
    have hbase : |f p.1 - f q.1| ≤ (K : ℝ) * dist p.1 q.1 := hK.dist_le_mul _ _
    calc
      _ = |((p.2 : ℝ) - q.2) * f p.1 + (q.2 : ℝ) * (f p.1 - f q.1)| := by congr 1; ring
      _ ≤ |(p.2 : ℝ) - q.2| * f p.1 + (q.2 : ℝ) * |f p.1 - f q.1| := by
        simpa only [abs_mul, abs_of_nonneg (hf p.1).1, abs_of_nonneg q.2.2.le] using
          abs_add_le (((p.2 : ℝ) - q.2) * f p.1) ((q.2 : ℝ) * (f p.1 - f q.1))
      _ ≤ D + (q.2 : ℝ) * ((K : ℝ) * dist p.1 q.1) := add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (hf p.1).2).trans hrad)
        (mul_le_mul_of_nonneg_left hbase q.2.2.le)
      _ = D + (K : ℝ) * ((q.2 : ℝ) * dist p.1 q.1) := by ring
      _ ≤ D + (K : ℝ) * (Real.pi / 2 * D) := by gcongr
      _ = _ := by change _ = (1 + Real.pi / 2 * (K : ℝ)) * D; ring
  · have hp := dist_positive_lower q p
    rw [dist_comm q.1 p.1, dist_comm (positive q) (positive p)] at hp
    simp only [min_eq_right (le_of_not_ge hd), Real.sin_pi_div_two, mul_one] at hp hq
    have hp' := linearTest_mem hf (positive p)
    have hq' := linearTest_mem hf (positive q)
    change 0 ≤ (p.2 : ℝ) * f p.1 ∧ (p.2 : ℝ) * f p.1 ≤ p.2 at hp'
    change 0 ≤ (q.2 : ℝ) * f q.1 ∧ (q.2 : ℝ) * f q.1 ≤ q.2 at hq'
    apply le_trans (b := D) _ (le_mul_of_one_le_left hD hC)
    exact abs_le.mpr ⟨by dsimp [D]; linarith [hp'.1, hq'.2],
      by dsimp [D]; linarith [hq'.1, hp'.2]⟩

/-- A Lipschitz test in [0,1] lifts with constant 1 + πK/2, including the apex
and angular separations on either side of the cutoff. -/
theorem abs_linearTest_sub_le (hK : LipschitzWith K f) (hf : ∀ x, f x ∈ Icc 0 1)
    (p q : PhysicalCone X) :
    |linearTest f p - linearTest f q| ≤ (1 + Real.pi / 2 * K) * dist p q := by
  have hC : 1 ≤ 1 + Real.pi / 2 * (K : ℝ) := le_add_of_nonneg_right (by positivity)
  rcases p with ⟨u | p⟩
  · cases u
    change |0 - linearTest f q| ≤ _ * dist apex q
    rw [zero_sub, abs_neg, abs_of_nonneg (linearTest_mem hf q).1, dist_apex_left]
    exact (linearTest_mem hf q).2.trans (le_mul_of_one_le_left (radius_nonneg q) hC)
  rcases q with ⟨u | q⟩
  · cases u
    change |linearTest f (positive p) - 0| ≤ _ * dist (positive p) apex
    rw [sub_zero, abs_of_nonneg (linearTest_mem hf _).1, dist_apex_right]
    exact (linearTest_mem hf _).2.trans (le_mul_of_one_le_left (radius_nonneg _) hC)
  exact positive_linearTest_bound hK hf p q

end EVIPaper.PhysicalCone
