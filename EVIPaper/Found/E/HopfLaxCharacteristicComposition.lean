module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicOrdered
public import EVIPaper.Found.E.HopfLaxCharacteristicTime
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-! codex. Composition of the base and radius characteristics in LMS23 (4.45)
at arbitrary interior times, with a physical endpoint allowed as the target. -/

@[expose] public section

namespace EVIPaper

open Set

private theorem comp_of_ordered {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {X : ι → Type*}
    (F : ∀ i j, X i → X j) (hself : ∀ i z, F i i z = z)
    (hinv : ∀ i j z, F j i (F i j z) = z)
    (hinc : ∀ {i j k}, i < j → j < k → ∀ z, F j k (F i j z) = F i k z)
    (i j k : ι) (z : X i) : F j k (F i j z) = F i k z := by
  obtain ⟨m, hm⟩ := exists_gt (max (max i j) k)
  have him : i < m := ((le_max_left i j).trans (le_max_left _ k)).trans_lt hm
  have hjm : j < m := ((le_max_right i j).trans (le_max_left _ k)).trans_lt hm
  have hkm : k < m := (le_max_right _ k).trans_lt hm
  -- Every path ending at the common later time can be written in increasing order.
  have proj {a b : ι} (ha : a < m) (hb : b < m) (w : X a) :
      F b m (F a b w) = F a m w := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hinc hab hb w
    · rw [hself]
    · have h := hinc hba ha (F a b w)
      rw [hinv] at h
      exact h.symm
  have h : F k m (F j k (F i j z)) = F k m (F i k z) :=
    (proj hjm hkm _).trans ((proj him hjm _).trans (proj him hkm _).symm)
  simpa only [hinv] using congrArg (F m k) h

private theorem weighted_comp_of_ordered {ι : Type*} [LinearOrder ι] [NoMaxOrder ι] {E : Type*}
    (C : ι → Set E) (T : ι → ι → E → E) (q : ι → ι → E → ℝ)
    (hself : ∀ i x, T i i x = x ∧ q i i x = 1)
    (hmem : ∀ i j x, x ∈ C i → T i j x ∈ C j)
    (hinv : ∀ i j x, x ∈ C i → T j i (T i j x) = x ∧ q j i (T i j x) * q i j x = 1)
    (hinc : ∀ i j k, i < j → j < k → ∀ x, x ∈ C i →
      T j k (T i j x) = T i k x ∧ q j k (T i j x) * q i j x = q i k x)
    (i j k : ι) {x : E} (hx : x ∈ C i) :
    T j k (T i j x) = T i k x ∧ q j k (T i j x) * q i j x = q i k x := by
  let X (i : ι) := C i × ℝ
  let F (i j : ι) (z : X i) : X j :=
    (⟨T i j z.1.1, hmem i j z.1.1 z.1.2⟩, q i j z.1.1 * z.2)
  have self (i : ι) (z : X i) : F i i z = z := by
    refine Prod.ext (Subtype.ext (hself i z.1.1).1) ?_
    dsimp only [F]
    rw [(hself i z.1.1).2, one_mul]
  have inv (i j : ι) (z : X i) : F j i (F i j z) = z := by
    obtain ⟨hT, hq⟩ := hinv i j z.1.1 z.1.2
    refine Prod.ext (Subtype.ext hT) ?_
    dsimp only [F]
    rw [← mul_assoc, hq, one_mul]
  have inc {i j k : ι} (hij : i < j) (hjk : j < k) (z : X i) : F j k (F i j z) = F i k z := by
    obtain ⟨hT, hq⟩ := hinc i j k hij hjk z.1.1 z.1.2
    refine Prod.ext (Subtype.ext hT) ?_
    dsimp only [F]
    rw [← mul_assoc, hq]
  have h := comp_of_ordered F self inv inc i j k (⟨x, hx⟩, 1)
  exact ⟨congrArg (fun z : X k ↦ z.1.1) h,
    by simpa only [F, mul_one] using congrArg Prod.snd h⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Both characteristic maps compose in any order of three interior times.
Only the floor on the initial data and the endpoint admissibility inequality are required. -/
theorem hopfLaxCharacteristic_comp_interior {s t r : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicMap t r u (hopfLaxCharacteristicMap s t u x) =
        hopfLaxCharacteristicMap s r u x ∧
      hopfLaxCharacteristicGrowth t r u (hopfLaxCharacteristicMap s t u x) *
        hopfLaxCharacteristicGrowth s t u x = hopfLaxCharacteristicGrowth s r u x := by
  exact weighted_comp_of_ordered (ι := OrderDual (Ioo (0 : ℝ) 1))
    (fun i ↦ hopfLaxContactSet i.1 u v) (fun i j ↦ hopfLaxCharacteristicMap i.1 j.1 u)
    (fun i j ↦ hopfLaxCharacteristicGrowth i.1 j.1 u)
    (fun i y ↦ ⟨hopfLaxCharacteristicMap_self i.1 u y, hopfLaxCharacteristicGrowth_self i.1 u y⟩)
    (fun i j _ hy ↦ hopfLaxCharacteristicMap_mem_contactSet i.2.1 i.2.2 j.2.1 j.2.2 hu huv hy)
    (fun i j _ hy ↦ hopfLaxCharacteristic_inverse i.2.1 i.2.2 j.2.1 j.2.2 hu huv hy)
    (fun i _ k hij hjk _ hy ↦ hopfLaxCharacteristic_ordered_decreasing k.2.1 hjk hij i.2.2 hu huv hy)
    ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩ ⟨r, hr, hr'⟩ hx

/-- The two identities in LMS23 (4.45) continue to both physical endpoints,
including a zero terminal radius. -/
theorem hopfLaxCharacteristic_comp {s t r : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hr : r ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicMap t r u (hopfLaxCharacteristicMap s t u x) =
        hopfLaxCharacteristicMap s r u x ∧
      hopfLaxCharacteristicGrowth t r u (hopfLaxCharacteristicMap s t u x) *
        hopfLaxCharacteristicGrowth s t u x = hopfLaxCharacteristicGrowth s r u x := by
  let y := hopfLaxCharacteristicMap s t u x
  let w := hopfLaxCharacteristicGrowth s t u x
  have hy : y ∈ hopfLaxContactSet t u v := hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv hx
  have h₁ := continuousOn_hopfLaxCharacteristic ht ht' hu hls hus huv hy
  have h₀ := continuousOn_hopfLaxCharacteristic hs hs' hu hls hus huv hx
  have heq : EqOn (fun a ↦ (hopfLaxCharacteristicMap t a u y, hopfLaxCharacteristicGrowth t a u y * w))
      (fun a ↦ (hopfLaxCharacteristicMap s a u x, hopfLaxCharacteristicGrowth s a u x)) (Ioo 0 1) := by
    intro a ha
    obtain ⟨hT, hq⟩ := hopfLaxCharacteristic_comp_interior hs hs' ht ht' ha.1 ha.2 hu huv hx
    exact Prod.ext hT hq
  have h := heq.of_subset_closure (h₁.1.prodMk (h₁.2.mul continuousOn_const)) (h₀.1.prodMk h₀.2)
    Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]) hr
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The radius for a new interior base time is the quotient of the two
radii from the original base time, including at a collapsed target. -/
theorem hopfLaxCharacteristicGrowth_eq_div {s t r : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hr : r ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) :
    hopfLaxCharacteristicGrowth t r u (hopfLaxCharacteristicMap s t u x) =
      hopfLaxCharacteristicGrowth s r u x / hopfLaxCharacteristicGrowth s t u x := by
  have hq : 0 < hopfLaxCharacteristicGrowth s t u x :=
    hopfLaxCharGrowth_pos _ (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x)
  exact (eq_div_iff hq.ne').mpr (hopfLaxCharacteristic_comp hs hs' ht ht' hr hu hls hus huv hx).2

end EVIPaper
