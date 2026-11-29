/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.Geodesic

/-! Scalar and planar certificates for the G1 observer-quantifier audit, by codex. -/

namespace G1ObserverAudit

theorem upper_support {a b c r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 < r)
    (htriangle : a ≤ c + b) :
    a ^ 2 ≤ (c + r) ^ 2 + ((c + r) / r) * (b ^ 2 - r ^ 2) := by
  have hsq : a ^ 2 ≤ (c + b) ^ 2 :=
    pow_le_pow_left₀ ha htriangle 2
  have hid : (c + r) ^ 2 + ((c + r) / r) * (b ^ 2 - r ^ 2) =
      (c + b) ^ 2 + (c / r) * (b - r) ^ 2 := by
    field_simp
    ring
  rw [hid]
  exact hsq.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hc hr.le) (sq_nonneg _)))

noncomputable def weightedSq {X : Type*} [MetricSpace X] (t : ℝ) (p a b : X) : ℝ :=
  (1 - t) * dist p a ^ 2 + t * dist p b ^ 2

/-- Transfer one Jensen inequality from observers in a ball to a farther observer.
The segment hypothesis provides a point at any prescribed positive distance from the pivot. -/
theorem ball_observer_comparison {X : Type*} [MetricSpace X]
    (p a m b center : X) {t A B R ε : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hA : 0 ≤ A) (hε : 0 < ε) (hroom : dist m center + ε < R) (hB : dist p m ≤ B)
    (hsegment : ∀ r : ℝ, 0 < r → r ≤ dist p m →
      ∃ q : X, dist q m = r ∧ dist p q + r = dist p m)
    (hbase : ∀ q : X, dist q center < R →
      weightedSq t q a b ≤ dist q m ^ 2 + A) :
    weightedSq t p a b ≤ dist p m ^ 2 + max 1 (B / ε) * A := by
  by_cases hnear : dist p m ≤ ε
  · have hpc : dist p center < R := by linarith [dist_triangle p m center]
    have hc := mul_le_mul_of_nonneg_right (le_max_left 1 (B / ε)) hA
    linarith only [hbase p hpc, hc]
  obtain ⟨q, hqm, hsum⟩ := hsegment ε hε (le_of_lt (lt_of_not_ge hnear))
  have hqc : dist q center < R := by linarith [dist_triangle q m center]
  have hs (y : X) : dist p y ^ 2 ≤ dist p m ^ 2 +
      (dist p m / ε) * (dist q y ^ 2 - ε ^ 2) := by
    rw [← hsum]
    exact upper_support dist_nonneg dist_nonneg hε (dist_triangle p q y)
  have ha := mul_le_mul_of_nonneg_left (hs a) (sub_nonneg.mpr ht₁)
  have hb := mul_le_mul_of_nonneg_left (hs b) ht₀
  have base := hbase q hqc
  rw [hqm] at base
  have hbound := mul_le_mul_of_nonneg_left base (div_nonneg (dist_nonneg (x := p) (y := m)) hε.le)
  have hfactor : dist p m / ε ≤ max 1 (B / ε) :=
    (div_le_div_of_nonneg_right hB hε.le).trans (le_max_right _ _)
  have hlast := mul_le_mul_of_nonneg_right hfactor hA
  unfold weightedSq at hbound ⊢
  linarith only [ha, hb, hbound, hlast]

open EVIPaper.Sec2 Set

private theorem on_segment {X : Type*} [MetricSpace X] [GeodesicSpace X] (p m : X)
    (r : ℝ) (hr : 0 < r) (hrv : r ≤ dist p m) :
    ∃ q : X, dist q m = r ∧ dist p q + r = dist p m := by
  obtain ⟨η, hη, h₀, h₁⟩ := GeodesicSpace.exists_geodesic m p
  have hd : 0 < dist m p := by rw [dist_comm]; exact hr.trans_le hrv
  let t := r / dist m p
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hd.le, (div_le_one hd).2 (by rwa [dist_comm])⟩
  have hid : t * dist m p = r := div_mul_cancel₀ _ hd.ne'
  have ha := hη.dist_zero_left ht
  have hb := hη.dist_one_right ht
  rw [h₀, h₁, hid] at ha
  rw [h₀, h₁] at hb
  refine ⟨η t, (dist_comm _ _).trans ha, ?_⟩
  rw [dist_comm p (η t), hb, dist_comm p m]
  linarith only [hid]

/-- The Jensen form of semiconcavity of squared distance along a constant-speed path. -/
def Compares {X : Type*} [MetricSpace X] (γ : ℝ → X) (p : X) (K : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
    weightedSq θ p (γ s) (γ t) ≤ dist p (γ ((1 - θ) * s + θ * t)) ^ 2 +
      K * θ * (1 - θ) * dist (γ s) (γ t) ^ 2

/-- A single nearby time suffices for every Jensen comparison on the chosen geodesic. -/
theorem semiconcavity_of_one_nearby_time {X : Type*} [MetricSpace X] [GeodesicSpace X]
    {γ : ℝ → X} (hγ : IsGeodesic γ) {K D₀ D₁ R : ℝ} (hK : 0 ≤ K)
    (hL : dist (γ 0) (γ 1) ≤ D₀) (hR : D₀ < R)
    (hbase : ∀ q : X, dist q (γ 0) < R → Compares γ q K)
    (p : X) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hobs : dist p (γ u) ≤ D₁) :
    Compares γ p (K * max 1 ((D₀ + D₁) / ((R - D₀) / 2))) := by
  have hdiam {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (γ s) (γ t) ≤ D₀ := by
    rw [hγ.dist_eq s hs t ht]
    have hab : |t - s| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    simpa using (mul_le_mul_of_nonneg_right hab (dist_nonneg (x := γ 0) (y := γ 1))).trans
      (show 1 * dist (γ 0) (γ 1) ≤ D₀ by simpa using hL)
  intro s hs t ht θ hθ
  let m := γ ((1 - θ) * s + θ * t)
  have hm := convexComb_mem_unit hs ht hθ
  have hroom : dist m (γ 0) + (R - D₀) / 2 < R := by
    have hd : dist m (γ 0) ≤ D₀ := hdiam hm zero_mem_unit
    linarith
  have hB : dist p m ≤ D₀ + D₁ := by
    have hd : dist (γ u) m ≤ D₀ := hdiam hu hm
    linarith [dist_triangle p (γ u) m]
  let A := K * θ * (1 - θ) * dist (γ s) (γ t) ^ 2
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (mul_nonneg hK hθ.1) (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
  have h := ball_observer_comparison p (γ s) m (γ t) (γ 0) hθ.1 hθ.2 hA
    (show 0 < (R - D₀) / 2 by linarith) hroom hB (on_segment p m)
    (fun q hq => hbase q hq s hs t ht θ hθ)
  change weightedSq θ p (γ s) (γ t) ≤ dist p m ^ 2 + _
  exact h.trans_eq (by dsimp [A]; ring)

abbrev Point := ℝ × ℝ

def euclideanSq (v : Point) : ℝ := v.1 ^ 2 + v.2 ^ 2

def energy (v u : Point) : ℝ :=
  2 * (max (u.1 ^ 2) (u.2 ^ 2) + (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2)

noncomputable def F (v : Point) : ℝ := sInf (Set.range (energy v))

private theorem le_F (v : Point) (b : ℝ) (h : ∀ u, b ≤ energy v u) :
    b ≤ F v :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact h u)

private theorem F_le (v u : Point) : F v ≤ energy v u := by
  apply csInf_le _ (Set.mem_range_self u)
  refine ⟨0, ?_⟩
  rintro _ ⟨w, rfl⟩
  unfold energy
  have hm : 0 ≤ max (w.1 ^ 2) (w.2 ^ 2) :=
    le_trans (sq_nonneg _) (le_max_left _ _)
  positivity

theorem euclidean_lower (v : Point) : 2 * euclideanSq v ≤ 3 * F v := by
  have h := le_F v ((2 / 3) * euclideanSq v) (by
    intro u
    unfold euclideanSq energy
    nlinarith only [le_max_left (u.1 ^ 2) (u.2 ^ 2),
      le_max_right (u.1 ^ 2) (u.2 ^ 2), sq_nonneg (3 * u.1 - 2 * v.1),
      sq_nonneg (3 * u.2 - 2 * v.2)])
  linarith

def segment (v w : Point) (t : ℝ) : Point :=
  ((1 - t) * v.1 + t * w.1, (1 - t) * v.2 + t * w.2)

def delta (v w : Point) : Point := (w.1 - v.1, w.2 - v.2)

theorem affine_comparison (v w : Point) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t) * F v + t * F w - 3 * F (delta v w) * t * (1 - t) ≤
      F (segment v w t) := by
  apply le_F
  intro u
  have a := mul_le_mul_of_nonneg_left (F_le v u) (sub_nonneg.mpr ht₁)
  have b := mul_le_mul_of_nonneg_left (F_le w u) ht₀
  have c := mul_le_mul_of_nonneg_right (euclidean_lower (delta v w))
    (mul_nonneg ht₀ (sub_nonneg.mpr ht₁))
  unfold euclideanSq delta at c
  unfold energy at a b ⊢
  unfold segment delta
  dsimp only at c ⊢
  linarith only [a, b, c]

theorem flat_horizontal (x y : ℝ) (h : y ^ 2 ≤ (x / 2) ^ 2) :
    F (x, y) = x ^ 2 := by
  apply le_antisymm
  · calc F (x, y) ≤ energy (x, y) (x / 2, y) := F_le _ _
         _ = x ^ 2 := by change 2 * (max ((x / 2) ^ 2) (y ^ 2) + _ + _) = _; rw [max_eq_left h]; ring
  · apply le_F
    rintro ⟨a, b⟩
    unfold energy
    dsimp only
    nlinarith only [le_max_left (a ^ 2) (b ^ 2), sq_nonneg (x - 2*a),
      sq_nonneg (y - b)]

theorem flat_vertical (x y : ℝ) (h : x ^ 2 ≤ (y / 2) ^ 2) :
    F (x, y) = y ^ 2 := by
  apply le_antisymm
  · calc F (x, y) ≤ energy (x, y) (x, y / 2) := F_le _ _
         _ = y ^ 2 := by change 2 * (max (x ^ 2) ((y / 2) ^ 2) + _ + _) = _; rw [max_eq_right h]; ring
  · apply le_F
    rintro ⟨a, b⟩
    unfold energy
    dsimp only
    nlinarith only [le_max_right (a ^ 2) (b ^ 2), sq_nonneg (y - 2*b),
      sq_nonneg (x - a)]

noncomputable def bent (t : ℝ) : Point := (t, |t| / 4)

theorem bent_isometric (s t : ℝ) : F (delta (bent s) (bent t)) = (t - s) ^ 2 := by
  have h₁ := abs_add_le (t - s) s
  have h₂ := abs_add_le (s - t) t
  rw [sub_add_cancel] at h₁ h₂
  rw [abs_sub_comm s t] at h₂
  have hd : abs (|t| / 4 - |s| / 4) ≤ |(t - s) / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (t-s)], by linarith [abs_nonneg (t-s)]⟩
  exact flat_horizontal _ _ (sq_le_sq.mpr hd)

theorem observer_distance (h : ℝ) (hh : |h| ≤ 1 / 8) :
    F (delta (0, -(1 / 4)) (bent h)) = (1 + |h|) ^ 2 / 16 := by
  have ha : |h| ≤ |((|h| / 4 + 1 / 4) / 2)| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (|h| / 4 + 1 / 4) / 2)]
    linarith [abs_nonneg h]
  change F (h - 0, |h| / 4 - -(1 / 4)) = _
  rw [sub_zero, sub_neg_eq_add, flat_vertical _ _ (sq_le_sq.mpr ha)]
  ring

theorem midpoint_obstruction (K : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 8 ∧
      F (delta (0, -(1 / 4)) (bent 0)) + K * h ^ 2 <
        (F (delta (0, -(1 / 4)) (bent (-h))) +
         F (delta (0, -(1 / 4)) (bent h))) / 2 := by
  let h := (1 / 16) / (|K| + 1)
  have hp : 0 < |K| + 1 := by positivity
  have hpos : 0 < h := by dsimp [h]; positivity
  have hsmall : h ≤ 1 / 8 := by
    dsimp [h]
    apply (div_le_iff₀ hp).2
    linarith [abs_nonneg K]
  have hid : h * (|K| + 1) = 1 / 16 := div_mul_cancel₀ _ hp.ne'
  have hk := mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg h)
  have heq := congrArg (fun a : ℝ => a * h) hid
  refine ⟨h, hpos, hsmall, ?_⟩
  have ha : |h| ≤ 1 / 8 := (abs_of_pos hpos).symm ▸ hsmall
  rw [observer_distance 0 (by norm_num), observer_distance h ha,
    observer_distance (-h) (by simpa using ha), abs_zero, abs_neg, abs_of_pos hpos]
  nlinarith only [hk, heq, hpos, sq_nonneg h]

theorem observer_at_midpoint {R : ℝ} (hR : 0 < R) :
    |7 * R / 8 - 0| < R ∧ |R / 4 - (-R / 4)| < R ∧
      R < |7 * R / 8 - (-R / 4)| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ 7 * R / 8 - 0)]
  rw [abs_of_nonneg (by linarith : 0 ≤ R / 4 - (-R / 4)),
    abs_of_nonneg (by linarith : 0 ≤ 7 * R / 8 - (-R / 4))]
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms upper_support
#print axioms ball_observer_comparison
#print axioms semiconcavity_of_one_nearby_time
#print axioms affine_comparison
#print axioms bent_isometric
#print axioms midpoint_obstruction
#print axioms observer_at_midpoint

end G1ObserverAudit

namespace G1ObserverAudit

open EVIPaper.Sec2 Set Filter Topology

/-- Take the limit from inside the open ball to use the entire available radius. -/
theorem ball_observer_full_margin {X : Type*} [MetricSpace X]
    (p a m b center : X) {t A B R ρ : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hA : 0 ≤ A) (hρ : 0 < ρ) (hroom : dist m center + ρ ≤ R) (hB : dist p m ≤ B)
    (hsegment : ∀ r : ℝ, 0 < r → r ≤ dist p m →
      ∃ q : X, dist q m = r ∧ dist p q + r = dist p m)
    (hbase : ∀ q : X, dist q center < R →
      weightedSq t q a b ≤ dist q m ^ 2 + A) :
    weightedSq t p a b ≤ dist p m ^ 2 + max 1 (B / ρ) * A := by
  let bound (r : ℝ) := dist p m ^ 2 + max 1 (B / r) * A
  have hcont : ContinuousAt bound ρ := by
    dsimp [bound]
    fun_prop (disch := positivity)
  apply ge_of_tendsto (hcont.continuousWithinAt : Tendsto bound (𝓝[<] ρ) (𝓝 (bound ρ)))
  have hpositive : ∀ᶠ r in 𝓝[<] ρ, 0 < r :=
    (eventually_gt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have hleft : ∀ᶠ r in 𝓝[<] ρ, r < ρ := self_mem_nhdsWithin
  filter_upwards [hpositive, hleft] with r hr hsmall
  exact ball_observer_comparison p a m b center ht₀ ht₁ hA hr (by linarith) hB hsegment hbase

/-- If an observer is close at one time, comparison holds along the entire selected
geodesic with the full clearance R − D₀ in the denominator. -/
theorem semiconcavity_full_margin {X : Type*} [MetricSpace X] [GeodesicSpace X]
    {γ : ℝ → X} (hγ : IsGeodesic γ) {K D₀ D₁ R : ℝ} (hK : 0 ≤ K)
    (hL : dist (γ 0) (γ 1) ≤ D₀) (hR : D₀ < R)
    (hbase : ∀ q : X, dist q (γ 0) < R → Compares γ q K)
    (p : X) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hobs : dist p (γ u) ≤ D₁) :
    Compares γ p (K * max 1 ((D₀ + D₁) / (R - D₀))) := by
  have hdiam {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (γ s) (γ t) ≤ D₀ := by
    rw [hγ.dist_eq s hs t ht]
    have hab : |t - s| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    simpa using (mul_le_mul_of_nonneg_right hab (dist_nonneg (x := γ 0) (y := γ 1))).trans
      (show 1 * dist (γ 0) (γ 1) ≤ D₀ by simpa using hL)
  intro s hs t ht θ hθ
  let m := γ ((1 - θ) * s + θ * t)
  have hm := convexComb_mem_unit hs ht hθ
  have hroom : dist m (γ 0) + (R - D₀) ≤ R := by
    have hd : dist m (γ 0) ≤ D₀ := hdiam hm zero_mem_unit
    linarith
  have hB : dist p m ≤ D₀ + D₁ := by
    have hd : dist (γ u) m ≤ D₀ := hdiam hu hm
    linarith [dist_triangle p (γ u) m]
  let A := K * θ * (1 - θ) * dist (γ s) (γ t) ^ 2
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (mul_nonneg hK hθ.1) (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
  have h := ball_observer_full_margin p (γ s) m (γ t) (γ 0) hθ.1 hθ.2 hA
    (sub_pos.mpr hR) hroom hB (on_segment p m)
    (fun q hq => hbase q hq s hs t ht θ hθ)
  change weightedSq θ p (γ s) (γ t) ≤ dist p m ^ 2 + _
  exact h.trans_eq (by dsimp [A]; ring)

#print axioms ball_observer_full_margin
#print axioms semiconcavity_full_margin

end G1ObserverAudit
