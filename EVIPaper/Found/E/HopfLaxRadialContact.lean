module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ForwardHopfLax

/-! codex. Strict radial minimizers, including infinite initial values, and their
relation to minimizing base points in the physical-cone Hopf–Lax objective. -/

@[expose] public section

namespace EVIPaper

open PhysicalCone
open scoped NNReal

/-- For a positive quadratic coefficient the clipped radial minimizer is unique.
The statement includes a target at the apex. -/
theorem hopfLaxRay_eq_iInf_iff {t c v r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hD : 0 < 1 + 2 * t * v) (s : ℝ≥0) :
    hopfLaxRay t c (v : EReal) r s = (⨅ s' : ℝ≥0, hopfLaxRay t c (v : EReal) r s') ↔
      (s : ℝ) = r * max c 0 / (1 + 2 * t * v) := by
  constructor
  · intro heq
    rw [iInf_hopfLaxRay_of_pos ht hr hD, hopfLaxRay, ← EReal.coe_mul, ← EReal.coe_add] at heq
    have hreal := EReal.coe_injective heq
    let D := 1 + 2 * t * v
    let k := max c 0
    have hgap : (D * (s : ℝ) - r * k) ^ 2 + 2 * D * r * (s : ℝ) * (k - c) = 0 := by
      calc
        _ = (2 * t * D) * (v * (s : ℝ) ^ 2 +
            (r ^ 2 + (s : ℝ) ^ 2 - 2 * r * (s : ℝ) * c) / (2 * t) -
            r ^ 2 / (2 * t) * (1 - k ^ 2 / D)) := by
              dsimp [D]
              field_simp [ht.ne', hD.ne']
              ring
        _ = _ := by rw [hreal]; simp [k, D]
    have hrest : 0 ≤ 2 * D * r * (s : ℝ) * (k - c) :=
      mul_nonneg (by dsimp [D]; positivity) (sub_nonneg.mpr (le_max_left _ _))
    have hsq : (D * (s : ℝ) - r * k) ^ 2 = 0 := by
      linarith [sq_nonneg (D * (s : ℝ) - r * k)]
    have he : D * (s : ℝ) = r * k := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (eq_div_iff hD.ne').mpr ((mul_comm (s : ℝ) D).trans he)
  · intro hs
    have he : s = hopfLaxRayMinimizer (c := c) hr hD := Subtype.ext hs
    rw [he, hopfLaxRay_at_minimizer ht hr hD, iInf_hopfLaxRay_of_pos ht hr hD]

/-- The source apex is the sole minimizing radius on a ray of infinite initial value. -/
theorem hopfLaxRay_top_eq_iInf_iff (t c r : ℝ) (s : ℝ≥0) :
    hopfLaxRay t c ⊤ r s = (⨅ s' : ℝ≥0, hopfLaxRay t c ⊤ r s') ↔ s = 0 := by
  rw [iInf_hopfLaxRay_top]
  constructor
  · intro h
    by_contra hs
    have hp : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    rw [hopfLaxRay, EReal.top_mul_coe_of_pos (sq_pos_of_pos hp), EReal.top_add_coe] at h
    exact EReal.coe_ne_top _ h.symm
  · rintro rfl
    exact hopfLaxRay_zero _ _ _ _

/-- The radius-squared ratio of LMS23 (4.14), including its infinite-source convention. -/
noncomputable def hopfLaxRadialRatio (t : ℝ) (a : EReal) (b : ℝ) : ℝ :=
  if a = ⊤ then 0 else (1 - 2 * t * b) / (1 + 2 * t * a.toReal)

@[simp] theorem hopfLaxRadialRatio_top (t b : ℝ) : hopfLaxRadialRatio t ⊤ b = 0 := by
  simp [hopfLaxRadialRatio]

@[simp] theorem hopfLaxRadialRatio_coe (t v b : ℝ) :
    hopfLaxRadialRatio t (v : EReal) b = (1 - 2 * t * b) / (1 + 2 * t * v) := by
  simp [hopfLaxRadialRatio]

/-- A finite kernel value identifies the squared radial minimizer. The initial
value can be infinite, and the angular cosine before clipping can be negative. -/
theorem hopfLaxRay_eq_iInf_iff_sq_ratio {t c r b : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    {a : EReal} (ha : ((-1 / (2 * t) : ℝ) : EReal) < a)
    (hb : hopfLaxKernel t (max c 0) a = (b : EReal)) (s : ℝ≥0) :
    hopfLaxRay t c a r s = (⨅ s' : ℝ≥0, hopfLaxRay t c a r s') ↔
      (s : ℝ) ^ 2 = hopfLaxRadialRatio t a b * r ^ 2 := by
  induction a using EReal.rec with
  | bot => exact False.elim (not_lt_of_ge bot_le ha)
  | top =>
    rw [hopfLaxRay_top_eq_iInf_iff, hopfLaxRadialRatio_top, zero_mul]
    simp
  | coe v =>
    have hval := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mp (EReal.coe_lt_coe_iff.mp ha)
    have hD : 0 < 1 + 2 * t * v := by linarith [show v * (2 * t) = 2 * t * v by ring]
    rw [hopfLaxKernel_regular hD] at hb
    have h := EReal.coe_injective hb
    have hsq : (r * max c 0 / (1 + 2 * t * v)) ^ 2 = hopfLaxRadialRatio t (v : EReal) b * r ^ 2 := by
      rw [hopfLaxRadialRatio_coe, ← h]
      field_simp [ht.ne', hD.ne']
      ring
    rw [hopfLaxRay_eq_iInf_iff ht hr hD, ← hsq]
    exact ⟨fun he ↦ congrArg (fun v : ℝ ↦ v ^ 2) he,
      Sec2.eq_of_sq_eq_sq s.coe_nonneg (div_nonneg (mul_nonneg hr (le_max_right _ _)) hD.le)⟩

variable {X : Type*}

/-- The physical squared-distance Hopf–Lax objective at target p and source q. -/
noncomputable def coneHopfLaxCandidate [Dist X] (t : ℝ) (u : X → EReal)
    (p q : PhysicalCone X) : EReal :=
  conePotentialLift u q + ((costSq p q / (2 * t) : ℝ) : EReal)

theorem coneHopfLaxCandidate_project [Dist X] (t : ℝ) (u : X → EReal) (x y : X) (r s : ℝ≥0) :
    coneHopfLaxCandidate t u (ConeCoordinates.project (x, r)) (ConeCoordinates.project (y, s)) =
      hopfLaxRay t (Real.cos (min (dist x y) Real.pi)) (u y) r s := by
  rw [coneHopfLaxCandidate, conePotentialLift_project, costSq_project_eq_cos_pi]
  rfl

variable [PseudoMetricSpace X]

/-- At positive target radius, conic contact is equivalent to minimizing on the
chosen ray and minimizing its angular kernel on the base. Source radius zero is allowed. -/
theorem coneHopfLaxCandidate_eq_action_iff_base_and_ray {t : ℝ} (ht : 0 < t)
    (u : X → EReal) (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) ≤ u y)
    (x y : X) {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) :
    coneHopfLaxCandidate t u (ConeCoordinates.project (x, r)) (ConeCoordinates.project (y, s)) =
        quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, r))) t ↔
      hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) = forwardHopfLax t u x ∧
      hopfLaxRay t (Real.cos (min (dist x y) Real.pi)) (u y) r s =
        ⨅ s' : ℝ≥0, hopfLaxRay t (Real.cos (min (dist x y) Real.pi)) (u y) r s' := by
  let F := forwardHopfLax t u x
  let K := hopfLaxKernel t (hopfLaxCos (dist x y)) (u y)
  let D : EReal := (((r : ℝ) ^ 2 : ℝ) : EReal)
  let f := hopfLaxRay t (Real.cos (min (dist x y) Real.pi)) (u y) (r : ℝ)
  have hD : 0 < D := EReal.coe_pos.mpr (sq_pos_of_pos (NNReal.coe_pos.mpr hr))
  have hD' : D ≠ ⊤ := EReal.coe_ne_top _
  have hmin : (⨅ s' : ℝ≥0, f s') = K * D := by
    simpa only [K, D, f, max_coneCos_zero_eq_hopfLaxCos (d := dist x y) dist_nonneg] using
      iInf_hopfLaxRay_eq_kernel_mul_sq ht r.coe_nonneg (Real.cos (min (dist x y) Real.pi)) (u y) (hu y)
  have hl : F * D ≤ K * D := mul_le_mul_of_nonneg_right (forwardHopfLax_le_kernel ht u x y) hD.le
  have hle : K * D ≤ f s := hmin.symm.le.trans (iInf_le f s)
  rw [coneHopfLaxCandidate_project, ← forwardHopfLax_mul_sq_eq_coneAction ht u hu x r]
  change f s = F * D ↔ K = F ∧ f s = ⨅ s', f s'
  rw [hmin]
  constructor
  · intro h
    have he : K * D = F * D := (hle.trans h.le).antisymm hl
    have hc : K = F := by
      have h₁ : K * D / D = K := (EReal.div_eq_iff (ne_bot_of_gt hD) hD' hD.ne').mpr rfl
      have h₂ : K * D / D = F := (EReal.div_eq_iff (ne_bot_of_gt hD) hD' hD.ne').mpr he
      exact h₁.symm.trans h₂
    exact ⟨hc, h.trans he.symm⟩
  · rintro ⟨hK, hs⟩
    exact hs.trans (congrArg (fun a ↦ a * D) hK)

/-- For finite target output and a regular initial value on the selected ray, the
base contact condition and the prescribed squared radius together characterize cone contact. -/
theorem coneHopfLaxCandidate_eq_action_iff_base_and_sq {t b : ℝ} (ht : 0 < t)
    (u : X → EReal) (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) ≤ u y)
    (x y : X) {r : ℝ≥0} (hr : 0 < r) (s : ℝ≥0) (hy : ((-1 / (2 * t) : ℝ) : EReal) < u y)
    (hb : forwardHopfLax t u x = (b : EReal)) :
    coneHopfLaxCandidate t u (ConeCoordinates.project (x, r)) (ConeCoordinates.project (y, s)) =
        quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, r))) t ↔
      hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) = forwardHopfLax t u x ∧
      (s : ℝ) ^ 2 = hopfLaxRadialRatio t (u y) b * (r : ℝ) ^ 2 := by
  rw [coneHopfLaxCandidate_eq_action_iff_base_and_ray ht u hu x y hr s]
  apply and_congr_right
  intro hbase
  apply hopfLaxRay_eq_iInf_iff_sq_ratio ht r.coe_nonneg hy _ s
  rw [max_coneCos_zero_eq_hopfLaxCos (d := dist x y) dist_nonneg]
  exact hbase.trans hb

/-- An arbitrary minimizing physical cone point can be recovered from a minimizing base
point and its prescribed squared radius. This also gives the converse for any representation. -/
theorem coneHopfLaxCandidate_eq_action_iff_exists_coordinates {t b : ℝ} (ht : 0 < t)
    (u : X → EReal) (hu : ∀ y, ((-1 / (2 * t) : ℝ) : EReal) < u y) (x : X)
    {r : ℝ≥0} (hr : 0 < r) (hb : forwardHopfLax t u x = (b : EReal)) (q : PhysicalCone X) :
    coneHopfLaxCandidate t u (ConeCoordinates.project (x, r)) q =
        quadraticActionInf (conePotentialLift u) (costSq (ConeCoordinates.project (x, r))) t ↔
      ∃ (y : X) (s : ℝ≥0), ConeCoordinates.project (y, s) = q ∧
        hopfLaxKernel t (hopfLaxCos (dist x y)) (u y) = forwardHopfLax t u x ∧
        (s : ℝ) ^ 2 = hopfLaxRadialRatio t (u y) b * (r : ℝ) ^ 2 := by
  have H := fun y s ↦ coneHopfLaxCandidate_eq_action_iff_base_and_sq ht u (fun v ↦ (hu v).le)
    x y hr s (hu y) hb
  constructor
  · intro h
    obtain ⟨⟨y, s⟩, rfl⟩ := coneCoordinates_project_surjective x q
    exact ⟨y, s, rfl, (H y s).mp h⟩
  · rintro ⟨y, s, rfl, h⟩
    exact (H y s).mpr h

end EVIPaper
