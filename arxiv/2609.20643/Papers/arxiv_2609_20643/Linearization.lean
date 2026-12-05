module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.ChartDoubling
public import Papers.arxiv_2609_20643.CurvePrelims

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearization, the Product Condition, and Tangential Maximality

This module formalizes Section 2.4 of `arXiv:2609.20643`:

- Normal-image diameter bounds $\alpha(I) \asymp \mu_\kappa(I)$ on arcs of angular range $\le \pi$.
- Lemma `lem:product-linearization`: exact normal-component integral formula, normal deviation
  bound by $|I| \cdot \alpha(I)$, and tangential rectangle inclusion.
- Proposition `prop:linearization-doubling`: two-sided comparability of endpoint normal deviation
  with $|I| \mu_\kappa(I)$ under local doubling (in both orientations).
- Proposition `prop:maximal-tangential-scale`: two-sided comparability of the centered
  linearization defect $\mathfrak{e}_\Gamma(\xi, r)$ with $r \mu_\kappa(B_\Gamma(\xi, r))$,
  and equivalence of the maximal linearization scale $r_{\mathrm{lin}, R}^{(A)}(\xi)$ with the
  terminal scale $r_R(\xi)$.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

namespace ConvexPlanarCurve

variable (Γ : ConvexPlanarCurve)

/-! ### 1. Periodicity Helpers on `Γ.paramDomain` -/

private lemma angle_shift_int (hc : Γ.isClosed = true) (k : ℤ) (u : ℝ) :
    Γ.angle (u + (k : ℝ) * Γ.length) = Γ.angle u + (k : ℝ) * (2 * Real.pi) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
        (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
    rw [hstep, Γ.periodic_angle hc, ih]; push_cast; ring
  | pred n ih =>
    have h1 := Γ.periodic_angle hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
    have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
        u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
    rw [h2, ih] at h1; push_cast at h1 ⊢; linarith

private lemma pos_shift_int (hc : Γ.isClosed = true) (k : ℤ) (u : ℝ) :
    Γ.pos (u + (k : ℝ) * Γ.length) = Γ.pos u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
        (u + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
    rw [hstep, Γ.periodic_pos hc, ih]
  | pred n ih =>
    have h1 := Γ.periodic_pos hc (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
    have h2 : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
        u + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
    rw [h2, ih] at h1; exact h1.symm

private lemma gaussMap_pos_of_mem_paramDomain {t : ℝ} (ht : t ∈ Γ.paramDomain) :
    Γ.gaussMap (Γ.pos t) = Γ.normal t := by
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊t / Γ.length⌋
    set t₀ := t - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := by
      have h1 : (q : ℝ) * Γ.length ≤ t := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
      have h2 : t < ((q : ℝ) + 1) * Γ.length :=
        (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hpos : Γ.pos t = Γ.pos t₀ := by
      have h := Γ.pos_shift_int hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    have hang : Γ.angle t = Γ.angle t₀ + (q : ℝ) * (2 * Real.pi) := by
      have h := Γ.angle_shift_int hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = t by dsimp [t₀]; ring] at h
    rw [hpos, Γ.gaussMap_pos ht₀, normal_def, normal_def, normalVec_def, normalVec_def, hang,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have htI : t ∈ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using ht
    exact Γ.gaussMap_pos htI

private lemma turningMeasure_ball_midpoint_local {a b : ℝ} (hsub : Set.Icc a b ⊆ Γ.paramDomain)
    (hab : a ≤ b) (hlen : b - a ≤ 8 * Γ.structuralRadius) :
    Γ.pos ((a + b) / 2) ∈ Γ.carrier ∧
      (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos ((a + b) / 2)) ((b - a) / 2))).toReal =
        Γ.angle b - Γ.angle a := by
  set y := (a + b) / 2
  set ρ := (b - a) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ4 : ρ ≤ 4 * Γ.structuralRadius := by dsimp [ρ]; linarith
  by_cases hc : Γ.isClosed = true
  · set q : ℤ := ⌊y / Γ.length⌋
    set t₀ := y - (q : ℝ) * Γ.length
    have ht₀ : t₀ ∈ Set.Icc 0 Γ.length := by
      have h1 : (q : ℝ) * Γ.length ≤ y := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
      have h2 : y < ((q : ℝ) + 1) * Γ.length :=
        (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
      exact ⟨by linarith, by linarith⟩
    have hpos_eq : Γ.pos y = Γ.pos t₀ := by
      have h := Γ.pos_shift_int hc q t₀
      rwa [show t₀ + (q : ℝ) * Γ.length = y by dsimp [t₀]; ring] at h
    refine ⟨by rw [hpos_eq, carrier_def]; exact ⟨t₀, ht₀, rfl⟩, ?_⟩
    rw [hpos_eq, Γ.turningMeasure_intrinsicBall_toReal_eq ht₀ hρ0 hρ4]
    simp only [hc, ↓reduceIte]
    have hsh : ∀ u, Γ.angle (u - (q : ℝ) * Γ.length) =
        Γ.angle u - (q : ℝ) * (2 * Real.pi) := by
      intro u
      have h := Γ.angle_shift_int hc (-q) u
      push_cast at h
      rw [show u - (q : ℝ) * Γ.length = u + -(q : ℝ) * Γ.length by ring, h]; ring
    have hadd : t₀ + ρ = b - (q : ℝ) * Γ.length := by dsimp [t₀, y, ρ]; ring
    have hsub' : t₀ - ρ = a - (q : ℝ) * Γ.length := by dsimp [t₀, y, ρ]; ring
    rw [hadd, hsub', hsh b, hsh a]; ring
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    have habI : Set.Icc a b ⊆ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hsub
    have hy : y ∈ Set.Icc 0 Γ.length := habI ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have ha0 : 0 ≤ a := (habI ⟨le_rfl, hab⟩).1
    have hbL : b ≤ Γ.length := (habI ⟨hab, le_rfl⟩).2
    refine ⟨by rw [carrier_def]; exact ⟨y, hy, rfl⟩, ?_⟩
    rw [Γ.turningMeasure_intrinsicBall_toReal_eq hy hρ0 hρ4]
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have h1 : y + ρ = b := by dsimp [y, ρ]; ring
    have h2 : y - ρ = a := by dsimp [y, ρ]; ring
    rw [h1, h2, min_eq_right hbL, max_eq_right ha0]

/-! ### 2. Normal-Image Diameter and Product Linearization (`lem:product-linearization`) -/

/-- Comparability of the normal-image diameter `Metric.diam (Γ.normal '' Set.Icc a b)` with the
total angular turning `Γ.angle b - Γ.angle a` on any subarc of angular range at most `π`. -/
lemma normal_diam_bounds {a b : ℝ} (hsub : Set.Icc a b ⊆ Γ.paramDomain)
    (hab : a ≤ b) (hang : Γ.angle b - Γ.angle a ≤ Real.pi) :
    (2 / Real.pi) * (Γ.angle b - Γ.angle a) ≤ Metric.diam (Γ.normal '' Set.Icc a b) ∧
      Metric.diam (Γ.normal '' Set.Icc a b) ≤ Γ.angle b - Γ.angle a := by
  have hmono := Γ.strictMonoOn_angle.monotoneOn
  have hdiff_nn : 0 ≤ Γ.angle b - Γ.angle a :=
    sub_nonneg.mpr (hmono (hsub ⟨le_rfl, hab⟩) (hsub ⟨hab, le_rfl⟩) hab)
  have hbdd : Bornology.IsBounded (Γ.normal '' Set.Icc a b) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨1, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    simp [normal_def]
  constructor
  · have hmem_a : Γ.normal a ∈ Γ.normal '' Set.Icc a b := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
    have hmem_b : Γ.normal b ∈ Γ.normal '' Set.Icc a b := ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    have hdist : dist (Γ.normal b) (Γ.normal a) ≤ Metric.diam (Γ.normal '' Set.Icc a b) :=
      Metric.dist_le_diam_of_mem hbdd hmem_b hmem_a
    rw [dist_eq_norm, normal_def, normal_def] at hdist
    have hbd := norm_normalVec_sub_bounds (θ₁ := Γ.angle b) (θ₂ := Γ.angle a)
      (by rwa [abs_of_nonneg hdiff_nn])
    rw [abs_of_nonneg hdiff_nn] at hbd
    exact hbd.1.trans hdist
  · refine Metric.diam_le_of_forall_dist_le hdiff_nn ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm, normal_def, normal_def]
    have hu1 : Γ.angle a ≤ Γ.angle u := hmono (hsub ⟨le_rfl, hab⟩) (hsub hu) hu.1
    have hu2 : Γ.angle u ≤ Γ.angle b := hmono (hsub hu) (hsub ⟨hab, le_rfl⟩) hu.2
    have hv1 : Γ.angle a ≤ Γ.angle v := hmono (hsub ⟨le_rfl, hab⟩) (hsub hv) hv.1
    have hv2 : Γ.angle v ≤ Γ.angle b := hmono (hsub hv) (hsub ⟨hab, le_rfl⟩) hv.2
    have habs_uv : |Γ.angle u - Γ.angle v| ≤ Γ.angle b - Γ.angle a := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hbd := norm_normalVec_sub_bounds (θ₁ := Γ.angle u) (θ₂ := Γ.angle v)
      (habs_uv.trans hang)
    exact hbd.2.trans habs_uv

/-- Exact integral formula for the normal component of `Γ.pos t - Γ.pos t₀` relative to
`Γ.normal t₀`. -/
lemma inner_normal_pos_sub_eq_integral {a b t₀ t : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain)
    (ht₀ : t₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ⟪Γ.pos t - Γ.pos t₀, Γ.normal t₀⟫_ℝ =
      ∫ u in t₀..t, Real.sin (Γ.angle u - Γ.angle t₀) := by
  have hfun : (fun u ↦ ⟪Γ.tangent u, Γ.normal t₀⟫_ℝ) =
      fun u ↦ Real.sin (Γ.angle u - Γ.angle t₀) := by
    ext u
    rw [tangent_def, normal_def, inner_unitVec_normalVec_eq_sin]
  rcases le_total t₀ t with hle | hle
  · have h1 := Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc ht₀.1 ht.2).trans hsub) hle
      (Γ.normal t₀)
    rwa [hfun] at h1
  · have h1 := Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc ht.1 ht₀.2).trans hsub) hle
      (Γ.normal t₀)
    rw [hfun] at h1
    have hneg : Γ.pos t - Γ.pos t₀ = -(Γ.pos t₀ - Γ.pos t) := by abel
    rw [hneg, inner_neg_left, h1, intervalIntegral.integral_symm, neg_neg]

/-- Lemma `lem:product-linearization` (turning form): the distance from any point on `γ([a, b])`
to the tangent line at `t₀ ∈ [a, b]` is bounded by `(b - a) * (Γ.angle b - Γ.angle a)`. -/
lemma product_implies_linearization {a b t₀ : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hab : a ≤ b) (ht₀ : t₀ ∈ Set.Icc a b) :
    ∀ t ∈ Set.Icc a b,
      Γ.tangentLineDist (Γ.pos t) (Γ.pos t₀) ≤ (b - a) * (Γ.angle b - Γ.angle a) := by
  intro t ht
  rw [Γ.tangentLineDist_eq_abs_inner_normal, Γ.gaussMap_pos_of_mem_paramDomain (hsub ht₀),
    Γ.inner_normal_pos_sub_eq_integral hsub ht₀ ht]
  have hmono := Γ.strictMonoOn_angle.monotoneOn
  have hbd : ∀ u ∈ Set.uIoc t₀ t,
      ‖Real.sin (Γ.angle u - Γ.angle t₀)‖ ≤ Γ.angle b - Γ.angle a := by
    intro u hu
    have huI : u ∈ Set.Icc a b := by
      rcases le_total t₀ t with hle | hle
      · rw [Set.uIoc_of_le hle] at hu
        exact ⟨ht₀.1.trans hu.1.le, hu.2.trans ht.2⟩
      · rw [Set.uIoc_of_ge hle] at hu
        exact ⟨ht.1.trans hu.1.le, hu.2.trans ht₀.2⟩
    rw [Real.norm_eq_abs]
    have hu1 : Γ.angle a ≤ Γ.angle u := hmono (hsub ⟨le_rfl, hab⟩) (hsub huI) huI.1
    have hu2 : Γ.angle u ≤ Γ.angle b := hmono (hsub huI) (hsub ⟨hab, le_rfl⟩) huI.2
    have ht1 : Γ.angle a ≤ Γ.angle t₀ := hmono (hsub ⟨le_rfl, hab⟩) (hsub ht₀) ht₀.1
    have ht2 : Γ.angle t₀ ≤ Γ.angle b := hmono (hsub ht₀) (hsub ⟨hab, le_rfl⟩) ht₀.2
    calc |Real.sin (Γ.angle u - Γ.angle t₀)|
        ≤ |Γ.angle u - Γ.angle t₀| := Real.abs_sin_le_abs
      _ ≤ Γ.angle b - Γ.angle a := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hint
  have habs_tt₀ : |t - t₀| ≤ b - a := by
    rw [abs_le]; exact ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
  have hdiff_nn : 0 ≤ Γ.angle b - Γ.angle a :=
    sub_nonneg.mpr (hmono (hsub ⟨le_rfl, hab⟩) (hsub ⟨hab, le_rfl⟩) hab)
  calc |∫ u in t₀..t, Real.sin (Γ.angle u - Γ.angle t₀)|
      ≤ (Γ.angle b - Γ.angle a) * |t - t₀| := hint
    _ ≤ (Γ.angle b - Γ.angle a) * (b - a) := mul_le_mul_of_nonneg_left habs_tt₀ hdiff_nn
    _ = (b - a) * (Γ.angle b - Γ.angle a) := mul_comm _ _

/-- Lemma `lem:product-linearization` (normal-diameter form): on an arc of angular range at most
`π`, the tangent-line distance is bounded by `(π / 2) * (b - a) * diam (Γ.normal '' [a, b])`. -/
lemma product_implies_linearization_diam {a b t₀ : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hab : a ≤ b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hang : Γ.angle b - Γ.angle a ≤ Real.pi) :
    ∀ t ∈ Set.Icc a b,
      Γ.tangentLineDist (Γ.pos t) (Γ.pos t₀) ≤
        (Real.pi / 2) * (b - a) * Metric.diam (Γ.normal '' Set.Icc a b) := by
  intro t ht
  have h1 := Γ.product_implies_linearization hsub hab ht₀ t ht
  have h2 := (Γ.normal_diam_bounds hsub hab hang).1
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h3 : Γ.angle b - Γ.angle a ≤ (Real.pi / 2) * Metric.diam (Γ.normal '' Set.Icc a b) := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.pi / 2 by positivity)
    have hcancel : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
    rwa [← mul_assoc, hcancel, one_mul] at this
  calc Γ.tangentLineDist (Γ.pos t) (Γ.pos t₀)
      ≤ (b - a) * (Γ.angle b - Γ.angle a) := h1
    _ ≤ (b - a) * ((Real.pi / 2) * Metric.diam (Γ.normal '' Set.Icc a b)) :=
        mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hab)
    _ = (Real.pi / 2) * (b - a) * Metric.diam (Γ.normal '' Set.Icc a b) := by ring

/-- Lemma `lem:product-linearization` (tangential rectangle inclusion): if
`(b - a) * (Γ.angle b - Γ.angle a) ≤ C₁ * δ`, then `γ([a, b])` is contained in the tangential
rectangle `Γ.tangentialRect a b δ (max 1 (C₁ / 2))`. -/
lemma subarc_subset_tangentialRect {a b δ C₁ : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hprod : (b - a) * (Γ.angle b - Γ.angle a) ≤ C₁ * δ) :
    Γ.pos '' Set.Icc a b ⊆ Γ.tangentialRect a b δ (max 1 (C₁ / 2)) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [tangentialRect_def, Set.mem_ofPred_eq]
  set t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Icc a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  set x := ⟪Γ.pos t - Γ.pos t₀, Γ.tangent t₀⟫_ℝ
  set y := ⟪Γ.pos t - Γ.pos t₀, Γ.normal t₀⟫_ℝ
  refine ⟨x, y, ?_, ?_, ?_⟩
  · have hx_int : x = ∫ u in t₀..t, ⟪Γ.tangent u, Γ.tangent t₀⟫_ℝ := by
      rcases le_total t₀ t with hle | hle
      · exact Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc ht₀.1 ht.2).trans hsub) hle _
      · have h1 := Γ.inner_pos_sub_eq_integral ((Set.Icc_subset_Icc ht.1 ht₀.2).trans hsub) hle
          (Γ.tangent t₀)
        have hneg : Γ.pos t - Γ.pos t₀ = -(Γ.pos t₀ - Γ.pos t) := by abel
        dsimp [x]
        rw [hneg, inner_neg_left, h1, intervalIntegral.integral_symm, neg_neg]
    have hx_bd : |x| ≤ |t - t₀| := by
      rw [hx_int]
      have h1 : ∀ u ∈ Set.uIoc t₀ t, ‖⟪Γ.tangent u, Γ.tangent t₀⟫_ℝ‖ ≤ 1 := by
        intro u _
        rw [tangent_def, tangent_def, inner_unitVec_unitVec_eq_cos, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const h1
      rw [Real.norm_eq_abs, one_mul] at hint
      exact hint
    have habs_tt₀ : |t - t₀| ≤ b - a := by
      rw [abs_le]; exact ⟨by dsimp [t₀]; linarith [ht.1], by dsimp [t₀]; linarith [ht.2]⟩
    have hA1 : 1 ≤ max 1 (C₁ / 2) := le_max_left _ _
    nlinarith
  · have hy_eq : |y| = Γ.tangentLineDist (Γ.pos t) (Γ.pos t₀) := by
      rw [Γ.tangentLineDist_eq_abs_inner_normal, Γ.gaussMap_pos_of_mem_paramDomain (hsub ht₀)]
    have hy_bd := Γ.product_implies_linearization hsub hab ht₀ t ht
    have hA2 : C₁ ≤ 2 * max 1 (C₁ / 2) := by
      have := le_max_right (1 : ℝ) (C₁ / 2)
      linarith
    calc |y| = Γ.tangentLineDist (Γ.pos t) (Γ.pos t₀) := hy_eq
      _ ≤ (b - a) * (Γ.angle b - Γ.angle a) := hy_bd
      _ ≤ C₁ * δ := hprod
      _ ≤ 2 * max 1 (C₁ / 2) * δ := mul_le_mul_of_nonneg_right hA2 hδ
  · ext i
    fin_cases i
    · change (Γ.pos t) 0 = (Γ.pos t₀ + x • Γ.tangent t₀ + y • Γ.normal t₀) 0
      simp only [x, y, tangent_def, normal_def, unitVec_def, normalVec_def, inner_fin2,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planeVec_zero, planeVec_one]
      have hsc := Real.sin_sq_add_cos_sq (Γ.angle t₀)
      linear_combination -((Γ.pos t) 0 - (Γ.pos t₀) 0) * hsc
    · change (Γ.pos t) 1 = (Γ.pos t₀ + x • Γ.tangent t₀ + y • Γ.normal t₀) 1
      simp only [x, y, tangent_def, normal_def, unitVec_def, normalVec_def, inner_fin2,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planeVec_zero, planeVec_one]
      have hsc := Real.sin_sq_add_cos_sq (Γ.angle t₀)
      linear_combination -((Γ.pos t) 1 - (Γ.pos t₀) 1) * hsc

/-! ### 3. Linearization under Doubling (`prop:linearization-doubling`) -/

/-- Proposition `prop:linearization-doubling` (forward orientation): under local doubling of
$\mu_\kappa$ with constant $D$, on any subarc $[a, b] \subseteq \Gamma.\mathrm{paramDomain}$ of
length at most $r_*(\Gamma)$, the endpoint normal deviation from the initial tangent satisfies
$\mathrm{dist}(\gamma(b), \gamma(a) + \mathbb{R} T(a)) \asymp_D (b - a)(\theta(b) - \theta(a))$.
-/
lemma linearization_under_doubling {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {a b : ℝ},
      Set.Icc a b ⊆ Γ.paramDomain → a ≤ b → b - a ≤ Γ.structuralRadius →
      c₁ * (b - a) * (Γ.angle b - Γ.angle a) ≤ Γ.tangentLineDist (Γ.pos b) (Γ.pos a) ∧
        Γ.tangentLineDist (Γ.pos b) (Γ.pos a) ≤ c₂ * (b - a) * (Γ.angle b - Γ.angle a) := by
  obtain ⟨c_dbl, hc_pos, hsub_dbl_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_subarcs
      ((Γ.isLocallyDoubling_iff D).mp hD).1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨c_dbl / Real.pi, div_pos hc_pos Real.pi_pos, 1, one_pos,
    fun {a b} hsub hab hlen ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have hmono := Γ.strictMonoOn_angle.monotoneOn
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hang_pi4 : Γ.angle b - Γ.angle a ≤ Real.pi / 4 := by
      have habs : |b - a| < 8 * Γ.structuralRadius := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith [Γ.structuralRadius_pos]
      have h := Γ.abs_angle_sub_le_pi_div_four (hsub hb_mem) (hsub ha_mem) habs
      rwa [abs_of_nonneg (sub_nonneg.mpr (hmono (hsub ha_mem) (hsub hb_mem) hab))] at h
    have hcont_sin : ContinuousOn (fun u ↦ Real.sin (Γ.angle u - Γ.angle a)) (Set.Icc a b) :=
      Real.continuous_sin.comp_continuousOn
        ((Γ.continuousOn_angle.mono hsub).sub continuousOn_const)
    have hsin_ge : ∀ u ∈ Set.Icc a b,
        (2 / Real.pi) * (Γ.angle u - Γ.angle a) ≤ Real.sin (Γ.angle u - Γ.angle a) := by
      intro u hu
      have hnn : 0 ≤ Γ.angle u - Γ.angle a :=
        sub_nonneg.mpr (hmono (hsub ha_mem) (hsub hu) hu.1)
      have hle : Γ.angle u - Γ.angle a ≤ Real.pi / 2 := by
        have := hmono (hsub hu) (hsub hb_mem) hu.2
        linarith [Real.pi_pos]
      exact Real.mul_le_sin hnn hle
    have hsin_nn : ∀ u ∈ Set.Icc a b, 0 ≤ Real.sin (Γ.angle u - Γ.angle a) := by
      intro u hu
      have hnn : 0 ≤ Γ.angle u - Γ.angle a :=
        sub_nonneg.mpr (hmono (hsub ha_mem) (hsub hu) hu.1)
      exact le_trans (mul_nonneg (by positivity) hnn) (hsin_ge u hu)
    set mid := (a + b) / 2
    have hmid_mem : mid ∈ Set.Icc a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hhalf : c_dbl * (Γ.angle b - Γ.angle a) ≤ Γ.angle mid - Γ.angle a :=
      hsub_dbl_all Γ hD hsub le_rfl (by dsimp [mid]; linarith) (by dsimp [mid]; linarith) hlen
        (by dsimp [mid]; linarith)
    have hint1 : IntervalIntegrable (fun u ↦ Real.sin (Γ.angle u - Γ.angle a)) volume a mid := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by dsimp [mid]; linarith)]
      exact hcont_sin.mono (Set.Icc_subset_Icc_right (by dsimp [mid]; linarith))
    have hint2 : IntervalIntegrable (fun u ↦ Real.sin (Γ.angle u - Γ.angle a)) volume mid b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by dsimp [mid]; linarith)]
      exact hcont_sin.mono (Set.Icc_subset_Icc_left (by dsimp [mid]; linarith))
    have hge1 : 0 ≤ ∫ u in a..mid, Real.sin (Γ.angle u - Γ.angle a) :=
      intervalIntegral.integral_nonneg (by dsimp [mid]; linarith)
        (fun u hu ↦ hsin_nn u ⟨hu.1, hu.2.trans hmid_mem.2⟩)
    have hge2 : (c_dbl / Real.pi) * (b - a) * (Γ.angle b - Γ.angle a) ≤
        ∫ u in mid..b, Real.sin (Γ.angle u - Γ.angle a) := by
      calc (c_dbl / Real.pi) * (b - a) * (Γ.angle b - Γ.angle a)
          = ∫ _u in mid..b, ((2 / Real.pi) * (c_dbl * (Γ.angle b - Γ.angle a))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              dsimp [mid]; ring
        _ ≤ ∫ u in mid..b, Real.sin (Γ.angle u - Γ.angle a) := by
              apply intervalIntegral.integral_mono_on (by dsimp [mid]; linarith)
                intervalIntegrable_const hint2
              intro u hu
              have huI : u ∈ Set.Icc a b := ⟨hmid_mem.1.trans hu.1, hu.2⟩
              have hle_u : Γ.angle mid - Γ.angle a ≤ Γ.angle u - Γ.angle a :=
                sub_le_sub_right (hmono (hsub hmid_mem) (hsub huI) hu.1) _
              calc (2 / Real.pi) * (c_dbl * (Γ.angle b - Γ.angle a))
                  ≤ (2 / Real.pi) * (Γ.angle u - Γ.angle a) :=
                    mul_le_mul_of_nonneg_left (hhalf.trans hle_u) (by positivity)
                _ ≤ Real.sin (Γ.angle u - Γ.angle a) := hsin_ge u huI
    have htot : (c_dbl / Real.pi) * (b - a) * (Γ.angle b - Γ.angle a) ≤
        ∫ u in a..b, Real.sin (Γ.angle u - Γ.angle a) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith
    rw [Γ.tangentLineDist_eq_abs_inner_normal, Γ.gaussMap_pos_of_mem_paramDomain (hsub ha_mem),
      Γ.inner_normal_pos_sub_eq_integral hsub ha_mem hb_mem]
    exact htot.trans (le_abs_self _)
  · rw [one_mul]
    exact Γ.product_implies_linearization hsub hab ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩

/-- Proposition `prop:linearization-doubling` (reversed orientation): under local doubling of
$\mu_\kappa$ with constant $D$, on any subarc $[a, b] \subseteq \Gamma.\mathrm{paramDomain}$ of
length at most $r_*(\Gamma)$, the initial-point normal deviation from the terminal tangent
satisfies $\mathrm{dist}(\gamma(a), \gamma(b) + \mathbb{R} T(b)) \asymp_D
(b - a)(\theta(b) - \theta(a))$. -/
lemma linearization_under_doubling_rev {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {a b : ℝ},
      Set.Icc a b ⊆ Γ.paramDomain → a ≤ b → b - a ≤ Γ.structuralRadius →
      c₁ * (b - a) * (Γ.angle b - Γ.angle a) ≤ Γ.tangentLineDist (Γ.pos a) (Γ.pos b) ∧
        Γ.tangentLineDist (Γ.pos a) (Γ.pos b) ≤ c₂ * (b - a) * (Γ.angle b - Γ.angle a) := by
  obtain ⟨c_dbl, hc_pos, hsub_dbl_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_subarcs
      ((Γ.isLocallyDoubling_iff D).mp hD).1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨c_dbl / Real.pi, div_pos hc_pos Real.pi_pos, 1, one_pos,
    fun {a b} hsub hab hlen ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · have hmono := Γ.strictMonoOn_angle.monotoneOn
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hang_pi4 : Γ.angle b - Γ.angle a ≤ Real.pi / 4 := by
      have habs : |b - a| < 8 * Γ.structuralRadius := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith [Γ.structuralRadius_pos]
      have h := Γ.abs_angle_sub_le_pi_div_four (hsub hb_mem) (hsub ha_mem) habs
      rwa [abs_of_nonneg (sub_nonneg.mpr (hmono (hsub ha_mem) (hsub hb_mem) hab))] at h
    have hcont_sin : ContinuousOn (fun u ↦ Real.sin (Γ.angle b - Γ.angle u)) (Set.Icc a b) :=
      Real.continuous_sin.comp_continuousOn
        (continuousOn_const.sub (Γ.continuousOn_angle.mono hsub))
    have hsin_ge : ∀ u ∈ Set.Icc a b,
        (2 / Real.pi) * (Γ.angle b - Γ.angle u) ≤ Real.sin (Γ.angle b - Γ.angle u) := by
      intro u hu
      have hnn : 0 ≤ Γ.angle b - Γ.angle u :=
        sub_nonneg.mpr (hmono (hsub hu) (hsub hb_mem) hu.2)
      have hle : Γ.angle b - Γ.angle u ≤ Real.pi / 2 := by
        have := hmono (hsub ha_mem) (hsub hu) hu.1
        linarith [Real.pi_pos]
      exact Real.mul_le_sin hnn hle
    have hsin_nn : ∀ u ∈ Set.Icc a b, 0 ≤ Real.sin (Γ.angle b - Γ.angle u) := by
      intro u hu
      have hnn : 0 ≤ Γ.angle b - Γ.angle u :=
        sub_nonneg.mpr (hmono (hsub hu) (hsub hb_mem) hu.2)
      exact le_trans (mul_nonneg (by positivity) hnn) (hsin_ge u hu)
    set mid := (a + b) / 2
    have hmid_mem : mid ∈ Set.Icc a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hhalf : c_dbl * (Γ.angle b - Γ.angle a) ≤ Γ.angle b - Γ.angle mid :=
      hsub_dbl_all Γ hD hsub (by dsimp [mid]; linarith) (by dsimp [mid]; linarith) le_rfl hlen
        (by dsimp [mid]; linarith)
    have hint1 : IntervalIntegrable (fun u ↦ Real.sin (Γ.angle b - Γ.angle u)) volume a mid := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by dsimp [mid]; linarith)]
      exact hcont_sin.mono (Set.Icc_subset_Icc_right (by dsimp [mid]; linarith))
    have hint2 : IntervalIntegrable (fun u ↦ Real.sin (Γ.angle b - Γ.angle u)) volume mid b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by dsimp [mid]; linarith)]
      exact hcont_sin.mono (Set.Icc_subset_Icc_left (by dsimp [mid]; linarith))
    have hge2 : 0 ≤ ∫ u in mid..b, Real.sin (Γ.angle b - Γ.angle u) :=
      intervalIntegral.integral_nonneg (by dsimp [mid]; linarith)
        (fun u hu ↦ hsin_nn u ⟨hmid_mem.1.trans hu.1, hu.2⟩)
    have hge1 : (c_dbl / Real.pi) * (b - a) * (Γ.angle b - Γ.angle a) ≤
        ∫ u in a..mid, Real.sin (Γ.angle b - Γ.angle u) := by
      calc (c_dbl / Real.pi) * (b - a) * (Γ.angle b - Γ.angle a)
          = ∫ _u in a..mid, ((2 / Real.pi) * (c_dbl * (Γ.angle b - Γ.angle a))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              dsimp [mid]; ring
        _ ≤ ∫ u in a..mid, Real.sin (Γ.angle b - Γ.angle u) := by
              apply intervalIntegral.integral_mono_on (by dsimp [mid]; linarith)
                intervalIntegrable_const hint1
              intro u hu
              have huI : u ∈ Set.Icc a b := ⟨hu.1, hu.2.trans hmid_mem.2⟩
              have hle_u : Γ.angle b - Γ.angle mid ≤ Γ.angle b - Γ.angle u :=
                sub_le_sub_left (hmono (hsub huI) (hsub hmid_mem) hu.2) _
              calc (2 / Real.pi) * (c_dbl * (Γ.angle b - Γ.angle a))
                  ≤ (2 / Real.pi) * (Γ.angle b - Γ.angle u) :=
                    mul_le_mul_of_nonneg_left (hhalf.trans hle_u) (by positivity)
                _ ≤ Real.sin (Γ.angle b - Γ.angle u) := hsin_ge u huI
    have htot : (c_dbl / Real.pi) * (b - a) * (Γ.angle b - Γ.angle a) ≤
        ∫ u in a..b, Real.sin (Γ.angle b - Γ.angle u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith
    have hrew : ∫ u in b..a, Real.sin (Γ.angle u - Γ.angle b) =
        ∫ u in a..b, Real.sin (Γ.angle b - Γ.angle u) := by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      congr 1; ext u; rw [← Real.sin_neg, neg_sub]
    rw [Γ.tangentLineDist_eq_abs_inner_normal, Γ.gaussMap_pos_of_mem_paramDomain (hsub hb_mem),
      Γ.inner_normal_pos_sub_eq_integral hsub hb_mem ha_mem, hrew]
    exact htot.trans (le_abs_self _)
  · rw [one_mul]
    exact Γ.product_implies_linearization hsub hab ⟨hab, le_rfl⟩ a ⟨le_rfl, hab⟩

/-! ### 4. Tangential Maximality of the Terminal Scale (`prop:maximal-tangential-scale`) -/

/-- Upper bound `Γ.linearizationDefect ξ r ≤ 2 * Γ.terminalProd ξ r` on the structural range
(valid for any convex $C^2$ curve without assuming doubling). -/
lemma linearizationDefect_le_two_mul_terminalProd {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ Γ.carrier) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ Γ.structuralRadius) :
    Γ.linearizationDefect ξ r ≤ 2 * Γ.terminalProd ξ r := by
  set t := Γ.paramOf ξ
  have ht : t ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
  have hpos_t : Γ.pos t = ξ := Γ.pos_paramOf hξ
  rw [linearizationDefect_def]
  have hne : ((fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r).Nonempty := by
    refine ⟨Γ.tangentLineDist ξ ξ, ξ, ?_, rfl⟩
    rw [intrinsicBall_def, Set.mem_ofPred_eq, intrinsicDist_def, paramDist_self]
    exact ⟨hξ, hr0⟩
  refine csSup_le hne ?_
  rintro _ ⟨η, hη, rfl⟩
  rw [← hpos_t, Γ.intrinsicBall_pos_eq_image ht] at hη
  rcases hη with ⟨s, hs_ball, rfl⟩
  rw [terminalProd_def, ← hpos_t, Γ.turningMeasure_intrinsicBall_toReal_eq ht hr0.le
    (by linarith [Γ.structuralRadius_pos])]
  by_cases hc : Γ.isClosed = true
  · simp only [hc, ↓reduceIte]
    have hsI : s ∈ Set.Icc 0 Γ.length := Γ.paramBall_subset_Icc t r hs_ball
    have hdist : Γ.paramDist t s < r := by
      rw [paramBall_def, Set.mem_ofPred_eq] at hs_ball
      exact hs_ball.2
    rw [Γ.paramDist_eq_min_of_closed hc hsI ht] at hdist
    have hdom : Set.Icc (t - r) (t + r) ⊆ Γ.paramDomain := by simp [paramDomain_def, hc]
    have ht_mem : t ∈ Set.Icc (t - r) (t + r) := ⟨by linarith, by linarith⟩
    have hex : ∃ s' ∈ Set.Icc (t - r) (t + r), Γ.pos s' = Γ.pos s := by
      rcases lt_or_ge |s - t| r with h1 | h1
      · rw [abs_lt] at h1
        exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
      · have h2 : Γ.length - |s - t| < r := by
          rcases min_cases |s - t| (Γ.length - |s - t|) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · linarith
          · linarith
        rcases le_total t s with hts | hst
        · have habs : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
          refine ⟨s - Γ.length, ⟨by linarith, by linarith [hsI.2, ht.1]⟩, ?_⟩
          have h := Γ.periodic_pos hc (s - Γ.length)
          simpa [sub_add_cancel] using h.symm
        · have habs : |s - t| = t - s := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
          refine ⟨s + Γ.length, ⟨by linarith [hsI.1, ht.2], by linarith⟩, Γ.periodic_pos hc s⟩
    obtain ⟨s', hs'_mem, hs'_pos⟩ := hex
    rw [← hs'_pos]
    have hlin := Γ.product_implies_linearization hdom (by linarith) ht_mem s' hs'_mem
    calc Γ.tangentLineDist (Γ.pos s') (Γ.pos t)
        ≤ ((t + r) - (t - r)) * (Γ.angle (t + r) - Γ.angle (t - r)) := hlin
      _ = 2 * (r * (Γ.angle (t + r) - Γ.angle (t - r))) := by ring
  · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    rw [Γ.paramBall_eq_of_not_closed (by simp [hcf])] at hs_ball
    set a := max 0 (t - r)
    set b := min Γ.length (t + r)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hbL : b ≤ Γ.length := min_le_left _ _
    have ht_mem : t ∈ Set.Icc a b :=
      ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
    have hs_mem : s ∈ Set.Icc a b :=
      ⟨max_le hs_ball.1.1 hs_ball.2.1.le, le_min hs_ball.1.2 hs_ball.2.2.le⟩
    have hab : a ≤ b := ht_mem.1.trans ht_mem.2
    have hdom : Set.Icc a b ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc ha0 hbL).trans Γ.Icc_subset_paramDomain
    have hlin := Γ.product_implies_linearization hdom hab ht_mem s hs_mem
    have hba_le : b - a ≤ 2 * r := by
      have h1 : t - r ≤ a := le_max_right _ _
      have h2 : b ≤ t + r := min_le_right _ _
      linarith
    have hang_nn : 0 ≤ Γ.angle b - Γ.angle a :=
      sub_nonneg.mpr (Γ.strictMonoOn_angle.monotoneOn (hdom ⟨le_rfl, hab⟩)
        (hdom ⟨hab, le_rfl⟩) hab)
    calc Γ.tangentLineDist (Γ.pos s) (Γ.pos t)
        ≤ (b - a) * (Γ.angle b - Γ.angle a) := hlin
      _ ≤ (2 * r) * (Γ.angle b - Γ.angle a) := mul_le_mul_of_nonneg_right hba_le hang_nn
      _ = 2 * (r * (Γ.angle b - Γ.angle a)) := by ring

/-- Proposition `prop:maximal-tangential-scale`, Part 1: under local doubling of $\mu_\kappa$,
the centered linearization defect $\mathfrak{e}_\Gamma(\xi, r)$ is uniformly comparable to
$r \mu_\kappa(B_\Gamma(\xi, r))$ for all $\xi \in \Gamma$ and $0 < r \le r_*(\Gamma)$. -/
lemma linearizationDefect_asymp_terminalProd {D : ℝ} (hD : Γ.IsLocallyDoubling D) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ξ ∈ Γ.carrier, ∀ r : ℝ,
      0 < r → r ≤ Γ.structuralRadius →
      c₁ * Γ.terminalProd ξ r ≤ Γ.linearizationDefect ξ r ∧
        Γ.linearizationDefect ξ r ≤ c₂ * Γ.terminalProd ξ r := by
  obtain ⟨d₁, hd₁_pos, _, _, hlin_fwd⟩ := Γ.linearization_under_doubling hD
  obtain ⟨d₁', hd₁'_pos, _, _, hlin_rev⟩ := Γ.linearization_under_doubling_rev hD
  obtain ⟨C, hC_pos, hballs_all⟩ :=
    ConvexPlanarCurve.doubling_local_comparison_balls (A := (1 : ℝ) / 4) (lam := (1 : ℝ) / 4)
      ((Γ.isLocallyDoubling_iff D).mp hD).1 (by norm_num)
  have hballs := hballs_all Γ hD
  set d₀ := min d₁ d₁'
  have hd₀_pos : 0 < d₀ := lt_min hd₁_pos hd₁'_pos
  refine ⟨d₀ / (2 * C), by positivity, 2, by norm_num, fun ξ hξ r hr0 hr ↦ ?_⟩
  refine ⟨?_, Γ.linearizationDefect_le_two_mul_terminalProd hξ hr0 hr⟩
  set t := Γ.paramOf ξ
  have ht : t ∈ Set.Icc 0 Γ.length := Γ.paramOf_mem_Icc hξ
  have hpos_t : Γ.pos t = ξ := Γ.pos_paramOf hξ
  have hbdd : BddAbove ((fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r) := by
    refine ⟨2 * Γ.length, ?_⟩
    rintro _ ⟨η', hη', rfl⟩
    dsimp only
    rw [Γ.tangentLineDist_eq_abs_inner_normal]
    have hcs := abs_real_inner_le_norm (η' - ξ) (Γ.gaussMap ξ)
    have hng : ‖Γ.gaussMap ξ‖ = 1 := by simp [gaussMap_def, normal_def]
    rw [hng, mul_one] at hcs
    have hdist_le : ‖η' - ξ‖ ≤ Γ.length := by
      have hξ' := hξ
      rw [carrier_def] at hξ'
      rcases hξ' with ⟨s₁, hs₁, hs₁_eq⟩
      have hη'_car : η' ∈ Γ.carrier := by
        rw [intrinsicBall_def, Set.mem_ofPred_eq] at hη'; exact hη'.1
      rw [carrier_def] at hη'_car
      rcases hη'_car with ⟨s₂, hs₂, rfl⟩
      rw [← hs₁_eq]
      have hlip : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
          |⟪Γ.pos s₂ - Γ.pos s₁, v⟫_ℝ| ≤ |s₂ - s₁| := by
        intro v hv
        rcases le_total s₁ s₂ with h12 | h21
        · rw [Γ.inner_pos_sub_eq_integral
            ((Set.Icc_subset_Icc hs₁.1 hs₂.2).trans Γ.Icc_subset_paramDomain) h12 v]
          have hbd : ∀ u ∈ Set.uIoc s₁ s₂, ‖⟪Γ.tangent u, v⟫_ℝ‖ ≤ 1 := by
            intro u _
            rw [Real.norm_eq_abs]
            calc |⟪Γ.tangent u, v⟫_ℝ| ≤ ‖Γ.tangent u‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ = 1 := by simp [tangent_def, hv]
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
          rwa [Real.norm_eq_abs, one_mul] at hint
        · have hneg : Γ.pos s₂ - Γ.pos s₁ = -(Γ.pos s₁ - Γ.pos s₂) := by abel
          rw [hneg, inner_neg_left, abs_neg,
            Γ.inner_pos_sub_eq_integral
              ((Set.Icc_subset_Icc hs₂.1 hs₁.2).trans Γ.Icc_subset_paramDomain) h21 v]
          have hbd : ∀ u ∈ Set.uIoc s₂ s₁, ‖⟪Γ.tangent u, v⟫_ℝ‖ ≤ 1 := by
            intro u _
            rw [Real.norm_eq_abs]
            calc |⟪Γ.tangent u, v⟫_ℝ| ≤ ‖Γ.tangent u‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ = 1 := by simp [tangent_def, hv]
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
          rw [Real.norm_eq_abs, one_mul, abs_sub_comm] at hint
          exact hint
      by_cases hzero : Γ.pos s₂ - Γ.pos s₁ = 0
      · rw [hzero, norm_zero]; exact Γ.length_pos.le
      · have hnorm_pos : 0 < ‖Γ.pos s₂ - Γ.pos s₁‖ := norm_pos_iff.mpr hzero
        set v := ‖Γ.pos s₂ - Γ.pos s₁‖⁻¹ • (Γ.pos s₂ - Γ.pos s₁)
        have hv : ‖v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have h1 := hlip v hv
        have hinner : ⟪Γ.pos s₂ - Γ.pos s₁, v⟫_ℝ = ‖Γ.pos s₂ - Γ.pos s₁‖ := by
          dsimp [v]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        rw [hinner, abs_of_pos hnorm_pos] at h1
        have habs_le : |s₂ - s₁| ≤ Γ.length := by
          rw [abs_le]; exact ⟨by linarith [hs₂.1, hs₁.2], by linarith [hs₂.2, hs₁.1]⟩
        exact h1.trans habs_le
    linarith [Γ.length_pos]
  have hrange : 2 * max (max ((1 : ℝ) / 4 + 1) ((1 : ℝ) / 4 + 1 / 4))
      (max ((1 : ℝ) / 4) 1) * r ≤ 4 * Γ.structuralRadius := by
    have hmax : max (max ((1 : ℝ) / 4 + 1) ((1 : ℝ) / 4 + 1 / 4)) (max ((1 : ℝ) / 4) 1) =
        5 / 4 := by norm_num
    rw [hmax]; linarith
  have hdist_param : ∀ u ∈ Γ.paramDomain, |u - t| ≤ r / 4 →
      Γ.intrinsicDist ξ (Γ.pos u) ≤ (1 / 4) * r := by
    intro u hu hdu
    rw [← hpos_t]
    by_cases hc : Γ.isClosed = true
    · set q : ℤ := ⌊u / Γ.length⌋
      set u₀ := u - (q : ℝ) * Γ.length
      have hu₀ : u₀ ∈ Set.Icc 0 Γ.length := by
        have h1 : (q : ℝ) * Γ.length ≤ u := (le_div_iff₀ Γ.length_pos).mp (Int.floor_le _)
        have h2 : u < ((q : ℝ) + 1) * Γ.length :=
          (div_lt_iff₀ Γ.length_pos).mp (Int.lt_floor_add_one _)
        exact ⟨by linarith, by linarith⟩
      have hpos_u : Γ.pos u = Γ.pos u₀ := by
        have h := Γ.pos_shift_int hc q u₀
        rwa [show u₀ + (q : ℝ) * Γ.length = u by dsimp [u₀]; ring] at h
      rw [hpos_u, Γ.intrinsicDist_pos ht hu₀]
      have hpd : Γ.paramDist t u₀ = Γ.paramDist t u := by
        have hshift : ∀ k : ℤ, Γ.paramDist t (u₀ + (k : ℝ) * Γ.length) = Γ.paramDist t u₀ := by
          intro k
          induction k using Int.induction_on with
          | zero => simp
          | succ n ih =>
            have hs : u₀ + (((n : ℤ) + 1 : ℤ) : ℝ) * Γ.length =
                (u₀ + ((n : ℤ) : ℝ) * Γ.length) + Γ.length := by push_cast; ring
            rw [hs, Γ.paramDist_add_length_right hc, ih]
          | pred n ih =>
            have h1 := Γ.paramDist_add_length_right hc t
              (u₀ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length)
            have hs : u₀ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Γ.length + Γ.length =
                u₀ + ((-(n : ℤ) : ℤ) : ℝ) * Γ.length := by push_cast; ring
            rw [hs, ih] at h1; exact h1.symm
        have hq := hshift q
        rw [show u₀ + (q : ℝ) * Γ.length = u by dsimp [u₀]; ring] at hq
        exact hq.symm
      rw [hpd]
      exact (Γ.paramDist_le_abs t u).trans (by rw [abs_sub_comm]; linarith)
    · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
      have huI : u ∈ Set.Icc 0 Γ.length := by simpa [paramDomain_def, hcf] using hu
      rw [Γ.intrinsicDist_pos ht huI]
      exact (Γ.paramDist_le_abs t u).trans (by rw [abs_sub_comm]; linarith)
  rcases Γ.exists_oneSided_subarc_of_paramBall ht hr0 hr with ⟨hL_dom, hL_ball⟩ | ⟨hR_dom, hR_ball⟩
  · set a := t - r / 2
    have hsubJ : Set.Icc a t ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc_left (by dsimp [a]; linarith)).trans hL_dom
    have ha_ball : Γ.pos a ∈ Γ.intrinsicBall ξ r := by
      rw [← hpos_t]
      exact hL_ball a ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hmid := Γ.turningMeasure_ball_midpoint_local hsubJ (by dsimp [a]; linarith)
      (by dsimp [a]; linarith)
    have hy_eq : (a + t) / 2 = t - r / 4 := by dsimp [a]; ring
    have hrad_eq : (t - a) / 2 = (1 / 4) * r := by dsimp [a]; ring
    rw [hy_eq, hrad_eq] at hmid
    have hdist_y : Γ.intrinsicDist ξ (Γ.pos (t - r / 4)) ≤ (1 / 4) * r :=
      hdist_param (t - r / 4) (hsubJ ⟨by dsimp [a]; linarith, by linarith⟩)
        (by rw [show t - r / 4 - t = -(r / 4) by ring, abs_neg, abs_of_pos (by positivity)])
    have hcomp := (hballs ξ hξ (Γ.pos (t - r / 4)) hmid.1 r hr0 hdist_y hrange).1
    have hcomp_real : C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
        Γ.angle t - Γ.angle a := by
      have h := ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) hcomp
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hC_pos.le), hmid.2] at h
      exact h
    have hrev := (hlin_rev hsubJ (by dsimp [a]; linarith) (by dsimp [a]; linarith)).1
    have hmem_img : Γ.tangentLineDist (Γ.pos a) ξ ∈
        (fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r := ⟨Γ.pos a, ha_ball, rfl⟩
    rw [linearizationDefect_def, terminalProd_def]
    calc d₀ / (2 * C) * (r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal)
        = d₀ * (t - a) * (C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) := by
            dsimp [a]; field_simp; ring
      _ ≤ d₁' * (t - a) * (Γ.angle t - Γ.angle a) := by
            have h1 : d₀ ≤ d₁' := min_le_right _ _
            have h2 : 0 ≤ C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
              mul_nonneg (inv_nonneg.mpr hC_pos.le) ENNReal.toReal_nonneg
            have h3 : 0 ≤ t - a := by dsimp [a]; linarith
            calc d₀ * (t - a) * (C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal)
                ≤ d₁' * (t - a) * (C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) := by
                  gcongr
              _ ≤ d₁' * (t - a) * (Γ.angle t - Γ.angle a) := by gcongr
      _ ≤ Γ.tangentLineDist (Γ.pos a) (Γ.pos t) := hrev
      _ = Γ.tangentLineDist (Γ.pos a) ξ := by rw [hpos_t]
      _ ≤ sSup ((fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r) :=
            le_csSup hbdd hmem_img
  · set b := t + r / 2
    have hsubJ : Set.Icc t b ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc_right (by dsimp [b]; linarith)).trans hR_dom
    have hb_ball : Γ.pos b ∈ Γ.intrinsicBall ξ r := by
      rw [← hpos_t]
      exact hR_ball b ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have hmid := Γ.turningMeasure_ball_midpoint_local hsubJ (by dsimp [b]; linarith)
      (by dsimp [b]; linarith)
    have hy_eq : (t + b) / 2 = t + r / 4 := by dsimp [b]; ring
    have hrad_eq : (b - t) / 2 = (1 / 4) * r := by dsimp [b]; ring
    rw [hy_eq, hrad_eq] at hmid
    have hdist_y : Γ.intrinsicDist ξ (Γ.pos (t + r / 4)) ≤ (1 / 4) * r :=
      hdist_param (t + r / 4) (hsubJ ⟨by linarith, by dsimp [b]; linarith⟩)
        (by rw [show t + r / 4 - t = r / 4 by ring, abs_of_pos (by positivity)])
    have hcomp := (hballs ξ hξ (Γ.pos (t + r / 4)) hmid.1 r hr0 hdist_y hrange).1
    have hcomp_real : C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal ≤
        Γ.angle b - Γ.angle t := by
      have h := ENNReal.toReal_mono (Γ.turningMeasure_ne_top _) hcomp
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hC_pos.le), hmid.2] at h
      exact h
    have hfwd := (hlin_fwd hsubJ (by dsimp [b]; linarith) (by dsimp [b]; linarith)).1
    have hmem_img : Γ.tangentLineDist (Γ.pos b) ξ ∈
        (fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r := ⟨Γ.pos b, hb_ball, rfl⟩
    rw [linearizationDefect_def, terminalProd_def]
    calc d₀ / (2 * C) * (r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal)
        = d₀ * (b - t) * (C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) := by
            dsimp [b]; field_simp; ring
      _ ≤ d₁ * (b - t) * (Γ.angle b - Γ.angle t) := by
            have h1 : d₀ ≤ d₁ := min_le_left _ _
            have h2 : 0 ≤ C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
              mul_nonneg (inv_nonneg.mpr hC_pos.le) ENNReal.toReal_nonneg
            have h3 : 0 ≤ b - t := by dsimp [b]; linarith
            calc d₀ * (b - t) * (C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal)
                ≤ d₁ * (b - t) * (C⁻¹ * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal) := by
                  gcongr
              _ ≤ d₁ * (b - t) * (Γ.angle b - Γ.angle t) := by gcongr
      _ ≤ Γ.tangentLineDist (Γ.pos b) (Γ.pos t) := hfwd
      _ = Γ.tangentLineDist (Γ.pos b) ξ := by rw [hpos_t]
      _ ≤ sSup ((fun η ↦ Γ.tangentLineDist η ξ) '' Γ.intrinsicBall ξ r) :=
            le_csSup hbdd hmem_img

/-- Proposition `prop:maximal-tangential-scale`, Part 2: under local doubling of $\mu_\kappa$,
for any tolerance $A > 0$ and all $R \ge R_*(\Gamma)$, $\xi \in \Gamma$, the maximal centered
linearization scale $r_{\mathrm{lin}, R}^{(A)}(\xi)$ is comparable to the terminal scale
$r_R(\xi)$. -/
lemma maxLinearizationScale_asymp_terminalScale {D A : ℝ} (hD : Γ.IsLocallyDoubling D)
    (hA : 0 < A) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {R : ℝ}, Γ.terminalThreshold ≤ R → ∀ ξ ∈ Γ.carrier,
      c₁ * Γ.terminalScale R ξ ≤ Γ.maxLinearizationScale A R ξ ∧
        Γ.maxLinearizationScale A R ξ ≤ c₂ * Γ.terminalScale R ξ := by
  obtain ⟨d₁, hd₁_pos, d₂, hd₂_pos, hdef⟩ := Γ.linearizationDefect_asymp_terminalProd hD
  set c₁ := min 1 (A / d₂)
  set c₂ := max 1 (A / d₁)
  have hc₁_pos : 0 < c₁ := lt_min one_pos (div_pos hA hd₂_pos)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun {R} hR ξ hξ ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by linarith [Γ.one_le_terminalThreshold]) hR
  obtain ⟨hr₀_pos, hr₀_le, hprod_eq⟩ := Γ.terminalScale_spec_of_ge hR hξ
  set r₀ := Γ.terminalScale R ξ
  set S := {r : ℝ | 0 < r ∧ r ≤ Γ.structuralRadius ∧ Γ.linearizationDefect ξ r ≤ A * R⁻¹}
  have hbdd : BddAbove S := ⟨Γ.structuralRadius, fun _ hr ↦ hr.2.1⟩
  have hr₁_mem : c₁ * r₀ ∈ S := by
    refine ⟨mul_pos hc₁_pos hr₀_pos, ?_, ?_⟩
    · calc c₁ * r₀ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right (min_le_left _ _) hr₀_pos.le
        _ = r₀ := one_mul _
        _ ≤ Γ.structuralRadius := hr₀_le
    · have hc₁_le1 : c₁ ≤ 1 := min_le_left _ _
      have hr₁_le_r₀ : c₁ * r₀ ≤ r₀ := by nlinarith
      have hmono_mu : (Γ.turningMeasure (Γ.intrinsicBall ξ (c₁ * r₀))).toReal ≤
          (Γ.turningMeasure (Γ.intrinsicBall ξ r₀)).toReal :=
        ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
          (measure_mono (Γ.intrinsicBall_mono hr₁_le_r₀))
      have hprod_le : Γ.terminalProd ξ (c₁ * r₀) ≤ c₁ * R⁻¹ := by
        rw [terminalProd_def]
        calc c₁ * r₀ * (Γ.turningMeasure (Γ.intrinsicBall ξ (c₁ * r₀))).toReal
            ≤ c₁ * r₀ * (Γ.turningMeasure (Γ.intrinsicBall ξ r₀)).toReal :=
              mul_le_mul_of_nonneg_left hmono_mu (mul_nonneg hc₁_pos.le hr₀_pos.le)
          _ = c₁ * Γ.terminalProd ξ r₀ := by rw [terminalProd_def]; ring
          _ = c₁ * R⁻¹ := by rw [hprod_eq]
      have hdef_le := (hdef ξ hξ (c₁ * r₀) (mul_pos hc₁_pos hr₀_pos)
        (hr₁_le_r₀.trans hr₀_le)).2
      calc Γ.linearizationDefect ξ (c₁ * r₀)
          ≤ d₂ * Γ.terminalProd ξ (c₁ * r₀) := hdef_le
        _ ≤ d₂ * (c₁ * R⁻¹) := mul_le_mul_of_nonneg_left hprod_le hd₂_pos.le
        _ = (d₂ * c₁) * R⁻¹ := by ring
        _ ≤ A * R⁻¹ := by
            have h1 : d₂ * c₁ ≤ A := by
              have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (A / d₂)) hd₂_pos.le
              rwa [mul_div_cancel₀ _ hd₂_pos.ne'] at this
            exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hRpos.le)
  rw [maxLinearizationScale_def]
  refine ⟨le_csSup hbdd hr₁_mem, csSup_le ⟨c₁ * r₀, hr₁_mem⟩ ?_⟩
  rintro r ⟨hr_pos, hr_le, hr_def⟩
  rcases le_or_gt r r₀ with hle | hgt
  · calc r ≤ 1 * r₀ := by linarith
      _ ≤ c₂ * r₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀_pos.le
  · have hmono_mu : (Γ.turningMeasure (Γ.intrinsicBall ξ r₀)).toReal ≤
        (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
      ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
        (measure_mono (Γ.intrinsicBall_mono hgt.le))
    have hprod_ge : (r / r₀) * R⁻¹ ≤ Γ.terminalProd ξ r := by
      rw [terminalProd_def]
      calc (r / r₀) * R⁻¹ = (r / r₀) * Γ.terminalProd ξ r₀ := by rw [hprod_eq]
        _ = r * (Γ.turningMeasure (Γ.intrinsicBall ξ r₀)).toReal := by
              rw [terminalProd_def]; field_simp
        _ ≤ r * (Γ.turningMeasure (Γ.intrinsicBall ξ r)).toReal :=
              mul_le_mul_of_nonneg_left hmono_mu hr_pos.le
    have hdef_ge := (hdef ξ hξ r hr_pos hr_le).1
    have hcomb : d₁ * ((r / r₀) * R⁻¹) ≤ A * R⁻¹ :=
      (mul_le_mul_of_nonneg_left hprod_ge hd₁_pos.le).trans (hdef_ge.trans hr_def)
    have hcomb' : d₁ * (r / r₀) ≤ A := by
      have hRinv : 0 < R⁻¹ := inv_pos.mpr hRpos
      have : (d₁ * (r / r₀)) * R⁻¹ ≤ A * R⁻¹ := by linarith
      exact le_of_mul_le_mul_right this hRinv
    have hdiv : r / r₀ ≤ A / d₁ := (le_div_iff₀ hd₁_pos).mpr (by linarith)
    calc r = (r / r₀) * r₀ := by field_simp
      _ ≤ (A / d₁) * r₀ := mul_le_mul_of_nonneg_right hdiv hr₀_pos.le
      _ ≤ c₂ * r₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀_pos.le

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
