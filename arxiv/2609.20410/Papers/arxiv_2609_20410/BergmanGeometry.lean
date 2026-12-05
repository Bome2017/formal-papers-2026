module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bergman Ball Reproducing Kernel, Metric Form, and Möbius Automorphisms

This module formalizes the complex Bergman ball reproducing kernel, Bergman metric sesquilinear
form, orthogonal line projections, and involutive holomorphic Möbius automorphisms on
`Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1` from Section 2.3.1 of Vladimir Jacimovic's preprint
*Maximum Entropy Probability Distributions on Spheres with Fixed Mean Busemann Function and
Holomorphic-Information-Geometric Model of Cognition* (`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.bergmanKernel`, `Papers.arxiv_2609_20410.bergmanKernel_def`,
  `Papers.arxiv_2609_20410.bergmanKernel_self`, and
  `Papers.arxiv_2609_20410.bergmanKernel_conj_symm`: the Bergman reproducing kernel
  `((m + 1) * (1 - ⟪w, z⟫_ℂ) ^ (m + 1))⁻¹`, diagonal evaluation, and Hermitian conjugate symmetry.
* `Papers.arxiv_2609_20410.bergmanMetricForm`,
  `Papers.arxiv_2609_20410.bergmanMetricForm_conj_symm`,
  `Papers.arxiv_2609_20410.bergmanMetricForm_zero_left`, and
  `Papers.arxiv_2609_20410.bergmanMetricForm_self_pos`: the canonical Bergman metric sesquilinear
  form and its positive definiteness on `Metric.ball 0 1` for `1 ≤ m`.
* `Papers.arxiv_2609_20410.bergmanProj`, `Papers.arxiv_2609_20410.bergmanOrthProj`,
  `Papers.arxiv_2609_20410.bergmanMobius`,
  `Papers.arxiv_2609_20410.one_sub_inner_bergmanMobius`,
  `Papers.arxiv_2609_20410.one_sub_norm_sq_bergmanMobius`,
  `Papers.arxiv_2609_20410.bergmanMobius_involutive`, and
  `Papers.arxiv_2609_20410.bergmanJacobian_eq`: orthogonal projections onto `ℂ a`, involutive
  Möbius automorphisms `m_a` of `Metric.ball 0 1`, Rudin's inner-product identity, and the
  Bergman Jacobian identity.
* `Papers.arxiv_2609_20410.bergmanDist`, `Papers.arxiv_2609_20410.bergmanDist_self`,
  `Papers.arxiv_2609_20410.bergmanDist_nonneg`, `Papers.arxiv_2609_20410.bergmanDist_symm`,
  `Papers.arxiv_2609_20410.bergmanDist_bergmanMobius`, and
  `Papers.arxiv_2609_20410.bergmanDist_linearIsometryEquiv`: the Bergman geodesic distance and
  its Möbius and unitary isometry invariance.

## Source correspondence

* `Manuscript.tex`, Section 2.3.1, Eqs. (20)–(24).
-/

@[expose] public section

open Complex
open scoped InnerProductSpace

namespace Papers.arxiv_2609_20410

/-! ### Bergman kernel, metric form, and Möbius automorphisms -/

section BergmanGeometry

/-- The Bergman reproducing kernel on `ℂ^m`,
`K(z, w) = ((m + 1) * (1 - ⟪w, z⟫_ℂ) ^ (m + 1))⁻¹` (equation `\label{Bergman_kernel}`).
In Mathlib's inner product convention `⟪w, z⟫_ℂ = w† z`. -/
noncomputable def bergmanKernel (m : ℕ) (z w : EuclideanSpace ℂ (Fin m)) : ℂ :=
  ((m + 1 : ℂ) * (1 - @inner ℂ _ _ w z) ^ (m + 1))⁻¹

/-- Unfolding lemma for `bergmanKernel`. -/
theorem bergmanKernel_def (m : ℕ) (z w : EuclideanSpace ℂ (Fin m)) :
    bergmanKernel m z w = ((m + 1 : ℂ) * (1 - @inner ℂ _ _ w z) ^ (m + 1))⁻¹ :=
  rfl

/-- Diagonal evaluation of the Bergman kernel:
`bergmanKernel m z z = (((m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1) : ℝ) : ℂ)⁻¹`. -/
theorem bergmanKernel_self (m : ℕ) (z : EuclideanSpace ℂ (Fin m)) :
    bergmanKernel m z z = (((m + 1 : ℝ) * (1 - ‖z‖ ^ 2) ^ (m + 1) : ℝ) : ℂ)⁻¹ := by
  simp only [bergmanKernel, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Conjugate symmetry of the Bergman kernel: `starRingEnd ℂ (K(z, w)) = K(w, z)`. -/
theorem bergmanKernel_conj_symm (m : ℕ) (z w : EuclideanSpace ℂ (Fin m)) :
    starRingEnd ℂ (bergmanKernel m z w) = bergmanKernel m w z := by
  simp only [bergmanKernel, map_inv₀, map_mul, map_pow, map_sub, map_add, map_one,
    Complex.conj_natCast, inner_conj_symm]

/-- Canonical Bergman metric sesquilinear form on `ℂ^m` (matching Remark 5, eq. (576)):
`g_z(u, v) = (m / (1 - ‖z‖²)²) * ((1 - ‖z‖²) ⟪u, v⟫_ℂ + ⟪u, z⟫_ℂ ⟪z, v⟫_ℂ)`. -/
noncomputable def bergmanMetricForm (m : ℕ) (z u v : EuclideanSpace ℂ (Fin m)) : ℂ :=
  ((m : ℂ) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) *
    (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * @inner ℂ _ _ u v + @inner ℂ _ _ u z * @inner ℂ _ _ z v)

/-- Hermitian symmetry of the Bergman metric form. -/
theorem bergmanMetricForm_conj_symm (m : ℕ) (z u v : EuclideanSpace ℂ (Fin m)) :
    starRingEnd ℂ (bergmanMetricForm m z u v) = bergmanMetricForm m z v u := by
  simp only [bergmanMetricForm, map_mul, map_div₀, map_pow, map_add, Complex.conj_natCast,
    Complex.conj_ofReal, inner_conj_symm]
  ring

/-- At the origin `z = 0`, the Bergman metric form reduces to `m` times the standard Hermitian
inner product. -/
theorem bergmanMetricForm_zero_left (m : ℕ) (u v : EuclideanSpace ℂ (Fin m)) :
    bergmanMetricForm m 0 u v = (m : ℂ) * @inner ℂ _ _ u v := by
  simp [bergmanMetricForm]

/-- Positive definiteness of the Bergman metric quadratic form on `Metric.ball 0 1` for `1 ≤ m`. -/
theorem bergmanMetricForm_self_pos {m : ℕ} (hm : 1 ≤ m)
    {z u : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ < 1) (hu : u ≠ 0) :
    0 < (bergmanMetricForm m z u u).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hre : (bergmanMetricForm m z u u).re =
      ((m : ℝ) / (1 - ‖z‖ ^ 2) ^ 2) *
        ((1 - ‖z‖ ^ 2) * ‖u‖ ^ 2 + Complex.normSq (@inner ℂ _ _ z u)) := by
    have h1 : @inner ℂ _ _ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : @inner ℂ _ _ u z * @inner ℂ _ _ z u =
        ((Complex.normSq (@inner ℂ _ _ z u) : ℝ) : ℂ) := by
      have hc : @inner ℂ _ _ u z = starRingEnd ℂ (@inner ℂ _ _ z u) :=
        (inner_conj_symm u z).symm
      rw [hc, mul_comm, Complex.mul_conj]
    simp only [bergmanMetricForm, h1, h2]
    norm_cast
  rw [hre]
  have hnn : 0 ≤ Complex.normSq (@inner ℂ _ _ z u) := Complex.normSq_nonneg _
  positivity

/-- Orthogonal projection of `z` onto the complex line `ℂ a` (equation `\label{Bergman_transf}`):
`P_a z = (⟪a, z⟫_ℂ / ‖a‖²) • a` for `a ≠ 0`, and `0` for `a = 0`. -/
noncomputable def bergmanProj {m : ℕ} (a z : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) :=
  if a = 0 then 0 else (@inner ℂ _ _ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a

/-- Orthogonal complement projection `Q_a z = z - P_a z` onto `(ℂ a)ᗮ`. -/
noncomputable def bergmanOrthProj {m : ℕ} (a z : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) :=
  z - bergmanProj a z

@[simp]
lemma bergmanProj_zero_left {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    bergmanProj (0 : EuclideanSpace ℂ (Fin m)) z = 0 := by
  simp [bergmanProj]

@[simp]
lemma bergmanOrthProj_zero_left {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    bergmanOrthProj (0 : EuclideanSpace ℂ (Fin m)) z = z := by
  simp [bergmanOrthProj]

lemma bergmanProj_add_bergmanOrthProj {m : ℕ} (a z : EuclideanSpace ℂ (Fin m)) :
    bergmanProj a z + bergmanOrthProj a z = z :=
  add_sub_cancel _ _

lemma inner_left_bergmanProj {m : ℕ} (a z : EuclideanSpace ℂ (Fin m)) :
    @inner ℂ _ _ a (bergmanProj a z) = @inner ℂ _ _ a z := by
  by_cases ha : a = 0
  · simp [ha]
  · have hnorm : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr ha)).ne'
    have haa : @inner ℂ _ _ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    simp only [bergmanProj, ha, ↓reduceIte, inner_smul_right, haa, div_mul_cancel₀ _ hnorm]

lemma inner_left_bergmanOrthProj {m : ℕ} (a z : EuclideanSpace ℂ (Fin m)) :
    @inner ℂ _ _ a (bergmanOrthProj a z) = 0 := by
  simp [bergmanOrthProj, inner_sub_right, inner_left_bergmanProj]

lemma inner_bergmanProj_bergmanOrthProj {m : ℕ} (a w z : EuclideanSpace ℂ (Fin m)) :
    @inner ℂ _ _ (bergmanProj a w) (bergmanOrthProj a z) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [bergmanProj, ha, inner_smul_left, inner_left_bergmanOrthProj]

/-- Involutive Möbius automorphism `m_a` of the Bergman ball (equation `\label{Bergman_transf}`):
`m_a(z) = (1 - ⟪a, z⟫_ℂ)⁻¹ • (a - P_a z - √(1 - ‖a‖²) • Q_a z)`. -/
noncomputable def bergmanMobius {m : ℕ} (a z : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) :=
  (1 - @inner ℂ _ _ a z)⁻¹ •
    (a - bergmanProj a z - Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a z)

@[simp]
lemma bergmanMobius_zero_left {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    bergmanMobius (0 : EuclideanSpace ℂ (Fin m)) z = -z := by
  simp [bergmanMobius]

@[simp]
lemma bergmanMobius_zero_right {m : ℕ} (a : EuclideanSpace ℂ (Fin m)) :
    bergmanMobius a 0 = a := by
  simp [bergmanMobius, bergmanProj, bergmanOrthProj]

@[simp]
lemma bergmanMobius_self {m : ℕ} (a : EuclideanSpace ℂ (Fin m)) :
    bergmanMobius a a = 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hPa : bergmanProj a a = a := by simp [bergmanProj, ha0]
    have hQa : bergmanOrthProj a a = 0 := by simp [bergmanOrthProj, hPa]
    simp [bergmanMobius, hPa, hQa]

lemma one_sub_inner_ne_zero {m : ℕ} {a z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - @inner ℂ _ _ a z ≠ 0 := by
  intro h
  have h1 : @inner ℂ _ _ a z = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖@inner ℂ _ _ a z‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  rw [h1, norm_one] at hnorm
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma inner_bergmanMobius_num {m : ℕ} {a w z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) :
    @inner ℂ _ _
        (a - bergmanProj a w - Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a w)
        (a - bergmanProj a z - Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a z) =
      (1 - @inner ℂ _ _ w a) * (1 - @inner ℂ _ _ a z) -
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - @inner ℂ _ _ w z) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hnorm : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
    have haa : @inner ℂ _ _ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hs2 : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      have hs : Real.sqrt (1 - ‖a‖ ^ 2) ^ 2 = 1 - ‖a‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith [norm_nonneg a])
      exact_mod_cast hs
    have h_orth1 : @inner ℂ _ _ a (bergmanOrthProj a z) = 0 := inner_left_bergmanOrthProj a z
    have h_orth2 : @inner ℂ _ _ (bergmanOrthProj a w) a = 0 := by
      rw [← inner_conj_symm, inner_left_bergmanOrthProj, map_zero]
    have h_orth3 : @inner ℂ _ _ (bergmanProj a w) (bergmanOrthProj a z) = 0 :=
      inner_bergmanProj_bergmanOrthProj a w z
    have h_orth4 : @inner ℂ _ _ (bergmanOrthProj a w) (bergmanProj a z) = 0 := by
      rw [← inner_conj_symm, inner_bergmanProj_bergmanOrthProj, map_zero]
    have h_expand :
        @inner ℂ _ _
            (a - bergmanProj a w - Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a w)
            (a - bergmanProj a z - Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a z) =
          @inner ℂ _ _ (a - bergmanProj a w) (a - bergmanProj a z) +
            ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * @inner ℂ _ _ (bergmanOrthProj a w) (bergmanOrthProj a z) := by
      have hsw : Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a w =
          ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • bergmanOrthProj a w :=
        (IsScalarTower.algebraMap_smul ℂ _ _).symm
      have hsz : Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a z =
          ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • bergmanOrthProj a z :=
        (IsScalarTower.algebraMap_smul ℂ _ _).symm
      rw [hsw, hsz]
      calc
        @inner ℂ _ _
            (a - bergmanProj a w - ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • bergmanOrthProj a w)
            (a - bergmanProj a z - ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • bergmanOrthProj a z) =
          (@inner ℂ _ _ a a - @inner ℂ _ _ (bergmanProj a w) a -
              (@inner ℂ _ _ a (bergmanProj a z) -
                @inner ℂ _ _ (bergmanProj a w) (bergmanProj a z))) +
            ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) ^ 2 *
              @inner ℂ _ _ (bergmanOrthProj a w) (bergmanOrthProj a z) := by
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, h_orth1, h_orth2, h_orth3, h_orth4]
          ring
        _ = _ := by rw [hs2, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have h_part1 :
        @inner ℂ _ _ (a - bergmanProj a w) (a - bergmanProj a z) =
          (((‖a‖ ^ 2 : ℝ) : ℂ) - @inner ℂ _ _ w a) *
            (((‖a‖ ^ 2 : ℝ) : ℂ) - @inner ℂ _ _ a z) / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [bergmanProj, ha0, ↓reduceIte, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, haa, map_div₀, Complex.conj_ofReal, inner_conj_symm]
      field_simp [hnorm]
    have h_part2 :
        @inner ℂ _ _ (bergmanOrthProj a w) (bergmanOrthProj a z) =
          @inner ℂ _ _ w z - @inner ℂ _ _ w a * @inner ℂ _ _ a z / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [bergmanOrthProj, bergmanProj, ha0, ↓reduceIte, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, haa, map_div₀, Complex.conj_ofReal, inner_conj_symm]
      field_simp [hnorm]
      ring
    rw [h_expand, h_part1, h_part2, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hnorm]
    ring

/-- Rudin's inner-product transformation identity for Bergman Möbius maps:
`1 - ⟪m_a(w), m_a(z)⟫_ℂ = ((1 - ‖a‖²) * (1 - ⟪w, z⟫_ℂ)) / ((1 - ⟪w, a⟫_ℂ) * (1 - ⟪a, z⟫_ℂ))`. -/
theorem one_sub_inner_bergmanMobius {m : ℕ} {a w z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    1 - @inner ℂ _ _ (bergmanMobius a w) (bergmanMobius a z) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - @inner ℂ _ _ w z) /
        ((1 - @inner ℂ _ _ w a) * (1 - @inner ℂ _ _ a z)) := by
  have hwa : 1 - @inner ℂ _ _ w a ≠ 0 := by
    have h := one_sub_inner_ne_zero ha hw
    intro h0
    apply h
    have hconj : starRingEnd ℂ (1 - @inner ℂ _ _ w a) = 1 - @inner ℂ _ _ a w := by
      simp [inner_conj_symm]
    exact hconj.symm.trans (by rw [h0, map_zero])
  have haz : 1 - @inner ℂ _ _ a z ≠ 0 := one_sub_inner_ne_zero ha hz
  simp only [bergmanMobius, inner_smul_left, inner_smul_right, map_inv₀, map_sub, map_one,
    inner_conj_symm]
  rw [← inv_mul_eq_div, mul_inv, inner_bergmanMobius_num ha]
  field_simp [hwa, haz]
  ring

/-- Identity `\label{phia}` (eq. (485)):
`1 - ‖m_a(z)‖² = (1 - ‖z‖²) * (1 - ‖a‖²) / Complex.normSq (1 - ⟪a, z⟫_ℂ)`. -/
theorem one_sub_norm_sq_bergmanMobius {m : ℕ} {a z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖bergmanMobius a z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ a z) := by
  have h := congr_arg Complex.re (one_sub_inner_bergmanMobius ha hz hz)
  have h1 : (1 - @inner ℂ _ _ (bergmanMobius a z) (bergmanMobius a z)).re =
      1 - ‖bergmanMobius a z‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : 1 - @inner ℂ _ _ z z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hdenom : (1 - @inner ℂ _ _ z a) * (1 - @inner ℂ _ _ a z) =
      ((Complex.normSq (1 - @inner ℂ _ _ a z) : ℝ) : ℂ) := by
    have hconj : 1 - @inner ℂ _ _ z a = starRingEnd ℂ (1 - @inner ℂ _ _ a z) := by
      simp [inner_conj_symm]
    rw [hconj, mul_comm, Complex.mul_conj]
  rw [h1, hdenom, h2, ← ofReal_mul, ← ofReal_div, Complex.ofReal_re] at h
  rw [h, mul_comm]

/-- `bergmanMobius a` maps the open Bergman ball `Metric.ball 0 1` into itself. -/
theorem bergmanMobius_mem_ball {m : ℕ} {a z : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    bergmanMobius a z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at ha hz ⊢
  have h1 : 0 < 1 - ‖bergmanMobius a z‖ ^ 2 := by
    rw [one_sub_norm_sq_bergmanMobius ha hz.le]
    have ha' : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hz' : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hd' : 0 < Complex.normSq (1 - @inner ℂ _ _ a z) :=
      Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hz.le)
    positivity
  nlinarith [norm_nonneg (bergmanMobius a z)]

/-- `bergmanMobius a` maps the boundary sphere `Metric.sphere 0 1` into itself. -/
theorem bergmanMobius_mem_sphere {m : ℕ} {a xi : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hxi : xi ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    bergmanMobius a xi ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at ha
  rw [Metric.mem_sphere, dist_zero_right] at hxi ⊢
  have h1 : 1 - ‖bergmanMobius a xi‖ ^ 2 = 0 := by
    rw [one_sub_norm_sq_bergmanMobius ha hxi.le, hxi]
    simp
  nlinarith [norm_nonneg (bergmanMobius a xi)]

/-- Involutivity of Bergman Möbius automorphisms: `m_a(m_a(z)) = z` for `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem bergmanMobius_involutive {m : ℕ} {a z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    bergmanMobius a (bergmanMobius a z) = z := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hnorm : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
    have haa : @inner ℂ _ _ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have hs2 : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) ^ 2 = 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      have hs : Real.sqrt (1 - ‖a‖ ^ 2) ^ 2 = 1 - ‖a‖ ^ 2 :=
        Real.sq_sqrt (by nlinarith [norm_nonneg a])
      exact_mod_cast hs
    have h1r2_ne : 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by nlinarith [norm_nonneg a] : 1 - ‖a‖ ^ 2 ≠ 0)
    have haz : 1 - @inner ℂ _ _ a z ≠ 0 := one_sub_inner_ne_zero ha hz
    have hsmul (x : EuclideanSpace ℂ (Fin m)) :
        Real.sqrt (1 - ‖a‖ ^ 2) • x = ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) • x :=
      (IsScalarTower.algebraMap_smul ℂ _ x).symm
    set y : EuclideanSpace ℂ (Fin m) := bergmanMobius a z
    have hay : @inner ℂ _ _ a y =
        (1 - @inner ℂ _ _ a z)⁻¹ * (((‖a‖ ^ 2 : ℝ) : ℂ) - @inner ℂ _ _ a z) := by
      dsimp only [y, bergmanMobius]
      rw [hsmul, inner_smul_right, inner_sub_right, inner_sub_right, haa,
        inner_left_bergmanProj, inner_smul_right, inner_left_bergmanOrthProj, mul_zero, sub_zero]
    have h1ay : 1 - @inner ℂ _ _ a y = (1 - @inner ℂ _ _ a z)⁻¹ * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hay]
      field_simp [haz]
      ring
    have hPy : bergmanProj a y = (1 - @inner ℂ _ _ a z)⁻¹ • (a - bergmanProj a z) := by
      simp only [bergmanProj, ha0, ↓reduceIte, hay]
      rw [smul_sub, smul_smul, ← sub_smul]
      congr 1
      field_simp [hnorm, haz]
    have hQy : bergmanOrthProj a y =
        -((1 - @inner ℂ _ _ a z)⁻¹ * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ)) •
          bergmanOrthProj a z := by
      dsimp only [bergmanOrthProj]
      rw [hPy]
      dsimp only [y, bergmanMobius]
      rw [hsmul, ← smul_sub, sub_sub_cancel_left, ← neg_smul, smul_smul, mul_neg, neg_smul,
        ← neg_smul]
      rfl
    have hnum_a :
        a - (1 - @inner ℂ _ _ a z)⁻¹ • (a - bergmanProj a z) =
          ((1 - @inner ℂ _ _ a z)⁻¹ * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ))) • bergmanProj a z := by
      simp only [bergmanProj, ha0, ↓reduceIte]
      have h_lin :
          a - (1 - @inner ℂ _ _ a z)⁻¹ •
              (a - (@inner ℂ _ _ a z / ((‖a‖ ^ 2 : ℝ) : ℂ)) • a) =
            (1 - (1 - @inner ℂ _ _ a z)⁻¹ +
              (1 - @inner ℂ _ _ a z)⁻¹ * (@inner ℂ _ _ a z / ((‖a‖ ^ 2 : ℝ) : ℂ))) • a := by
        rw [add_smul, sub_smul, one_smul, smul_sub, smul_smul]
        abel
      rw [h_lin, smul_smul]
      congr 1
      field_simp [hnorm, haz]
      ring
    have hnum_orth :
        -(((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) •
          (-((1 - @inner ℂ _ _ a z)⁻¹ * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ)) •
            bergmanOrthProj a z)) =
          ((1 - @inner ℂ _ _ a z)⁻¹ * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ))) • bergmanOrthProj a z := by
      rw [neg_smul, smul_neg, neg_neg, smul_smul]
      congr 1
      calc
        ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) *
            ((1 - @inner ℂ _ _ a z)⁻¹ * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ)) =
          (1 - @inner ℂ _ _ a z)⁻¹ * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) ^ 2 := by ring
        _ = (1 - @inner ℂ _ _ a z)⁻¹ * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) := by rw [hs2]
    dsimp only [bergmanMobius]
    rw [h1ay, hPy, hQy, hsmul, sub_eq_add_neg _ (((Real.sqrt _ : ℝ) : ℂ) • _),
      hnum_a, hnum_orth, ← smul_add, bergmanProj_add_bergmanOrthProj]
    exact inv_smul_smul₀ (mul_ne_zero (inv_ne_zero haz) h1r2_ne) z

/-- Jacobian identity for Bergman Möbius transformations (line 488):
`((1 - ‖m_a(z)‖²) / (1 - ‖z‖²)) ^ (m + 1) =
  ((1 - ‖a‖²) / Complex.normSq (1 - ⟪a, z⟫_ℂ)) ^ (m + 1)`. -/
theorem bergmanJacobian_eq (m : ℕ) {a z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ((1 - ‖bergmanMobius a z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ (m + 1) =
      ((1 - ‖a‖ ^ 2) / Complex.normSq (1 - @inner ℂ _ _ a z)) ^ (m + 1) := by
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  congr 1
  rw [one_sub_norm_sq_bergmanMobius ha hz.le]
  field_simp [h1z]

/-- Unitary equivariance of Bergman Möbius maps: for every `ℂ`-linear isometry equivalence `U`,
`m_{U a}(U z) = U (m_a(z))`. -/
theorem bergmanMobius_linearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (a z : EuclideanSpace ℂ (Fin m)) :
    bergmanMobius (U a) (U z) = U (bergmanMobius a z) := by
  have hP : bergmanProj (U a) (U z) = U (bergmanProj a z) := by
    by_cases ha : a = 0
    · simp [ha]
    · have hUa : U a ≠ 0 := fun h ↦ ha (U.injective (by simpa using h))
      simp [bergmanProj, ha, hUa, U.inner_map_map, U.norm_map, map_smul]
  have hQ : bergmanOrthProj (U a) (U z) = U (bergmanOrthProj a z) := by
    simp [bergmanOrthProj, hP, map_sub]
  have hsmul :
      Real.sqrt (1 - ‖a‖ ^ 2) • U (bergmanOrthProj a z) =
        U (Real.sqrt (1 - ‖a‖ ^ 2) • bergmanOrthProj a z) :=
    ((U.toLinearEquiv.restrictScalars ℝ).map_smul _ _).symm
  simp only [bergmanMobius, U.inner_map_map, U.norm_map, hP, hQ, hsmul, map_smul, map_sub]

/-- The Bergman metric distance on `Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1`
(equation `\label{bergmet}`, eq. (477)):
`d_{Bergman}(z, w) = (1 / 2) * Real.log ((1 + ‖m_w(z)‖) / (1 - ‖m_w(z)‖))`. -/
noncomputable def bergmanDist {m : ℕ} (z w : EuclideanSpace ℂ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + ‖bergmanMobius w z‖) / (1 - ‖bergmanMobius w z‖))

/-- Zero self-distance: `bergmanDist z z = 0`. -/
theorem bergmanDist_self {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    bergmanDist z z = 0 := by
  simp [bergmanDist]

/-- Nonnegativity of `bergmanDist` on `Metric.ball 0 1`. -/
theorem bergmanDist_nonneg {m : ℕ} {z w : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    0 ≤ bergmanDist z w := by
  have hm : bergmanMobius w z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 :=
    bergmanMobius_mem_ball hw hz
  rw [Metric.mem_ball, dist_zero_right] at hm
  have hnn : 0 ≤ ‖bergmanMobius w z‖ := norm_nonneg _
  have h1 : 1 ≤ (1 + ‖bergmanMobius w z‖) / (1 - ‖bergmanMobius w z‖) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact mul_nonneg (by norm_num) (Real.log_nonneg h1)

private lemma norm_bergmanMobius_eq_of_one_sub_sq_eq {m : ℕ} {x y : EuclideanSpace ℂ (Fin m)}
    (h : 1 - ‖x‖ ^ 2 = 1 - ‖y‖ ^ 2) : ‖x‖ = ‖y‖ := by
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Symmetry of the Bergman distance: `bergmanDist z w = bergmanDist w z` on `Metric.ball 0 1`. -/
theorem bergmanDist_symm {m : ℕ} {z w : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    bergmanDist z w = bergmanDist w z := by
  rw [Metric.mem_ball, dist_zero_right] at hz hw
  have hnorm_eq : ‖bergmanMobius w z‖ = ‖bergmanMobius z w‖ := by
    refine norm_bergmanMobius_eq_of_one_sub_sq_eq ?_
    rw [one_sub_norm_sq_bergmanMobius hw hz.le, one_sub_norm_sq_bergmanMobius hz hw.le]
    have hconj : Complex.normSq (1 - @inner ℂ _ _ w z) =
        Complex.normSq (1 - @inner ℂ _ _ z w) := by
      have hc : starRingEnd ℂ (1 - @inner ℂ _ _ w z) = 1 - @inner ℂ _ _ z w := by
        simp [inner_conj_symm]
      rw [← hc, Complex.normSq_conj]
    rw [hconj, mul_comm (1 - ‖z‖ ^ 2)]
  simp only [bergmanDist, hnorm_eq]

/-- Squared-modulus transformation identity for `1 - ⟪m_a(w), m_a(z)⟫_ℂ` on `‖a‖ < 1`,
`‖w‖ ≤ 1`, and `‖z‖ ≤ 1`. -/
lemma normSq_one_sub_inner_bergmanMobius {m : ℕ} {a w z : EuclideanSpace ℂ (Fin m)}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    Complex.normSq (1 - @inner ℂ _ _ (bergmanMobius a w) (bergmanMobius a z)) =
      (1 - ‖a‖ ^ 2) ^ 2 * Complex.normSq (1 - @inner ℂ _ _ w z) /
        (Complex.normSq (1 - @inner ℂ _ _ a w) * Complex.normSq (1 - @inner ℂ _ _ a z)) := by
  have hinner := congr_arg Complex.normSq (one_sub_inner_bergmanMobius ha hw hz)
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal] at hinner
  have hconj_wa : Complex.normSq (1 - @inner ℂ _ _ w a) =
      Complex.normSq (1 - @inner ℂ _ _ a w) := by
    have hc : starRingEnd ℂ (1 - @inner ℂ _ _ w a) = 1 - @inner ℂ _ _ a w := by
      simp [inner_conj_symm]
    rw [← hc, Complex.normSq_conj]
  rw [hinner, hconj_wa]
  ring

/-- Möbius isometry invariance of the Bergman distance (line 480):
`bergmanDist (bergmanMobius a z) (bergmanMobius a w) = bergmanDist z w`. -/
theorem bergmanDist_bergmanMobius {m : ℕ} {a z w : EuclideanSpace ℂ (Fin m)}
    (ha : a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1)
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1) :
    bergmanDist (bergmanMobius a z) (bergmanMobius a w) = bergmanDist z w := by
  have haz : bergmanMobius a z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 :=
    bergmanMobius_mem_ball ha hz
  have haw : bergmanMobius a w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1 :=
    bergmanMobius_mem_ball ha hw
  rw [Metric.mem_ball, dist_zero_right] at ha hz hw haz haw
  have hnorm_eq :
      ‖bergmanMobius (bergmanMobius a w) (bergmanMobius a z)‖ = ‖bergmanMobius w z‖ := by
    refine norm_bergmanMobius_eq_of_one_sub_sq_eq ?_
    have ha_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have haz_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a z) :=
      Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hz.le)
    have haw_pos : 0 < Complex.normSq (1 - @inner ℂ _ _ a w) :=
      Complex.normSq_pos.mpr (one_sub_inner_ne_zero ha hw.le)
    have hinner_pos :
        0 < Complex.normSq (1 - @inner ℂ _ _ (bergmanMobius a w) (bergmanMobius a z)) :=
      Complex.normSq_pos.mpr (one_sub_inner_ne_zero haw haz.le)
    rw [one_sub_norm_sq_bergmanMobius haw haz.le, one_sub_norm_sq_bergmanMobius hw hz.le,
      one_sub_norm_sq_bergmanMobius ha hz.le, one_sub_norm_sq_bergmanMobius ha hw.le,
      normSq_one_sub_inner_bergmanMobius ha hw.le hz.le]
    field_simp [ha_pos.ne', haz_pos.ne', haw_pos.ne', hinner_pos.ne']
  simp only [bergmanDist, hnorm_eq]

/-- Unitary isometry invariance of the Bergman distance. -/
theorem bergmanDist_linearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (z w : EuclideanSpace ℂ (Fin m)) :
    bergmanDist (U z) (U w) = bergmanDist z w := by
  simp [bergmanDist, bergmanMobius_linearIsometryEquiv, U.norm_map]

end BergmanGeometry

end Papers.arxiv_2609_20410
