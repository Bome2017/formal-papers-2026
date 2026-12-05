module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.SmoothFrameExpansions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Uniform Asymptotic Expansions of the Discrete Torsion Angle

This module builds on `Papers.«arxiv-2609.00673».SmoothFrameExpansions` to establish the uniform
midpoint Taylor expansions of `chordBinormal` and `chordNormal` about $m = s + h/2$, the uniform
$O(h^4)$ asymptotic expansions of $\sin \phi_i^h$, $\cos \phi_i^h$, and $\phi_i^h$, the leading
$O(h^3)$ expansion $\phi_i^h = h\tau(m_i) + O(h^3)$, and uniform nondegeneracy $\phi_i^h \notin
\{0, \pi\}$ on compact 4-point cells $C_i = [s - h, s + 2h] \subset [a, b] \subset
\mathrm{int}(I)$ with $\kappa \ge \kappa_0 > 0$ (and $|\tau| \ge \tau_0 > 0$ for nondegeneracy).

## Main declarations

- `Papers.«arxiv-2609.00673».deriv_chordBinormalCoeff2_unitSpeed`: explicit Frenet derivative of
  `chordBinormalCoeff2` at unit-speed interior points with nonzero curvature.
- `Papers.«arxiv-2609.00673».chordBinormal_midpoint_pm_expansion`: uniform $O(h^4)$ Taylor
  expansions of `chordBinormal γ (s + h) h` and `chordBinormal γ s h` around $m = s + h/2$.
- `Papers.«arxiv-2609.00673».sin_chordTorsionAngle_expansion`: uniform $O(h^4)$ expansion of
  $\sin \phi_i^h = h\tau(m_i) + h^3 E(m_i) + O(h^4)$ with chord and binormal nondegeneracy.
- `Papers.«arxiv-2609.00673».cos_chordTorsionAngle_expansion`: uniform $O(h^4)$ expansion of
  $\cos \phi_i^h = 1 - \frac{h^2}{2}\tau(m_i)^2 + O(h^4)$.
- `Papers.«arxiv-2609.00673».chordTorsionAngle_expansion_refined`: uniform $O(h^4)$ expansion of
  $\phi_i^h = h\tau(m_i) + h^3 A_\phi(m_i) + O(h^4)$.
- `Papers.«arxiv-2609.00673».chordTorsionAngle_expansion`: leading uniform $O(h^3)$ expansion
  $\phi_i^h = h\tau(m_i) + O(h^3)$.
- `Papers.«arxiv-2609.00673».chordTorsionAngle_ne_zero_ne_pi_of_torsion_bound`: uniform
  nondegeneracy $\phi_i^h \in (-\pi, \pi) \setminus \{0\}$ and lower bound
  $\frac{\tau_0}{2} h \le |\sin \phi_i^h|$ when $|\tau| \ge \tau_0 > 0$.

## Source correspondence

- Smooth consistency torsion expansions (`arXiv:2609.00673`, Section 5, Proposition
  `prop:smooth-consistency`, equations `(sinphi-expanded)`, `(cosphi-expanded)`, `(phi-refined)`,
  `(phi-asymptotic)`, and uniform nondegeneracy $\phi_i^h \notin \{0, \pi\}$).

-/

@[expose] public section

open Set Filter WithLp
open InnerProductGeometry (curveTangent principalNormal curveBinormal frenetCurvature
  frenetTorsion cross3 tripleProduct3 IsRightHandedFrame3 isRightHandedFrame3_frenetFrame
  hasDerivAt_curveTangent hasDerivAt_principalNormal hasDerivAt_curveBinormal
  cross3_add_left cross3_add_right cross3_sub_left cross3_sub_right cross3_smul_left
  cross3_smul_right cross3_neg_left cross3_neg_right cross3_self inner_self_cross3
  tripleProduct3_def tripleProduct3_eq_inner_cross3_left tripleProduct3_cyclic
  tripleProduct3_swap_left)
open scoped Topology Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section AlgebraicAndTaylorHelpers

/-- Pointwise Frenet frame helper `IsRightHandedFrame3 (T s) (N s) (B s)`. -/
private lemma frenetFrame_at {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    IsRightHandedFrame3 (curveTangent γ s) (principalNormal γ s) (curveBinormal γ s) := by
  refine isRightHandedFrame3_frenetFrame (γ := γ) (t := s) ?_ ?_
  · intro h0; have h1 := hunit s (interior_subset hs); rw [h0, norm_zero] at h1; norm_num at h1
  · exact (InnerProductGeometry.frenetCurvature_pos_iff.mp
      (lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg γ s) hκ.symm)).2

/-- Unit-speed `HasDerivAt` helper for `curveTangent γ`, `principalNormal γ`, `curveBinormal γ`. -/
private lemma hasDerivAt_frenet_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    HasDerivAt (curveTangent γ) (frenetCurvature γ s • principalNormal γ s) s ∧
      HasDerivAt (principalNormal γ)
        (-frenetCurvature γ s • curveTangent γ s + frenetTorsion γ s • curveBinormal γ s) s ∧
      HasDerivAt (curveBinormal γ) (-frenetTorsion γ s • principalNormal γ s) s := by
  have hγ3 : ContDiffAt ℝ 3 γ s := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num)
  have hreg : deriv γ s ≠ 0 := by
    intro h0; have h1 := hunit s (interior_subset hs); rw [h0, norm_zero] at h1; norm_num at h1
  have hacc := (InnerProductGeometry.frenetCurvature_pos_iff.mp
    (lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg γ s) hκ.symm)).2
  have hu := hunit s (interior_subset hs)
  refine ⟨?_, ?_, ?_⟩
  · simpa [hu] using hasDerivAt_curveTangent (hγ3.of_le (by norm_num)) hreg
  · simpa [hu, neg_smul] using hasDerivAt_principalNormal hγ3 hreg hacc
  · simpa [hu, neg_smul] using hasDerivAt_curveBinormal hγ3 hreg hacc

/-- Cell inclusion: if `[s - h, s + 2h] ⊆ [a, b]` and `0 < h`, then `s, s + h/2, s + h ∈ [a, b]`. -/
private lemma mem_Icc_cell_points {a b s h : ℝ} (hh : 0 < h)
    (hsm : s - h ∈ Icc a b) (hs2 : s + 2 * h ∈ Icc a b) :
    s ∈ Icc a b ∧ s + h / 2 ∈ Icc a b ∧ s + h ∈ Icc a b :=
  ⟨⟨by linarith [hsm.1], by linarith [hs2.2]⟩,
   ⟨by linarith [hsm.1], by linarith [hs2.2]⟩,
   ⟨by linarith [hsm.1], by linarith [hs2.2]⟩⟩

/-- Submultiplicativity of `cross3`: `‖cross3 u v‖ ≤ ‖u‖ * ‖v‖`. -/
private lemma norm_cross3_le (u v : ℝ³) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp ?_
  rw [InnerProductGeometry.norm_cross3_sq, mul_pow]; linarith only [sq_nonneg ⟪u, v⟫]

/-- Any `chordUnitTangent` has norm at most `1`. -/
private lemma norm_chordUnitTangent_le_one (γ : ℝ → ℝ³) (s h : ℝ) :
    ‖chordUnitTangent γ s h‖ ≤ 1 := by
  rw [chordUnitTangent_def]
  by_cases h0 : γ (s + h) - γ s = 0
  · simp [h0]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

/-- Any `chordBinormal` has norm at most `1`. -/
private lemma norm_chordBinormal_le_one (γ : ℝ → ℝ³) (s h : ℝ) :
    ‖chordBinormal γ s h‖ ≤ 1 := by
  rw [chordBinormal_def]
  set w := cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h)
  by_cases hw : w = 0
  · simp [hw]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- Any `chordNormal` has norm at most `1`. -/
private lemma norm_chordNormal_le_one (γ : ℝ → ℝ³) (s h : ℝ) :
    ‖chordNormal γ s h‖ ≤ 1 := by
  rw [chordNormal_def]
  exact (norm_cross3_le _ _).trans ((mul_le_mul (norm_chordBinormal_le_one γ s h)
    (norm_chordUnitTangent_le_one γ s h) (norm_nonneg _) zero_le_one).trans_eq (mul_one _))

/-- Norm bound `‖h ^ k • v‖ ≤ M * h ^ k` from `0 ≤ h` and `‖v‖ ≤ M`. -/
private lemma norm_pow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h M : ℝ} {k : ℕ} {v : E} (hh : 0 ≤ h) (hv : ‖v‖ ≤ M) : ‖h ^ k • v‖ ≤ M * h ^ k := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh k)]
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg hh k)).trans_eq (mul_comm _ _)

/-- Triangle bound for a four-term sum in a normed group. -/
private lemma norm_sum4_le {E : Type*} [NormedAddCommGroup E] {x₁ x₂ x₃ x₄ : E} {b₁ b₂ b₃ b₄ : ℝ}
    (h₁ : ‖x₁‖ ≤ b₁) (h₂ : ‖x₂‖ ≤ b₂) (h₃ : ‖x₃‖ ≤ b₃) (h₄ : ‖x₄‖ ≤ b₄) :
    ‖x₁ + x₂ + x₃ + x₄‖ ≤ b₁ + b₂ + b₃ + b₄ :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

/-- Norm bound on a cubic vector polynomial `u₀ + h • u₁ + h ^ 2 • u₂ + h ^ 3 • u₃`
for `0 ≤ h ≤ 1`. -/
private lemma norm_poly3_le {u₀ u₁ u₂ u₃ : ℝ³} {h M₀ M₁ M₂ M₃ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (h0 : ‖u₀‖ ≤ M₀) (h1 : ‖u₁‖ ≤ M₁) (h2 : ‖u₂‖ ≤ M₂) (h3 : ‖u₃‖ ≤ M₃) :
    ‖u₀ + h • u₁ + h ^ 2 • u₂ + h ^ 3 • u₃‖ ≤ M₀ + M₁ + M₂ + M₃ := by
  have hp2 : h ^ 2 ≤ 1 := pow_le_one₀ hh0 hh1
  have hp3 : h ^ 3 ≤ 1 := pow_le_one₀ hh0 hh1
  have hb1 : ‖h • u₁‖ ≤ M₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh0]
    exact (mul_le_mul hh1 h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb2 : ‖h ^ 2 • u₂‖ ≤ M₂ :=
    (norm_pow_smul_le hh0 h2).trans
      ((mul_le_mul_of_nonneg_left hp2 ((norm_nonneg _).trans h2)).trans_eq (mul_one _))
  have hb3 : ‖h ^ 3 • u₃‖ ≤ M₃ :=
    (norm_pow_smul_le hh0 h3).trans
      ((mul_le_mul_of_nonneg_left hp3 ((norm_nonneg _).trans h3)).trans_eq (mul_one _))
  exact norm_sum4_le h0 hb1 hb2 hb3

/-- Generic $O(h^4)$ inner-product expansion for two cubic polynomial approximations in `ℝ³`. -/
private lemma inner_poly3_o4 {u_h v_h u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : ℝ³}
    {h C_u C_v M_u0 M_u1 M_u2 M_u3 M_v1 M_v2 M_v3 : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hCu : 0 ≤ C_u) (hvh : ‖v_h‖ ≤ 1)
    (hu0 : ‖u₀‖ ≤ M_u0) (hu1 : ‖u₁‖ ≤ M_u1) (hu2 : ‖u₂‖ ≤ M_u2) (hu3 : ‖u₃‖ ≤ M_u3)
    (hv1 : ‖v₁‖ ≤ M_v1) (hv2 : ‖v₂‖ ≤ M_v2) (hv3 : ‖v₃‖ ≤ M_v3)
    (hu : ‖u_h - (u₀ + h • u₁ + h ^ 2 • u₂ + h ^ 3 • u₃)‖ ≤ C_u * h ^ 4)
    (hv : ‖v_h - (v₀ + h • v₁ + h ^ 2 • v₂ + h ^ 3 • v₃)‖ ≤ C_v * h ^ 4) :
    |⟪u_h, v_h⟫ - (⟪u₀, v₀⟫ + h * (⟪u₀, v₁⟫ + ⟪u₁, v₀⟫) +
        h ^ 2 * (⟪u₀, v₂⟫ + ⟪u₁, v₁⟫ + ⟪u₂, v₀⟫) +
        h ^ 3 * (⟪u₀, v₃⟫ + ⟪u₁, v₂⟫ + ⟪u₂, v₁⟫ + ⟪u₃, v₀⟫))| ≤
      (C_u + (M_u0 + M_u1 + M_u2 + M_u3) * C_v +
        M_u1 * M_v3 + M_u2 * M_v2 + M_u3 * M_v1 +
        M_u2 * M_v3 + M_u3 * M_v2 + M_u3 * M_v3) * h ^ 4 := by
  have hMu0 : 0 ≤ M_u0 := (norm_nonneg _).trans hu0
  have hMu1 : 0 ≤ M_u1 := (norm_nonneg _).trans hu1
  have hMu2 : 0 ≤ M_u2 := (norm_nonneg _).trans hu2
  have hMu3 : 0 ≤ M_u3 := (norm_nonneg _).trans hu3
  have hMv1 : 0 ≤ M_v1 := (norm_nonneg _).trans hv1
  have hMv2 : 0 ≤ M_v2 := (norm_nonneg _).trans hv2
  have hMv3 : 0 ≤ M_v3 := (norm_nonneg _).trans hv3
  set u_app := u₀ + h • u₁ + h ^ 2 • u₂ + h ^ 3 • u₃
  set v_app := v₀ + h • v₁ + h ^ 2 • v₂ + h ^ 3 • v₃
  set r_u := u_h - u_app
  set r_v := v_h - v_app
  have hu_app_bd : ‖u_app‖ ≤ M_u0 + M_u1 + M_u2 + M_u3 :=
    norm_poly3_le hh0.le hh1 hu0 hu1 hu2 hu3
  have h_app : ⟪u_app, v_app⟫ =
      (⟪u₀, v₀⟫ + h * (⟪u₀, v₁⟫ + ⟪u₁, v₀⟫) +
        h ^ 2 * (⟪u₀, v₂⟫ + ⟪u₁, v₁⟫ + ⟪u₂, v₀⟫) +
        h ^ 3 * (⟪u₀, v₃⟫ + ⟪u₁, v₂⟫ + ⟪u₂, v₁⟫ + ⟪u₃, v₀⟫)) +
      (h ^ 4 * (⟪u₁, v₃⟫ + ⟪u₂, v₂⟫ + ⟪u₃, v₁⟫) +
        h ^ 5 * (⟪u₂, v₃⟫ + ⟪u₃, v₂⟫) + h ^ 6 * ⟪u₃, v₃⟫) := by
    dsimp only [u_app, v_app]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hdiff : ⟪u_h, v_h⟫ - (⟪u₀, v₀⟫ + h * (⟪u₀, v₁⟫ + ⟪u₁, v₀⟫) +
        h ^ 2 * (⟪u₀, v₂⟫ + ⟪u₁, v₁⟫ + ⟪u₂, v₀⟫) +
        h ^ 3 * (⟪u₀, v₃⟫ + ⟪u₁, v₂⟫ + ⟪u₂, v₁⟫ + ⟪u₃, v₀⟫)) =
      ⟪r_u, v_h⟫ + ⟪u_app, r_v⟫ +
        (h ^ 4 * (⟪u₁, v₃⟫ + ⟪u₂, v₂⟫ + ⟪u₃, v₁⟫) +
          h ^ 5 * (⟪u₂, v₃⟫ + ⟪u₃, v₂⟫) + h ^ 6 * ⟪u₃, v₃⟫) := by
    have h1 : ⟪u_h, v_h⟫ - ⟪u_app, v_app⟫ = ⟪r_u, v_h⟫ + ⟪u_app, r_v⟫ := by
      dsimp only [r_u, r_v]; rw [inner_sub_left, inner_sub_right]; ring
    linarith [h1, h_app]
  have hru_bd : |⟪r_u, v_h⟫| ≤ C_u * h ^ 4 :=
    (abs_real_inner_le_norm r_u v_h).trans
      ((mul_le_mul hu hvh (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hrv_bd : |⟪u_app, r_v⟫| ≤ (M_u0 + M_u1 + M_u2 + M_u3) * C_v * h ^ 4 :=
    (abs_real_inner_le_norm u_app r_v).trans
      ((mul_le_mul hu_app_bd hv (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hh5 : h ^ 5 ≤ h ^ 4 := pow_le_pow_of_le_one hh0.le hh1 (by omega)
  have hh6 : h ^ 6 ≤ h ^ 4 := pow_le_pow_of_le_one hh0.le hh1 (by omega)
  have hib {a b : ℝ³} {Ma Mb : ℝ} (ha : ‖a‖ ≤ Ma) (hb : ‖b‖ ≤ Mb) : |⟪a, b⟫| ≤ Ma * Mb :=
    (abs_real_inner_le_norm a b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have ht4 : |h ^ 4 * (⟪u₁, v₃⟫ + ⟪u₂, v₂⟫ + ⟪u₃, v₁⟫)| ≤
      (M_u1 * M_v3 + M_u2 * M_v2 + M_u3 * M_v1) * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 4)]
    have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hib hu1 hv3) (hib hu2 hv2))) (hib hu3 hv1))
    exact (mul_le_mul_of_nonneg_left hsum (pow_nonneg hh0.le 4)).trans_eq (mul_comm _ _)
  have ht5 : |h ^ 5 * (⟪u₂, v₃⟫ + ⟪u₃, v₂⟫)| ≤ (M_u2 * M_v3 + M_u3 * M_v2) * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 5)]
    have hsum := (abs_add_le _ _).trans (add_le_add (hib hu2 hv3) (hib hu3 hv2))
    exact (mul_le_mul hh5 hsum (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have ht6 : |h ^ 6 * ⟪u₃, v₃⟫| ≤ (M_u3 * M_v3) * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh0.le 6)]
    exact (mul_le_mul hh6 (hib hu3 hv3) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  rw [hdiff]
  have h1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hru_bd hrv_bd))
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht4 ht5)) ht6)))
  exact h1.trans_eq (by ring)

/-- For `z = ⟨c, s⟩ : ℂ` with `0 < c`, `Complex.arg z = Real.arctan (s / c)`. -/
private lemma arg_eq_arctan_of_re_pos {c s : ℝ} (hc : 0 < c) :
    Complex.arg ⟨c, s⟩ = Real.arctan (s / c) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp ((Complex.abs_arg_lt_pi_div_two_iff (z := ⟨c, s⟩)).mpr (Or.inl hc))
  have htan : Real.tan (Complex.arg ⟨c, s⟩) = s / c := Complex.tan_arg ⟨c, s⟩
  rw [← htan, Real.arctan_tan h1 h2]

/-- Third-order arctangent remainder bound: `|Real.arctan u - (u - u ^ 3 / 3)| ≤ |u| ^ 5`. -/
private lemma abs_arctan_sub_cubic_le (u : ℝ) :
    |Real.arctan u - (u - u ^ 3 / 3)| ≤ |u| ^ 5 := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t ^ 4 / (1 + t ^ 2)) t := by
    intro t
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - t ^ 2) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
        simpa [mul_div_cancel_right₀] using ((hasDerivAt_pow 3 t).div_const 3)
      exact (hasDerivAt_id t).sub hp
    refine (h1.sub h2).congr_deriv ?_
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hf_cont : ∀ a b : ℝ, ContinuousOn f (Icc a b) := fun _ _ t _ ↦
    (hf_deriv t).continuousAt.continuousWithinAt
  have hf_bd : ∀ c : ℝ, |c| ≤ |u| → |c ^ 4 / (1 + c ^ 2)| ≤ |u| ^ 4 := by
    intro c hc
    have hden : 1 ≤ 1 + c ^ 2 := by linarith [sq_nonneg c]
    rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 1 + c ^ 2)]
    exact (div_le_self (by positivity) hden).trans (pow_le_pow_left₀ (abs_nonneg c) hc 4)
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t ^ 4 / (1 + t ^ 2))
      hu (hf_cont u 0) (fun t _ ↦ hf_deriv t)
    have hfu : f u = (c ^ 4 / (1 + c ^ 2)) * u := by
      rw [hf0] at hc_eq
      have hne : (0 : ℝ) - u ≠ 0 := by linarith
      have := congrArg (· * (0 - u)) hc_eq
      rw [div_mul_cancel₀ _ hne] at this
      linarith
    have hc_le : |c| ≤ |u| := by
      rw [abs_of_neg hc_mem.2, abs_of_neg hu]; linarith [hc_mem.1]
    change |f u| ≤ |u| ^ 5
    rw [hfu, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hf_bd c hc_le) (abs_nonneg u)).trans_eq (by ring)
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t ^ 4 / (1 + t ^ 2))
      hu (hf_cont 0 u) (fun t _ ↦ hf_deriv t)
    have hfu : f u = (c ^ 4 / (1 + c ^ 2)) * u := by
      rw [hf0, sub_zero, sub_zero] at hc_eq
      have := congrArg (· * u) hc_eq
      rw [div_mul_cancel₀ _ hu.ne'] at this
      exact this.symm
    have hc_le : |c| ≤ |u| := by
      rw [abs_of_pos hc_mem.1, abs_of_pos hu]; exact hc_mem.2.le
    change |f u| ≤ |u| ^ 5
    rw [hfu, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hf_bd c hc_le) (abs_nonneg u)).trans_eq (by ring)

end AlgebraicAndTaylorHelpers

section BinormalCoeff2DerivAndMidpoint

/-- Explicit Frenet expression for the derivative of `chordBinormalCoeff2 γ` at any interior point
`m ∈ interior I` where `frenetCurvature γ m ≠ 0`. -/
theorem deriv_chordBinormalCoeff2_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {m : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hm : m ∈ interior I) (hκ : frenetCurvature γ m ≠ 0) :
    deriv (chordBinormalCoeff2 γ) m =
      (-(frenetCurvature γ m * deriv (frenetTorsion γ) m / 12)) • curveTangent γ m +
        (-(frenetCurvature γ m ^ 2 * frenetTorsion γ m / 6) -
          iteratedDeriv 2 (frenetCurvature γ) m * frenetTorsion γ m / (6 * frenetCurvature γ m) -
          deriv (frenetCurvature γ) m * deriv (frenetTorsion γ) m / (6 * frenetCurvature γ m) +
          deriv (frenetCurvature γ) m ^ 2 * frenetTorsion γ m / (6 * frenetCurvature γ m ^ 2) -
          iteratedDeriv 2 (frenetTorsion γ) m / 12) • principalNormal γ m -
        ((2 * deriv (frenetCurvature γ) m * frenetTorsion γ m ^ 2 +
          frenetCurvature γ m * frenetTorsion γ m * deriv (frenetTorsion γ) m) /
          (12 * frenetCurvature γ m)) • curveBinormal γ m := by
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hm hκ
  have hτ3 := contDiffAt_frenetTorsion hγ hunit hm hκ
  have hκ_d : HasDerivAt (frenetCurvature γ) (deriv (frenetCurvature γ) m) m :=
    ((hκ4.differentiableAt (by norm_num)).hasDerivAt)
  have h2κ : deriv (deriv (frenetCurvature γ)) m = iteratedDeriv 2 (frenetCurvature γ) m := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hκ'_d : HasDerivAt (deriv (frenetCurvature γ))
      (iteratedDeriv 2 (frenetCurvature γ) m) m := by
    rw [← h2κ]
    exact ((hκ4.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hτ_d : HasDerivAt (frenetTorsion γ) (deriv (frenetTorsion γ) m) m :=
    ((hτ3.differentiableAt (by norm_num)).hasDerivAt)
  have h2τ : deriv (deriv (frenetTorsion γ)) m = iteratedDeriv 2 (frenetTorsion γ) m := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hτ'_d : HasDerivAt (deriv (frenetTorsion γ))
      (iteratedDeriv 2 (frenetTorsion γ) m) m := by
    rw [← h2τ]
    exact ((hτ3.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨hT_d, hN_d, _⟩ := hasDerivAt_frenet_unitSpeed hγ hunit hm hκ
  let c₁ : ℝ → ℝ := fun t ↦ -((frenetCurvature γ t * frenetTorsion γ t) / 6)
  let c₁' : ℝ :=
    -((deriv (frenetCurvature γ) m * frenetTorsion γ m +
        frenetCurvature γ m * deriv (frenetTorsion γ) m) / 6)
  have hc₁ : HasDerivAt c₁ c₁' m := (((hκ_d.mul hτ_d).div_const 6).neg)
  let num : ℝ → ℝ := fun t ↦
    2 * deriv (frenetCurvature γ) t * frenetTorsion γ t +
      frenetCurvature γ t * deriv (frenetTorsion γ) t
  let num' : ℝ :=
    2 * iteratedDeriv 2 (frenetCurvature γ) m * frenetTorsion γ m +
      2 * deriv (frenetCurvature γ) m * deriv (frenetTorsion γ) m +
      (deriv (frenetCurvature γ) m * deriv (frenetTorsion γ) m +
        frenetCurvature γ m * iteratedDeriv 2 (frenetTorsion γ) m)
  have hnum : HasDerivAt num num' m :=
    (((hκ'_d.const_mul 2).mul hτ_d).add (hκ_d.mul hτ'_d)).congr_deriv (by ring)
  let den : ℝ → ℝ := fun t ↦ 12 * frenetCurvature γ t
  have hden : HasDerivAt den (12 * deriv (frenetCurvature γ) m) m := hκ_d.const_mul 12
  have hden_ne : den m ≠ 0 := mul_ne_zero (by norm_num) hκ
  let c₂ : ℝ → ℝ := fun t ↦ num t / den t
  let c₂' : ℝ := (num' * den m - num m * (12 * deriv (frenetCurvature γ) m)) / den m ^ 2
  have hc₂ : HasDerivAt c₂ c₂' m := hnum.div hden hden_ne
  have hfull : HasDerivAt (chordBinormalCoeff2 γ)
      ((c₁' • curveTangent γ m + c₁ m • (frenetCurvature γ m • principalNormal γ m)) -
        (c₂' • principalNormal γ m +
          c₂ m • (-frenetCurvature γ m • curveTangent γ m +
            frenetTorsion γ m • curveBinormal γ m))) m := by
    have hfun : (fun t ↦ c₁ t • curveTangent γ t - c₂ t • principalNormal γ t) =
        chordBinormalCoeff2 γ := funext fun t ↦ (chordBinormalCoeff2_def γ t).symm
    rw [← hfun]
    have h1 := (hc₁.smul hT_d).congr_deriv (add_comm _ _)
    have h2 := (hc₂.smul hN_d).congr_deriv (add_comm _ _)
    exact h1.fun_sub h2
  rw [hfull.deriv]
  have hsT : c₁' + c₂ m * frenetCurvature γ m =
      -(frenetCurvature γ m * deriv (frenetTorsion γ) m / 12) := by
    dsimp only [c₁', c₂, num, den]
    field_simp [hκ]
    ring
  have hsN : c₁ m * frenetCurvature γ m - c₂' =
      -(frenetCurvature γ m ^ 2 * frenetTorsion γ m / 6) -
        iteratedDeriv 2 (frenetCurvature γ) m * frenetTorsion γ m / (6 * frenetCurvature γ m) -
        deriv (frenetCurvature γ) m * deriv (frenetTorsion γ) m / (6 * frenetCurvature γ m) +
        deriv (frenetCurvature γ) m ^ 2 * frenetTorsion γ m / (6 * frenetCurvature γ m ^ 2) -
        iteratedDeriv 2 (frenetTorsion γ) m / 12 := by
    dsimp only [c₁, c₂', num', num, den]
    field_simp [hκ]
    ring
  have hsB : c₂ m * frenetTorsion γ m =
      (2 * deriv (frenetCurvature γ) m * frenetTorsion γ m ^ 2 +
        frenetCurvature γ m * frenetTorsion γ m * deriv (frenetTorsion γ) m) /
        (12 * frenetCurvature γ m) := by
    dsimp only [c₂, num, den]
    field_simp [hκ]
  rw [← hsT, ← hsN, ← hsB]
  simp only [smul_add, smul_smul, neg_smul]
  module

/-- Midpoint Taylor coefficients `b₁, b₂, b₃` in the $O(h^4)$ expansion of `chordBinormal`. -/
private noncomputable def chordBinMid1 (γ : ℝ → ℝ³) (m : ℝ) : ℝ³ :=
  (1 / 2 : ℝ) • deriv (curveBinormal γ) m

private noncomputable def chordBinMid2 (γ : ℝ → ℝ³) (m : ℝ) : ℝ³ :=
  (1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m + chordBinormalCoeff2 γ m

private noncomputable def chordBinMid3 (γ : ℝ → ℝ³) (m : ℝ) : ℝ³ :=
  (1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m +
    (1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m

/-- Signed 3rd-order Taylor remainder for `curveBinormal γ` around `m` at `m + σ * (h / 2)`. -/
private lemma curveBinormal_taylor3_signed {γ : ℝ → ℝ³} {a b m h σ M_B4 : ℝ}
    (hB4 : ∀ y ∈ Icc a b, ContDiffAt ℝ 4 (curveBinormal γ) y)
    (hm : m ∈ Icc a b) (hx : m + σ * (h / 2) ∈ Icc a b)
    (hMB4 : ∀ y ∈ Icc a b, ‖iteratedDeriv 4 (curveBinormal γ) y‖ ≤ M_B4)
    (hh0 : 0 ≤ h) (hσ : |σ| = 1) :
    ‖curveBinormal γ (m + σ * (h / 2)) -
        (curveBinormal γ m + (σ * h) • ((1 / 2 : ℝ) • deriv (curveBinormal γ) m) +
          h ^ 2 • ((1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m) +
          (σ * h ^ 3) • ((1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m))‖ ≤
      (M_B4 / 96) * h ^ 4 := by
  have ht := uniform_taylor_remainder_bound (n := 3) hB4 hm hx hMB4
  have hd : |m + σ * (h / 2) - m| = h / 2 := by
    rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
  have hσ2 : σ ^ 2 = 1 := by nlinarith [sq_abs σ]
  have hσ3 : σ ^ 3 = σ := by rw [show σ ^ 3 = σ * σ ^ 2 by ring, hσ2, mul_one]
  have hsum : ∑ k ∈ Finset.range 4,
        ((Nat.factorial k : ℝ)⁻¹ * (m + σ * (h / 2) - m) ^ k) •
          iteratedDeriv k (curveBinormal γ) m =
      curveBinormal γ m + (σ * h) • ((1 / 2 : ℝ) • deriv (curveBinormal γ) m) +
        h ^ 2 • ((1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m) +
        (σ * h ^ 3) • ((1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, smul_smul]
    norm_num
    rw [show 1 / 2 * (σ * (h / 2)) ^ 2 = h ^ 2 * (1 / 8) * σ ^ 2 by ring, hσ2, mul_one,
      show 1 / 6 * (σ * (h / 2)) ^ 3 = σ ^ 3 * h ^ 3 * (1 / 48) by ring, hσ3,
      show σ * (h / 2) = (σ * h) * (1 / 2) by ring]
  rw [hsum, hd] at ht
  exact ht.trans_eq (by norm_num [Nat.factorial]; ring)

/-- Signed 1st-order Taylor remainder for `h ^ 2 • chordBinormalCoeff2 γ (m + σ * (h / 2))`. -/
private lemma h2_chordBinormalCoeff2_taylor1_signed {γ : ℝ → ℝ³} {a b m h σ M_CB2 : ℝ}
    (hCB2 : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 (chordBinormalCoeff2 γ) y)
    (hm : m ∈ Icc a b) (hx : m + σ * (h / 2) ∈ Icc a b)
    (hMCB2 : ∀ y ∈ Icc a b, ‖iteratedDeriv 2 (chordBinormalCoeff2 γ) y‖ ≤ M_CB2)
    (hh0 : 0 ≤ h) (hσ : |σ| = 1) :
    ‖h ^ 2 • chordBinormalCoeff2 γ (m + σ * (h / 2)) -
        (h ^ 2 • chordBinormalCoeff2 γ m +
          (σ * h ^ 3) • ((1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m))‖ ≤
      (M_CB2 / 4) * h ^ 4 := by
  have ht := uniform_taylor_remainder_bound (n := 1) hCB2 hm hx hMCB2
  have hd : |m + σ * (h / 2) - m| = h / 2 := by
    rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
  have hsum : ∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹ * (m + σ * (h / 2) - m) ^ k) •
          iteratedDeriv k (chordBinormalCoeff2 γ) m =
      chordBinormalCoeff2 γ m +
        (σ * h) • ((1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      add_sub_cancel_left, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, smul_smul]
    norm_num
    rw [show σ * (h / 2) = (σ * h) * (1 / 2) by ring]
  rw [hsum, hd] at ht
  have hbd := mul_le_mul_of_nonneg_left ht (pow_nonneg hh0 2)
  rw [← abs_of_nonneg (pow_nonneg hh0 2), ← Real.norm_eq_abs, ← norm_smul] at hbd
  have hvec : h ^ 2 • (chordBinormalCoeff2 γ (m + σ * (h / 2)) -
        (chordBinormalCoeff2 γ m +
          (σ * h) • ((1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m))) =
      h ^ 2 • chordBinormalCoeff2 γ (m + σ * (h / 2)) -
        (h ^ 2 • chordBinormalCoeff2 γ m +
          (σ * h ^ 3) • ((1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m)) := by
    simp only [smul_sub, smul_add, smul_smul]
    rw [show h ^ 2 * (σ * h * (1 / 2)) = σ * h ^ 3 * (1 / 2) by ring]
  rw [hvec] at hbd
  exact hbd.trans_eq (by norm_num [Nat.factorial]; ring)

/-- Uniform $O(h^4)$ Taylor expansions of `chordBinormal γ (s + h) h` and `chordBinormal γ s h`
centered at `m = s + h / 2`. -/
theorem chordBinormal_midpoint_pm_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        let m := s + h / 2
        let b₁ := (1 / 2 : ℝ) • deriv (curveBinormal γ) m
        let b₂ := (1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m + chordBinormalCoeff2 γ m
        let b₃ := (1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m +
          (1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m
        ‖chordBinormal γ (s + h) h -
            (curveBinormal γ m + h • b₁ + h ^ 2 • b₂ + h ^ 3 • b₃)‖ ≤ C * h ^ 4 ∧
          ‖chordBinormal γ s h -
              (curveBinormal γ m - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃)‖ ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_B, hh1, hCB, hbin⟩ := chordBinormal_expansion hγ hunit hJ hab hκ₀ hκ
  have hB4_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 4 (curveBinormal γ) y := fun y hy ↦
    contDiffAt_curveBinormal hγ hunit (hJ hy) ((hκ₀.trans_le (hκ y hy)).ne')
  have hCB2_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 (chordBinormalCoeff2 γ) y := fun y hy ↦
    contDiffAt_chordBinormalCoeff2 hγ hunit (hJ hy) ((hκ₀.trans_le (hκ y hy)).ne')
  obtain ⟨M_B4, hMB4_nn, hMB4⟩ := uniform_iteratedDeriv_bound (m := 4) hab hB4_mem (k := 4) le_rfl
  obtain ⟨M_CB2, hMCB2_nn, hMCB2⟩ :=
    uniform_iteratedDeriv_bound (m := 2) hab hCB2_mem (k := 2) le_rfl
  refine ⟨h₁, C_B + M_B4 / 96 + M_CB2 / 4, hh1, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨hs, hm, hsp⟩ := mem_Icc_cell_points hh_pos hsm hs2
  set m := s + h / 2
  have hb_p := (hbin hh_pos hh_lt (by simpa [add_sub_cancel_right] using hs) hsp
    (by simpa [two_mul, add_assoc] using hs2)).2
  have hb_m := (hbin hh_pos hh_lt hsm hs hsp).2
  have hm_p : m + (1 : ℝ) * (h / 2) ∈ Icc a b := by
    simpa [m, one_mul, show s + h / 2 + h / 2 = s + h by ring] using hsp
  have hm_m : m + (-1 : ℝ) * (h / 2) ∈ Icc a b := by
    simpa [m, show s + h / 2 + -1 * (h / 2) = s by ring] using hs
  have htB_p := curveBinormal_taylor3_signed hB4_mem hm hm_p hMB4 hh_pos.le (by norm_num)
  have htB_m := curveBinormal_taylor3_signed hB4_mem hm hm_m hMB4 hh_pos.le (by norm_num)
  have htCB_p := h2_chordBinormalCoeff2_taylor1_signed hCB2_mem hm hm_p hMCB2 hh_pos.le
    (by norm_num)
  have htCB_m := h2_chordBinormalCoeff2_taylor1_signed hCB2_mem hm hm_m hMCB2 hh_pos.le
    (by norm_num)
  rw [show m + (1 : ℝ) * (h / 2) = s + h by dsimp only [m]; ring] at htB_p htCB_p
  simp only [one_mul] at htB_p htCB_p
  rw [show m + (-1 : ℝ) * (h / 2) = s by dsimp only [m]; ring] at htB_m htCB_m
  simp only [neg_one_mul] at htB_m htCB_m
  refine ⟨?_, ?_⟩
  · rw [show chordBinormal γ (s + h) h -
        (curveBinormal γ m + h • ((1 / 2 : ℝ) • deriv (curveBinormal γ) m) +
          h ^ 2 • ((1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m +
            chordBinormalCoeff2 γ m) +
          h ^ 3 • ((1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m +
            (1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m)) =
      (chordBinormal γ (s + h) h -
        (curveBinormal γ (s + h) + h ^ 2 • chordBinormalCoeff2 γ (s + h))) +
      (curveBinormal γ (s + h) -
        (curveBinormal γ m + h • ((1 / 2 : ℝ) • deriv (curveBinormal γ) m) +
          h ^ 2 • ((1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m) +
          h ^ 3 • ((1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m))) +
      (h ^ 2 • chordBinormalCoeff2 γ (s + h) -
        (h ^ 2 • chordBinormalCoeff2 γ m +
          h ^ 3 • ((1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m))) by
      simp only [smul_add]; module]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hb_p htB_p)) htCB_p)).trans_eq ?_
    ring
  · rw [show chordBinormal γ s h -
        (curveBinormal γ m - h • ((1 / 2 : ℝ) • deriv (curveBinormal γ) m) +
          h ^ 2 • ((1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m +
            chordBinormalCoeff2 γ m) -
          h ^ 3 • ((1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m +
            (1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m)) =
      (chordBinormal γ s h -
        (curveBinormal γ s + h ^ 2 • chordBinormalCoeff2 γ s)) +
      (curveBinormal γ s -
        (curveBinormal γ m + (-h) • ((1 / 2 : ℝ) • deriv (curveBinormal γ) m) +
          h ^ 2 • ((1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m) +
          (-h ^ 3) • ((1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m))) +
      (h ^ 2 • chordBinormalCoeff2 γ s -
        (h ^ 2 • chordBinormalCoeff2 γ m +
          (-h ^ 3) • ((1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m))) by
      simp only [smul_add, neg_smul]; module]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hb_m htB_m)) htCB_m)).trans_eq ?_
    ring

end BinormalCoeff2DerivAndMidpoint

section NormalAndInnerProductExpansions

/-- Midpoint $O(h^2)$ tangent coefficient `t₂(m)` from `chordUnitTangent_expansion`. -/
private noncomputable def chordTanMid2 (γ : ℝ → ℝ³) (m : ℝ) : ℝ³ :=
  (1 / 24 : ℝ) • (deriv (frenetCurvature γ) m • principalNormal γ m +
    (frenetCurvature γ m * frenetTorsion γ m) • curveBinormal γ m)

/-- Uniform bounds on `b₁, b₂, b₃, t₂` on `Icc a b`. -/
private lemma uniform_midpoint_coeff_bounds {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ M₁ M₂ M₃ M_t2 : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧ 0 ≤ M_t2 ∧
      ∀ m ∈ Icc a b,
        ‖chordBinMid1 γ m‖ ≤ M₁ ∧ ‖chordBinMid2 γ m‖ ≤ M₂ ∧
          ‖chordBinMid3 γ m‖ ≤ M₃ ∧ ‖chordTanMid2 γ m‖ ≤ M_t2 := by
  have hB4_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 4 (curveBinormal γ) y := fun y hy ↦
    contDiffAt_curveBinormal hγ hunit (hJ hy) ((hκ₀.trans_le (hκ y hy)).ne')
  have hCB2_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 (chordBinormalCoeff2 γ) y := fun y hy ↦
    contDiffAt_chordBinormalCoeff2 hγ hunit (hJ hy) ((hκ₀.trans_le (hκ y hy)).ne')
  have hκ4_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 4 (frenetCurvature γ) y := fun y hy ↦
    contDiffAt_frenetCurvature hγ hunit (hJ hy) ((hκ₀.trans_le (hκ y hy)).ne')
  have hτ3_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 3 (frenetTorsion γ) y := fun y hy ↦
    contDiffAt_frenetTorsion hγ hunit (hJ hy) ((hκ₀.trans_le (hκ y hy)).ne')
  obtain ⟨M_B1, hMB1_nn, hMB1⟩ := uniform_iteratedDeriv_bound (m := 4) hab hB4_mem (k := 1)
    (by norm_num)
  obtain ⟨M_B2, hMB2_nn, hMB2⟩ := uniform_iteratedDeriv_bound (m := 4) hab hB4_mem (k := 2)
    (by norm_num)
  obtain ⟨M_B3, hMB3_nn, hMB3⟩ := uniform_iteratedDeriv_bound (m := 4) hab hB4_mem (k := 3)
    (by norm_num)
  obtain ⟨M_CB0, hMCB0_nn, hMCB0⟩ := uniform_iteratedDeriv_bound (m := 2) hab hCB2_mem (k := 0)
    (by norm_num)
  obtain ⟨M_CB1, hMCB1_nn, hMCB1⟩ := uniform_iteratedDeriv_bound (m := 2) hab hCB2_mem (k := 1)
    (by norm_num)
  obtain ⟨M_κ, hMκ_nn, hMκ⟩ := uniform_iteratedDeriv_bound (m := 4) hab hκ4_mem (k := 0)
    (by norm_num)
  obtain ⟨M_κ', hMκ'_nn, hMκ'⟩ := uniform_iteratedDeriv_bound (m := 4) hab hκ4_mem (k := 1)
    (by norm_num)
  obtain ⟨M_τ, hMτ_nn, hMτ⟩ := uniform_iteratedDeriv_bound (m := 3) hab hτ3_mem (k := 0)
    (by norm_num)
  refine ⟨M_B1 / 2, M_B2 / 8 + M_CB0, M_B3 / 48 + M_CB1 / 2, (M_κ' + M_κ * M_τ) / 24,
    by positivity, by positivity, by positivity, by positivity, fun m hm ↦ ?_⟩
  have hκne : frenetCurvature γ m ≠ 0 := (hκ₀.trans_le (hκ m hm)).ne'
  have hf := frenetFrame_at hunit (hJ hm) hκne
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hMB1 m hm; rw [iteratedDeriv_one] at h1
    rw [chordBinMid1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  · have h2 := hMB2 m hm; have h0 := hMCB0 m hm; rw [iteratedDeriv_zero] at h0
    rw [chordBinMid2]
    refine (norm_add_le _ _).trans (add_le_add ?_ h0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring)
  · have h3 := hMB3 m hm; have h1 := hMCB1 m hm; rw [iteratedDeriv_one] at h1
    rw [chordBinMid3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  · have hk0 := hMκ m hm; rw [iteratedDeriv_zero, Real.norm_eq_abs] at hk0
    have hk1 := hMκ' m hm; rw [iteratedDeriv_one, Real.norm_eq_abs] at hk1
    have ht0 := hMτ m hm; rw [iteratedDeriv_zero, Real.norm_eq_abs] at ht0
    rw [chordTanMid2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hN : ‖deriv (frenetCurvature γ) m • principalNormal γ m‖ ≤ M_κ' := by
      rw [norm_smul, Real.norm_eq_abs, hf.norm_n, mul_one]; exact hk1
    have hB : ‖(frenetCurvature γ m * frenetTorsion γ m) • curveBinormal γ m‖ ≤ M_κ * M_τ := by
      rw [norm_smul, Real.norm_eq_abs, hf.norm_b, mul_one, abs_mul]
      exact mul_le_mul hk0 ht0 (abs_nonneg _) hMκ_nn
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hN hB))
      (by norm_num)).trans_eq (by ring)

/-- Algebraic expansion of `cross3 (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃) (T₀ + h ^ 2 • t₂)`. -/
private lemma cross3_chordNormal_poly (B₀ b₁ b₂ b₃ T₀ t₂ : ℝ³) (h : ℝ) :
    cross3 (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃) (T₀ + h ^ 2 • t₂) -
        (cross3 B₀ T₀ + h • (-cross3 b₁ T₀) +
          h ^ 2 • (cross3 b₂ T₀ + cross3 B₀ t₂) +
          h ^ 3 • (-(cross3 b₃ T₀ + cross3 b₁ t₂))) =
      h ^ 4 • cross3 b₂ t₂ - h ^ 5 • cross3 b₃ t₂ := by
  simp only [cross3_sub_left, cross3_add_left, cross3_add_right, cross3_smul_left,
    cross3_smul_right, smul_add, smul_sub, smul_neg, smul_smul]
  rw [show h ^ 2 * h = h ^ 3 by ring, show h ^ 2 * h ^ 2 = h ^ 4 by ring,
    show h ^ 2 * h ^ 3 = h ^ 5 by ring]
  module

/-- Uniform $O(h^4)$ expansion of `chordNormal γ s h` around `m = s + h / 2`. -/
private lemma chordNormal_midpoint_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        let m := s + h / 2
        let b₁ := chordBinMid1 γ m
        let b₂ := chordBinMid2 γ m
        let b₃ := chordBinMid3 γ m
        let t₂ := chordTanMid2 γ m
        ‖chordNormal γ s h -
            (cross3 (curveBinormal γ m) (curveTangent γ m) +
              h • (-cross3 b₁ (curveTangent γ m)) +
              h ^ 2 • (cross3 b₂ (curveTangent γ m) + cross3 (curveBinormal γ m) t₂) +
              h ^ 3 • (-(cross3 b₃ (curveTangent γ m) + cross3 b₁ t₂)))‖ ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_B, hh1, hCB, hbin⟩ :=
    chordBinormal_midpoint_pm_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_T, hh2, hCT, htan⟩ := chordUnitTangent_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M₁, M₂, M₃, M_t2, hM1, hM2, hM3, hMt2, hbd⟩ :=
    uniform_midpoint_coeff_bounds hγ hunit hJ hab hκ₀ hκ
  refine ⟨min (min h₁ h₂) 1, C_B + (1 + M₁ + M₂ + M₃) * C_T + M₂ * M_t2 + M₃ * M_t2,
    lt_min (lt_min hh1 hh2) zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨hs, hm, hsp⟩ := mem_Icc_cell_points hh_pos hsm hs2
  have hh_le1 : h ≤ 1 := hh_lt.le.trans (min_le_right _ _)
  have hBm := (hbin hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hsm hs2).2
  have hTm := htan hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hs hsp
  set m := s + h / 2
  set B₀ := curveBinormal γ m
  set T₀ := curveTangent γ m
  set b₁ := chordBinMid1 γ m
  set b₂ := chordBinMid2 γ m
  set b₃ := chordBinMid3 γ m
  set t₂ := chordTanMid2 γ m
  have hκne : frenetCurvature γ m ≠ 0 := (hκ₀.trans_le (hκ m hm)).ne'
  have hf := frenetFrame_at hunit (hJ hm) hκne
  obtain ⟨hb1_le, hb2_le, hb3_le, ht2_le⟩ := hbd m hm
  change ‖chordBinormal γ s h - (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃)‖ ≤ C_B * h ^ 4 at hBm
  change ‖chordUnitTangent γ s h - (T₀ + h ^ 2 • t₂)‖ ≤ C_T * h ^ 4 at hTm
  set B_app := B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃
  set T_app := T₀ + h ^ 2 • t₂
  set r_B := chordBinormal γ s h - B_app
  set r_T := chordUnitTangent γ s h - T_app
  have hB_app_bd : ‖B_app‖ ≤ 1 + M₁ + M₂ + M₃ := by
    dsimp only [B_app]
    rw [show B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃ =
      B₀ + h • (-b₁) + h ^ 2 • b₂ + h ^ 3 • (-b₃) by module]
    exact norm_poly3_le hh_pos.le hh_le1 hf.norm_b.le
      (by simpa [norm_neg] using hb1_le) hb2_le (by simpa [norm_neg] using hb3_le)
  have hcross_split : chordNormal γ s h -
        (cross3 B₀ T₀ + h • (-cross3 b₁ T₀) +
          h ^ 2 • (cross3 b₂ T₀ + cross3 B₀ t₂) +
          h ^ 3 • (-(cross3 b₃ T₀ + cross3 b₁ t₂))) =
      cross3 r_B (chordUnitTangent γ s h) + cross3 B_app r_T +
        h ^ 4 • cross3 b₂ t₂ - h ^ 5 • cross3 b₃ t₂ := by
    have h1 : chordNormal γ s h =
        cross3 r_B (chordUnitTangent γ s h) + cross3 B_app r_T + cross3 B_app T_app := by
      rw [chordNormal_def, show chordBinormal γ s h = B_app + r_B by dsimp only [r_B]; module,
        cross3_add_left, show chordUnitTangent γ s h = T_app + r_T by dsimp only [r_T]; module,
        cross3_add_right]
      module
    have hc := cross3_chordNormal_poly B₀ b₁ b₂ b₃ T₀ t₂ h
    rw [h1]
    dsimp only [B_app, T_app]
    rw [show cross3 r_B (chordUnitTangent γ s h) +
          cross3 (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃) r_T +
          cross3 (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃) (T₀ + h ^ 2 • t₂) -
        (cross3 B₀ T₀ + h • (-cross3 b₁ T₀) +
          h ^ 2 • (cross3 b₂ T₀ + cross3 B₀ t₂) +
          h ^ 3 • (-(cross3 b₃ T₀ + cross3 b₁ t₂))) =
      cross3 r_B (chordUnitTangent γ s h) +
        cross3 (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃) r_T +
        (cross3 (B₀ - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃) (T₀ + h ^ 2 • t₂) -
          (cross3 B₀ T₀ + h • (-cross3 b₁ T₀) +
            h ^ 2 • (cross3 b₂ T₀ + cross3 B₀ t₂) +
            h ^ 3 • (-(cross3 b₃ T₀ + cross3 b₁ t₂)))) by abel, hc]
    abel
  have ht1 : ‖cross3 r_B (chordUnitTangent γ s h)‖ ≤ C_B * h ^ 4 :=
    (norm_cross3_le _ _).trans ((mul_le_mul hBm (norm_chordUnitTangent_le_one γ s h)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have ht2 : ‖cross3 B_app r_T‖ ≤ (1 + M₁ + M₂ + M₃) * C_T * h ^ 4 :=
    (norm_cross3_le _ _).trans ((mul_le_mul hB_app_bd hTm (norm_nonneg _) (by positivity)).trans_eq
      (by ring))
  have ht3 : ‖h ^ 4 • cross3 b₂ t₂‖ ≤ M₂ * M_t2 * h ^ 4 :=
    norm_pow_smul_le hh_pos.le ((norm_cross3_le b₂ t₂).trans
      (mul_le_mul hb2_le ht2_le (norm_nonneg _) hM2))
  have ht4 : ‖-(h ^ 5 • cross3 b₃ t₂)‖ ≤ M₃ * M_t2 * h ^ 4 := by
    rw [norm_neg]
    have hh5_le : h ^ 5 ≤ h ^ 4 := pow_le_pow_of_le_one hh_pos.le hh_le1 (by omega)
    have hc : ‖cross3 b₃ t₂‖ ≤ M₃ * M_t2 :=
      (norm_cross3_le b₃ t₂).trans (mul_le_mul hb3_le ht2_le (norm_nonneg _) hM3)
    exact (norm_pow_smul_le hh_pos.le hc).trans
      ((mul_le_mul_of_nonneg_left hh5_le (by positivity)).trans_eq (by ring))
  change ‖chordNormal γ s h -
      (cross3 B₀ T₀ + h • (-cross3 b₁ T₀) +
        h ^ 2 • (cross3 b₂ T₀ + cross3 B₀ t₂) +
        h ^ 3 • (-(cross3 b₃ T₀ + cross3 b₁ t₂)))‖ ≤ _
  rw [hcross_split, sub_eq_add_neg]
  exact (norm_sum4_le ht1 ht2 ht3 ht4).trans_eq (by ring)

/-- Exact Frenet identities for the midpoint inner products of `chordBinMid1..3` and
`chordTanMid2` at an interior point `m ∈ interior I` with `κ(m) ≠ 0`. -/
private lemma midpoint_inner_identities {γ : ℝ → ℝ³} {I : Set ℝ} {m : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hm : m ∈ interior I) (hκ : frenetCurvature γ m ≠ 0) :
    let B := curveBinormal γ m
    let T := curveTangent γ m
    let N := principalNormal γ m
    let b₁ := chordBinMid1 γ m
    let b₂ := chordBinMid2 γ m
    let b₃ := chordBinMid3 γ m
    let t₂ := chordTanMid2 γ m
    let n₀ := cross3 B T
    let n₁ := -cross3 b₁ T
    let n₂ := cross3 b₂ T + cross3 B t₂
    let n₃ := -(cross3 b₃ T + cross3 b₁ t₂)
    b₁ = (-(frenetTorsion γ m / 2)) • N ∧
      ⟪B, b₂⟫ = -(frenetTorsion γ m ^ 2 / 8) ∧
      (⟪B, B⟫ = 1 ∧ ⟪B, -b₁⟫ + ⟪b₁, B⟫ = 0 ∧
        ⟪B, b₂⟫ + ⟪b₁, -b₁⟫ + ⟪b₂, B⟫ = -(frenetTorsion γ m ^ 2 / 2) ∧
        ⟪B, -b₃⟫ + ⟪b₁, b₂⟫ + ⟪b₂, -b₁⟫ + ⟪b₃, B⟫ = 0) ∧
      (-(⟪B, n₀⟫) = 0 ∧ -(⟪B, n₁⟫ + ⟪b₁, n₀⟫) = frenetTorsion γ m ∧
        -(⟪B, n₂⟫ + ⟪b₁, n₁⟫ + ⟪b₂, n₀⟫) = 0 ∧
        -(⟪B, n₃⟫ + ⟪b₁, n₂⟫ + ⟪b₂, n₁⟫ + ⟪b₃, n₀⟫) = chordSinPhiCoeff3 γ m) := by
  have hf := frenetFrame_at hunit hm hκ
  obtain ⟨_, _, hB_d⟩ := hasDerivAt_frenet_unitSpeed hγ hunit hm hκ
  obtain ⟨hB2, hB3⟩ := iteratedDeriv_two_three_curveBinormal_unitSpeed hγ hunit hm hκ
  have hCB' := deriv_chordBinormalCoeff2_unitSpeed hγ hunit hm hκ
  set B := curveBinormal γ m
  set T := curveTangent γ m
  set N := principalNormal γ m
  set κ := frenetCurvature γ m
  set τ := frenetTorsion γ m
  set κ' := deriv (frenetCurvature γ) m
  set κ'' := iteratedDeriv 2 (frenetCurvature γ) m
  set τ' := deriv (frenetTorsion γ) m
  set τ'' := iteratedDeriv 2 (frenetTorsion γ) m
  set b₁ := chordBinMid1 γ m
  set b₂ := chordBinMid2 γ m
  set b₃ := chordBinMid3 γ m
  set t₂ := chordTanMid2 γ m
  have hb1_eq : b₁ = (-(τ / 2)) • N := by
    rw [show b₁ = (1 / 2 : ℝ) • deriv (curveBinormal γ) m from rfl, hB_d.deriv, smul_smul]
    congr 1; ring
  have hB_CB : ⟪B, chordBinormalCoeff2 γ m⟫ = 0 := by
    rw [chordBinormalCoeff2_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hf.inner_b_t, hf.inner_b_n, mul_zero, mul_zero, sub_zero]
  have hB_b2 : ⟪B, b₂⟫ = -(τ ^ 2 / 8) := by
    rw [show b₂ = (1 / 8 : ℝ) • iteratedDeriv 2 (curveBinormal γ) m +
      chordBinormalCoeff2 γ m from rfl, inner_add_right, real_inner_smul_right, hB_CB, add_zero,
      hB2, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
    ring
  have hb2_B : ⟪b₂, B⟫ = -(τ ^ 2 / 8) := by rw [real_inner_comm, hB_b2]
  have hn0_eq : cross3 B T = N := hf.cross3_b_t
  have hb1_cross_T : cross3 b₁ T = (τ / 2) • B := by
    rw [hb1_eq, cross3_smul_left, hf.cross3_n_t, smul_neg, neg_smul, neg_neg]
  have hn1_eq : -cross3 b₁ T = (-(τ / 2)) • B := by rw [hb1_cross_T, neg_smul]
  have hB_b3_T : ⟪B, cross3 b₃ T⟫ = -⟪b₃, N⟫ := by
    have h := tripleProduct3_swap_left B b₃ T
    rw [tripleProduct3_def, tripleProduct3_def, hf.cross3_b_t] at h
    linarith [h]
  have hB_b1_t2 : ⟪B, cross3 b₁ t₂⟫ = 0 := by
    have ht2_eq : t₂ = (1 / 24 : ℝ) • (κ' • N + (κ * τ) • B) := rfl
    rw [hb1_eq, ht2_eq, cross3_smul_left, cross3_smul_right, cross3_add_right, cross3_smul_right,
      cross3_smul_right, cross3_self, smul_zero, zero_add, hf.cross3_n_b, smul_smul, smul_smul,
      real_inner_smul_right, hf.inner_b_t, mul_zero]
  have hb1_B_t2 : ⟪b₁, cross3 B t₂⟫ = 0 := by
    have ht2_eq : t₂ = (1 / 24 : ℝ) • (κ' • N + (κ * τ) • B) := rfl
    rw [hb1_eq, ht2_eq, cross3_smul_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_self, smul_zero, add_zero, hf.cross3_b_n, smul_neg, smul_neg, real_inner_smul_left,
      inner_neg_right, real_inner_smul_right, real_inner_smul_right, hf.inner_n_t, mul_zero,
      mul_zero, neg_zero, mul_zero]
  have hb1_b2_T : ⟪b₁, cross3 b₂ T⟫ = τ ^ 3 / 16 := by
    have hcyc : ⟪N, cross3 b₂ T⟫ = ⟪B, b₂⟫ := by
      have h := (tripleProduct3_cyclic T N b₂).symm
      rw [tripleProduct3_def, tripleProduct3_eq_inner_cross3_left, hf.cross3_t_n] at h
      exact h
    rw [hb1_eq, real_inner_smul_left, hcyc, hB_b2]; ring
  have hb3_N : ⟪b₃, N⟫ =
      (κ ^ 2 * τ - τ'' + τ ^ 3) / 48 +
        (-(κ ^ 2 * τ / 6) - κ'' * τ / (6 * κ) - κ' * τ' / (6 * κ) +
          κ' ^ 2 * τ / (6 * κ ^ 2) - τ'' / 12) / 2 := by
    rw [show b₃ = (1 / 48 : ℝ) • iteratedDeriv 3 (curveBinormal γ) m +
      (1 / 2 : ℝ) • deriv (chordBinormalCoeff2 γ) m from rfl,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, hB3, hCB']
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hf.inner_t_n, hf.inner_n_n,
      hf.inner_b_n, mul_zero, mul_one, zero_add, sub_zero]
    ring
  refine ⟨hb1_eq, hB_b2, ⟨hf.inner_b_b, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [inner_neg_right, real_inner_comm b₁ B]; ring
  · rw [hB_b2, hb2_B, inner_neg_right, hb1_eq, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n]
    ring
  · rw [inner_neg_right, inner_neg_right, real_inner_comm b₃ B, real_inner_comm b₂ b₁]; ring
  · rw [hn0_eq, hf.inner_b_n, neg_zero]
  · rw [hn0_eq, hn1_eq, real_inner_smul_right, hf.inner_b_b, hb1_eq, real_inner_smul_left,
      hf.inner_n_n]
    ring
  · rw [hn0_eq, hn1_eq, inner_add_right, inner_self_cross3, add_zero, real_inner_smul_right,
      hb1_eq, real_inner_smul_left, hf.inner_n_b, mul_zero, mul_zero,
      show ⟪B, cross3 b₂ T⟫ = -⟪b₂, N⟫ by
        have h := tripleProduct3_swap_left B b₂ T
        rw [tripleProduct3_def, tripleProduct3_def, hf.cross3_b_t] at h
        linarith [h]]
    ring
  · rw [hn0_eq, hn1_eq, inner_neg_right, inner_add_right, hB_b3_T, hB_b1_t2, add_zero,
      inner_add_right, hb1_b2_T, hb1_B_t2, add_zero, real_inner_smul_right, hb2_B, hb3_N,
      chordSinPhiCoeff3_def]
    dsimp only [κ, τ, κ', κ'', τ', τ'']
    have hκ' : frenetCurvature γ m ≠ 0 := hκ
    field_simp [hκ']
    ring

/-- Uniform $O(h^4)$ asymptotic expansion of `-⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫`
centered at `m = s + h / 2`. -/
private lemma neg_inner_chordBinormal_chordNormal_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |-⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫ -
            (h * frenetTorsion γ (s + h / 2) +
              h ^ 3 * chordSinPhiCoeff3 γ (s + h / 2))| ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_B, hh1, hCB, hbin⟩ :=
    chordBinormal_midpoint_pm_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_N, hh2, hCN, hnor⟩ := chordNormal_midpoint_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M₁, M₂, M₃, M_t2, hM1, hM2, hM3, hMt2, hbd⟩ :=
    uniform_midpoint_coeff_bounds hγ hunit hJ hab hκ₀ hκ
  refine ⟨min (min h₁ h₂) 1,
    C_B + (1 + M₁ + M₂ + M₃) * C_N +
      M₁ * (M₃ + M₁ * M_t2) + M₂ * (M₂ + M_t2) + M₃ * M₁ +
      M₂ * (M₃ + M₁ * M_t2) + M₃ * (M₂ + M_t2) + M₃ * (M₃ + M₁ * M_t2),
    lt_min (lt_min hh1 hh2) zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨_, hm, _⟩ := mem_Icc_cell_points hh_pos hsm hs2
  have hh_le1 : h ≤ 1 := hh_lt.le.trans (min_le_right _ _)
  have hBp := (hbin hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hsm hs2).1
  have hNs := hnor hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hsm hs2
  set m := s + h / 2
  set B := curveBinormal γ m
  set T := curveTangent γ m
  set b₁ := chordBinMid1 γ m
  set b₂ := chordBinMid2 γ m
  set b₃ := chordBinMid3 γ m
  set t₂ := chordTanMid2 γ m
  have hκne : frenetCurvature γ m ≠ 0 := (hκ₀.trans_le (hκ m hm)).ne'
  have hf := frenetFrame_at hunit (hJ hm) hκne
  obtain ⟨hb1_le, hb2_le, hb3_le, ht2_le⟩ := hbd m hm
  have hn1_bd : ‖-cross3 b₁ T‖ ≤ M₁ := by
    rw [norm_neg]; exact (norm_cross3_le b₁ T).trans (by rw [hf.norm_t, mul_one]; exact hb1_le)
  have hn2_bd : ‖cross3 b₂ T + cross3 B t₂‖ ≤ M₂ + M_t2 :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_cross3_le b₂ T).trans (by rw [hf.norm_t, mul_one]; exact hb2_le))
      ((norm_cross3_le B t₂).trans (by rw [hf.norm_b, one_mul]; exact ht2_le)))
  have hn3_bd : ‖-(cross3 b₃ T + cross3 b₁ t₂)‖ ≤ M₃ + M₁ * M_t2 := by
    rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_cross3_le b₃ T).trans (by rw [hf.norm_t, mul_one]; exact hb3_le))
      ((norm_cross3_le b₁ t₂).trans (mul_le_mul hb1_le ht2_le (norm_nonneg _) hM1)))
  have hinner := inner_poly3_o4 hh_pos hh_le1 hCB (norm_chordNormal_le_one γ s h)
    hf.norm_b.le hb1_le hb2_le hb3_le hn1_bd hn2_bd hn3_bd hBp hNs
  obtain ⟨_, _, _, hs0, hs1, hs2', hs3⟩ := midpoint_inner_identities hγ hunit (hJ hm) hκne
  have hexpr : ⟪B, cross3 B T⟫ + h * (⟪B, -cross3 b₁ T⟫ + ⟪b₁, cross3 B T⟫) +
        h ^ 2 * (⟪B, cross3 b₂ T + cross3 B t₂⟫ + ⟪b₁, -cross3 b₁ T⟫ +
          ⟪b₂, cross3 B T⟫) +
        h ^ 3 * (⟪B, -(cross3 b₃ T + cross3 b₁ t₂)⟫ + ⟪b₁, cross3 b₂ T + cross3 B t₂⟫ +
          ⟪b₂, -cross3 b₁ T⟫ + ⟪b₃, cross3 B T⟫) =
      -(h * frenetTorsion γ m + h ^ 3 * chordSinPhiCoeff3 γ m) := by
    have h0 : ⟪B, cross3 B T⟫ = 0 := by dsimp only [B, T]; linarith only [hs0]
    have h1 : ⟪B, -cross3 b₁ T⟫ + ⟪b₁, cross3 B T⟫ = -frenetTorsion γ m := by
      dsimp only [B, T, b₁]; linarith only [hs1]
    have h2 : ⟪B, cross3 b₂ T + cross3 B t₂⟫ + ⟪b₁, -cross3 b₁ T⟫ + ⟪b₂, cross3 B T⟫ = 0 := by
      dsimp only [B, T, b₁, b₂, t₂]; linarith only [hs2']
    have h3 : ⟪B, -(cross3 b₃ T + cross3 b₁ t₂)⟫ + ⟪b₁, cross3 b₂ T + cross3 B t₂⟫ +
        ⟪b₂, -cross3 b₁ T⟫ + ⟪b₃, cross3 B T⟫ = -chordSinPhiCoeff3 γ m := by
      dsimp only [B, T, b₁, b₂, b₃, t₂]; linarith only [hs3]
    rw [h0, h1, h2, h3]
    ring
  rw [hexpr] at hinner
  rw [show -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫ -
      (h * frenetTorsion γ (s + h / 2) + h ^ 3 * chordSinPhiCoeff3 γ (s + h / 2)) =
    -(⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫ -
      -(h * frenetTorsion γ m + h ^ 3 * chordSinPhiCoeff3 γ m)) by dsimp only [m]; ring, abs_neg]
  exact hinner

/-- Uniform $O(h^4)$ asymptotic expansion of `⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫`
centered at `m = s + h / 2`. -/
private lemma inner_chordBinormal_chordBinormal_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫ -
            (1 - h ^ 2 / 2 * frenetTorsion γ (s + h / 2) ^ 2)| ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_B, hh1, hCB, hbin⟩ :=
    chordBinormal_midpoint_pm_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M₁, M₂, M₃, _, hM1, hM2, hM3, _, hbd⟩ :=
    uniform_midpoint_coeff_bounds hγ hunit hJ hab hκ₀ hκ
  refine ⟨min h₁ 1,
    C_B + (1 + M₁ + M₂ + M₃) * C_B +
      M₁ * M₃ + M₂ * M₂ + M₃ * M₁ + M₂ * M₃ + M₃ * M₂ + M₃ * M₃,
    lt_min hh1 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨_, hm, _⟩ := mem_Icc_cell_points hh_pos hsm hs2
  have hh_lt1 : h < h₁ := hh_lt.trans_le (min_le_left _ _)
  have hh_le1 : h ≤ 1 := hh_lt.le.trans (min_le_right _ _)
  obtain ⟨hBp, hBm⟩ := hbin hh_pos hh_lt1 hsm hs2
  set m := s + h / 2
  set B := curveBinormal γ m
  set b₁ := chordBinMid1 γ m
  set b₂ := chordBinMid2 γ m
  set b₃ := chordBinMid3 γ m
  have hκne : frenetCurvature γ m ≠ 0 := (hκ₀.trans_le (hκ m hm)).ne'
  have hf := frenetFrame_at hunit (hJ hm) hκne
  obtain ⟨hb1_le, hb2_le, hb3_le, _⟩ := hbd m hm
  have hBm' : ‖chordBinormal γ s h - (B + h • (-b₁) + h ^ 2 • b₂ + h ^ 3 • (-b₃))‖ ≤
      C_B * h ^ 4 := by
    rwa [show B + h • (-b₁) + h ^ 2 • b₂ + h ^ 3 • (-b₃) =
      B - h • b₁ + h ^ 2 • b₂ - h ^ 3 • b₃ by simp only [smul_neg]; module]
  have hinner := inner_poly3_o4 hh_pos hh_le1 hCB (norm_chordBinormal_le_one γ s h)
    hf.norm_b.le hb1_le hb2_le hb3_le (by simpa [norm_neg] using hb1_le)
    hb2_le (by simpa [norm_neg] using hb3_le) hBp hBm'
  obtain ⟨_, _, ⟨hc0, hc1, hc2, hc3⟩, _⟩ := midpoint_inner_identities hγ hunit (hJ hm) hκne
  dsimp only [B, b₁, b₂, b₃] at hinner
  rw [hc0, hc1, hc2, hc3] at hinner
  dsimp only [m] at hinner
  simpa only [mul_zero, add_zero, show 1 + h ^ 2 * -(frenetTorsion γ (s + h / 2) ^ 2 / 2) =
    1 - h ^ 2 / 2 * frenetTorsion γ (s + h / 2) ^ 2 by ring] using hinner

end NormalAndInnerProductExpansions

section MainTorsionAngleExpansions

/-- Nondegeneracy of the three chord tangents and two adjacent binormal cross products on the
4-point cell `[s - h, s + 2 * h] ⊆ Icc a b`. -/
private lemma chordTorsionAngle_cell_nondegenerate {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        chordUnitTangent γ (s - h) h ≠ 0 ∧ chordUnitTangent γ s h ≠ 0 ∧
          chordUnitTangent γ (s + h) h ≠ 0 ∧
          cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0 ∧
          cross3 (chordUnitTangent γ s h) (chordUnitTangent γ (s + h) h) ≠ 0 := by
  obtain ⟨h₀, _, hh0, _, htan⟩ := chordTurningTanHalf_expansion_refined hγ hunit hJ hab hκ₀ hκ
  refine ⟨h₀, hh0, fun s h hh_pos hh_lt hsm hs2 ↦ ?_⟩
  obtain ⟨hs, _, hsp⟩ := mem_Icc_cell_points hh_pos hsm hs2
  obtain ⟨hTm, hTs, _, _, hB0, _⟩ := htan hh_pos hh_lt hsm hs hsp
  obtain ⟨_, hTp, _, _, hB1, _⟩ := htan hh_pos hh_lt
    (by simpa [add_sub_cancel_right] using hs) hsp
    (by simpa [two_mul, add_assoc] using hs2)
  rw [add_sub_cancel_right] at hB1
  exact ⟨hTm, hTs, hTp, hB0, hB1⟩

/-- Uniform $O(h^4)$ asymptotic expansion of `Real.sin (chordTorsionAngle γ s h)` centered at
`m = s + h / 2`, together with chord-tangent and binormal nondegeneracy on `[s - h, s + 2 * h]`. -/
theorem sin_chordTorsionAngle_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        chordUnitTangent γ (s - h) h ≠ 0 ∧ chordUnitTangent γ s h ≠ 0 ∧
          chordUnitTangent γ (s + h) h ≠ 0 ∧
          InnerProductGeometry.cross3
            (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0 ∧
          InnerProductGeometry.cross3
            (chordUnitTangent γ s h) (chordUnitTangent γ (s + h) h) ≠ 0 ∧
          |Real.sin (chordTorsionAngle γ s h) -
              (h * InnerProductGeometry.frenetTorsion γ (s + h / 2) +
                h ^ 3 * chordSinPhiCoeff3 γ (s + h / 2))| ≤ C * h ^ 4 := by
  obtain ⟨h₁, hh1, hnd⟩ := chordTorsionAngle_cell_nondegenerate hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_s, hh2, hCs, hsin⟩ :=
    neg_inner_chordBinormal_chordNormal_expansion hγ hunit hJ hab hκ₀ hκ
  refine ⟨min h₁ h₂, C_s, lt_min hh1 hh2, hCs, fun s h hh_pos hh_lt hsm hs2 ↦ ?_⟩
  obtain ⟨hTm, hTs, hTp, hB0, hB1⟩ :=
    hnd hh_pos (hh_lt.trans_le (min_le_left _ _)) hsm hs2
  have hsc := chordTorsionAngle_sin_cos hTs hB0 hB1
  have hbd := hsin hh_pos (hh_lt.trans_le (min_le_right _ _)) hsm hs2
  rw [← hsc.1] at hbd
  exact ⟨hTm, hTs, hTp, hB0, hB1, hbd⟩

/-- Uniform $O(h^4)$ asymptotic expansion of `Real.cos (chordTorsionAngle γ s h)` centered at
`m = s + h / 2`. -/
theorem cos_chordTorsionAngle_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |Real.cos (chordTorsionAngle γ s h) -
            (1 - h ^ 2 / 2 * InnerProductGeometry.frenetTorsion γ (s + h / 2) ^ 2)| ≤
          C * h ^ 4 := by
  obtain ⟨h₁, hh1, hnd⟩ := chordTorsionAngle_cell_nondegenerate hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_c, hh2, hCc, hcos⟩ :=
    inner_chordBinormal_chordBinormal_expansion hγ hunit hJ hab hκ₀ hκ
  refine ⟨min h₁ h₂, C_c, lt_min hh1 hh2, hCc, fun s h hh_pos hh_lt hsm hs2 ↦ ?_⟩
  obtain ⟨_, hTs, _, hB0, hB1⟩ :=
    hnd hh_pos (hh_lt.trans_le (min_le_left _ _)) hsm hs2
  have hsc := chordTorsionAngle_sin_cos hTs hB0 hB1
  have hbd := hcos hh_pos (hh_lt.trans_le (min_le_right _ _)) hsm hs2
  rwa [← hsc.2] at hbd

/-- Refined uniform $O(h^4)$ asymptotic expansion of `chordTorsionAngle γ s h` centered at
`m = s + h / 2`. -/
theorem chordTorsionAngle_expansion_refined {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |chordTorsionAngle γ s h -
            (h * InnerProductGeometry.frenetTorsion γ (s + h / 2) +
              h ^ 3 * chordPhiCoeff3 γ (s + h / 2))| ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_s, hh1, hCs, hsin⟩ :=
    neg_inner_chordBinormal_chordNormal_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_c, hh2, hCc, hcos⟩ :=
    inner_chordBinormal_chordBinormal_expansion hγ hunit hJ hab hκ₀ hκ
  have hτ_cd := (frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ).2.2.2
  have hE_cd := (chordPhiCoeff3_regularity hγ hunit hJ hκ₀ hκ).1
  obtain ⟨y_τ, _, hy_τ⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hτ_cd.continuousOn.norm
  obtain ⟨y_E, _, hy_E⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hE_cd.continuousOn.norm
  obtain ⟨M_τ, hMτ_nn, hτ_bd⟩ :
      ∃ M_τ : ℝ, 0 ≤ M_τ ∧ ∀ x ∈ Icc a b, |frenetTorsion γ x| ≤ M_τ :=
    ⟨‖frenetTorsion γ y_τ‖, norm_nonneg _, fun x hx ↦ (Real.norm_eq_abs _).symm ▸ (hy_τ hx)⟩
  obtain ⟨M_E, hME_nn, hE_bd⟩ :
      ∃ M_E : ℝ, 0 ≤ M_E ∧ ∀ x ∈ Icc a b, |chordSinPhiCoeff3 γ x| ≤ M_E :=
    ⟨‖chordSinPhiCoeff3 γ y_E‖, norm_nonneg _, fun x hx ↦ (Real.norm_eq_abs _).symm ▸ (hy_E hx)⟩
  set D_c := M_τ ^ 2 + 2 * C_c + 1
  have hDc_pos : 0 < D_c := by positivity
  obtain ⟨C_inv, hCinv_nn, hCinv_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = 2 * (C_c * (1 + M_τ ^ 2 / 2) + M_τ ^ 4 / 4) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_u, hCu_nn, hCu_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = 2 * C_s + (M_τ + M_E) * C_inv + M_E * M_τ ^ 2 / 2 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨M_u, hMu_nn, hMu_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = M_τ + M_E + M_τ ^ 3 / 2 + C_u :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_u1, hCu1_nn, hCu1_eq⟩ :
      ∃ x : ℝ, 0 ≤ x ∧ x = C_u + M_E + M_τ ^ 3 / 2 :=
    ⟨_, by positivity, rfl⟩
  let C_ref := M_u ^ 5 + C_u + C_u1 * (M_u ^ 2 + M_u * M_τ + M_τ ^ 2) / 3
  refine ⟨min (min h₁ h₂) (min 1 (1 / √D_c)), C_ref,
    lt_min (lt_min hh1 hh2) (lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hDc_pos))),
    by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨_, hm, _⟩ := mem_Icc_cell_points hh_pos hsm hs2
  have hh_lt1 : h < h₁ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_lt2 : h < h₂ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh_le1 : h ≤ 1 := hh_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_sq : h ^ 2 ≤ 1 / D_c := by
    have h1 := hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := pow_le_pow_left₀ hh_pos.le h1 2
    rwa [div_pow, one_pow, Real.sq_sqrt hDc_pos.le] at h2
  have hh2_le1 : h ^ 2 ≤ 1 := pow_le_one₀ hh_pos.le hh_le1
  have hh4_le_h2 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh_pos.le hh_le1 (by omega)
  have hh4_le_h3 : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one hh_pos.le hh_le1 (by omega)
  have hh4_le_h : h ^ 4 ≤ h :=
    (pow_le_pow_of_le_one hh_pos.le hh_le1 (by omega : 1 ≤ 4)).trans_eq (pow_one h)
  have hh5_le_h4 : h ^ 5 ≤ h ^ 4 := pow_le_pow_of_le_one hh_pos.le hh_le1 (by omega)
  set m := s + h / 2
  set τ := frenetTorsion γ m
  set E := chordSinPhiCoeff3 γ m
  set s_φ := -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫
  set c_φ := ⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫
  have hs_bd : |s_φ - (h * τ + h ^ 3 * E)| ≤ C_s * h ^ 4 := hsin hh_pos hh_lt1 hsm hs2
  have hc_bd : |c_φ - (1 - h ^ 2 / 2 * τ ^ 2)| ≤ C_c * h ^ 4 := hcos hh_pos hh_lt2 hsm hs2
  have hτ_le : |τ| ≤ M_τ := hτ_bd m hm
  have hE_le : |E| ≤ M_E := hE_bd m hm
  have hτ2_le : τ ^ 2 ≤ M_τ ^ 2 := sq_le_sq' (abs_le.mp hτ_le).1 (abs_le.mp hτ_le).2
  have hτ3_le : |τ| ^ 3 ≤ M_τ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hτ_le 3
  have hτ4_le : τ ^ 4 ≤ M_τ ^ 4 := by
    have := pow_le_pow_left₀ (sq_nonneg τ) hτ2_le 2
    rwa [← pow_mul, ← pow_mul] at this
  have hc_sub_one : |c_φ - 1| ≤ 1 / 2 := by
    have h1 : c_φ - 1 = (c_φ - (1 - h ^ 2 / 2 * τ ^ 2)) - h ^ 2 / 2 * τ ^ 2 := by ring
    have h2 : |h ^ 2 / 2 * τ ^ 2| ≤ M_τ ^ 2 / 2 * h ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hτ2_le (by positivity)).trans_eq (by ring)
    calc |c_φ - 1| ≤ |c_φ - (1 - h ^ 2 / 2 * τ ^ 2)| + |h ^ 2 / 2 * τ ^ 2| := by
          rw [h1]; exact abs_sub _ _
      _ ≤ C_c * h ^ 4 + M_τ ^ 2 / 2 * h ^ 2 := add_le_add hc_bd h2
      _ ≤ C_c * h ^ 2 + M_τ ^ 2 / 2 * h ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hh4_le_h2 hCc) le_rfl
      _ = (M_τ ^ 2 / 2 + C_c) * h ^ 2 := by ring
      _ ≤ (M_τ ^ 2 / 2 + C_c) * (1 / D_c) := mul_le_mul_of_nonneg_left hh_sq (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ hDc_pos (by norm_num)]
          dsimp only [D_c]; linarith only
  have hc_ge : 1 / 2 ≤ c_φ := by linarith only [(abs_le.mp hc_sub_one).1]
  have hc_pos : 0 < c_φ := by linarith only [hc_ge]
  have hc_inv_le : c_φ⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hc_ge)
  have harg : chordTorsionAngle γ s h = Real.arctan (s_φ / c_φ) := by
    rw [chordTorsionAngle_def]; exact arg_eq_arctan_of_re_pos hc_pos
  have hcinv_bd : |c_φ⁻¹ - (1 + h ^ 2 / 2 * τ ^ 2)| ≤ C_inv * h ^ 4 := by
    have hid : c_φ⁻¹ - (1 + h ^ 2 / 2 * τ ^ 2) =
        (-(c_φ - (1 - h ^ 2 / 2 * τ ^ 2)) * (1 + h ^ 2 / 2 * τ ^ 2) +
          h ^ 4 / 4 * τ ^ 4) * c_φ⁻¹ := by
      field_simp [hc_pos.ne']; ring
    have hfac : |1 + h ^ 2 / 2 * τ ^ 2| ≤ 1 + M_τ ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : h ^ 2 / 2 * τ ^ 2 ≤ M_τ ^ 2 / 2 := by
        calc h ^ 2 / 2 * τ ^ 2 ≤ 1 / 2 * M_τ ^ 2 :=
              mul_le_mul (by linarith only [hh2_le1]) hτ2_le (sq_nonneg _) (by norm_num)
          _ = M_τ ^ 2 / 2 := by ring
      linarith only [h1]
    have ht1 : |-(c_φ - (1 - h ^ 2 / 2 * τ ^ 2)) * (1 + h ^ 2 / 2 * τ ^ 2)| ≤
        C_c * (1 + M_τ ^ 2 / 2) * h ^ 4 := by
      rw [abs_mul, abs_neg]
      refine (mul_le_mul hc_bd hfac (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have ht2 : |h ^ 4 / 4 * τ ^ 4| ≤ M_τ ^ 4 / 4 * h ^ 4 := by
      rw [abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left hτ4_le (by positivity)).trans_eq ?_
      ring
    rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
    calc |-(c_φ - (1 - h ^ 2 / 2 * τ ^ 2)) * (1 + h ^ 2 / 2 * τ ^ 2) + h ^ 4 / 4 * τ ^ 4| *
            c_φ⁻¹
        ≤ (C_c * (1 + M_τ ^ 2 / 2) * h ^ 4 + M_τ ^ 4 / 4 * h ^ 4) * 2 :=
          mul_le_mul ((abs_add_le _ _).trans (add_le_add ht1 ht2)) hc_inv_le (by positivity)
            (by positivity)
      _ = C_inv * h ^ 4 := by rw [hCinv_eq]; ring
  set u := s_φ / c_φ
  set u₀ := h * τ + h ^ 3 * (E + τ ^ 3 / 2)
  have hmain_bd : |h * τ + h ^ 3 * E| ≤ M_τ + M_E := by
    have ha : |h * τ| ≤ M_τ := by
      rw [abs_mul, abs_of_pos hh_pos]
      exact (mul_le_mul hh_le1 hτ_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hb : |h ^ 3 * E| ≤ M_E := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
      exact (mul_le_mul (pow_le_one₀ hh_pos.le hh_le1) hE_le (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hu_bd : |u - u₀| ≤ C_u * h ^ 4 := by
    have hid : u - u₀ =
        (s_φ - (h * τ + h ^ 3 * E)) * c_φ⁻¹ +
          (h * τ + h ^ 3 * E) * (c_φ⁻¹ - (1 + h ^ 2 / 2 * τ ^ 2)) +
          h ^ 5 * (E * τ ^ 2 / 2) := by
      dsimp only [u, u₀]; rw [div_eq_mul_inv]; ring
    have ht1 : |(s_φ - (h * τ + h ^ 3 * E)) * c_φ⁻¹| ≤ 2 * C_s * h ^ 4 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      refine (mul_le_mul hs_bd hc_inv_le (by positivity) (by positivity)).trans_eq ?_
      ring
    have ht2 : |(h * τ + h ^ 3 * E) * (c_φ⁻¹ - (1 + h ^ 2 / 2 * τ ^ 2))| ≤
        (M_τ + M_E) * C_inv * h ^ 4 := by
      rw [abs_mul]
      refine (mul_le_mul hmain_bd hcinv_bd (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    have ht3 : |h ^ 5 * (E * τ ^ 2 / 2)| ≤ M_E * M_τ ^ 2 / 2 * h ^ 4 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 5), abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have h5 : |E| * |τ| ^ 2 / 2 ≤ M_E * M_τ ^ 2 / 2 := by gcongr
      refine (mul_le_mul hh5_le_h4 h5 (by positivity) (by positivity)).trans_eq ?_
      ring
    rw [hid]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      ht3)).trans_eq ?_
    rw [hCu_eq]; ring
  have hu0_bd : |u₀| ≤ (M_τ + M_E + M_τ ^ 3 / 2) * h := by
    have hEτ : |E + τ ^ 3 / 2| ≤ M_E + M_τ ^ 3 / 2 := by
      refine (abs_add_le _ _).trans (add_le_add hE_le ?_)
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hτ3_le (by norm_num)
    have h1 : u₀ = h * (τ + h ^ 2 * (E + τ ^ 3 / 2)) := by dsimp only [u₀]; ring
    rw [h1, abs_mul, abs_of_pos hh_pos]
    have h2 : |τ + h ^ 2 * (E + τ ^ 3 / 2)| ≤ M_τ + M_E + M_τ ^ 3 / 2 := by
      have ht : |h ^ 2 * (E + τ ^ 3 / 2)| ≤ M_E + M_τ ^ 3 / 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
        exact (mul_le_mul hh2_le1 hEτ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine ((abs_add_le _ _).trans (add_le_add hτ_le ht)).trans_eq ?_
      ring
    exact (mul_le_mul_of_nonneg_left h2 hh_pos.le).trans_eq (mul_comm _ _)
  have hu_le : |u| ≤ M_u * h := by
    have h1 : |u - u₀| ≤ C_u * h :=
      hu_bd.trans (mul_le_mul_of_nonneg_left hh4_le_h hCu_nn)
    calc |u| = |(u - u₀) + u₀| := by ring_nf
      _ ≤ |u - u₀| + |u₀| := abs_add_le _ _
      _ ≤ C_u * h + (M_τ + M_E + M_τ ^ 3 / 2) * h := add_le_add h1 hu0_bd
      _ = M_u * h := by rw [hMu_eq]; ring
  have hu_htau : |u - h * τ| ≤ C_u1 * h ^ 3 := by
    have hEτ : |E + τ ^ 3 / 2| ≤ M_E + M_τ ^ 3 / 2 := by
      refine (abs_add_le _ _).trans (add_le_add hE_le ?_)
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hτ3_le (by norm_num)
    have hid : u - h * τ = (u - u₀) + h ^ 3 * (E + τ ^ 3 / 2) := by dsimp only [u₀]; ring
    have ht1 : |u - u₀| ≤ C_u * h ^ 3 :=
      hu_bd.trans (mul_le_mul_of_nonneg_left hh4_le_h3 hCu_nn)
    have ht2 : |h ^ 3 * (E + τ ^ 3 / 2)| ≤ (M_E + M_τ ^ 3 / 2) * h ^ 3 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
      exact (mul_le_mul_of_nonneg_left hEτ (pow_nonneg hh_pos.le 3)).trans_eq (mul_comm _ _)
    rw [hid]
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq ?_
    rw [hCu1_eq]; ring
  have hu3_bd : |u ^ 3 - h ^ 3 * τ ^ 3| ≤ C_u1 * (M_u ^ 2 + M_u * M_τ + M_τ ^ 2) * h ^ 4 := by
    have hfac : u ^ 3 - h ^ 3 * τ ^ 3 = (u - h * τ) * (u ^ 2 + u * (h * τ) + (h * τ) ^ 2) := by
      ring
    have hhtau : |h * τ| ≤ M_τ * h := by
      rw [abs_mul, abs_of_pos hh_pos]
      exact (mul_le_mul_of_nonneg_left hτ_le hh_pos.le).trans_eq (mul_comm _ _)
    have hquad : |u ^ 2 + u * (h * τ) + (h * τ) ^ 2| ≤
        (M_u ^ 2 + M_u * M_τ + M_τ ^ 2) * h ^ 2 := by
      have ha : |u ^ 2| ≤ M_u ^ 2 * h ^ 2 := by
        rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg _) hu_le 2).trans_eq ?_; ring
      have hb : |u * (h * τ)| ≤ M_u * M_τ * h ^ 2 := by
        rw [abs_mul]
        refine (mul_le_mul hu_le hhtau (abs_nonneg _) (by positivity)).trans_eq ?_
        ring
      have hc : |(h * τ) ^ 2| ≤ M_τ ^ 2 * h ^ 2 := by
        rw [abs_pow]; refine (pow_le_pow_left₀ (abs_nonneg _) hhtau 2).trans_eq ?_; ring
      refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
        hc)).trans_eq ?_
      ring
    rw [hfac, abs_mul]
    calc |u - h * τ| * |u ^ 2 + u * (h * τ) + (h * τ) ^ 2|
        ≤ (C_u1 * h ^ 3) * ((M_u ^ 2 + M_u * M_τ + M_τ ^ 2) * h ^ 2) :=
          mul_le_mul hu_htau hquad (abs_nonneg _) (by positivity)
      _ = C_u1 * (M_u ^ 2 + M_u * M_τ + M_τ ^ 2) * h ^ 5 := by ring
      _ ≤ C_u1 * (M_u ^ 2 + M_u * M_τ + M_τ ^ 2) * h ^ 4 :=
          mul_le_mul_of_nonneg_left hh5_le_h4 (by positivity)
  have harc_bd : |Real.arctan u - (u - u ^ 3 / 3)| ≤ M_u ^ 5 * h ^ 4 := by
    have h1 : |u| ^ 5 ≤ M_u ^ 5 * h ^ 5 := by
      refine (pow_le_pow_left₀ (abs_nonneg _) hu_le 5).trans_eq ?_
      ring
    exact (abs_arctan_sub_cubic_le u).trans
      (h1.trans (mul_le_mul_of_nonneg_left hh5_le_h4 (by positivity)))
  have hsplit : chordTorsionAngle γ s h - (h * τ + h ^ 3 * chordPhiCoeff3 γ m) =
      (Real.arctan u - (u - u ^ 3 / 3)) + (u - u₀) - (u ^ 3 - h ^ 3 * τ ^ 3) / 3 := by
    rw [harg, chordPhiCoeff3_def]
    dsimp only [u, u₀, τ, E]
    ring
  rw [hsplit]
  have hdiv3 : |(u ^ 3 - h ^ 3 * τ ^ 3) / 3| ≤
      C_u1 * (M_u ^ 2 + M_u * M_τ + M_τ ^ 2) / 3 * h ^ 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine (div_le_div_of_nonneg_right hu3_bd (by norm_num)).trans_eq ?_
    ring
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add harc_bd hu_bd)) hdiv3)).trans_eq ?_
  dsimp only [C_ref]; ring

/-- Leading uniform $O(h^3)$ asymptotic expansion of `chordTorsionAngle γ s h` centered at
`m = s + h / 2`. -/
theorem chordTorsionAngle_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |chordTorsionAngle γ s h - h * InnerProductGeometry.frenetTorsion γ (s + h / 2)| ≤
          C * h ^ 3 := by
  obtain ⟨h₀, C₄, hh0, hC4, href⟩ := chordTorsionAngle_expansion_refined hγ hunit hJ hab hκ₀ hκ
  have hcd := (chordPhiCoeff3_regularity hγ hunit hJ hκ₀ hκ).2.1
  obtain ⟨y₀, _, hy₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcd.continuousOn.norm
  let M₃ := ‖chordPhiCoeff3 γ y₀‖
  have hM3_nn : 0 ≤ M₃ := norm_nonneg _
  refine ⟨min h₀ 1, C₄ + M₃, lt_min hh0 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨_, hm, _⟩ := mem_Icc_cell_points hh_pos hsm hs2
  have hbound := href hh_pos (hh_lt.trans_le (min_le_left _ _)) hsm hs2
  have hh4_le : h ^ 4 ≤ h ^ 3 :=
    pow_le_pow_of_le_one hh_pos.le (hh_lt.le.trans (min_le_right _ _)) (by omega)
  have hterm3 : |h ^ 3 * chordPhiCoeff3 γ (s + h / 2)| ≤ M₃ * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
    exact (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm ▸ (hy₀ hm))
      (pow_nonneg hh_pos.le 3)).trans_eq (mul_comm _ _)
  rw [show chordTorsionAngle γ s h - h * frenetTorsion γ (s + h / 2) =
    (chordTorsionAngle γ s h -
      (h * frenetTorsion γ (s + h / 2) + h ^ 3 * chordPhiCoeff3 γ (s + h / 2))) +
    h ^ 3 * chordPhiCoeff3 γ (s + h / 2) by ring]
  calc |_| ≤ C₄ * h ^ 4 + M₃ * h ^ 3 := (abs_add_le _ _).trans (add_le_add hbound hterm3)
    _ ≤ C₄ * h ^ 3 + M₃ * h ^ 3 := add_le_add (mul_le_mul_of_nonneg_left hh4_le hC4) le_rfl
    _ = (C₄ + M₃) * h ^ 3 := by ring

/-- Uniform nondegeneracy of the discrete torsion angle (`φ_i^h ∉ {0, π}`, `φ_i^h ∈ (-π, π)`,
`sin φ_i^h ≠ 0`, and `τ₀ / 2 * h ≤ |sin φ_i^h|`) under a uniform positive lower bound on `|τ|`. -/
theorem chordTorsionAngle_ne_zero_ne_pi_of_torsion_bound
    {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ InnerProductGeometry.frenetCurvature γ s)
    (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |InnerProductGeometry.frenetTorsion γ s|) :
    ∃ h₀ > 0,
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        chordTorsionAngle γ s h ∈ Set.Ioo (-π) π ∧
          chordTorsionAngle γ s h ≠ 0 ∧ chordTorsionAngle γ s h ≠ π ∧
          Real.sin (chordTorsionAngle γ s h) ≠ 0 ∧
          τ₀ / 2 * h ≤ |Real.sin (chordTorsionAngle γ s h)| := by
  obtain ⟨h₁, C_s, hh1, hCs, hsin⟩ := sin_chordTorsionAngle_expansion hγ hunit hJ hab hκ₀ hκ
  have hE_cd := (chordPhiCoeff3_regularity hγ hunit hJ hκ₀ hκ).1
  obtain ⟨y_E, _, hy_E⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hE_cd.continuousOn.norm
  let M_E := ‖chordSinPhiCoeff3 γ y_E‖
  have hME_nn : 0 ≤ M_E := norm_nonneg _
  let D := C_s + M_E + 1
  have hD_pos : 0 < D := by positivity
  let h₀ := min (min h₁ 1) (√(τ₀ / (2 * D)))
  refine ⟨h₀, lt_min (lt_min hh1 zero_lt_one) (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨_, hm, _⟩ := mem_Icc_cell_points hh_pos hsm hs2
  have hh_lt1 : h < h₁ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_le1 : h ≤ 1 := hh_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh4_le : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one hh_pos.le hh_le1 (by omega)
  have hsin_bd := (hsin hh_pos hh_lt1 hsm hs2).2.2.2.2.2
  have hE_le : |chordSinPhiCoeff3 γ (s + h / 2)| ≤ M_E :=
    (Real.norm_eq_abs _).symm ▸ (hy_E hm)
  have hlead_bd : |Real.sin (chordTorsionAngle γ s h) -
      h * frenetTorsion γ (s + h / 2)| ≤ (C_s + M_E) * h ^ 3 := by
    rw [show Real.sin (chordTorsionAngle γ s h) - h * frenetTorsion γ (s + h / 2) =
      (Real.sin (chordTorsionAngle γ s h) -
        (h * frenetTorsion γ (s + h / 2) + h ^ 3 * chordSinPhiCoeff3 γ (s + h / 2))) +
      h ^ 3 * chordSinPhiCoeff3 γ (s + h / 2) by ring]
    have ht3 : |h ^ 3 * chordSinPhiCoeff3 γ (s + h / 2)| ≤ M_E * h ^ 3 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
      exact (mul_le_mul_of_nonneg_left hE_le (pow_nonneg hh_pos.le 3)).trans_eq (mul_comm _ _)
    calc |_| ≤ C_s * h ^ 4 + M_E * h ^ 3 := (abs_add_le _ _).trans (add_le_add hsin_bd ht3)
      _ ≤ C_s * h ^ 3 + M_E * h ^ 3 := add_le_add (mul_le_mul_of_nonneg_left hh4_le hCs) le_rfl
      _ = (C_s + M_E) * h ^ 3 := by ring
  have hsq : (C_s + M_E) * h ^ 2 ≤ τ₀ / 2 := by
    have h1 : h ≤ √(τ₀ / (2 * D)) := hh_lt.le.trans (min_le_right _ _)
    have h2 : h ^ 2 ≤ τ₀ / (2 * D) := by
      have hsq' := pow_le_pow_left₀ hh_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq'
    calc (C_s + M_E) * h ^ 2 ≤ D * h ^ 2 :=
          mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (sq_nonneg _)
      _ ≤ D * (τ₀ / (2 * D)) := mul_le_mul_of_nonneg_left h2 hD_pos.le
      _ = τ₀ / 2 := by field_simp [hD_pos.ne']
  have hlow : τ₀ / 2 * h ≤ |Real.sin (chordTorsionAngle γ s h)| := by
    have hrev := abs_sub_abs_le_abs_sub
      (h * frenetTorsion γ (s + h / 2)) (Real.sin (chordTorsionAngle γ s h))
    rw [abs_sub_comm] at hrev
    have hhtau : τ₀ * h ≤ |h * frenetTorsion γ (s + h / 2)| := by
      rw [abs_mul, abs_of_pos hh_pos]
      calc τ₀ * h = h * τ₀ := mul_comm _ _
        _ ≤ h * |frenetTorsion γ (s + h / 2)| :=
          mul_le_mul_of_nonneg_left (hτ (s + h / 2) hm) hh_pos.le
    have herr : (C_s + M_E) * h ^ 3 ≤ τ₀ / 2 * h := by
      calc (C_s + M_E) * h ^ 3 = ((C_s + M_E) * h ^ 2) * h := by ring
        _ ≤ (τ₀ / 2) * h := mul_le_mul_of_nonneg_right hsq hh_pos.le
    linarith only [hrev, hlead_bd, hhtau, herr]
  have hsin_ne : Real.sin (chordTorsionAngle γ s h) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hlow
    linarith [mul_pos (half_pos hτ₀) hh_pos]
  have hne0 : chordTorsionAngle γ s h ≠ 0 := fun h0 ↦ hsin_ne (by simp [h0])
  have hnepi : chordTorsionAngle γ s h ≠ π := fun hpi ↦ hsin_ne (by simp [hpi])
  have hIoc := Complex.arg_mem_Ioc
    ⟨⟪chordBinormal γ (s + h) h, chordBinormal γ s h⟫,
      -⟪chordBinormal γ (s + h) h, chordNormal γ s h⟫⟩
  rw [← chordTorsionAngle_def] at hIoc
  exact ⟨⟨hIoc.1, lt_of_le_of_ne hIoc.2 hnepi⟩, hne0, hnepi, hsin_ne, hlow⟩

end MainTorsionAngleExpansions

end Papers.arxiv_2609_00673
