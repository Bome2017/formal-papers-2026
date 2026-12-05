module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.Dilations

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Two-Projection Functional Calculus and Algebraic Operator Envelope

Hilbert-space two-projection identities, algebraic positivity envelope `M_+` for eliminating a
third commuting projection, and spectral-endpoint functional calculus identities at `z = 0` and
`z = 1` for Minbo Gao, Zhengfeng Ji, and Chenghua Liu, *"Quantum Behaviors Are Not Semialgebraic"*
(`arXiv:2609.18865v1`).

## Main declarations

* `Papers.arxiv_2609_18865.envR`, `Papers.arxiv_2609_18865.envU`,
  `Papers.arxiv_2609_18865.envV`, `Papers.arxiv_2609_18865.envP`,
  `Papers.arxiv_2609_18865.envQ`:
  explicit continuous functions forming the algebraic operator envelope `M_+`.
* `Papers.arxiv_2609_18865.two_proj_identities`,
  `Papers.arxiv_2609_18865.envelope_nonneg`,
  `Papers.arxiv_2609_18865.endpoint_zero_identities`,
  `Papers.arxiv_2609_18865.endpoint_max_id`:
  two-projection spectrum bounds, positivity of `M_+` and `M_+ - W`, and endpoint evaluation at
  `z ∈ {0, 1}`.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`, L434–442 and Corollary
  (L1344–1360), supporting the `n ≤ 3` synchronous collapse.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open CStarAlgebra Set

namespace Papers.arxiv_2609_18865

/-! ### Continuous Functional Calculus Envelope and Endpoint Identities -/

/-- Radial square-root term `√(max 0 (a^2(1 - z) + b^2 z))` of the two-projection envelope. -/
def envR (a b z : ℝ) : ℝ := Real.sqrt (max 0 (a ^ 2 * (1 - z) + b ^ 2 * z))

/-- Definitional unfolding of `envR`. -/
theorem envR_def (a b z : ℝ) :
    envR a b z = Real.sqrt (max 0 (a ^ 2 * (1 - z) + b ^ 2 * z)) := by rfl

/-- Upper envelope `max |c| (envR a b z)`. -/
def envU (c a b z : ℝ) : ℝ := max |c| (envR a b z)

/-- Definitional unfolding of `envU`. -/
theorem envU_def (c a b z : ℝ) : envU c a b z = max |c| (envR a b z) := by rfl

/-- Normalized ratio `if c = 0 then 0 else c / envU c a b z`. -/
def envV (c a b z : ℝ) : ℝ := if c = 0 then 0 else c / envU c a b z

/-- Definitional unfolding of `envV`. -/
theorem envV_def (c a b z : ℝ) :
    envV c a b z = if c = 0 then 0 else c / envU c a b z := by rfl

/-- Scalar polynomial coefficient `(envU c a b z + c) / 2` of the envelope `M_+`. -/
def envP (c a b z : ℝ) : ℝ := (envU c a b z + c) / 2

/-- Definitional unfolding of `envP`. -/
theorem envP_def (c a b z : ℝ) : envP c a b z = (envU c a b z + c) / 2 := by rfl

/-- Operator-coefficient `(envV c a b z + 1) / 2` of the envelope `M_+`. -/
def envQ (c a b z : ℝ) : ℝ := (envV c a b z + 1) / 2

/-- Definitional unfolding of `envQ`. -/
theorem envQ_def (c a b z : ℝ) : envQ c a b z = (envV c a b z + 1) / 2 := by rfl

/-- Continuity of `envR a b`. -/
theorem continuous_envR (a b : ℝ) : Continuous (envR a b) := by
  change Continuous fun z ↦ Real.sqrt (max 0 (a ^ 2 * (1 - z) + b ^ 2 * z)); fun_prop

/-- Continuity of `envU c a b`. -/
theorem continuous_envU (c a b : ℝ) : Continuous (envU c a b) :=
  continuous_const.max (continuous_envR a b)

/-- Continuity of `envV c a b`. -/
theorem continuous_envV (c a b : ℝ) : Continuous (envV c a b) := by
  change Continuous fun z ↦ if c = 0 then 0 else c / envU c a b z
  split_ifs with hc
  · exact continuous_const
  · exact continuous_const.div (continuous_envU c a b) fun z ↦
      ne_of_gt (lt_of_lt_of_le (abs_pos.mpr hc) (le_max_left |c| _))

/-- Continuity of `envP c a b`. -/
theorem continuous_envP (c a b : ℝ) : Continuous (envP c a b) :=
  ((continuous_envU c a b).add continuous_const).div_const 2

/-- Continuity of `envQ c a b`. -/
theorem continuous_envQ (c a b : ℝ) : Continuous (envQ c a b) :=
  ((continuous_envV c a b).add continuous_const).div_const 2

/-- Real part of `⟪u, u⟫_ℂ` equals `‖u‖^2`. -/
theorem inner_self_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u : H) :
    (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖u‖ : ℂ) ^ 2)).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Real part of `⟪φ, (r • T) φ⟫_ℂ` for a real scalar `r`. -/
theorem inner_real_smul_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : ℝ) (T : H →L[ℂ] H) (φ : H) :
    (⟪φ, (r • T) φ⟫_ℂ).re = r * (⟪φ, T φ⟫_ℂ).re := by
  change (⟪φ, r • (T φ)⟫_ℂ).re = _
  rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

section OperatorHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator on a complex Hilbert space is nonnegative iff all quadratic forms have
nonnegative real part. -/
theorem nonneg_clm_iff_re {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    0 ≤ T ↔ ∀ φ : H, 0 ≤ (⟪φ, T φ⟫_ℂ).re := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hsym (φ : H) : ⟪T φ, φ⟫_ℂ = ⟪φ, T φ⟫_ℂ ∧ (⟪T φ, φ⟫_ℂ).im = 0 := by
    have h1 : ⟪T φ, φ⟫_ℂ = ⟪φ, T φ⟫_ℂ := by
      conv_rhs => rw [← hT.adjoint_eq, ContinuousLinearMap.adjoint_inner_right]
    have hc : starRingEnd ℂ ⟪T φ, φ⟫_ℂ = ⟪T φ, φ⟫_ℂ := by rw [inner_conj_symm, h1]
    have him : (⟪T φ, φ⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im hc; rw [Complex.conj_im] at h; linarith
    exact ⟨h1, him⟩
  refine ⟨fun h φ ↦ ?_, fun h φ ↦ ?_⟩
  · have h2 := (h φ).2; rwa [RCLike.re_to_complex, (hsym φ).1] at h2
  · rw [RCLike.re_to_complex]
    exact ⟨Complex.ext (by simp) (by simp [(hsym φ).2]), by rw [(hsym φ).1]; exact h φ⟩

/-- Monotonicity of quadratic-form real parts for ordered operators. -/
theorem le_clm_re {S T : H →L[ℂ] H} (h : S ≤ T) (φ : H) :
    (⟪φ, S φ⟫_ℂ).re ≤ (⟪φ, T φ⟫_ℂ).re := by
  have hsub : 0 ≤ T - S := sub_nonneg.mpr h
  have hre := (nonneg_clm_iff_re hsub.isSelfAdjoint).mp hsub φ
  simp only [sub_apply, inner_sub_right, Complex.sub_re] at hre; linarith

/-- Continuous functional calculus additivity wrapper for globally continuous functions. -/
theorem cfc_add_c {f g : ℝ → ℝ} (Z : H →L[ℂ] H) (hf : Continuous f) (hg : Continuous g) :
    cfc (fun z ↦ f z + g z) Z = cfc f Z + cfc g Z :=
  cfc_add Z f g hf.continuousOn hg.continuousOn

/-- Continuous functional calculus subtraction wrapper for globally continuous functions. -/
theorem cfc_sub_c {f g : ℝ → ℝ} (Z : H →L[ℂ] H) (hf : Continuous f) (hg : Continuous g) :
    cfc (fun z ↦ f z - g z) Z = cfc f Z - cfc g Z :=
  cfc_sub f g Z hf.continuousOn hg.continuousOn

/-- Continuous functional calculus product wrapper for globally continuous functions. -/
theorem cfc_mul_c {f g : ℝ → ℝ} (Z : H →L[ℂ] H) (hf : Continuous f) (hg : Continuous g) :
    cfc (fun z ↦ f z * g z) Z = cfc f Z * cfc g Z :=
  cfc_mul f g Z hf.continuousOn hg.continuousOn

/-- Continuous functional calculus scalar-multiple wrapper for globally continuous functions. -/
theorem cfc_smul_c (c : ℝ) {f : ℝ → ℝ} (Z : H →L[ℂ] H) (hf : Continuous f) :
    cfc (fun z ↦ c * f z) Z = c • cfc f Z :=
  cfc_smul c f Z hf.continuousOn

/-- Continuous functional calculus constant wrapper for self-adjoint operators. -/
theorem cfc_const_c (r : ℝ) {Z : H →L[ℂ] H} (hZ : IsSelfAdjoint Z) :
    cfc (fun _ : ℝ ↦ r) Z = r • (1 : H →L[ℂ] H) :=
  (cfc_const r Z hZ).trans (Algebra.algebraMap_eq_smul_one r)

/-- Continuous functional calculus identity wrapper for self-adjoint operators. -/
theorem cfc_id_c {Z : H →L[ℂ] H} (hZ : IsSelfAdjoint Z) : cfc (fun z : ℝ ↦ z) Z = Z :=
  cfc_id ℝ Z hZ

/-- Continuous functional calculus monotonicity wrapper for globally continuous functions. -/
theorem cfc_mono_c {f g : ℝ → ℝ} (Z : H →L[ℂ] H) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ∈ spectrum ℝ Z, f z ≤ g z) : cfc f Z ≤ cfc g Z :=
  cfc_mono h hf.continuousOn hg.continuousOn

/-- Core algebraic and spectral identities for two orthogonal projections `P₀` and `P₁`. -/
theorem two_proj_identities {P₀ P₁ : H →L[ℂ] H} (hP₀ : IsStarProjection P₀)
    (hP₁ : IsStarProjection P₁) :
    let D := P₀ - P₁; let K := P₀ + P₁ - 1; let Z := D * D
    IsSelfAdjoint D ∧ IsSelfAdjoint K ∧ IsSelfAdjoint Z ∧ 1 - Z = K * K ∧ D * K + K * D = 0 ∧
      0 ≤ Z ∧ 0 ≤ 1 - Z ∧ (∀ z ∈ spectrum ℝ Z, z ∈ Set.Icc (0 : ℝ) 1) ∧
      Commute Z K ∧ Commute Z D := by
  intro D K Z
  have hD : IsSelfAdjoint D := hP₀.isSelfAdjoint.sub hP₁.isSelfAdjoint
  have hK : IsSelfAdjoint K := (hP₀.isSelfAdjoint.add hP₁.isSelfAdjoint).sub (IsSelfAdjoint.one _)
  have hZ : IsSelfAdjoint Z := by rw [IsSelfAdjoint, star_mul, hD.star_eq]
  have hKK : IsSelfAdjoint (K * K) := by rw [IsSelfAdjoint, star_mul, hK.star_eq]
  have hZK : 1 - Z = K * K := by
    dsimp [Z, D, K]
    calc 1 - (P₀ - P₁) * (P₀ - P₁)
        = 1 - (P₀ * P₀ - P₀ * P₁ - P₁ * P₀ + P₁ * P₁) := by noncomm_ring
      _ = 1 - (P₀ - P₀ * P₁ - P₁ * P₀ + P₁) := by
          rw [hP₀.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]
      _ = P₀ * P₀ + P₀ * P₁ - P₀ + P₁ * P₀ + P₁ * P₁ - P₁ - P₀ - P₁ + 1 := by
          rw [hP₀.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]; noncomm_ring
      _ = (P₀ + P₁ - 1) * (P₀ + P₁ - 1) := by noncomm_ring
  have hDK : D * K + K * D = 0 := by
    dsimp [D, K]
    calc (P₀ - P₁) * (P₀ + P₁ - 1) + (P₀ + P₁ - 1) * (P₀ - P₁)
        = 2 * (P₀ * P₀ - P₀) - 2 * (P₁ * P₁ - P₁) := by noncomm_ring
      _ = 0 := by rw [hP₀.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]; noncomm_ring
  have hZ0 : 0 ≤ Z := (nonneg_clm_iff_re hZ).mpr fun φ ↦ by
    change 0 ≤ (⟪φ, D (D φ)⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_left, hD.adjoint_eq, inner_self_re]; positivity
  have hZ1 : 0 ≤ 1 - Z := by
    rw [hZK]
    refine (nonneg_clm_iff_re hKK).mpr fun φ ↦ ?_
    change 0 ≤ (⟪φ, K (K φ)⟫_ℂ).re
    rw [← ContinuousLinearMap.adjoint_inner_left, hK.adjoint_eq, inner_self_re]; positivity
  have hspec : ∀ z ∈ spectrum ℝ Z, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
    refine ⟨spectrum_nonneg_of_nonneg hZ0 hz, ?_⟩
    have hc : cfc (fun t : ℝ ↦ (1 : ℝ) - t) Z = 1 - Z := by
      rw [cfc_sub_c Z continuous_const continuous_id', cfc_const_c 1 hZ, cfc_id_c hZ, one_smul]
    have hle := (cfc_nonneg_iff (fun t : ℝ ↦ (1 : ℝ) - t) Z
      (continuous_const.sub continuous_id').continuousOn hZ).mp (hc.symm ▸ hZ1) z hz
    linarith
  have hCommZK : Commute Z K := by
    have hdk : D * K = -(K * D) := eq_neg_of_add_eq_zero_left hDK
    change D * D * K = K * (D * D)
    rw [mul_assoc D D K, hdk, mul_neg, ← mul_assoc D K D, hdk, neg_mul, neg_neg, mul_assoc]
  exact ⟨hD, hK, hZ, hZK, hDK, hZ0, hZ1, hspec, hCommZK, mul_assoc D D D⟩

/-- Nonnegativity of the algebraic operator envelope `cfc (envP c a b) Z + cfc (envQ c a b) Z * X`.
-/
theorem envelope_nonneg {P₀ P₁ : H →L[ℂ] H} (hP₀ : IsStarProjection P₀)
    (hP₁ : IsStarProjection P₁) (c a b : ℝ) :
    let D := P₀ - P₁; let K := P₀ + P₁ - 1; let Z := D * D
    0 ≤ cfc (envP c a b) Z + cfc (envQ c a b) Z * (a • K + b • D) := by
  intro D K Z
  obtain ⟨hD, hK, hZ, hZK, hDK, _, _, hspec, hCommZK, hCommZD⟩ := two_proj_identities hP₀ hP₁
  set X : H →L[ℂ] H := a • K + b • D
  have hp := continuous_envP c a b
  have hq := continuous_envQ c a b
  have hCommZX : Commute Z X := (hCommZK.smul_right a).add_right (hCommZD.smul_right b)
  have hX_sa : IsSelfAdjoint X :=
    ((IsSelfAdjoint.all a).smul hK).add ((IsSelfAdjoint.all b).smul hD)
  have hX_sq : X * X = cfc (fun z ↦ envR a b z ^ 2) Z := by
    have halg : X * X = a ^ 2 • (1 - Z) + b ^ 2 • Z := by
      have h1 : (a • K + b • D) * (a • K + b • D) =
          a ^ 2 • (K * K) + (a * b) • (D * K + K * D) + b ^ 2 • (D * D) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        ext1 v; simp only [add_apply, smul_apply]; module
      dsimp only [X]; rw [h1, ← hZK, hDK, smul_zero, add_zero]
    have hcfc1 : cfc (fun z : ℝ ↦ a ^ 2 * (1 - z) + b ^ 2 * z) Z =
        a ^ 2 • (1 - Z) + b ^ 2 • Z := by
      have h1 : cfc (fun z : ℝ ↦ a ^ 2 * (1 - z)) Z = a ^ 2 • (1 - Z) := by
        rw [cfc_smul_c (a ^ 2) (f := fun z : ℝ ↦ 1 - z) Z
            (continuous_const.sub continuous_id'),
          cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun z : ℝ ↦ z) Z continuousOn_const
            continuous_id'.continuousOn,
          cfc_const_c 1 hZ, cfc_id_c hZ, one_smul]
      have h2 : cfc (fun z : ℝ ↦ b ^ 2 * z) Z = b ^ 2 • Z := by
        rw [cfc_smul_c (b ^ 2) Z continuous_id', cfc_id_c hZ]
      rw [cfc_add Z (fun z : ℝ ↦ a ^ 2 * (1 - z)) (fun z : ℝ ↦ b ^ 2 * z)
        (continuous_const.mul (continuous_const.sub continuous_id')).continuousOn
        (continuous_const.mul continuous_id').continuousOn, h1, h2]
    rw [halg, ← hcfc1]
    refine cfc_congr fun z hz ↦ ?_
    obtain ⟨hz0, hz1⟩ := hspec z hz
    have hnn : 0 ≤ a ^ 2 * (1 - z) + b ^ 2 * z :=
      add_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (mul_nonneg (sq_nonneg b) hz0)
    rw [envR_def, max_eq_right hnn, Real.sq_sqrt hnn]
  have hdom : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ envP c a b z ∧
      |envQ c a b z| * envR a b z ≤ envP c a b z := fun z _ ↦ by
    have huc : 0 ≤ envU c a b z + c := by
      rw [envU_def]; linarith [le_max_left |c| (envR a b z), neg_abs_le c]
    refine ⟨by rw [envP_def]; linarith, ?_⟩
    rw [envP_def, envQ_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    refine (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) huc).mp ?_
    rw [mul_pow, sq_abs]
    have hur : envR a b z ≤ envU c a b z := by rw [envU_def]; exact le_max_right _ _
    have hsq_ur : envR a b z ^ 2 ≤ envU c a b z ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hur)).mpr hur
    rw [envV_def]; split_ifs with hc
    · rw [hc, envU_def, abs_zero, zero_add, one_pow, one_mul, add_zero,
        max_eq_right (show 0 ≤ envR a b z from Real.sqrt_nonneg _), envR_def]
    · have hu_pos : 0 < envU c a b z := by
        rw [envU_def]; exact lt_of_lt_of_le (abs_pos.mpr hc) (le_max_left _ _)
      have hcv : c = envU c a b z * (c / envU c a b z) := (mul_div_cancel₀ c (ne_of_gt hu_pos)).symm
      calc (c / envU c a b z + 1) ^ 2 * envR a b z ^ 2
          ≤ (c / envU c a b z + 1) ^ 2 * envU c a b z ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ur (sq_nonneg _)
        _ = (envU c a b z + envU c a b z * (c / envU c a b z)) ^ 2 := by ring
        _ = (envU c a b z + c) ^ 2 := by rw [← hcv]
  have hT_sa : IsSelfAdjoint (cfc (envP c a b) Z + cfc (envQ c a b) Z * X) := by
    refine (cfc_predicate (envP c a b) Z).add ?_
    rw [IsSelfAdjoint, star_mul, hX_sa.star_eq, (cfc_predicate (envQ c a b) Z).star_eq,
      (hCommZX.cfc_real (envQ c a b)).symm.eq]
  refine (nonneg_clm_iff_re hT_sa).mpr fun φ ↦ ?_
  by_contra hneg; push Not at hneg
  set y := (⟪φ, (cfc (envP c a b) Z + cfc (envQ c a b) Z * X) φ⟫_ℂ).re
  let ε : ℝ := -y / (2 * (‖φ‖ ^ 2 + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let f₁ (z : ℝ) : ℝ := Real.sqrt (max 0 (envP c a b z) + ε)
  let f₂ (z : ℝ) : ℝ := envQ c a b z / f₁ z
  have hf₁_pos (z : ℝ) : 0 < f₁ z :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hε (le_add_of_nonneg_left (le_max_left 0 _)))
  have hf₁_cont : Continuous f₁ :=
    Real.continuous_sqrt.comp ((continuous_const.max hp).add continuous_const)
  have hf₂_cont : Continuous f₂ := hq.div hf₁_cont fun z ↦ ne_of_gt (hf₁_pos z)
  let S₁_op := cfc f₁ Z; let S₂_op := cfc f₂ Z
  have hS₁_sq : S₁_op * S₁_op = cfc (envP c a b) Z + ε • 1 := by
    dsimp only [S₁_op]; rw [← cfc_mul_c Z hf₁_cont hf₁_cont, ← cfc_const_c ε hZ,
      ← cfc_add_c Z hp continuous_const]
    exact cfc_congr fun z hz ↦ by
      have hpz := (hdom z (hspec z hz)).1
      dsimp [f₁]; rw [max_eq_right hpz, ← sq, Real.sq_sqrt (by linarith)]
  have hS₁₂ : S₁_op * S₂_op = cfc (envQ c a b) Z := by
    dsimp only [S₁_op, S₂_op]; rw [← cfc_mul_c Z hf₁_cont hf₂_cont]
    exact cfc_congr fun z _ ↦ mul_div_cancel₀ _ (ne_of_gt (hf₁_pos z))
  have hS₂₁ : S₂_op * S₁_op = cfc (envQ c a b) Z := by
    dsimp only [S₁_op, S₂_op]; rw [← cfc_mul_c Z hf₂_cont hf₁_cont]
    exact cfc_congr fun z _ ↦ div_mul_cancel₀ _ (ne_of_gt (hf₁_pos z))
  have hS₂_bound : (S₂_op * S₂_op) * (X * X) ≤ cfc (envP c a b) Z + ε • 1 := by
    dsimp only [S₂_op]
    rw [← cfc_mul_c Z hf₂_cont hf₂_cont, hX_sq, ← cfc_const_c ε hZ,
      ← cfc_add_c Z hp continuous_const]
    have hmul : cfc (fun z ↦ f₂ z * f₂ z) Z * cfc (fun z ↦ envR a b z ^ 2) Z =
        cfc (fun z ↦ (f₂ z * f₂ z) * envR a b z ^ 2) Z :=
      (cfc_mul_c Z (hf₂_cont.mul hf₂_cont) ((continuous_envR a b).pow 2)).symm
    rw [hmul]
    refine cfc_mono_c Z ((hf₂_cont.mul hf₂_cont).mul ((continuous_envR a b).pow 2))
      (hp.add continuous_const) fun z hz ↦ ?_
    obtain ⟨hpz, hqr⟩ := hdom z (hspec z hz)
    have hpos : 0 < envP c a b z + ε := by linarith
    have hf₁_sq : f₁ z * f₁ z = envP c a b z + ε := by
      dsimp [f₁]; rw [max_eq_right hpz, ← sq, Real.sq_sqrt hpos.le]
    have hsq_le : (envQ c a b z * envR a b z) ^ 2 ≤ (envP c a b z + ε) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_pos hpos, abs_mul, abs_of_nonneg (show 0 ≤ envR a b z from Real.sqrt_nonneg _)]
      linarith
    dsimp only [f₂]
    calc envQ c a b z / f₁ z * (envQ c a b z / f₁ z) * envR a b z ^ 2
        = (envQ c a b z * envR a b z) ^ 2 / (f₁ z * f₁ z) := by ring
      _ = (envQ c a b z * envR a b z) ^ 2 / (envP c a b z + ε) := by rw [hf₁_sq]
      _ ≤ (envP c a b z + ε) ^ 2 / (envP c a b z + ε) := div_le_div_of_nonneg_right hsq_le hpos.le
      _ = envP c a b z + ε := by rw [sq, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  have hsum_nn : 0 ≤ (⟪S₁_op φ + S₂_op (X φ), S₁_op φ + S₂_op (X φ)⟫_ℂ).re := by
    rw [inner_self_re]; positivity
  have ht1 : (⟪S₁_op φ, S₁_op φ⟫_ℂ).re = (⟪φ, cfc (envP c a b) Z φ⟫_ℂ).re + ε * ‖φ‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (cfc_predicate f₁ Z).adjoint_eq]
    change (⟪φ, (S₁_op * S₁_op) φ⟫_ℂ).re = _
    rw [hS₁_sq, add_apply, inner_add_right, Complex.add_re, inner_real_smul_re,
      one_apply_eq_self, inner_self_re]
  have ht2 : (⟪S₁_op φ, S₂_op (X φ)⟫_ℂ).re = (⟪φ, (cfc (envQ c a b) Z * X) φ⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (cfc_predicate f₁ Z).adjoint_eq]
    change (⟪φ, (S₁_op * S₂_op * X) φ⟫_ℂ).re = _; rw [hS₁₂]
  have ht3 : (⟪S₂_op (X φ), S₁_op φ⟫_ℂ).re = (⟪φ, (cfc (envQ c a b) Z * X) φ⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (cfc_predicate f₂ Z).adjoint_eq,
      ← ContinuousLinearMap.adjoint_inner_right, hX_sa.adjoint_eq]
    change (⟪φ, (X * (S₂_op * S₁_op)) φ⟫_ℂ).re = _; rw [hS₂₁, (hCommZX.cfc_real _).symm.eq]
  have ht4 : (⟪S₂_op (X φ), S₂_op (X φ)⟫_ℂ).re ≤
      (⟪φ, cfc (envP c a b) Z φ⟫_ℂ).re + ε * ‖φ‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (cfc_predicate f₂ Z).adjoint_eq,
      ← ContinuousLinearMap.adjoint_inner_right, hX_sa.adjoint_eq]
    have hc := (hCommZX.cfc_real f₂).mul_left (hCommZX.cfc_real f₂)
    have hcomm2 : X * (S₂_op * S₂_op * X) = (S₂_op * S₂_op) * (X * X) := by
      rw [← mul_assoc X (S₂_op * S₂_op) X, hc.symm.eq, mul_assoc]
    change (⟪φ, (X * (S₂_op * S₂_op * X)) φ⟫_ℂ).re ≤ _; rw [hcomm2]
    have hle := le_clm_re hS₂_bound φ
    rw [add_apply, inner_add_right, Complex.add_re, inner_real_smul_re,
      one_apply_eq_self, inner_self_re] at hle; exact hle
  simp only [inner_add_left, inner_add_right, Complex.add_re, ht1, ht2, ht3] at hsum_nn
  have hy_def : y = (⟪φ, cfc (envP c a b) Z φ⟫_ℂ).re + (⟪φ, (cfc (envQ c a b) Z * X) φ⟫_ℂ).re := by
    dsimp [y]; rw [add_apply, inner_add_right, Complex.add_re]
  have hε_bound : ε * ‖φ‖ ^ 2 < -y / 2 := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- Endpoint functional-calculus identity `⟪ψ, (cfc f Z * K) ψ⟫ = f(0) ⟪ψ, K ψ⟫` and the
corresponding absolute-value bound on `|Re ⟪ψ, K ψ⟫|`. -/
theorem endpoint_zero_identities {P₀ P₁ Q₀ Q₁ : H →L[ℂ] H} {ψ : H}
    (hP₀ : IsStarProjection P₀) (hP₁ : IsStarProjection P₁)
    (hQ₀ : IsStarProjection Q₀) (hQ₁ : IsStarProjection Q₁)
    (hc00 : P₀ * Q₀ = Q₀ * P₀) (hc01 : P₀ * Q₁ = Q₁ * P₀)
    (hc10 : P₁ * Q₀ = Q₀ * P₁) (hc11 : P₁ * Q₁ = Q₁ * P₁)
    (hψ0 : P₀ ψ = Q₀ ψ) (hψ1 : P₁ ψ = Q₁ ψ) (hψ : ‖ψ‖ = 1) :
    let D := P₀ - P₁; let K := P₀ + P₁ - 1; let Z := D * D
    (∀ f : ℝ → ℝ, Continuous f → ⟪ψ, (cfc f Z * K) ψ⟫_ℂ = (f 0 : ℂ) * ⟪ψ, K ψ⟫_ℂ) ∧
    (∀ ϕ : ℝ → ℝ, Continuous ϕ → (∀ z, 0 ≤ ϕ z) → ϕ 0 = 1 →
      |(⟪ψ, K ψ⟫_ℂ).re| ≤ (⟪ψ, cfc ϕ Z ψ⟫_ℂ).re) := by
  intro D K Z
  obtain ⟨hD, hK, hZ, hZK, hDK, hZ0, _, hspec, hCommZK, hCommZD⟩ := two_proj_identities hP₀ hP₁
  have htr {P Q T : H →L[ℂ] H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
      (hPQ : P ψ = Q ψ) (hTQ : T * Q = Q * T) :
      ⟪ψ, (T * P) ψ⟫_ℂ = ⟪ψ, (P * T) ψ⟫_ℂ := by
    calc ⟪ψ, (T * P) ψ⟫_ℂ = ⟪ψ, T (Q ψ)⟫_ℂ := by change ⟪ψ, T (P ψ)⟫_ℂ = _; rw [hPQ]
      _ = ⟪ψ, (T * Q) ψ⟫_ℂ := rfl
      _ = ⟪ψ, (Q * T) ψ⟫_ℂ := by rw [hTQ]
      _ = ⟪Q ψ, T ψ⟫_ℂ := by
          change ⟪ψ, Q (T ψ)⟫_ℂ = _
          rw [← ContinuousLinearMap.adjoint_inner_left, hQ.isSelfAdjoint.adjoint_eq]
      _ = ⟪P ψ, T ψ⟫_ℂ := by rw [← hPQ]
      _ = ⟪ψ, (P * T) ψ⟫_ℂ := by
          change _ = ⟪ψ, P (T ψ)⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
  have hvanish (g : ℝ → ℝ) (hg : Continuous g) :
      ⟪ψ, (cfc (fun z ↦ g z * z) Z * K) ψ⟫_ℂ = 0 := by
    have hc : cfc (fun z ↦ g z * z) Z = cfc g Z * Z := by
      rw [cfc_mul_c Z hg continuous_id', cfc_id_c hZ]
    rw [hc]
    let T := cfc g Z * D * K
    have hDQ0 : Commute D Q₀ := Commute.sub_left hc00 hc10
    have hDQ1 : Commute D Q₁ := Commute.sub_left hc01 hc11
    have hKQ0 : Commute K Q₀ := (Commute.add_left hc00 hc10).sub_left (Commute.one_left Q₀)
    have hKQ1 : Commute K Q₁ := (Commute.add_left hc01 hc11).sub_left (Commute.one_left Q₁)
    have hTQ0 : T * Q₀ = Q₀ * T :=
      ((((hDQ0.mul_left hDQ0).cfc_real g).mul_left hDQ0).mul_left hKQ0).eq
    have hTQ1 : T * Q₁ = Q₁ * T :=
      ((((hDQ1.mul_left hDQ1).cfc_real g).mul_left hDQ1).mul_left hKQ1).eq
    have ht : ⟪ψ, (T * D) ψ⟫_ℂ = ⟪ψ, (D * T) ψ⟫_ℂ := by
      dsimp [D]; rw [mul_sub, sub_mul, sub_apply, sub_apply, inner_sub_right, inner_sub_right,
        htr hP₀ hQ₀ hψ0 hTQ0, htr hP₁ hQ₁ hψ1 hTQ1]
    have hdk : K * D = -(D * K) := eq_neg_of_add_eq_zero_right hDK
    have hlhs : T * D = -(cfc g Z * Z * K) := by
      dsimp [T, Z]; rw [mul_assoc (cfc g Z * D) K D, hdk, mul_neg, mul_assoc (cfc g Z) D,
        ← mul_assoc D D K, ← mul_assoc (cfc g Z) (D * D) K]
    have hrhs : D * T = cfc g Z * Z * K := by
      dsimp [T, Z]; rw [← mul_assoc D (cfc g Z * D) K, ← mul_assoc D (cfc g Z) D,
        ((hCommZD.cfc_real g).symm).eq, mul_assoc (cfc g Z) D D]
    rw [hlhs, hrhs, neg_apply, inner_neg_right] at ht
    exact Complex.ext (by have h := congrArg Complex.re ht; simp only [Complex.neg_re,
        Complex.zero_re] at h ⊢; linarith)
      (by have h := congrArg Complex.im ht; simp only [Complex.neg_im, Complex.zero_im] at h ⊢
          linarith)
  have hK_norm : ‖K ψ‖ ≤ 1 := by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have h1 : ⟪K ψ, K ψ⟫_ℂ = ⟪ψ, (1 - Z) ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hK.adjoint_eq]
      exact congrArg (⟪ψ, ·⟫_ℂ) (DFunLike.congr_fun hZK.symm ψ)
    have hre := congrArg Complex.re h1; rw [inner_self_re] at hre
    have hle := le_clm_re (sub_le_self (1 : H →L[ℂ] H) hZ0) ψ
    rw [one_apply_eq_self, inner_self_re, hψ, one_pow] at hle; linarith
  have heval (f : ℝ → ℝ) (hf : Continuous f) :
      ⟪ψ, (cfc f Z * K) ψ⟫_ℂ = (f 0 : ℂ) * ⟪ψ, K ψ⟫_ℂ := by
    suffices h0 : ∀ f₀ : ℝ → ℝ, Continuous f₀ → f₀ 0 = 0 → ⟪ψ, (cfc f₀ Z * K) ψ⟫_ℂ = 0 by
      have hsub := h0 (fun z ↦ f z - f 0) (hf.sub continuous_const) (sub_self _)
      have hc : cfc (fun z ↦ f z - f 0) Z * K = cfc f Z * K - f 0 • K := by
        rw [cfc_sub_c Z hf continuous_const, cfc_const_c (f 0) hZ, sub_mul, smul_mul_assoc,
          one_mul]
      rw [hc, sub_apply, inner_sub_right, ← Complex.coe_smul, smul_apply, inner_smul_right] at hsub
      exact sub_eq_zero.mp hsub
    intro f₀ hf₀ hf₀_zero
    apply norm_eq_zero.mp; refine le_antisymm ?_ (norm_nonneg _)
    by_contra hgt; push Not at hgt
    set η := ‖⟪ψ, (cfc f₀ Z * K) ψ⟫_ℂ‖ / 2
    have hη : 0 < η := half_pos hgt
    obtain ⟨δ₀, hδ₀, hcont⟩ :=
      Metric.continuousAt_iff.mp (hf₀.continuousAt (x := (0 : ℝ))) (η / 2) (half_pos hη)
    let δ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
    have hsmall {z : ℝ} (hz0 : 0 ≤ z) (hzδ : z ≤ δ) : |f₀ z| ≤ η / 2 := by
      have hlt : dist z 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0]; exact hzδ.trans_lt (half_lt_self hδ₀)
      have hc := hcont hlt; rw [Real.dist_eq, hf₀_zero, sub_zero] at hc; exact hc.le
    let q (z : ℝ) : ℝ := f₀ (max z δ) / max z δ
    have hq_cont : Continuous q :=
      (hf₀.comp (continuous_id'.max continuous_const)).div (continuous_id'.max continuous_const)
        fun z ↦ ne_of_gt (lt_of_lt_of_le hδ (le_max_right z δ))
    let d (z : ℝ) : ℝ := f₀ z - q z * z
    have hd_cont : Continuous d := hf₀.sub (hq_cont.mul continuous_id')
    have hd_bound : ∀ z ∈ Set.Icc (0 : ℝ) 1, |d z| ≤ η := fun z ⟨hz0, _⟩ ↦ by
      by_cases hz : δ ≤ z
      · dsimp [d, q]; rw [max_eq_left hz, div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le hδ hz)),
          sub_self, abs_zero]; exact hη.le
      · push Not at hz; dsimp [d, q]; rw [max_eq_right hz.le]
        have h2 : |f₀ δ / δ * z| ≤ η / 2 := by
          rw [abs_mul, abs_div, abs_of_pos hδ, abs_of_nonneg hz0, div_mul_eq_mul_div,
            div_le_iff₀ hδ]; nlinarith [hsmall hδ.le le_rfl]
        exact (abs_sub _ _).trans (by linarith [hsmall hz0 hz.le])
    have hd_norm : ‖cfc d Z ψ‖ ≤ η := by
      refine (sq_le_sq₀ (norm_nonneg _) hη.le).mp ?_
      have h1 : ⟪cfc d Z ψ, cfc d Z ψ⟫_ℂ = ⟪ψ, cfc (fun z ↦ d z * d z) Z ψ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, (cfc_predicate d Z).adjoint_eq,
          cfc_mul_c Z hd_cont hd_cont]; rfl
      have hre := congrArg Complex.re h1; rw [inner_self_re] at hre
      have hle : cfc (fun z ↦ d z * d z) Z ≤ (η ^ 2) • (1 : H →L[ℂ] H) := by
        rw [← cfc_const_c (η ^ 2) hZ]
        refine cfc_mono_c Z (hd_cont.mul hd_cont) continuous_const fun z hz ↦ ?_
        simpa [sq] using sq_le_sq.mpr (by rw [abs_of_pos hη]; exact hd_bound z (hspec z hz))
      have hre_le := le_clm_re hle ψ
      rw [inner_real_smul_re, one_apply_eq_self, inner_self_re, hψ, one_pow, mul_one] at hre_le
      linarith
    have heq_in : ⟪ψ, (cfc f₀ Z * K) ψ⟫_ℂ = ⟪cfc d Z ψ, K ψ⟫_ℂ := by
      rw [← (cfc_predicate d Z).adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
      change _ = ⟪ψ, (cfc d Z * K) ψ⟫_ℂ
      have hcd : cfc d Z = cfc f₀ Z - cfc (fun z ↦ q z * z) Z :=
        cfc_sub_c Z hf₀ (hq_cont.mul continuous_id')
      rw [hcd, sub_mul, sub_apply, inner_sub_right, hvanish q hq_cont, sub_zero]
    have hcs : ‖⟪ψ, (cfc f₀ Z * K) ψ⟫_ℂ‖ ≤ η := by
      rw [heq_in]; exact (norm_inner_le_norm _ _).trans ((mul_le_mul hd_norm hK_norm
        (norm_nonneg _) hη.le).trans (mul_one η).le)
    dsimp [η] at hcs; linarith
  refine ⟨heval, fun ϕ hϕ hϕ_nn hϕ0 ↦ ?_⟩
  have hprod {T : H →L[ℂ] H} (hComm : Commute Z T) (hT : 0 ≤ T) :
      0 ≤ (⟪ψ, (cfc ϕ Z * T) ψ⟫_ℂ).re := by
    let sqϕ (z : ℝ) : ℝ := Real.sqrt (ϕ z)
    have hsq : Continuous sqϕ := Real.continuous_sqrt.comp hϕ
    let R := cfc sqϕ Z
    have hR_sq : R * R = cfc ϕ Z := by
      dsimp [R]; rw [← cfc_mul_c Z hsq hsq]
      exact cfc_congr fun z _ ↦ by dsimp [sqϕ]; rw [← sq, Real.sq_sqrt (hϕ_nn z)]
    have hRT : cfc ϕ Z * T = R * T * R := by
      rw [← hR_sq, mul_assoc R R T, mul_assoc R T R]; congr 1
      exact (hComm.cfc_real sqϕ).eq
    have hin : ⟪ψ, (cfc ϕ Z * T) ψ⟫_ℂ = ⟪R ψ, T (R ψ)⟫_ℂ := by
      rw [hRT]
      change ⟪ψ, R (T (R ψ))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, (cfc_predicate sqϕ Z).adjoint_eq]
    rw [hin]; exact (nonneg_clm_iff_re hT.isSelfAdjoint).mp hT (R ψ)
  have heK := heval ϕ hϕ; rw [hϕ0, Complex.ofReal_one, one_mul] at heK
  have hp1 : 0 ≤ 1 + K := by
    have : 1 + K = P₀ + P₁ := by dsimp [K]; abel
    rw [this]; exact add_nonneg hP₀.nonneg hP₁.nonneg
  have hm1 : 0 ≤ 1 - K := by
    have : 1 - K = (1 - P₀) + (1 - P₁) := by dsimp [K]; abel
    rw [this]; exact add_nonneg hP₀.one_sub.nonneg hP₁.one_sub.nonneg
  have h1 := hprod ((Commute.one_right Z).add_right hCommZK) hp1
  have h2 := hprod ((Commute.one_right Z).sub_right hCommZK) hm1
  rw [mul_add, mul_one, add_apply, inner_add_right, Complex.add_re, heK] at h1
  rw [mul_sub, mul_one, sub_apply, inner_sub_right, Complex.sub_re, heK] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OperatorHelpers

/-- Endpoint algebraic identity equating the envelope value at `z ∈ {0, 1}` with `max (c + x) 0`.
-/
theorem endpoint_max_id (c x : ℝ) :
    (max |c| |x| + c) / 2 + ((if c = 0 then 0 else c / max |c| |x|) + 1) / 2 * x =
      max (c + x) 0 := by
  by_cases hc : c = 0
  · rw [hc]; simp only [abs_zero, ↓reduceIte, zero_add]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right hx, max_eq_left hx]; ring
    · rw [abs_of_nonpos hx, max_eq_right (neg_nonneg.mpr hx), max_eq_right hx]; ring
  · simp only [hc, ↓reduceIte]
    rcases le_total |x| |c| with hle | hle
    · rw [max_eq_left hle]
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · have hcx : c + x ≤ 0 := by linarith [(abs_le.mp (hle.trans_eq (abs_of_neg hlt))).2]
        rw [abs_of_neg hlt, div_neg_self hc, max_eq_right hcx]; ring
      · have hcx : 0 ≤ c + x := by linarith [(abs_le.mp (hle.trans_eq (abs_of_pos hgt))).1]
        rw [abs_of_pos hgt, div_self hc, max_eq_left hcx]; ring
    · rw [max_eq_right hle]
      have hx0 : x ≠ 0 :=
        fun h ↦ hc (abs_eq_zero.mp (le_antisymm (hle.trans_eq (by rw [h, abs_zero]))
          (abs_nonneg c)))
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · have hcx : c + x ≤ 0 := by
          have := abs_le.mp (hle.trans_eq (abs_of_neg hlt))
          linarith
        rw [abs_of_neg hlt, max_eq_right hcx]; field_simp [ne_of_gt (neg_pos.mpr hlt)]; ring
      · have hcx : 0 ≤ c + x := by
          have := abs_le.mp (hle.trans_eq (abs_of_pos hgt))
          linarith
        rw [abs_of_pos hgt, max_eq_left hcx]; field_simp [ne_of_gt hgt]; ring

end Papers.arxiv_2609_18865
