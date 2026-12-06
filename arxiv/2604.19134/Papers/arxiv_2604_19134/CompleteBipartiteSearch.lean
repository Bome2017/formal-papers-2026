module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19134.Asymptotics
public import Papers.arxiv_2604_19134.KnnDiscriminantSpectrum
public import Papers.arxiv_2604_19134.KnnScalarEstimates

/-!
# Arc Search on $K_{n,n}$: Three-Term Decomposition and Success Probability Bound

Formalizes Sections 5.1 and 5.3 of Sho Kubota and Kiyoto Yoshino, *Arc search in graphs via
Szegedy walks* (`arXiv:2604.19134v1`, `main_02.tex`): the lifted
eigenvectors $\boldsymbol{\varphi}_\pm$ and superpositions $\boldsymbol{\beta}_\pm$, the success
probability $p^* = |(U_{\sigma_a}^{t^*} \mathbf{j})_a|^2$, Lemma 5.6,
Proposition 5.7, Proposition 5.8, Proposition 5.9, and Theorem 5.14 ($p^* \ge \frac{1}{2} -
\Theta(1/\sqrt{n})$).

## Main declarations

- **Lifted vectors & success probability**: `knnPhiPos`, `knnPhiNeg`, `knnBetaPos`, `knnBetaNeg`,
  `knnSuccessProb`, `sqrt_knnSuccessProb`, `knnSuccessProb_eq`, `knnPhiPos_knnPhiNeg_orthonormal`,
  `sum_norm_sq_knnBetaPos_eq_one`.
- **Lemma 5.6 (`main_02.tex:852–858`, Eq. (5.4))**: `sqrt_knnSuccessProb_ge`.
- **Proposition 5.7 (`main_02.tex:887–896`, Eq. (5.5)–(5.6))**: `knnBetaPos_apply_eq`,
  `knnBetaPos_apply_self`, `norm_knnBetaPos_apply_self_gt`,
  `eventually_norm_knnBetaPos_apply_self_gt`.
- **Proposition 5.8 (`main_02.tex:961–972`, Eq. (5.9)–(5.10))**:
  `arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_le`,
  `arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_lt`,
  `eventually_arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_lt`.
- **Proposition 5.9 (`main_02.tex:1023–1042`, Eq. (5.11)–(5.12))**:
  `I_smul_knnBetaNeg_eq`, `arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_eq`,
  `arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_lt`,
  `eventually_arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_lt`.
- **Theorem 5.14 ($p^* \ge \frac{1}{2} - \Theta(n^{-1/2})$)**:
  `sqrt_knnSuccessProb_ge_inv_sqrt_two_sub_error`, `exists_isSameOrder_knnSuccessProb_ge_half_sub`,
  `exists_isTheta_knnSuccessProb_ge_half_sub`, `knnGraph_eight_search_sanity`.

## Source correspondence

- Section 5 (`main_02.tex`, lines 826–835): definitions of $\boldsymbol{\varphi}_\pm$,
  $\boldsymbol{\beta}_\pm$, $t^*$, and $p^*$.
- Section 5.1 (`main_02.tex`, lines 836–1083): Lemma 5.6, Proposition 5.7, Proposition 5.8,
  Proposition 5.9.
- Section 5.3 (`main_02.tex`, lines 1212–1251): Theorem 5.14.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Filter Finset Matrix SimpleGraph Topology

/-! ### 1. Lifted Vectors $\boldsymbol{\varphi}_\pm$, $\boldsymbol{\beta}_\pm$, and Success
Probability $p^*$ -/

section KnnSearchVectors

/-- The positive-phase lifted Szegedy eigenvector
$\boldsymbol{\varphi}_+ = \frac{1}{\sqrt{2}\sin\theta}
(d_{\sigma_a}^* - e^{i\theta} S d_{\sigma_a}^*)\mathbf{f}$
on $K_{n,n}$ associated with the largest eigenvalue $\lambda(n)$. -/
@[nolint defsWithUnderscore]
noncomputable def knnPhiPos {n : ℕ} (a : (knnGraph n).Dart) : (knnGraph n).Dart → ℂ :=
  szegedyEigenvectorPos (knnGraph n) (singleArcSign (knnGraph n) a) (knnLargestEigenvalue n)
    (knnPrincipalEigenvector a)

/-- Definitional expansion of `knnPhiPos`. -/
theorem knnPhiPos_def {n : ℕ} (a : (knnGraph n).Dart) :
    knnPhiPos a =
      szegedyEigenvectorPos (knnGraph n) (singleArcSign (knnGraph n) a) (knnLargestEigenvalue n)
        (knnPrincipalEigenvector a) := by rfl

/-- The negative-phase lifted Szegedy eigenvector
$\boldsymbol{\varphi}_- = \frac{1}{\sqrt{2}\sin\theta}
(d_{\sigma_a}^* - e^{-i\theta} S d_{\sigma_a}^*)\mathbf{f}$
on $K_{n,n}$ associated with the largest eigenvalue $\lambda(n)$. -/
@[nolint defsWithUnderscore]
noncomputable def knnPhiNeg {n : ℕ} (a : (knnGraph n).Dart) : (knnGraph n).Dart → ℂ :=
  szegedyEigenvectorNeg (knnGraph n) (singleArcSign (knnGraph n) a) (knnLargestEigenvalue n)
    (knnPrincipalEigenvector a)

/-- Definitional expansion of `knnPhiNeg`. -/
theorem knnPhiNeg_def {n : ℕ} (a : (knnGraph n).Dart) :
    knnPhiNeg a =
      szegedyEigenvectorNeg (knnGraph n) (singleArcSign (knnGraph n) a) (knnLargestEigenvalue n)
        (knnPrincipalEigenvector a) := by rfl

/-- The symmetric superposition
$\boldsymbol{\beta}_+ = \frac{1}{\sqrt{2}}(\boldsymbol{\varphi}_+ + \boldsymbol{\varphi}_-)$
on $K_{n,n}$. -/
@[nolint defsWithUnderscore]
noncomputable def knnBetaPos {n : ℕ} (a : (knnGraph n).Dart) : (knnGraph n).Dart → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (knnPhiPos a + knnPhiNeg a)

/-- Definitional expansion of `knnBetaPos`. -/
theorem knnBetaPos_def {n : ℕ} (a : (knnGraph n).Dart) :
    knnBetaPos a = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (knnPhiPos a + knnPhiNeg a) := by rfl

@[simp, grind =]
theorem knnBetaPos_apply {n : ℕ} (a z : (knnGraph n).Dart) :
    knnBetaPos a z = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (knnPhiPos a z + knnPhiNeg a z) := by rfl

/-- The antisymmetric superposition
$\boldsymbol{\beta}_- = \frac{1}{\sqrt{2}}(\boldsymbol{\varphi}_+ - \boldsymbol{\varphi}_-)$
on $K_{n,n}$. -/
@[nolint defsWithUnderscore]
noncomputable def knnBetaNeg {n : ℕ} (a : (knnGraph n).Dart) : (knnGraph n).Dart → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (knnPhiPos a - knnPhiNeg a)

/-- Definitional expansion of `knnBetaNeg`. -/
theorem knnBetaNeg_def {n : ℕ} (a : (knnGraph n).Dart) :
    knnBetaNeg a = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (knnPhiPos a - knnPhiNeg a) := by rfl

@[simp, grind =]
theorem knnBetaNeg_apply {n : ℕ} (a z : (knnGraph n).Dart) :
    knnBetaNeg a z = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (knnPhiPos a z - knnPhiNeg a z) := by rfl

/-- The success probability $p^* = |(U_{\sigma_a}^{t^*} \mathbf{j})_a|^2$ of finding the marked arc
$a$ on $K_{n,n}$ at measurement time $t^* = \lfloor \frac{\pi}{2\theta} \rfloor$. -/
@[nolint defsWithUnderscore]
noncomputable def knnSuccessProb {n : ℕ} (a : (knnGraph n).Dart) : ℝ :=
  ‖((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
      arcInitialState (knnGraph n)) a‖ ^ 2

/-- Definitional expansion of `knnSuccessProb`. -/
theorem knnSuccessProb_def {n : ℕ} (a : (knnGraph n).Dart) :
    knnSuccessProb a =
      ‖((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
          arcInitialState (knnGraph n)) a‖ ^ 2 := by rfl

@[simp, grind =]
theorem sqrt_knnSuccessProb {n : ℕ} (a : (knnGraph n).Dart) :
    Real.sqrt (knnSuccessProb a) =
      ‖((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
          arcInitialState (knnGraph n)) a‖ :=
  Real.sqrt_sq (norm_nonneg _)

/-- By arc-transitivity of $K_{n,n}$, `knnSuccessProb a` is independent of the choice of marked
arc `a : (knnGraph n).Dart`. -/
theorem knnSuccessProb_eq {n : ℕ} (a b : (knnGraph n).Dart) :
    knnSuccessProb a = knnSuccessProb b :=
  knnGraph_norm_sq_szegedyWalk_singleArcSign_eq n a b (knnMeasurementTime n)

private lemma sin_knnAngle_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.sin (knnAngle n) := by
  rw [sin_knnAngle hn]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos (Real.sqrt_pos.mpr (sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos hn)) (by positivity)

private lemma knnLargestEigenvalue_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    knnLargestEigenvalue n ∈ Set.Ioo (-1) 1 :=
  ⟨by linarith [knnLargestEigenvalue_pos hn], knnLargestEigenvalue_lt_one hn⟩

private lemma knnLargestEigenvalue_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    knnLargestEigenvalue n ∈ Set.Icc (-1) 1 :=
  ⟨(knnLargestEigenvalue_mem_Ioo hn).1.le, (knnLargestEigenvalue_mem_Ioo hn).2.le⟩

/-- Orthonormality of $\boldsymbol{\varphi}_+$ and $\boldsymbol{\varphi}_-$ on $K_{n,n}$ for
`2 ≤ n`. -/
theorem knnPhiPos_knnPhiNeg_orthonormal {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    (∑ z : (knnGraph n).Dart, ‖knnPhiPos a z‖ ^ 2 = 1) ∧
      (∑ z : (knnGraph n).Dart, ‖knnPhiNeg a z‖ ^ 2 = 1) ∧
      (∑ z : (knnGraph n).Dart, star (knnPhiPos a z) * knnPhiNeg a z = 0) := by
  have hdeg : ∀ x : Fin n ⊕ Fin n, 0 < (knnGraph n).degree x := fun x ↦ by
    rw [knnGraph_degree]; omega
  have hσ := singleArcSign_mul_self (knnGraph n) a
  have hf := discriminantMatrix_knnGraph_mulVec_knnPrincipalEigenvector hn a
  have hIoo := knnLargestEigenvalue_mem_Ioo hn
  have hnorm := sum_norm_sq_knnPrincipalEigenvector_eq_one hn a
  exact ⟨sum_norm_sq_szegedyEigenvectorPos_eq_one (knnGraph n) hσ hf hdeg hIoo hnorm,
    sum_norm_sq_szegedyEigenvectorNeg_eq_one (knnGraph n) hσ hf hdeg hIoo hnorm,
    sum_star_szegedyEigenvectorPos_mul_neg_eq_zero (knnGraph n) hσ hf hdeg hIoo hnorm⟩

/-- For `2 ≤ n`, $\boldsymbol{\beta}_+$ has unit Euclidean norm:
$\sum_{z \in \mathcal{A}(K_{n,n})} \|(\boldsymbol{\beta}_+)_z\|^2 = 1$. -/
theorem sum_norm_sq_knnBetaPos_eq_one {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    ∑ z : (knnGraph n).Dart, ‖knnBetaPos a z‖ ^ 2 = 1 := by
  obtain ⟨h1, h2, horth⟩ := knnPhiPos_knnPhiNeg_orthonormal hn a
  rw [← arcL2Norm_sq (knnGraph n) (knnBetaPos a)]
  have hlin : knnBetaPos a =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • knnPhiPos a + ((1 / Real.sqrt 2 : ℝ) : ℂ) • knnPhiNeg a := by
    rw [knnBetaPos_def, smul_add]
  rw [hlin, arcL2Norm_sq_smul_add_smul_of_orthonormal (knnGraph n) h1 h2 horth]
  have hnorm : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
  rw [hnorm]; ring

end KnnSearchVectors

/-! ### 2. Three-Term Decomposition and Component Bounds -/

section KnnSearchEstimates

/-- Three-term triangle-inequality lower bound for $\sqrt{p^*}$ on $K_{n,n}$:
$\sqrt{p^*} = |(U_{\sigma_a}^{t^*} \mathbf{j})_a| \ge
|(\boldsymbol{\beta}_+)_a| - \|U_{\sigma_a}^{t^*}(i\boldsymbol{\beta}_-) + \boldsymbol{\beta}_+\| -
\|\mathbf{j} - i\boldsymbol{\beta}_-\|$. -/
theorem sqrt_knnSuccessProb_ge {n : ℕ} (a : (knnGraph n).Dart) :
    Real.sqrt (knnSuccessProb a) ≥
      ‖knnBetaPos a a‖ -
        arcL2Norm (knnGraph n)
          ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
            (Complex.I • knnBetaNeg a) + knnBetaPos a) -
        arcL2Norm (knnGraph n) (arcInitialState (knnGraph n) - Complex.I • knnBetaNeg a) := by
  rw [sqrt_knnSuccessProb]
  let U_t := szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n
  let j := arcInitialState (knnGraph n)
  let β_pos := knnBetaPos a
  let β_neg := knnBetaNeg a
  have h1 : ‖β_pos a‖ - ‖(U_t *ᵥ j + β_pos) a‖ ≤ ‖(U_t *ᵥ j) a‖ := by
    have htri := norm_sub_le ((U_t *ᵥ j + β_pos) a) ((U_t *ᵥ j) a)
    have hsub : (U_t *ᵥ j + β_pos) a - (U_t *ᵥ j) a = β_pos a := by dsimp [Pi.add_apply]; ring
    rw [hsub] at htri; linarith
  have h2 : ‖(U_t *ᵥ j + β_pos) a‖ ≤ arcL2Norm (knnGraph n) (U_t *ᵥ j + β_pos) :=
    norm_apply_le_arcL2Norm (knnGraph n) (U_t *ᵥ j + β_pos) a
  have hdecomp : U_t *ᵥ j + β_pos =
      U_t *ᵥ (j - Complex.I • β_neg) + (U_t *ᵥ (Complex.I • β_neg) + β_pos) := by
    rw [Matrix.mulVec_sub]; abel
  have h3 : arcL2Norm (knnGraph n) (U_t *ᵥ j + β_pos) ≤
      arcL2Norm (knnGraph n) (j - Complex.I • β_neg) +
        arcL2Norm (knnGraph n) (U_t *ᵥ (Complex.I • β_neg) + β_pos) := by
    rw [hdecomp]
    have htri := arcL2Norm_add_le (knnGraph n) (U_t *ᵥ (j - Complex.I • β_neg))
      (U_t *ᵥ (Complex.I • β_neg) + β_pos)
    have hunit := arcL2Norm_szegedyWalk_pow_mulVec (knnGraph n)
      (singleArcSign_mul_self (knnGraph n) a) (knnMeasurementTime n) (j - Complex.I • β_neg)
    rwa [hunit] at htri
  linarith

/-- Explicit coordinate formula for $\boldsymbol{\beta}_+$ on $K_{n,n}$: for `2 ≤ n` and any arc
`z : (knnGraph n).Dart`,
$(\boldsymbol{\beta}_+)_z = \frac{1}{\sin\theta}
\left((d_{\sigma_a}^* \mathbf{f})_z - \lambda(n) (S d_{\sigma_a}^* \mathbf{f})_z\right)$. -/
theorem knnBetaPos_apply_eq {n : ℕ} (hn : 2 ≤ n) (a z : (knnGraph n).Dart) :
    knnBetaPos a z =
      ((1 / Real.sin (knnAngle n) : ℝ) : ℂ) *
        (((signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ *ᵥ
            knnPrincipalEigenvector a) z -
          (knnLargestEigenvalue n : ℂ) *
            (((groverShift (knnGraph n) *
              (signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ) *ᵥ
              knnPrincipalEigenvector a) z)) := by
  have hsin_pos : 0 < Real.sin (knnAngle n) := sin_knnAngle_pos hn
  have habs : |Real.sin (Real.arccos (knnLargestEigenvalue n))| = Real.sin (knnAngle n) := by
    rw [← knnAngle_def, abs_of_pos hsin_pos]
  have hexp_sum :
      Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) +
        Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) =
        2 * (knnLargestEigenvalue n : ℂ) := by
    have hcos : Real.cos (Real.arccos (knnLargestEigenvalue n)) = knnLargestEigenvalue n :=
      Real.cos_arccos (knnLargestEigenvalue_mem_Icc hn).1 (knnLargestEigenvalue_mem_Icc hn).2
    have h1 : Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ) =
        (Real.arccos (knnLargestEigenvalue n) : ℂ) * Complex.I := mul_comm _ _
    have h2 : -Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ) =
        -(Real.arccos (knnLargestEigenvalue n) : ℂ) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    calc (Complex.cos (Real.arccos (knnLargestEigenvalue n) : ℂ) +
            Complex.sin (Real.arccos (knnLargestEigenvalue n) : ℂ) * Complex.I) +
          (Complex.cos (Real.arccos (knnLargestEigenvalue n) : ℂ) +
            -Complex.sin (Real.arccos (knnLargestEigenvalue n) : ℂ) * Complex.I)
        = 2 * Complex.cos (Real.arccos (knnLargestEigenvalue n) : ℂ) := by ring
      _ = 2 * (knnLargestEigenvalue n : ℂ) := by rw [← Complex.ofReal_cos, hcos]
  let u := ((signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ *ᵥ
    knnPrincipalEigenvector a) z
  let v := (((groverShift (knnGraph n) *
    (signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ) *ᵥ
    knnPrincipalEigenvector a) z)
  rw [knnBetaPos_apply, knnPhiPos_def, knnPhiNeg_def, szegedyEigenvectorPos_apply,
    szegedyEigenvectorNeg_apply, habs]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
          (u - Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v) +
        (1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
          (u - Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v)) =
    ((1 / Real.sin (knnAngle n) : ℝ) : ℂ) * (u - (knnLargestEigenvalue n : ℂ) * v)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  have hsin_ne : ((Real.sin (knnAngle n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
            (u - Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v) +
          (1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
            (u - Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v))
      = (1 / ((((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
          ((Real.sin (knnAngle n) : ℝ) : ℂ))) *
          (2 * u - (Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) +
            Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ))) * v) := by
          push_cast; ring
    _ = ((1 / Real.sin (knnAngle n) : ℝ) : ℂ) * (u - (knnLargestEigenvalue n : ℂ) * v) := by
          rw [h2, hexp_sum]; push_cast; field_simp [hsin_ne]

/-- Closed-form formula for the marked-arc amplitude $(\boldsymbol{\beta}_+)_a$ on $K_{n,n}$
($n \ge 2$):
$(\boldsymbol{\beta}_+)_a = \frac{(n - \sqrt{\Delta})(3n - 2 + \sqrt{\Delta})}
{2\sqrt{2n}\sqrt{\Delta - n\sqrt{\Delta}}\sqrt{n^2 - (n - 2)\sqrt{\Delta}}}$. -/
theorem knnBetaPos_apply_self {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    knnBetaPos a a = (knnBetaPlusMarkedVal n : ℂ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [knnBetaPos_apply_eq hn,
    signedBoundary_conjTranspose_knnGraph_mulVec_knnPrincipalEigenvector,
    groverShift_mul_signedBoundary_conjTranspose_knnGraph_mulVec_principal,
    singleArcSign_self, singleArcSign_symm, knnPrincipalEigenvector_apply,
    knnPrincipalEigenvector_apply, knnPrincipalEigenvectorReal_def,
    knnPrincipalEigenvectorReal_def]
  simp only [true_or, or_true, ↓reduceIte]
  have hreal :
      (1 / Real.sin (knnAngle n)) *
        ((-1 / Real.sqrt (n : ℝ)) *
          ((1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) *
            ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2)) -
          knnLargestEigenvalue n *
            ((1 / Real.sqrt (n : ℝ)) *
              ((1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) *
                ((-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2)))) =
      knnBetaPlusMarkedVal n := by
    rw [sin_knnAngle hn, knnLargestEigenvalue_def, knnBetaPlusMarkedVal_def,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hns : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hsub1 : Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (knnDiscriminant_sub_mul_sqrt_pos hn)
    have hsub2 : Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos hn)
    field_simp; rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]; ring
  exact_mod_cast hreal

/-- For `7 ≤ n`, $|(\boldsymbol{\beta}_+)_a| > \frac{(n - 1)(4n - 1)}{4\sqrt{2}\,n(n + 2)}$. -/
theorem norm_knnBetaPos_apply_self_gt {n : ℕ} (hn : 7 ≤ n) (a : (knnGraph n).Dart) :
    ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)) <
      ‖knnBetaPos a a‖ := by
  rw [knnBetaPos_apply_self (by omega), Complex.norm_real, Real.norm_eq_abs]
  exact abs_knnBetaPlusMarkedVal_gt hn

/-- For all sufficiently large $n$ and every marked arc `a : (knnGraph n).Dart`,
$|(\boldsymbol{\beta}_+)_a| > \frac{(n - 1)(4n - 1)}{4\sqrt{2}\,n(n + 2)}$. -/
theorem eventually_norm_knnBetaPos_apply_self_gt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a : (knnGraph n).Dart,
      ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)) <
        ‖knnBetaPos a a‖ :=
  Filter.eventually_atTop.mpr ⟨7, fun _ hn a ↦ norm_knnBetaPos_apply_self_gt hn a⟩

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`,
$\|U_{\sigma_a}^{t^*}(i\boldsymbol{\beta}_-) + \boldsymbol{\beta}_+\| \le
\sqrt{\frac{n + 2 - \sqrt{\Delta(n)}}{n}}$. -/
theorem arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_le
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    arcL2Norm (knnGraph n)
        ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
          (Complex.I • knnBetaNeg a) + knnBetaPos a) ≤
      Real.sqrt (((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) / (n : ℝ)) := by
  obtain ⟨h1, h2, horth⟩ := knnPhiPos_knnPhiNeg_orthonormal hn a
  have hσ := singleArcSign_mul_self (knnGraph n) a
  have hf := discriminantMatrix_knnGraph_mulVec_knnPrincipalEigenvector hn a
  have hIcc := knnLargestEigenvalue_mem_Icc hn
  let t := knnMeasurementTime n
  let θ := knnAngle n
  let ω_pos : ℂ := Complex.exp (Complex.I * (((t : ℝ) * θ : ℝ) : ℂ))
  let ω_neg : ℂ := Complex.exp (-Complex.I * (((t : ℝ) * θ : ℝ) : ℂ))
  have hU_pos : (szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ t) *ᵥ knnPhiPos a =
      ω_pos • knnPhiPos a := by
    simpa [knnPhiPos_def, ω_pos, θ, knnAngle_def] using
      szegedyWalk_pow_mulVec_szegedyEigenvectorPos (knnGraph n) hσ hf hIcc t
  have hU_neg : (szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ t) *ᵥ knnPhiNeg a =
      ω_neg • knnPhiNeg a := by
    simpa [knnPhiNeg_def, ω_neg, θ, knnAngle_def] using
      szegedyWalk_pow_mulVec_szegedyEigenvectorNeg (knnGraph n) hσ hf hIcc t
  let c_pos : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * ω_pos + 1)
  let c_neg : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ω_neg + 1)
  have hvec : ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ t) *ᵥ
      (Complex.I • knnBetaNeg a) + knnBetaPos a) =
      c_pos • knnPhiPos a + c_neg • knnPhiNeg a := by
    rw [knnBetaNeg_def, knnBetaPos_def, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_sub, hU_pos, hU_neg]
    ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c_pos, c_neg]; ring
  have hnorm_sq : arcL2Norm (knnGraph n)
      ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ t) *ᵥ
        (Complex.I • knnBetaNeg a) + knnBetaPos a) ^ 2 = ‖Complex.I * ω_pos + 1‖ ^ 2 := by
    rw [hvec, arcL2Norm_sq_smul_add_smul_of_orthonormal (knnGraph n) h1 h2 horth]
    have hconj : star (Complex.I * ω_pos + 1) = -Complex.I * ω_neg + 1 := by
      rw [star_add, star_one, star_mul, RCLike.star_def, Complex.conj_I]
      dsimp only [ω_pos, ω_neg]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]; ring
    have hnorm_eq : ‖-Complex.I * ω_neg + 1‖ = ‖Complex.I * ω_pos + 1‖ := by
      rw [← hconj, norm_star]
    have hs2 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt (by positivity)]
    dsimp [c_pos, c_neg]; rw [norm_mul, norm_mul, mul_pow, mul_pow, hs2, hnorm_eq]; ring
  rw [← Real.sqrt_sq (arcL2Norm_nonneg (knnGraph n) _), hnorm_sq]
  exact Real.sqrt_le_sqrt (norm_sq_I_mul_exp_knnMeasurementTime_le hn)

/-- For `3 ≤ n` and any marked arc `a : (knnGraph n).Dart`,
$\|U_{\sigma_a}^{t^*}(i\boldsymbol{\beta}_-) + \boldsymbol{\beta}_+\| <
\sqrt{\frac{8}{n(2n + 3)}}$. -/
theorem arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_lt
    {n : ℕ} (hn : 3 ≤ n) (a : (knnGraph n).Dart) :
    arcL2Norm (knnGraph n)
        ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
          (Complex.I • knnBetaNeg a) + knnBetaPos a) <
      Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) :=
  lt_of_le_of_lt
    (arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_le (by omega) a)
    (sqrt_knn_one_sub_lambda_lt hn)

/-- For all sufficiently large $n$ and every marked arc `a : (knnGraph n).Dart`,
$\|U_{\sigma_a}^{t^*}(i\boldsymbol{\beta}_-) + \boldsymbol{\beta}_+\| <
\sqrt{\frac{8}{n(2n + 3)}}$. -/
theorem eventually_arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_lt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a : (knnGraph n).Dart,
      arcL2Norm (knnGraph n)
          ((szegedyWalk (knnGraph n) (singleArcSign (knnGraph n) a) ^ knnMeasurementTime n) *ᵥ
            (Complex.I • knnBetaNeg a) + knnBetaPos a) <
        Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) :=
  Filter.eventually_atTop.mpr
    ⟨3, fun _ hn a ↦ arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_lt hn a⟩

/-- For `2 ≤ n` and any marked arc `a : (knnGraph n).Dart`,
$i\boldsymbol{\beta}_- = S d_{\sigma_a}^* \mathbf{f}$. -/
theorem I_smul_knnBetaNeg_eq {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    Complex.I • knnBetaNeg a =
      (groverShift (knnGraph n) *
        (signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ) *ᵥ
        knnPrincipalEigenvector a := by
  have hsin_pos : 0 < Real.sin (knnAngle n) := sin_knnAngle_pos hn
  have habs : |Real.sin (Real.arccos (knnLargestEigenvalue n))| = Real.sin (knnAngle n) := by
    rw [← knnAngle_def, abs_of_pos hsin_pos]
  have hexp_sub :
      Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) -
        Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) =
        2 * Complex.I * ((Real.sin (knnAngle n) : ℝ) : ℂ) := by
    have h1 : Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ) =
        (Real.arccos (knnLargestEigenvalue n) : ℂ) * Complex.I := mul_comm _ _
    have h2 : -Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ) =
        -(Real.arccos (knnLargestEigenvalue n) : ℂ) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← knnAngle_def, ← Complex.ofReal_sin]; ring
  ext z
  let u := ((signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ *ᵥ
    knnPrincipalEigenvector a) z
  let v := (((groverShift (knnGraph n) *
    (signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ) *ᵥ
    knnPrincipalEigenvector a) z)
  rw [Pi.smul_apply, smul_eq_mul, knnBetaNeg_apply, knnPhiPos_def, knnPhiNeg_def,
    szegedyEigenvectorPos_apply, szegedyEigenvectorNeg_apply, habs]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
          (u - Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v) -
        (1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
          (u - Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v))) = v
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  have hsin_ne : ((Real.sin (knnAngle n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  calc Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
            (u - Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v) -
          (1 / ((Real.sqrt 2 * Real.sin (knnAngle n) : ℝ) : ℂ)) *
            (u - Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) * v)))
      = (-Complex.I / ((((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) *
          ((Real.sin (knnAngle n) : ℝ) : ℂ))) *
          ((Complex.exp (Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ)) -
            Complex.exp (-Complex.I * (Real.arccos (knnLargestEigenvalue n) : ℂ))) * v) := by
          push_cast; ring
    _ = v := by rw [h2, hexp_sub]; field_simp [hsin_ne]; simp [Complex.I_sq]

private lemma sum_groverShift_signedBoundary_knnPrincipalEigenvector
    {n : ℕ} (a : (knnGraph n).Dart) :
    (∑ z : (knnGraph n).Dart,
      (singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
        knnPrincipalEigenvectorReal a z.fst) =
    ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
      (Real.sqrt (n : ℝ) *
        Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
  let c : ℝ := 1 / Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))
  let α : ℝ := (-(n : ℝ) + Real.sqrt (knnDiscriminant n)) / 2
  have hsign (z : (knnGraph n).Dart) :
      singleArcSign (knnGraph n) a z.symm * knnPrincipalEigenvectorReal a z.fst =
        knnPrincipalEigenvectorReal a z.fst -
          if z = a.symm then 2 * knnPrincipalEigenvectorReal a a.snd else 0 := by
    rw [singleArcSign_apply]
    by_cases hz : z = a.symm
    · subst hz; simp only [Dart.symm_symm, ↓reduceIte, Dart.fst_symm]; ring
    · have hne : z.symm ≠ a := fun h ↦ hz (by simp [← h])
      simp [hz, hne]
  have hrew : (∑ z : (knnGraph n).Dart,
      (singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
        knnPrincipalEigenvectorReal a z.fst) =
      (1 / Real.sqrt (n : ℝ)) *
        ((∑ z : (knnGraph n).Dart, knnPrincipalEigenvectorReal a z.fst) -
          2 * knnPrincipalEigenvectorReal a a.snd) := by
    have hcongr : (∑ z : (knnGraph n).Dart,
        (singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
          knnPrincipalEigenvectorReal a z.fst) =
        ∑ z : (knnGraph n).Dart,
          (1 / Real.sqrt (n : ℝ)) *
            (knnPrincipalEigenvectorReal a z.fst -
              if z = a.symm then 2 * knnPrincipalEigenvectorReal a a.snd else 0) :=
      Finset.sum_congr rfl fun z _ ↦ by rw [div_mul_eq_mul_div, ← one_div_mul_eq_div, hsign]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib]; simp
  have hfiber : (∑ z : (knnGraph n).Dart, knnPrincipalEigenvectorReal a z.fst) =
      (n : ℝ) * ∑ x : Fin n ⊕ Fin n, knnPrincipalEigenvectorReal a x := by
    have hmap : (∑ z ∈ (Finset.univ : Finset (knnGraph n).Dart),
        knnPrincipalEigenvectorReal a z.fst) =
        ∑ x ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
          ∑ z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z.fst = x),
            knnPrincipalEigenvectorReal a z.fst := by
      simpa using (Finset.sum_fiberwise_of_maps_to
        (g := fun z : (knnGraph n).Dart ↦ z.fst) (s := Finset.univ) (t := Finset.univ)
        (fun z _ ↦ Finset.mem_univ z.fst) (fun z ↦ knnPrincipalEigenvectorReal a z.fst)).symm
    rw [hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : (∑ z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z.fst = x),
        knnPrincipalEigenvectorReal a z.fst) =
        ∑ _z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z.fst = x),
          knnPrincipalEigenvectorReal a x :=
      Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, card_dart_filter_fst_eq_degree (knnGraph n) x, knnGraph_degree,
      nsmul_eq_mul]
  have hsum_V : (∑ x : Fin n ⊕ Fin n, knnPrincipalEigenvectorReal a x) =
      2 * (c * α) + (2 * (n : ℝ) - 2) * c := by
    rw [Fintype.sum_sum_type]
    simp only [knnPrincipalEigenvectorReal_def, inl_eq_fst_or_snd_iff, inr_eq_fst_or_snd_iff]
    have hL : (∑ i : Fin n, c * if i = knnDartLeft a then α else 1) =
        ∑ i : Fin n, if i = knnDartLeft a then c * α else c :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hR : (∑ j : Fin n, c * if j = knnDartRight a then α else 1) =
        ∑ j : Fin n, if j = knnDartRight a then c * α else c :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    dsimp [c, α] at hL hR ⊢
    rw [hL, hR, sum_fin_ite_eq_real, sum_fin_ite_eq_real]; ring
  have hsnd : knnPrincipalEigenvectorReal a a.snd = c * α := by
    rw [knnPrincipalEigenvectorReal_def]; simp [c, α]
  rw [hrew, hfiber, hsum_V, hsnd]; dsimp [c, α]; ring

/-- Closed-form formula for the third error term $\|\mathbf{j} - i\boldsymbol{\beta}_-\|$ on
$K_{n,n}$ ($n \ge 2$):
$\|\mathbf{j} - i\boldsymbol{\beta}_-\| =
\sqrt{2 - \frac{\sqrt{2}(n - 1)(\sqrt{\Delta(n)} + n)}
{n\sqrt{n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}}}$. -/
theorem arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_eq
    {n : ℕ} (hn : 2 ≤ n) (a : (knnGraph n).Dart) :
    arcL2Norm (knnGraph n) (arcInitialState (knnGraph n) - Complex.I • knnBetaNeg a) =
      Real.sqrt
        (2 - Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [arcL2Norm_def, I_smul_knnBetaNeg_eq hn]
  refine congrArg Real.sqrt ?_
  have hreal_pt (z : (knnGraph n).Dart) :
      ‖(arcInitialState (knnGraph n) -
          (groverShift (knnGraph n) *
            (signedBoundary (knnGraph n) (singleArcSign (knnGraph n) a))ᴴ) *ᵥ
            knnPrincipalEigenvector a) z‖ ^ 2 =
        (1 / Real.sqrt (2 * (n : ℝ) ^ 2)) ^ 2 -
          2 * (1 / Real.sqrt (2 * (n : ℝ) ^ 2)) *
            ((singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
              knnPrincipalEigenvectorReal a z.fst) +
          ((singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
            knnPrincipalEigenvectorReal a z.fst) ^ 2 := by
    rw [Pi.sub_apply, arcInitialState_apply, card_dart_knnGraph,
      groverShift_mul_signedBoundary_conjTranspose_knnGraph_mulVec_principal,
      knnPrincipalEigenvector_apply, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hc : (1 : ℂ) / ((Real.sqrt (2 * (n : ℝ) ^ 2) : ℝ) : ℂ) -
        ((singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (knnPrincipalEigenvectorReal a z.fst : ℂ) =
        (((1 / Real.sqrt (2 * (n : ℝ) ^ 2) -
          (singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
            knnPrincipalEigenvectorReal a z.fst : ℝ) : ℂ)) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hreal_pt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum1 : (∑ _z : (knnGraph n).Dart, (1 / Real.sqrt (2 * (n : ℝ) ^ 2)) ^ 2) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_dart_knnGraph, nsmul_eq_mul, div_pow, one_pow,
      Real.sq_sqrt (by positivity), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact mul_one_div_cancel (by positivity)
  have hsum3 : (∑ z : (knnGraph n).Dart,
      ((singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
        knnPrincipalEigenvectorReal a z.fst) ^ 2) = 1 := by
    have hpt3 (z : (knnGraph n).Dart) :
        ((singleArcSign (knnGraph n) a z.symm / Real.sqrt (n : ℝ)) *
          knnPrincipalEigenvectorReal a z.fst) ^ 2 =
        (1 / (n : ℝ)) * knnPrincipalEigenvectorReal a z.fst ^ 2 := by
      rw [mul_pow, div_pow, (isArcSign_singleArcSign (knnGraph n) a).sq_eq_one z.symm,
        Real.sq_sqrt hn_pos.le]
    simp_rw [hpt3, ← Finset.mul_sum]
    have hmap : (∑ z ∈ (Finset.univ : Finset (knnGraph n).Dart),
        knnPrincipalEigenvectorReal a z.fst ^ 2) =
        ∑ x ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
          ∑ z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z.fst = x),
            knnPrincipalEigenvectorReal a z.fst ^ 2 := by
      simpa using (Finset.sum_fiberwise_of_maps_to
        (g := fun z : (knnGraph n).Dart ↦ z.fst) (s := Finset.univ) (t := Finset.univ)
        (fun z _ ↦ Finset.mem_univ z.fst) (fun z ↦ knnPrincipalEigenvectorReal a z.fst ^ 2)).symm
    have hdeg_sum : (∑ z : (knnGraph n).Dart, knnPrincipalEigenvectorReal a z.fst ^ 2) =
        (n : ℝ) * ∑ x : Fin n ⊕ Fin n, ‖knnPrincipalEigenvector a x‖ ^ 2 := by
      rw [hmap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hconst : (∑ z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z.fst = x),
          knnPrincipalEigenvectorReal a z.fst ^ 2) =
          ∑ _z ∈ Finset.univ.filter (fun z : (knnGraph n).Dart ↦ z.fst = x),
            ‖knnPrincipalEigenvector a x‖ ^ 2 :=
        Finset.sum_congr rfl fun z hz ↦ by
          rw [(Finset.mem_filter.mp hz).2, knnPrincipalEigenvector_apply, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
      rw [hconst, Finset.sum_const, card_dart_filter_fst_eq_degree (knnGraph n) x, knnGraph_degree,
        nsmul_eq_mul]
    rw [hdeg_sum, sum_norm_sq_knnPrincipalEigenvector_eq_one hn a, mul_one,
      one_div_mul_cancel hn_pos.ne']
  rw [hsum1, hsum3, sum_groverShift_signedBoundary_knnPrincipalEigenvector]
  have hsqrt2n2 : Real.sqrt (2 * (n : ℝ) ^ 2) = Real.sqrt 2 * (n : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn_pos.le]
  have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp; exact (Real.sq_sqrt (by positivity)).symm
  rw [hsqrt2n2]
  calc 1 - 2 * (1 / (Real.sqrt 2 * (n : ℝ))) *
          (((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
            (Real.sqrt (n : ℝ) *
              Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) + 1
      = 2 - (2 / Real.sqrt 2) * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by ring
    _ = 2 - Real.sqrt 2 * ((n : ℝ) - 1) * (Real.sqrt (knnDiscriminant n) + (n : ℝ)) /
          ((n : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by rw [h2]

/-- For `7 ≤ n` and any marked arc `a : (knnGraph n).Dart`,
$\|\mathbf{j} - i\boldsymbol{\beta}_-\| <
\sqrt{2 - \frac{(n + 1)(n - 1)(2n + 1)}{n^2(n + 2)}}$. -/
theorem arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_lt
    {n : ℕ} (hn : 7 ≤ n) (a : (knnGraph n).Dart) :
    arcL2Norm (knnGraph n) (arcInitialState (knnGraph n) - Complex.I • knnBetaNeg a) <
      Real.sqrt
        (2 - ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) /
          ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) := by
  rw [arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_eq (by omega)]
  exact sqrt_two_sub_knn_third_term_lt hn

/-- For all sufficiently large $n$ and every marked arc `a : (knnGraph n).Dart`,
$\|\mathbf{j} - i\boldsymbol{\beta}_-\| <
\sqrt{2 - \frac{(n + 1)(n - 1)(2n + 1)}{n^2(n + 2)}}$. -/
theorem eventually_arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_lt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a : (knnGraph n).Dart,
      arcL2Norm (knnGraph n) (arcInitialState (knnGraph n) - Complex.I • knnBetaNeg a) <
        Real.sqrt
          (2 - ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) /
            ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) :=
  Filter.eventually_atTop.mpr
    ⟨7, fun _ hn a ↦ arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_lt hn a⟩

end KnnSearchEstimates

/-! ### 3. Asymptotic Success Probability Bound on $K_{n,n}$ -/

section MainTheorem

/-- Explicit lower bound on $\sqrt{p^*}$ for `7 ≤ n` and any marked arc `a : (knnGraph n).Dart`:
$\sqrt{p^*} \ge \frac{1}{\sqrt{2}} - \mathrm{knnSqrtProbError}(n)$. -/
theorem sqrt_knnSuccessProb_ge_inv_sqrt_two_sub_error
    {n : ℕ} (hn : 7 ≤ n) (a : (knnGraph n).Dart) :
    1 / Real.sqrt 2 - knnSqrtProbError n ≤ Real.sqrt (knnSuccessProb a) := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  have hlem := sqrt_knnSuccessProb_ge a
  have h1 := norm_knnBetaPos_apply_self_gt hn a
  have h2 := arcL2Norm_szegedyWalk_knnMeasurementTime_betaNeg_add_betaPos_lt (by omega) a
  have h3 := arcL2Norm_arcInitialState_sub_I_smul_knnBetaNeg_lt hn a
  have halg1 : ((n : ℝ) - 1) * (4 * (n : ℝ) - 1) / (4 * Real.sqrt 2 * (n : ℝ) * ((n : ℝ) + 2)) =
      1 / Real.sqrt 2 -
        (13 * Real.sqrt 2 * (n : ℝ) - Real.sqrt 2) / (8 * (n : ℝ) * ((n : ℝ) + 2)) := by
    field_simp; nlinarith
  have halg3 :
      2 - ((n : ℝ) + 1) * ((n : ℝ) - 1) * (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) =
        (3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
    field_simp; ring
  rw [halg1] at h1; rw [halg3] at h3; rw [knnSqrtProbError_def]; linarith

/-- There exists an error sequence $h : \mathbb{N} \to \mathbb{R}$ of asymptotic order
$\Theta(n^{-1/2})$ in the sense of `IsSameOrder` such that for all sufficiently large $n$ and every
marked arc `a : (knnGraph n).Dart`, $p^*(a) \ge \frac{1}{2} - h(n)$. -/
theorem exists_isSameOrder_knnSuccessProb_ge_half_sub :
    ∃ h : ℕ → ℝ,
      IsSameOrder h (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∀ a : (knnGraph n).Dart, 1 / 2 - h n ≤ knnSuccessProb a := by
  let f : ℕ → ℝ := fun n ↦
    if h : 1 ≤ n then
      Real.sqrt (knnSuccessProb (⟨(Sum.inl ⟨0, h⟩, Sum.inr ⟨0, h⟩), by simp⟩ : (knnGraph n).Dart))
    else 1
  have hf_bound : ∀ᶠ n : ℕ in Filter.atTop, 1 / Real.sqrt 2 - knnSqrtProbError n ≤ f n := by
    refine Filter.eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    dsimp only [f]; simp only [hn1, ↓reduceDIte]
    exact sqrt_knnSuccessProb_ge_inv_sqrt_two_sub_error hn _
  have herr_lim : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.sqrt 2 - knnSqrtProbError n)
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have hinv_sqrt : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Function.comp_def, Real.sqrt_zero] at h2
      exact h2.congr fun n ↦ by rw [Real.sqrt_inv, one_div]
    have herr_zero : Filter.Tendsto knnSqrtProbError Filter.atTop (nhds 0) := by
      have hmul := tendsto_knnSqrtProbError_div_inv_sqrt.mul hinv_sqrt
      rw [mul_zero] at hmul
      refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      exact div_mul_cancel₀ _ (one_div_ne_zero hn_pos.ne')
    simpa using tendsto_const_nhds.sub herr_zero
  have hf_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < f n := by
    have hev := herr_lim.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / Real.sqrt 2))
    filter_upwards [hf_bound, hev] with n hle hgt using lt_of_lt_of_le hgt hle
  obtain ⟨h, hh_order, hh_ev⟩ :=
    exists_isSameOrder_sq_ge_half_sub hf_pos isSameOrder_knnSqrtProbError hf_bound
  refine ⟨h, hh_order, ?_⟩
  filter_upwards [hh_ev, Filter.eventually_ge_atTop 1] with n hfn hn1 a
  let a₀ : (knnGraph n).Dart := ⟨(Sum.inl ⟨0, hn1⟩, Sum.inr ⟨0, hn1⟩), by simp⟩
  have hf_sq : f n ^ 2 = knnSuccessProb a₀ := by
    dsimp only [f]; simp only [hn1, ↓reduceDIte]; exact Real.sq_sqrt (sq_nonneg _)
  rwa [hf_sq, knnSuccessProb_eq a₀ a] at hfn

/-- Equivalence formulation of the asymptotic lower bound $p^* \ge \frac{1}{2} - \Theta(n^{-1/2})$
using Mathlib's `Asymptotics.IsTheta` (`=Θ[Filter.atTop]`). -/
theorem exists_isTheta_knnSuccessProb_ge_half_sub :
    ∃ h : ℕ → ℝ,
      h =Θ[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∀ a : (knnGraph n).Dart, 1 / 2 - h n ≤ knnSuccessProb a := by
  obtain ⟨h, hh, hev⟩ := exists_isSameOrder_knnSuccessProb_ge_half_sub
  exact ⟨h, hh.isTheta, hev⟩

/-- Joint intended-domain sanity witness on $K_{8,8}$: exhibits a concrete marked arc
`a₀ : (knnGraph 8).Dart` simultaneously satisfying `IsArcSign`, the exact 5-element spectrum of
$T_{\sigma_{a_0}}$, orthonormality of $\boldsymbol{\varphi}_\pm$, and the explicit quantitative
lower bound on $\sqrt{p^*(a_0)}$. -/
theorem knnGraph_eight_search_sanity :
    ∃ a₀ : (knnGraph 8).Dart,
      IsArcSign (knnGraph 8) (singleArcSign (knnGraph 8) a₀) ∧
        spectrum ℂ (discriminantMatrix (knnGraph 8) (singleArcSign (knnGraph 8) a₀)) =
          {(knnLargestEigenvalue 8 : ℂ), -(knnLargestEigenvalue 8 : ℂ),
            (knnSecondEigenvalue 8 : ℂ), -(knnSecondEigenvalue 8 : ℂ), 0} ∧
        (∑ z : (knnGraph 8).Dart, ‖knnPhiPos a₀ z‖ ^ 2 = 1) ∧
        1 / Real.sqrt 2 - knnSqrtProbError 8 ≤ Real.sqrt (knnSuccessProb a₀) := by
  let a₀ : (knnGraph 8).Dart := ⟨(Sum.inl 0, Sum.inr 0), by simp⟩
  exact ⟨a₀, isArcSign_singleArcSign (knnGraph 8) a₀,
    spectrum_discriminantMatrix_knnGraph_of_three_le (by omega) a₀,
    (knnPhiPos_knnPhiNeg_orthonormal (by omega) a₀).1,
    sqrt_knnSuccessProb_ge_inv_sqrt_two_sub_error (by omega) a₀⟩

end MainTheorem

end Papers.arxiv_2604_19134
