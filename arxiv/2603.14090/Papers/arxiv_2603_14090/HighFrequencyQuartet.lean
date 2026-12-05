module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Akers, Ryan P. Creedon, "Sheets of
   Spectral Data of Stokes Waves in Weakly Nonlinear Models", arXiv:2603.14090,
   https://arxiv.org/abs/2603.14090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2603_14090.StokesAndFloquet

/-!
# High-Frequency Quartet Instabilities, Drifted Isolas, and Higher-Order Resonances

Formalizes Sections 3.1.1–3.1.3 of Akers and Creedon (`arXiv:2603.14090`):
1. $\mathcal{O}(\varepsilon)$ eigenfunction correction coefficients $\alpha_j^\pm$ and reality.
2. $\mathcal{O}(\varepsilon^2)$ Fredholm solvability system (`\label{MatrixSolvabilityQuartet}`,
   Eq. (3.11)) for general $(k_1, k_2)$, quartet resonance $k_2 = k_1 + 2$, and higher-order
   resonances $|k_1 - k_2| > 2$.
3. Closed-form quartet coefficients $A, B, C, E, F, G$ and exact solution $(\lambda_2, p_2)$.
4. Polar form $\beta = \rho e^{i\theta}$, quartet Krein signature condition $G/E > 0$, and
   drifted elliptical isola.
5. Higher-order resonances ($|k_1 - k_2| > 2$): $\beta$-independence and absence of instability
   at $\mathcal{O}(\varepsilon^2)$.
-/

@[expose] public section

namespace Papers.arxiv_2603_14090

open Complex

/-! ### Section 3.1.1: $\mathcal{O}(\varepsilon)$ Eigenfunction Coefficients $\alpha_j^\pm$ -/

/-- Upper sideband $\mathcal{O}(\varepsilon)$ eigenfunction correction coefficient $\alpha_j^+$
(Section 3.1.1). -/
noncomputable def quartetAlphaPlus (ω : ℝ → ℝ) (k : ℤ) (p₀ : ℝ) : ℝ :=
  -(((k : ℝ) + p₀ + 1) / ((flatEigenvalue ω k p₀ - flatEigenvalue ω (k + 1) p₀).im))

/-- Lower sideband $\mathcal{O}(\varepsilon)$ eigenfunction correction coefficient $\alpha_j^-$
(Section 3.1.1). -/
noncomputable def quartetAlphaMinus (ω : ℝ → ℝ) (k : ℤ) (p₀ : ℝ) : ℝ :=
  -(((k : ℝ) + p₀ - 1) / ((flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀).im))

/-- Complex ratio $\frac{-i(k + p_0 + 1)}{\lambda_0(k, p_0) - \lambda_0(k + 1, p_0)}$
equals the real coefficient $\alpha^+$ (Section 3.1.1). -/
theorem quartetAlphaPlus_complex_eq (ω : ℝ → ℝ) (k : ℤ) (p₀ : ℝ)
    (hne : flatEigenvalue ω k p₀ - flatEigenvalue ω (k + 1) p₀ ≠ 0) :
    (-Complex.I * (((k : ℝ) + p₀ + 1 : ℝ) : ℂ)) /
      (flatEigenvalue ω k p₀ - flatEigenvalue ω (k + 1) p₀) =
      (quartetAlphaPlus ω k p₀ : ℂ) := by
  have hden : flatEigenvalue ω k p₀ - flatEigenvalue ω (k + 1) p₀ =
      Complex.I *
        (((flatEigenvalue ω k p₀ - flatEigenvalue ω (k + 1) p₀).im : ℝ) : ℂ) := by
    rw [Complex.sub_im, flatEigenvalue_im, flatEigenvalue_im,
      flatEigenvalue_apply, flatEigenvalue_apply]; push_cast; ring
  have him_ne : ((flatEigenvalue ω k p₀ - flatEigenvalue ω (k + 1) p₀).im : ℂ) ≠ 0 :=
    fun h0 ↦ hne (by rw [hden, h0, mul_zero])
  rw [quartetAlphaPlus, hden]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  field_simp [Complex.I_ne_zero, him_ne]

/-- Complex ratio $\frac{-i(k + p_0 - 1)}{\lambda_0(k, p_0) - \lambda_0(k - 1, p_0)}$
equals the real coefficient $\alpha^-$ (Section 3.1.1). -/
theorem quartetAlphaMinus_complex_eq (ω : ℝ → ℝ) (k : ℤ) (p₀ : ℝ)
    (hne : flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀ ≠ 0) :
    (-Complex.I * (((k : ℝ) + p₀ - 1 : ℝ) : ℂ)) /
      (flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀) =
      (quartetAlphaMinus ω k p₀ : ℂ) := by
  have hden : flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀ =
      Complex.I *
        (((flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀).im : ℝ) : ℂ) := by
    rw [Complex.sub_im, flatEigenvalue_im, flatEigenvalue_im,
      flatEigenvalue_apply, flatEigenvalue_apply]; push_cast; ring
  have him_ne : ((flatEigenvalue ω k p₀ - flatEigenvalue ω (k - 1) p₀).im : ℂ) ≠ 0 :=
    fun h0 ↦ hne (by rw [hden, h0, mul_zero])
  rw [quartetAlphaMinus, hden]
  simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  field_simp [Complex.I_ne_zero, him_ne]

/-! ### $\mathcal{O}(\varepsilon^2)$ Solvability System -/

/-- The $\mathcal{O}(\varepsilon^2)$ Fredholm solvability matrix in Eq. (3.11). -/
noncomputable def quartetSolvabilityMatrix (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ![![-1, -Complex.I * (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ)],
    ![-β, -Complex.I * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ) * β]]

/-- Determinant of the $\mathcal{O}(\varepsilon^2)$ solvability matrix:
$\det M = i\beta(\tilde{c}_g(k_2+p_0) - \tilde{c}_g(k_1+p_0))$. -/
theorem det_quartetSolvabilityMatrix (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Matrix.det (quartetSolvabilityMatrix ω k₁ k₂ p₀ β) =
      Complex.I * β *
        ((relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [quartetSolvabilityMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_sub]; ring

/-- Nondegeneracy condition for the $\mathcal{O}(\varepsilon^2)$ solvability matrix. -/
theorem quartetSolvabilityMatrix_det_ne_zero_iff (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Matrix.det (quartetSolvabilityMatrix ω k₁ k₂ p₀ β) ≠ 0 ↔
      β ≠ 0 ∧ relGroupVel ω ((k₂ : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀) := by
  rw [det_quartetSolvabilityMatrix]
  simp only [ne_eq, mul_eq_zero, Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero, sub_eq_zero]
  tauto

/-- Fourier inner product $\langle \phi_j, 2(v_0 u_2 + v_1 u_1)_x \rangle$ for $k_1 \neq k_2$
in Eq. (3.11). -/
noncomputable def quartetNonlinearInner (ω : ℝ → ℝ) (k₁ k₂ k_j : ℤ) (p₀ : ℝ) (β : ℂ) : ℂ :=
  (if k_j = k₁ then Complex.I * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) *
    ((quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ : ℝ) : ℂ) else 0) +
  (if k_j = k₁ + 2 then Complex.I * (((k₁ + 2 : ℤ) : ℝ) + p₀ : ℂ) *
    ((quartetAlphaPlus ω k₁ p₀ + stokesCoeffD ω : ℝ) : ℂ) else 0) +
  (if k_j = k₁ - 2 then Complex.I * (((k₁ - 2 : ℤ) : ℝ) + p₀ : ℂ) *
    ((quartetAlphaMinus ω k₁ p₀ + stokesCoeffD ω : ℝ) : ℂ) else 0) +
  (if k_j = k₂ then Complex.I * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) * β *
    ((quartetAlphaPlus ω k₂ p₀ + quartetAlphaMinus ω k₂ p₀ : ℝ) : ℂ) else 0) +
  (if k_j = k₂ + 2 then Complex.I * (((k₂ + 2 : ℤ) : ℝ) + p₀ : ℂ) * β *
    ((quartetAlphaPlus ω k₂ p₀ + stokesCoeffD ω : ℝ) : ℂ) else 0) +
  (if k_j = k₂ - 2 then Complex.I * (((k₂ - 2 : ℤ) : ℝ) + p₀ : ℂ) * β *
    ((quartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω : ℝ) : ℂ) else 0)

/-- General $\mathcal{O}(\varepsilon^2)$ right-hand side forcing vector in Eq. (3.11). -/
noncomputable def quartetForcingVec (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : Fin 2 → ℂ :=
  ![quartetNonlinearInner ω k₁ k₂ k₁ p₀ β -
      (stokesSpeed2 ω : ℂ) * Complex.I * (((k₁ : ℝ) + p₀ : ℝ) : ℂ),
    quartetNonlinearInner ω k₁ k₂ k₂ p₀ β -
      (stokesSpeed2 ω : ℂ) * Complex.I * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) * β]

/-- Simplified $\mathcal{O}(\varepsilon^2)$ forcing vector for a quartet resonance $k_2 = k_1 + 2$
(`\label{MatrixSolvabilityResQuartet}`, Eq. (3.12)). -/
noncomputable def quartetResForcingVec (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : Fin 2 → ℂ :=
  ![Complex.I * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) *
      (((quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ - stokesSpeed2 ω : ℝ) : ℂ) +
        ((quartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω : ℝ) : ℂ) * β),
    Complex.I * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) *
      (((quartetAlphaPlus ω k₂ p₀ + quartetAlphaMinus ω k₂ p₀ - stokesSpeed2 ω : ℝ) : ℂ) * β +
        ((quartetAlphaPlus ω k₁ p₀ + stokesCoeffD ω : ℝ) : ℂ))]

/-- Reduction of `quartetForcingVec` to `quartetResForcingVec` when $k_2 = k_1 + 2$. -/
theorem quartetForcingVec_res (ω : ℝ → ℝ) (k₁ : ℤ) (p₀ : ℝ) (β : ℂ) :
    quartetForcingVec ω k₁ (k₁ + 2) p₀ β = quartetResForcingVec ω k₁ (k₁ + 2) p₀ β := by
  ext i
  fin_cases i <;>
    simp only [quartetForcingVec, quartetResForcingVec, quartetNonlinearInner,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · have h1 : k₁ ≠ k₁ + 2 := by omega
    have h2 : k₁ ≠ k₁ - 2 := by omega
    have h3 : k₁ ≠ k₁ + 2 + 2 := by omega
    have h4 : k₁ + 2 - 2 = k₁ := by omega
    simp only [↓reduceIte, h1, h2, h3, h4, add_zero]; push_cast; ring
  · have h1 : k₁ + 2 ≠ k₁ := by omega
    have h2 : k₁ + 2 ≠ k₁ - 2 := by omega
    have h3 : k₁ + 2 ≠ k₁ + 2 + 2 := by omega
    have h4 : k₁ + 2 ≠ k₁ + 2 - 2 := by omega
    simp only [↓reduceIte, h1, h2, h3, h4, add_zero]; push_cast; ring

/-- Simplified $\mathcal{O}(\varepsilon^2)$ forcing vector for higher-order resonances
$|k_1 - k_2| > 2$ (`\label{MatrixSolvabilityGenQuartet}`, Section 3.1.3). -/
noncomputable def quartetHigherOrderForcingVec (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Fin 2 → ℂ :=
  ![Complex.I * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) *
      ((quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ - stokesSpeed2 ω : ℝ) : ℂ),
    Complex.I * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) *
      ((quartetAlphaPlus ω k₂ p₀ + quartetAlphaMinus ω k₂ p₀ - stokesSpeed2 ω : ℝ) : ℂ) * β]

/-- Reduction of `quartetForcingVec` for higher-order resonances $|k_1 - k_2| > 2$. -/
theorem quartetForcingVec_higherOrder (ω : ℝ → ℝ) {k₁ k₂ : ℤ} (h : 2 < |k₁ - k₂|)
    (p₀ : ℝ) (β : ℂ) :
    quartetForcingVec ω k₁ k₂ p₀ β = quartetHigherOrderForcingVec ω k₁ k₂ p₀ β := by
  have habs : k₁ - k₂ < -2 ∨ 2 < k₁ - k₂ := by
    rcases lt_abs.mp h with hpos | hneg
    · exact Or.inr hpos
    · exact Or.inl (by omega)
  ext i
  fin_cases i <;>
    simp only [quartetForcingVec, quartetHigherOrderForcingVec, quartetNonlinearInner,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · have h1 : k₁ ≠ k₁ + 2 := by omega
    have h2 : k₁ ≠ k₁ - 2 := by omega
    have h3 : k₁ ≠ k₂ := by omega
    have h4 : k₁ ≠ k₂ + 2 := by omega
    have h5 : k₁ ≠ k₂ - 2 := by omega
    simp only [↓reduceIte, h1, h2, h3, h4, h5, add_zero]; push_cast; ring
  · have h1 : k₂ ≠ k₁ := by omega
    have h2 : k₂ ≠ k₁ + 2 := by omega
    have h3 : k₂ ≠ k₁ - 2 := by omega
    have h4 : k₂ ≠ k₂ + 2 := by omega
    have h5 : k₂ ≠ k₂ - 2 := by omega
    simp only [↓reduceIte, h1, h2, h3, h4, h5, add_zero, zero_add]; push_cast; ring

/-! ### Section 3.1.2: Quartet Coefficients $A, B, C, E, F, G$ and Solution -/

/-- Quartet eigenvalue quadratic coefficient $A$ (Section 3.1.2). -/
noncomputable def quartetCoeffA (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  (-relGroupVel ω ((k₂ : ℝ) + p₀) * ((k₁ : ℝ) + p₀) *
      (quartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀))

/-- Quartet eigenvalue linear coefficient $B$ governing imaginary center drift (Section 3.1.2). -/
noncomputable def quartetCoeffB (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  (-relGroupVel ω ((k₂ : ℝ) + p₀) * ((k₁ : ℝ) + p₀) *
      (quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ - stokesSpeed2 ω) +
    relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) *
      (quartetAlphaPlus ω k₂ p₀ + quartetAlphaMinus ω k₂ p₀ - stokesSpeed2 ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀))

/-- Quartet eigenvalue constant coefficient $C$ (Section 3.1.2). -/
noncomputable def quartetCoeffC (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  -((-relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) *
      (quartetAlphaPlus ω k₁ p₀ + stokesCoeffD ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)))

/-- Quartet Floquet exponent quadratic coefficient $E$ (Section 3.1.2). -/
noncomputable def quartetCoeffE (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  (((k₁ : ℝ) + p₀) * (quartetAlphaMinus ω k₂ p₀ + stokesCoeffD ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀))

/-- Quartet Floquet exponent linear coefficient $F$ (Section 3.1.2). -/
noncomputable def quartetCoeffF (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  (((k₁ : ℝ) + p₀) * (quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ - stokesSpeed2 ω) -
    ((k₂ : ℝ) + p₀) * (quartetAlphaPlus ω k₂ p₀ + quartetAlphaMinus ω k₂ p₀ - stokesSpeed2 ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀))

/-- Quartet Floquet exponent constant coefficient $G$ (Section 3.1.2). -/
noncomputable def quartetCoeffG (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℝ :=
  -((((k₂ : ℝ) + p₀) * (quartetAlphaPlus ω k₁ p₀ + stokesCoeffD ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)))

/-- $\mathcal{O}(\varepsilon^2)$ eigenvalue correction $\lambda_2 = i(A\beta^2 + B\beta + C)/\beta$
for a quartet resonance (Section 3.1.2). -/
noncomputable def quartetLambda2 (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : ℂ :=
  Complex.I * ((quartetCoeffA ω k₁ k₂ p₀ : ℂ) * β ^ 2 +
    (quartetCoeffB ω k₁ k₂ p₀ : ℂ) * β + (quartetCoeffC ω k₁ k₂ p₀ : ℂ)) / β

/-- $\mathcal{O}(\varepsilon^2)$ Floquet correction $p_2 = (E\beta^2 + F\beta + G)/\beta$
for a quartet resonance (Section 3.1.2). -/
noncomputable def quartetFloquet2 (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : ℂ :=
  ((quartetCoeffE ω k₁ k₂ p₀ : ℂ) * β ^ 2 +
    (quartetCoeffF ω k₁ k₂ p₀ : ℂ) * β + (quartetCoeffG ω k₁ k₂ p₀ : ℂ)) / β

/-- Exact solution of the quartet solvability system (`\label{MatrixSolvabilityResQuartet}`,
Eq. (3.12)) for $k_2 = k_1 + 2$. -/
theorem quartet_solvability_solution (ω : ℝ → ℝ) (k₁ : ℤ) (p₀ : ℝ) {β : ℂ}
    (hβ : β ≠ 0)
    (hcg : relGroupVel ω (((k₁ + 2 : ℤ) : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀)) :
    Matrix.mulVec (quartetSolvabilityMatrix ω k₁ (k₁ + 2) p₀ β)
      ![quartetLambda2 ω k₁ (k₁ + 2) p₀ β, quartetFloquet2 ω k₁ (k₁ + 2) p₀ β] =
        quartetResForcingVec ω k₁ (k₁ + 2) p₀ β := by
  have hcg_c : ((relGroupVel ω (((k₁ + 2 : ℤ) : ℝ) + p₀) -
      relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcg)
  ext i
  fin_cases i <;>
    simp only [quartetSolvabilityMatrix, quartetLambda2, quartetFloquet2,
      quartetCoeffA, quartetCoeffB, quartetCoeffC, quartetCoeffE, quartetCoeffF, quartetCoeffG,
      quartetResForcingVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] at hcg_c ⊢ <;>
    · field_simp [hβ, hcg_c]; ring

/-! ### Quartet Krein Signature Condition $G/E > 0$ and Drifted Elliptical Isola -/

private theorem exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.I * Complex.sin θ := by
  rw [mul_comm, Complex.exp_mul_I]; ring

private theorem polar_sq_div_q (ρ θ : ℝ) (hρ : ρ ≠ 0) :
    (((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) /
      ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (ρ : ℂ) * (Complex.cos θ + Complex.I * Complex.sin θ) := by
  have hne : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
  rw [sq, mul_div_cancel_right₀ _ hne, exp_I_mul_real]

private theorem one_div_polar_q (ρ θ : ℝ) (hρ : ρ ≠ 0) :
    (1 : ℂ) / ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((1 / ρ : ℝ) : ℂ) * (Complex.cos θ - Complex.I * Complex.sin θ) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have h2 : Complex.cos θ + Complex.I * Complex.sin θ ≠ 0 := by
    rw [← exp_I_mul_real]; exact Complex.exp_ne_zero _
  have hsc : (Complex.cos θ + Complex.I * Complex.sin θ) *
      (Complex.cos θ - Complex.I * Complex.sin θ) = 1 := by
    calc (Complex.cos θ + Complex.I * Complex.sin θ) *
            (Complex.cos θ - Complex.I * Complex.sin θ)
        = Complex.cos θ ^ 2 + Complex.sin θ ^ 2 := by ring_nf; simp [Complex.I_sq]
      _ = 1 := Complex.cos_sq_add_sin_sq _
  rw [exp_I_mul_real, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hρc, h2]
  exact hsc.symm

private theorem quartetFloquet2_polar_split (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ) (hρ : ρ ≠ 0) :
    quartetFloquet2 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (((quartetCoeffE ω k₁ k₂ p₀ * ρ + quartetCoeffG ω k₁ k₂ p₀ / ρ) * Real.cos θ +
        quartetCoeffF ω k₁ k₂ p₀ : ℝ) : ℂ) +
      Complex.I *
        (((quartetCoeffE ω k₁ k₂ p₀ * ρ - quartetCoeffG ω k₁ k₂ p₀ / ρ) * Real.sin θ : ℝ) : ℂ) := by
  set β : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hβ : β ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
  have hsplit : ((quartetCoeffE ω k₁ k₂ p₀ : ℂ) * β ^ 2 +
      (quartetCoeffF ω k₁ k₂ p₀ : ℂ) * β + (quartetCoeffG ω k₁ k₂ p₀ : ℂ)) / β =
      (quartetCoeffE ω k₁ k₂ p₀ : ℂ) * (β ^ 2 / β) + (quartetCoeffF ω k₁ k₂ p₀ : ℂ) +
        (quartetCoeffG ω k₁ k₂ p₀ : ℂ) * ((1 : ℂ) / β) := by field_simp [hβ]
  rw [quartetFloquet2, hsplit, polar_sq_div_q ρ θ hρ, one_div_polar_q ρ θ hρ]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- Imaginary part of $p_2$ in polar coordinates $\beta = \rho e^{i\theta}$ (Section 3.1.2):
$\mathrm{Im}(p_2) = (E\rho - G\rho^{-1})\sin\theta$. -/
theorem quartetFloquet2_polar_im (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ) (hρ : ρ ≠ 0) :
    (quartetFloquet2 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im =
      (quartetCoeffE ω k₁ k₂ p₀ * ρ - quartetCoeffG ω k₁ k₂ p₀ / ρ) * Real.sin θ := by
  rw [quartetFloquet2_polar_split ω k₁ k₂ p₀ ρ θ hρ]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Reality condition $\mathrm{Im}(p_2) = 0$ for $\beta = \rho e^{i\theta}$ ($\rho > 0$,
$E \neq 0$): either $\sin\theta = 0$ or $\rho^2 = G/E$ (Section 3.1.2). -/
theorem quartetFloquet2_polar_im_eq_zero_iff (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ)
    (hρ : 0 < ρ) (hE : quartetCoeffE ω k₁ k₂ p₀ ≠ 0) :
    (quartetFloquet2 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im = 0 ↔
      Real.sin θ = 0 ∨ ρ ^ 2 = quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀ := by
  rw [quartetFloquet2_polar_im ω k₁ k₂ p₀ ρ θ hρ.ne', mul_eq_zero]
  have hiff : quartetCoeffE ω k₁ k₂ p₀ * ρ - quartetCoeffG ω k₁ k₂ p₀ / ρ = 0 ↔
      ρ ^ 2 = quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀ := by
    constructor
    · intro h
      have hmul : quartetCoeffE ω k₁ k₂ p₀ * ρ ^ 2 = quartetCoeffG ω k₁ k₂ p₀ := by
        have h' := congr_arg (· * ρ) h; field_simp [hρ.ne'] at h'; linarith
      field_simp [hE]; linarith
    · intro h
      have hmul : quartetCoeffE ω k₁ k₂ p₀ * ρ ^ 2 = quartetCoeffG ω k₁ k₂ p₀ := by
        have h' := congr_arg (quartetCoeffE ω k₁ k₂ p₀ * ·) h; field_simp [hE] at h'; linarith
      field_simp [hρ.ne']; linarith
  rw [hiff, or_comm]

/-- Stability for real $\beta = r \in \mathbb{R}$: $\lambda_2$ is purely imaginary, so
$\mathrm{Re}(\lambda_2) = 0$ (Section 3.1.2). -/
theorem quartet_real_beta_stable (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ r : ℝ) :
    (quartetLambda2 ω k₁ k₂ p₀ (r : ℂ)).re = 0 := by
  rw [quartetLambda2]
  set x : ℝ := (quartetCoeffA ω k₁ k₂ p₀ * r ^ 2 +
      quartetCoeffB ω k₁ k₂ p₀ * r + quartetCoeffC ω k₁ k₂ p₀) / r
  have heq : Complex.I * ((quartetCoeffA ω k₁ k₂ p₀ : ℂ) * (r : ℂ) ^ 2 +
      (quartetCoeffB ω k₁ k₂ p₀ : ℂ) * (r : ℂ) + (quartetCoeffC ω k₁ k₂ p₀ : ℂ)) / (r : ℂ) =
      Complex.I * (x : ℂ) := by
    simp only [x, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [heq]; simp

private theorem quartetLambda2_polar_split (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ) (hρ : ρ ≠ 0) :
    quartetLambda2 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (((-quartetCoeffA ω k₁ k₂ p₀ * ρ + quartetCoeffC ω k₁ k₂ p₀ / ρ) * Real.sin θ : ℝ) : ℂ) +
      Complex.I *
        (((quartetCoeffA ω k₁ k₂ p₀ * ρ + quartetCoeffC ω k₁ k₂ p₀ / ρ) * Real.cos θ +
          quartetCoeffB ω k₁ k₂ p₀ : ℝ) : ℂ) := by
  set β : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hβ : β ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
  have hsplit : Complex.I * ((quartetCoeffA ω k₁ k₂ p₀ : ℂ) * β ^ 2 +
      (quartetCoeffB ω k₁ k₂ p₀ : ℂ) * β + (quartetCoeffC ω k₁ k₂ p₀ : ℂ)) / β =
      Complex.I * ((quartetCoeffA ω k₁ k₂ p₀ : ℂ) * (β ^ 2 / β) + (quartetCoeffB ω k₁ k₂ p₀ : ℂ) +
        (quartetCoeffC ω k₁ k₂ p₀ : ℂ) * ((1 : ℂ) / β)) := by field_simp [hβ]
  rw [quartetLambda2, hsplit, polar_sq_div_q ρ θ hρ, one_div_polar_q ρ θ hρ]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_sin]
  calc Complex.I * ((quartetCoeffA ω k₁ k₂ p₀ : ℂ) *
          ((ρ : ℂ) * (Complex.cos ↑θ + Complex.I * Complex.sin ↑θ)) +
        (quartetCoeffB ω k₁ k₂ p₀ : ℂ) + (quartetCoeffC ω k₁ k₂ p₀ : ℂ) *
          ((1 / (ρ : ℂ)) * (Complex.cos ↑θ - Complex.I * Complex.sin ↑θ)))
      = (((-(quartetCoeffA ω k₁ k₂ p₀ : ℂ) * (ρ : ℂ) + (quartetCoeffC ω k₁ k₂ p₀ : ℂ) / (ρ : ℂ)) *
          Complex.sin ↑θ) + Complex.I * (((quartetCoeffA ω k₁ k₂ p₀ : ℂ) * (ρ : ℂ) +
          (quartetCoeffC ω k₁ k₂ p₀ : ℂ) / (ρ : ℂ)) * Complex.cos ↑θ +
          (quartetCoeffB ω k₁ k₂ p₀ : ℂ))) +
        ((Complex.I ^ 2 + 1) * ((quartetCoeffA ω k₁ k₂ p₀ : ℂ) * (ρ : ℂ) -
          (quartetCoeffC ω k₁ k₂ p₀ : ℂ) / (ρ : ℂ)) * Complex.sin ↑θ) := by ring
    _ = _ := by simp [Complex.I_sq]

/-- Real and imaginary parts of $\lambda_2$ along the drifted elliptical isola
$\rho = \sqrt{G / E}$ (`\label{QuartetLam2}`, Eq. (3.14)). -/
theorem quartet_isola_re_im (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ θ : ℝ)
    (hGE : 0 < quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀) :
    let ρ := Real.sqrt (quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀)
    let lam := quartetLambda2 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    lam.re =
      (-quartetCoeffA ω k₁ k₂ p₀ *
          Real.sqrt (quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀) +
        quartetCoeffC ω k₁ k₂ p₀ *
          Real.sqrt (quartetCoeffE ω k₁ k₂ p₀ / quartetCoeffG ω k₁ k₂ p₀)) * Real.sin θ ∧
    lam.im =
      (quartetCoeffA ω k₁ k₂ p₀ *
          Real.sqrt (quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀) +
        quartetCoeffC ω k₁ k₂ p₀ *
          Real.sqrt (quartetCoeffE ω k₁ k₂ p₀ / quartetCoeffG ω k₁ k₂ p₀)) * Real.cos θ +
      quartetCoeffB ω k₁ k₂ p₀ := by
  dsimp only
  set q := quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀
  have hρ : 0 < Real.sqrt q := Real.sqrt_pos.mpr hGE
  have hinv : 1 / Real.sqrt q =
      Real.sqrt (quartetCoeffE ω k₁ k₂ p₀ / quartetCoeffG ω k₁ k₂ p₀) := by
    rw [one_div, ← Real.sqrt_inv, inv_div]
  rw [quartetLambda2_polar_split ω k₁ k₂ p₀ (Real.sqrt q) θ hρ.ne']
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  rw [div_eq_mul_one_div, hinv]; exact ⟨rfl, rfl⟩

/-- Necessary and sufficient quartet Krein signature instability criterion (Section 3.1.2):
for $E \neq 0$, there exists $\beta \neq 0$ with $p_2 \in \mathbb{R}$ and
$\mathrm{Re}(\lambda_2) > 0$ iff $G/E > 0$ and $-A\sqrt{G/E} + C\sqrt{E/G} \neq 0$. -/
theorem quartet_instability_iff_krein (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ)
    (hE : quartetCoeffE ω k₁ k₂ p₀ ≠ 0) :
    (∃ β : ℂ, β ≠ 0 ∧ (quartetFloquet2 ω k₁ k₂ p₀ β).im = 0 ∧
      0 < (quartetLambda2 ω k₁ k₂ p₀ β).re) ↔
    0 < quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀ ∧
      -quartetCoeffA ω k₁ k₂ p₀ *
          Real.sqrt (quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀) +
        quartetCoeffC ω k₁ k₂ p₀ *
          Real.sqrt (quartetCoeffE ω k₁ k₂ p₀ / quartetCoeffG ω k₁ k₂ p₀) ≠ 0 := by
  constructor
  · rintro ⟨β, hβ, hp2_im, hlam2_re⟩
    set ρ : ℝ := ‖β‖
    set θ : ℝ := Complex.arg β
    have hρ : 0 < ρ := norm_pos_iff.mpr hβ
    have hpolar : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = β := by
      simp [ρ, θ, mul_comm Complex.I]
    rw [← hpolar, quartetFloquet2_polar_im_eq_zero_iff ω k₁ k₂ p₀ ρ θ hρ hE] at hp2_im
    rcases hp2_im with hsin | hρsq
    · have hreal : β = ((ρ * Real.cos θ : ℝ) : ℂ) := by
        rw [← hpolar, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, hsin]; simp
      rw [hreal, quartet_real_beta_stable] at hlam2_re
      exact absurd hlam2_re (lt_irrefl 0)
    · have hGE : 0 < quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀ := by
        rw [← hρsq]; exact sq_pos_of_pos hρ
      have hρ_eq : ρ = Real.sqrt (quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀) := by
        rw [← hρsq, Real.sqrt_sq hρ.le]
      have hre := (quartet_isola_re_im ω k₁ k₂ p₀ θ hGE).1
      rw [← hρ_eq, hpolar] at hre
      refine ⟨hGE, fun hamp ↦ ?_⟩
      rw [hρ_eq, hamp, zero_mul] at hre; linarith
  · rintro ⟨hGE, hamp⟩
    set ρ : ℝ := Real.sqrt (quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr hGE
    have hρsq : ρ ^ 2 = quartetCoeffG ω k₁ k₂ p₀ / quartetCoeffE ω k₁ k₂ p₀ :=
      Real.sq_sqrt hGE.le
    set amp : ℝ := -quartetCoeffA ω k₁ k₂ p₀ * ρ +
      quartetCoeffC ω k₁ k₂ p₀ * Real.sqrt (quartetCoeffE ω k₁ k₂ p₀ / quartetCoeffG ω k₁ k₂ p₀)
    set θ : ℝ := if 0 < amp then Real.pi / 2 else -(Real.pi / 2)
    have hsin_prod : 0 < amp * Real.sin θ := by
      by_cases hpos : 0 < amp
      · simp [θ, hpos, Real.sin_pi_div_two]
      · have hneg : amp < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hamp
        simp only [θ, hpos, ↓reduceIte, Real.sin_neg, Real.sin_pi_div_two]; nlinarith
    refine ⟨(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _), ?_, ?_⟩
    · rw [quartetFloquet2_polar_im_eq_zero_iff ω k₁ k₂ p₀ ρ θ hρ hE]; exact Or.inr hρsq
    · rw [(quartet_isola_re_im ω k₁ k₂ p₀ θ hGE).1]; exact hsin_prod

/-! ### Section 3.1.3: Higher-Order Resonances ($|k_1 - k_2| > 2$) -/

/-- $\mathcal{O}(\varepsilon^2)$ eigenvalue correction $\lambda_2$ for higher-order resonances
$|k_1 - k_2| > 2$ (Section 3.1.3). -/
noncomputable def higherOrderLambda2 (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℂ :=
  Complex.I * (((-((k₁ : ℝ) + p₀) * relGroupVel ω ((k₂ : ℝ) + p₀) *
      (quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ - stokesSpeed2 ω) +
    relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) *
      (quartetAlphaPlus ω k₂ p₀ + quartetAlphaMinus ω k₂ p₀ - stokesSpeed2 ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) : ℝ) : ℂ)

/-- $\mathcal{O}(\varepsilon^2)$ Floquet correction $p_2$ for higher-order resonances
$|k_1 - k_2| > 2$ (Section 3.1.3). -/
noncomputable def higherOrderFloquet2 (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) : ℂ :=
  (((((k₁ : ℝ) + p₀) * (quartetAlphaPlus ω k₁ p₀ + quartetAlphaMinus ω k₁ p₀ - stokesSpeed2 ω) -
    ((k₂ : ℝ) + p₀) * (quartetAlphaMinus ω k₂ p₀ + quartetAlphaPlus ω k₂ p₀ - stokesSpeed2 ω)) /
    (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) : ℝ) : ℂ)

/-- Exact $\beta$-independent solution of the higher-order resonance system
(`\label{MatrixSolvabilityGenQuartet}`, Section 3.1.3) for all $\beta \neq 0$. -/
theorem higherOrder_solvability_solution (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ)
    (hcg : relGroupVel ω ((k₂ : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀)) :
    Matrix.mulVec (quartetSolvabilityMatrix ω k₁ k₂ p₀ β)
      ![higherOrderLambda2 ω k₁ k₂ p₀, higherOrderFloquet2 ω k₁ k₂ p₀] =
        quartetHigherOrderForcingVec ω k₁ k₂ p₀ β := by
  have hcg_c : ((relGroupVel ω ((k₂ : ℝ) + p₀) -
      relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcg)
  ext i
  fin_cases i <;>
    simp only [quartetSolvabilityMatrix, higherOrderLambda2, higherOrderFloquet2,
      quartetHigherOrderForcingVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg] at hcg_c ⊢ <;>
    · field_simp [hcg_c]; ring

/-- Purely imaginary eigenvalue correction $\mathrm{Re}(\lambda_2) = 0$ and real Floquet
correction $\mathrm{Im}(p_2) = 0$ for higher-order resonances $|k_1 - k_2| > 2$
(Section 3.1.3). -/
theorem higherOrder_no_order2_instability (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) :
    (higherOrderLambda2 ω k₁ k₂ p₀).re = 0 ∧
      (higherOrderFloquet2 ω k₁ k₂ p₀).im = 0 := by
  simp only [higherOrderLambda2, higherOrderFloquet2, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, and_self]

end Papers.arxiv_2603_14090
