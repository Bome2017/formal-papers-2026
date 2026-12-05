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
# High-Frequency Triad Instabilities and Krein Signature Criterion

Formalizes Section 3 and Section 3.1 of Akers and Creedon
(`arXiv:2603.14090`): the $\mathcal{O}(\varepsilon)$ Fredholm solvability matrix
(`\label{MatrixSolvability}`, Eq. (3.6)), non-triad forcing vanishing (`\label{InnerProd}`,
Remarks 3.2–3.3), exact triad solution (`\label{MatrixSolveTriad}`, Eq. (3.8)), necessary and
sufficient Krein signature instability criterion, elliptical isola, and
the Akers–Milewski $\sigma = 2$ non-vacuity witness (Figure 1, right panel).
-/

@[expose] public section

namespace Papers.arxiv_2603_14090

open Complex Filter MeasureTheory Topology intervalIntegral

/-! ### Section 3: $\mathcal{O}(\varepsilon)$ Fredholm Solvability Matrix -/

/-- The $\mathcal{O}(\varepsilon)$ Fredholm solvability matrix in Eq. (3.6). -/
noncomputable def hfSolvabilityMatrix (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ![![-1, -Complex.I * (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ)],
    ![-β, -Complex.I * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ) * β]]

theorem hfSolvabilityMatrix_def (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    hfSolvabilityMatrix ω k₁ k₂ p₀ β =
      ![![-1, -Complex.I * (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ)],
        ![-β, -Complex.I * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ) * β]] := rfl

@[simp]
theorem hfSolvabilityMatrix_apply (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) (i j : Fin 2) :
    hfSolvabilityMatrix ω k₁ k₂ p₀ β i j =
      ![![-1, -Complex.I * (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ)],
        ![-β, -Complex.I * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ) * β]] i j := rfl

/-- Determinant of the $\mathcal{O}(\varepsilon)$ solvability matrix (Remark 3.2). -/
theorem det_hfSolvabilityMatrix (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Matrix.det (hfSolvabilityMatrix ω k₁ k₂ p₀ β) =
      Complex.I * β *
        ((relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [hfSolvabilityMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_sub]; ring

/-- Nondegeneracy condition for the $\mathcal{O}(\varepsilon)$ solvability matrix (Remark 3.2). -/
theorem hfSolvabilityMatrix_det_ne_zero_iff (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    Matrix.det (hfSolvabilityMatrix ω k₁ k₂ p₀ β) ≠ 0 ↔
      β ≠ 0 ∧ relGroupVel ω ((k₂ : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀) := by
  rw [det_hfSolvabilityMatrix]
  simp only [ne_eq, mul_eq_zero, Complex.I_ne_zero, false_or, Complex.ofReal_eq_zero, sub_eq_zero]
  tauto

/-! ### Nonlinear Forcing Inner Products & Non-Triad Vanishing (Remark 3.3) -/

/-- Floquet–Bloch plane wave $\phi(x) = e^{i(k+p_0)x}$. -/
noncomputable def blochMode (k : ℤ) (p₀ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ) * (x : ℂ))

theorem blochMode_def (k : ℤ) (p₀ : ℝ) :
    blochMode k p₀ = fun x : ℝ ↦ Complex.exp (Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ) * (x : ℂ)) :=
  rfl

@[simp]
theorem blochMode_apply (k : ℤ) (p₀ : ℝ) (x : ℝ) :
    blochMode k p₀ x = Complex.exp (Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ) * (x : ℂ)) := rfl

private theorem blochMode_hasDerivAt (k : ℤ) (p₀ : ℝ) (x : ℝ) :
    HasDerivAt (blochMode k p₀)
      (Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ) * blochMode k p₀ x) x := by
  rw [blochMode_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ) * (t : ℂ))
      (Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
      (Complex.I * (((k : ℝ) + p₀ : ℝ) : ℂ))
  convert h1.cexp using 1; ring

private theorem periodicInner_blochMode (k_j m : ℤ) (p₀ : ℝ) :
    periodicInner (blochMode k_j p₀) (blochMode m p₀) = if k_j = m then 1 else 0 := by
  rw [periodicInner_def]
  have hfn : (fun x ↦ star (blochMode k_j p₀ x) * blochMode m p₀ x) =
      fun x ↦ star (fourierMode k_j x) * fourierMode m x := by
    ext x
    simp only [blochMode_apply, fourierMode_apply, RCLike.star_def, ← Complex.exp_conj, map_mul,
      map_add, Complex.conj_I, Complex.conj_ofReal, map_intCast, ← Complex.exp_add,
      Complex.ofReal_add, Complex.ofReal_intCast]
    congr 1; ring
  rw [hfn, ← periodicInner_def, periodicInner_fourierMode]

private theorem periodicInner_add4 (f g₁ g₂ g₃ g₄ : ℝ → ℂ)
    (h₁ : IntervalIntegrable (fun x ↦ star (f x) * g₁ x) volume 0 (2 * Real.pi))
    (h₂ : IntervalIntegrable (fun x ↦ star (f x) * g₂ x) volume 0 (2 * Real.pi))
    (h₃ : IntervalIntegrable (fun x ↦ star (f x) * g₃ x) volume 0 (2 * Real.pi))
    (h₄ : IntervalIntegrable (fun x ↦ star (f x) * g₄ x) volume 0 (2 * Real.pi)) :
    periodicInner f (fun x ↦ g₁ x + g₂ x + g₃ x + g₄ x) =
      periodicInner f g₁ + periodicInner f g₂ + periodicInner f g₃ + periodicInner f g₄ := by
  have h₁₂ : IntervalIntegrable (fun x ↦ star (f x) * (g₁ x + g₂ x)) volume 0 (2 * Real.pi) := by
    simpa [mul_add] using h₁.add h₂
  have h₁₂₃ :
      IntervalIntegrable (fun x ↦ star (f x) * (g₁ x + g₂ x + g₃ x)) volume 0 (2 * Real.pi) := by
    simpa [mul_add] using h₁₂.add h₃
  rw [periodicInner_add_right f (fun x ↦ g₁ x + g₂ x + g₃ x) g₄ h₁₂₃ h₄,
    periodicInner_add_right f (fun x ↦ g₁ x + g₂ x) g₃ h₁₂ h₃,
    periodicInner_add_right f g₁ g₂ h₁ h₂]

/-- Quadratic interaction flux $2 v_0(x) u_1(x)$ appearing in Eq. (3.7). -/
noncomputable def hfNonlinearFlux (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) (x : ℝ) : ℂ :=
  2 * (blochMode k₁ p₀ x + β * blochMode k₂ p₀ x) * stokesWave1 x

private theorem hfNonlinearFlux_eq (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) (x : ℝ) :
    hfNonlinearFlux k₁ k₂ p₀ β x =
      blochMode (k₁ + 1) p₀ x + blochMode (k₁ - 1) p₀ x +
        β * blochMode (k₂ + 1) p₀ x + β * blochMode (k₂ - 1) p₀ x := by
  have hmul : ∀ (k m : ℤ), blochMode k p₀ x * fourierMode m x = blochMode (k + m) p₀ x := by
    intro k m
    simp only [blochMode_apply, fourierMode_apply, ← Complex.exp_add, Int.cast_add,
      Complex.ofReal_add, Complex.ofReal_intCast]
    congr 1; ring
  have h1 : Complex.exp ((x : ℂ) * Complex.I) = fourierMode 1 x := by
    simp only [fourierMode_apply, Int.cast_one]; ring_nf
  have h2 : Complex.exp (-(x : ℂ) * Complex.I) = fourierMode (-1) x := by
    simp only [fourierMode_apply, Int.cast_neg, Int.cast_one]; ring_nf
  rw [hfNonlinearFlux, stokesWave1_eq_cos, Complex.cos, h1, h2]
  calc 2 * (blochMode k₁ p₀ x + β * blochMode k₂ p₀ x) *
          ((fourierMode 1 x + fourierMode (-1) x) / 2)
      = blochMode k₁ p₀ x * fourierMode 1 x + blochMode k₁ p₀ x * fourierMode (-1) x +
          β * (blochMode k₂ p₀ x * fourierMode 1 x) +
          β * (blochMode k₂ p₀ x * fourierMode (-1) x) := by ring
    _ = _ := by
        rw [hmul k₁ 1, hmul k₁ (-1), hmul k₂ 1, hmul k₂ (-1), ← sub_eq_add_neg, ← sub_eq_add_neg]

private theorem deriv_hfNonlinearFlux (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) (x : ℝ) :
    deriv (hfNonlinearFlux k₁ k₂ p₀ β) x =
      Complex.I * (((k₁ + 1 : ℤ) : ℝ) + p₀ : ℂ) * blochMode (k₁ + 1) p₀ x +
        Complex.I * (((k₁ - 1 : ℤ) : ℝ) + p₀ : ℂ) * blochMode (k₁ - 1) p₀ x +
        β * Complex.I * (((k₂ + 1 : ℤ) : ℝ) + p₀ : ℂ) * blochMode (k₂ + 1) p₀ x +
        β * Complex.I * (((k₂ - 1 : ℤ) : ℝ) + p₀ : ℂ) * blochMode (k₂ - 1) p₀ x := by
  rw [show hfNonlinearFlux k₁ k₂ p₀ β = _ from funext (hfNonlinearFlux_eq k₁ k₂ p₀ β)]
  have hd1 := blochMode_hasDerivAt (k₁ + 1) p₀ x
  have hd2 := blochMode_hasDerivAt (k₁ - 1) p₀ x
  have hd3 := (blochMode_hasDerivAt (k₂ + 1) p₀ x).const_mul β
  have hd4 := (blochMode_hasDerivAt (k₂ - 1) p₀ x).const_mul β
  convert (((hd1.add hd2).add hd3).add hd4).deriv using 1; push_cast; ring

/-- Nonlinear forcing inner product $\langle \phi_j, 2(v_0 u_1)_x \rangle$ in Eq. (3.7). -/
noncomputable def hfForcingEntry (k₁ k₂ k_j : ℤ) (p₀ : ℝ) (β : ℂ) : ℂ :=
  periodicInner (blochMode k_j p₀) (deriv (hfNonlinearFlux k₁ k₂ p₀ β))

/-- Closed-form evaluation of $\langle \phi_j, 2(v_0 u_1)_x \rangle$ by Fourier orthogonality. -/
theorem hfForcingEntry_eq (k₁ k₂ k_j : ℤ) (p₀ : ℝ) (β : ℂ) :
    hfForcingEntry k₁ k₂ k_j p₀ β =
      (if k_j = k₁ + 1 then Complex.I * (((k₁ + 1 : ℤ) : ℝ) + p₀ : ℂ) else 0) +
      (if k_j = k₁ - 1 then Complex.I * (((k₁ - 1 : ℤ) : ℝ) + p₀ : ℂ) else 0) +
      (if k_j = k₂ + 1 then β * Complex.I * (((k₂ + 1 : ℤ) : ℝ) + p₀ : ℂ) else 0) +
      (if k_j = k₂ - 1 then β * Complex.I * (((k₂ - 1 : ℤ) : ℝ) + p₀ : ℂ) else 0) := by
  have hint : ∀ (c : ℂ) (m : ℤ),
      IntervalIntegrable (fun x ↦ star (blochMode k_j p₀ x) * (c * blochMode m p₀ x))
        volume 0 (2 * Real.pi) :=
    fun c m ↦ (by unfold blochMode; fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfForcingEntry, funext (deriv_hfNonlinearFlux k₁ k₂ p₀ β),
    periodicInner_add4 _ _ _ _ _ (hint _ _) (hint _ _) (hint _ _) (hint _ _)]
  simp only [periodicInner_smul_right, periodicInner_blochMode, mul_ite, mul_one, mul_zero]

/-- Right-hand side forcing vector $[\langle \phi_1, 2(v_0 u_1)_x \rangle,
\langle \phi_2, 2(v_0 u_1)_x \rangle]^T$ of Eq. (3.6)–(3.7). -/
noncomputable def hfForcingVec (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : Fin 2 → ℂ :=
  ![hfForcingEntry k₁ k₂ k₁ p₀ β, hfForcingEntry k₁ k₂ k₂ p₀ β]

/-- Non-triad vanishing (Remark 3.3): when $|k_1 - k_2| > 1$, the forcing vector vanishes. -/
theorem hfForcingVec_eq_zero_of_one_lt_abs_sub {k₁ k₂ : ℤ} (h : 1 < |k₁ - k₂|) (p₀ : ℝ) (β : ℂ) :
    hfForcingVec k₁ k₂ p₀ β = 0 := by
  have habs : 1 < k₁ - k₂ ∨ 1 < -(k₁ - k₂) := lt_abs.mp h
  have h1 : k₁ ≠ k₂ + 1 := by omega
  have h2 : k₁ ≠ k₂ - 1 := by omega
  have h3 : k₂ ≠ k₁ + 1 := by omega
  have h4 : k₂ ≠ k₁ - 1 := by omega
  have h5 : k₁ ≠ k₁ + 1 := by omega
  have h6 : k₁ ≠ k₁ - 1 := by omega
  have h7 : k₂ ≠ k₂ + 1 := by omega
  have h8 : k₂ ≠ k₂ - 1 := by omega
  ext i; fin_cases i <;> simp [hfForcingVec, hfForcingEntry_eq, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Absence of $\mathcal{O}(\varepsilon)$ instability away from a triad resonance (Remark 3.3). -/
theorem no_order1_instability_of_non_triad (ω : ℝ → ℝ) {k₁ k₂ : ℤ} (h : 1 < |k₁ - k₂|)
    (p₀ : ℝ) {β : ℂ} (hβ : β ≠ 0)
    (hcg : relGroupVel ω ((k₂ : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀))
    (lam₁ p₁ : ℂ)
    (hsol : Matrix.mulVec (hfSolvabilityMatrix ω k₁ k₂ p₀ β) ![lam₁, p₁] =
      hfForcingVec k₁ k₂ p₀ β) :
    lam₁ = 0 ∧ p₁ = 0 := by
  rw [hfForcingVec_eq_zero_of_one_lt_abs_sub h] at hsol
  have hr0 := congr_fun hsol 0; have hr1 := congr_fun hsol 1
  simp only [hfSolvabilityMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hr0 hr1
  have hcg_c : ((relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ) - (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hcg
  have hp1_mul : Complex.I * β *
      ((relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ) - (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ)) * p₁ = 0 := by
    linear_combination β * hr0 - hr1
  have hp1 : p₁ = 0 := by
    rcases mul_eq_zero.mp hp1_mul with h1 | rfl
    · rcases mul_eq_zero.mp h1 with h2 | h3
      · exact absurd h2 (mul_ne_zero Complex.I_ne_zero hβ)
      · exact absurd h3 hcg_c
    · rfl
  rw [hp1] at hr0; exact ⟨by linear_combination -hr0, hp1⟩

/-! ### Section 3.1: Triad Resonance ($k_2 = k_1 + 1$) -/

/-- Evaluation of the nonlinear forcing vector for a triad resonance $k_2 = k_1 + 1$ (Eq. (3.8)). -/
theorem hfForcingVec_triad (k₁ : ℤ) (p₀ : ℝ) (β : ℂ) :
    hfForcingVec k₁ (k₁ + 1) p₀ β =
      ![β * Complex.I * ((k₁ : ℝ) + p₀ : ℂ), Complex.I * (((k₁ + 1 : ℤ) : ℝ) + p₀ : ℂ)] := by
  have h1 : k₁ ≠ k₁ + 1 := by omega
  have h2 : k₁ ≠ k₁ - 1 := by omega
  have h3 : k₁ ≠ k₁ + 1 + 1 := by omega
  have h4 : k₁ + 1 ≠ k₁ - 1 := by omega
  have h5 : k₁ + 1 ≠ k₁ + 1 + 1 := by omega
  have h6 : k₁ + 1 - 1 = k₁ := by ring
  ext i; fin_cases i <;> simp [hfForcingVec, hfForcingEntry_eq, h1, h2, h3, h4, h5, h6]

/-- $\mathcal{O}(\varepsilon)$ eigenvalue correction $\lambda_1$ for a triad resonance. -/
noncomputable def triadLambda1 (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : ℂ :=
  (Complex.I * ((relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ) * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) -
    β ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ))) /
    (β * ((relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ))

theorem triadLambda1_def (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    triadLambda1 ω k₁ k₂ p₀ β =
      (Complex.I * ((relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ) * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) -
        β ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ))) /
        (β * ((relGroupVel ω ((k₂ : ℝ) + p₀) -
          relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ)) := rfl

/-- $\mathcal{O}(\varepsilon)$ Floquet exponent correction $p_1$ for a triad resonance. -/
noncomputable def triadFloquet1 (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) : ℂ :=
  (β ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) - (((k₂ : ℝ) + p₀ : ℝ) : ℂ)) /
    (β * ((relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ))

theorem triadFloquet1_def (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ) (β : ℂ) :
    triadFloquet1 ω k₁ k₂ p₀ β =
      (β ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) - (((k₂ : ℝ) + p₀ : ℝ) : ℂ)) /
        (β * ((relGroupVel ω ((k₂ : ℝ) + p₀) -
          relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ)) := rfl

/-- Exact solution of the triad solvability system Eq. (3.8). -/
theorem triad_solvability_solution (ω : ℝ → ℝ) (k₁ : ℤ) (p₀ : ℝ) {β : ℂ}
    (hβ : β ≠ 0)
    (hcg : relGroupVel ω (((k₁ + 1 : ℤ) : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀)) :
    Matrix.mulVec (hfSolvabilityMatrix ω k₁ (k₁ + 1) p₀ β)
      ![triadLambda1 ω k₁ (k₁ + 1) p₀ β, triadFloquet1 ω k₁ (k₁ + 1) p₀ β] =
        hfForcingVec k₁ (k₁ + 1) p₀ β := by
  rw [hfForcingVec_triad]
  ext i
  fin_cases i <;>
    simp only [hfSolvabilityMatrix_def, triadLambda1_def, triadFloquet1_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_sub] <;>
    · generalize relGroupVel ω ((k₁ : ℝ) + p₀) = g₁ at hcg ⊢
      generalize relGroupVel ω (((k₁ + 1 : ℤ) : ℝ) + p₀) = g₂ at hcg ⊢
      have hcg_c : ((g₂ : ℂ) - (g₁ : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hcg
      have hden : β * ((g₂ : ℂ) - (g₁ : ℂ)) ≠ 0 := mul_ne_zero hβ hcg_c
      field_simp [hden]; push_cast; ring

/-! ### Krein Signature Equivalence and Elliptical Isola -/

private theorem polar_sq_div (ρ θ : ℝ) (hρ : ρ ≠ 0) :
    (((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) /
      ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (ρ : ℂ) * (Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ)) := by
  have hne : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
  rw [sq, mul_div_cancel_left₀ _ hne, mul_comm Complex.I, Complex.exp_mul_I]; ring

private theorem one_div_polar (ρ θ : ℝ) :
    (1 : ℂ) / ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((1 / ρ : ℝ) : ℂ) * (Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ)) := by
  have hsc : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
      (Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ)) = 1 := by
    calc (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
            (Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ))
        = Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
      _ = 1 := Complex.cos_sq_add_sin_sq _
  rw [mul_comm Complex.I, Complex.exp_mul_I, one_div, mul_inv,
    inv_eq_of_mul_eq_one_right hsc, Complex.ofReal_div, Complex.ofReal_one, one_div]

private theorem triadFloquet1_polar_split (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ) (hρ : ρ ≠ 0) :
    triadFloquet1 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((((ρ * ((k₁ : ℝ) + p₀) - ((k₂ : ℝ) + p₀) / ρ) * Real.cos θ) /
        (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) : ℝ) : ℂ) +
      Complex.I *
        ((((ρ * ((k₁ : ℝ) + p₀) + ((k₂ : ℝ) + p₀) / ρ) * Real.sin θ) /
          (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) : ℝ) : ℂ) := by
  set β : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set Δ : ℝ := relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)
  have hsplit : (β ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) - (((k₂ : ℝ) + p₀ : ℝ) : ℂ)) /
      (β * (Δ : ℂ)) =
      ((β ^ 2 / β) * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) -
        ((1 : ℂ) / β) * (((k₂ : ℝ) + p₀ : ℝ) : ℂ)) / (Δ : ℂ) := by
    by_cases hΔ : (Δ : ℂ) = 0
    · simp [hΔ]
    · have hβ : β ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
      field_simp [hβ, hΔ]
  rw [triadFloquet1_def, hsplit, polar_sq_div ρ θ hρ, one_div_polar ρ θ]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_intCast, Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- Imaginary part of $p_1$ in polar coordinates $\beta = \rho e^{i\theta}$. -/
theorem triadFloquet1_polar_im (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ) (hρ : ρ ≠ 0) :
    (triadFloquet1 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im =
      ((ρ * ((k₁ : ℝ) + p₀) + ((k₂ : ℝ) + p₀) / ρ) * Real.sin θ) /
        (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) := by
  rw [triadFloquet1_polar_split ω k₁ k₂ p₀ ρ θ hρ]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Reality condition $\mathrm{Im}(p_1) = 0$ for $\beta = \rho e^{i\theta}$ ($\rho > 0$). -/
theorem triadFloquet1_polar_im_eq_zero_iff (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ)
    (hρ : 0 < ρ)
    (hcg : relGroupVel ω ((k₂ : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀))
    (hk₁ : (k₁ : ℝ) + p₀ ≠ 0) :
    (triadFloquet1 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im = 0 ↔
      Real.sin θ = 0 ∨ ρ ^ 2 = -(((k₂ : ℝ) + p₀) / ((k₁ : ℝ) + p₀)) := by
  rw [triadFloquet1_polar_im ω k₁ k₂ p₀ ρ θ hρ.ne', div_eq_zero_iff, sub_eq_zero]
  simp only [hcg, or_false, mul_eq_zero]; rw [or_comm]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : ρ ^ 2 * ((k₁ : ℝ) + p₀) + ((k₂ : ℝ) + p₀) = 0 := by
      have h' := congr_arg (· * ρ) h; field_simp [hρ.ne'] at h'; linarith
    field_simp [hk₁]; linarith
  · have hmul : ρ ^ 2 * ((k₁ : ℝ) + p₀) = -((k₂ : ℝ) + p₀) := by
      have h' := congr_arg (· * ((k₁ : ℝ) + p₀)) h; field_simp [hk₁] at h'; linarith
    field_simp [hρ.ne']; linarith

/-- Stability for real $\beta \in \mathbb{R}$: $\mathrm{Re}(\lambda_1) = 0$. -/
theorem triad_real_beta_stable (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ r : ℝ) :
    (triadLambda1 ω k₁ k₂ p₀ (r : ℂ)).re = 0 := by
  rw [triadLambda1_def]
  set x : ℝ := (relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) -
      r ^ 2 * ((k₁ : ℝ) + p₀) * relGroupVel ω ((k₂ : ℝ) + p₀)) /
      (r * (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)))
  rw [show (Complex.I * ((relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ) * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) -
      (r : ℂ) ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ))) /
      ((r : ℂ) * ((relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀) : ℝ) : ℂ)) =
      Complex.I * (x : ℂ) by
    simp only [x, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_intCast]; ring]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_self]

private theorem triadLambda1_polar_split (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ ρ θ : ℝ) (hρ : ρ ≠ 0) :
    triadLambda1 ω k₁ k₂ p₀ ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((((ρ * ((k₁ : ℝ) + p₀) * relGroupVel ω ((k₂ : ℝ) + p₀) +
        relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) / ρ) * Real.sin θ) /
        (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) : ℝ) : ℂ) +
      Complex.I *
        ((((-ρ * ((k₁ : ℝ) + p₀) * relGroupVel ω ((k₂ : ℝ) + p₀) +
          relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) / ρ) * Real.cos θ) /
          (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) : ℝ) : ℂ) := by
  set β : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set Δ : ℝ := relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)
  have hsplit : (Complex.I * ((relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ) * (((k₂ : ℝ) + p₀ : ℝ) : ℂ) -
      β ^ 2 * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ))) /
      (β * (Δ : ℂ)) =
      Complex.I * (((1 : ℂ) / β) * (relGroupVel ω ((k₁ : ℝ) + p₀) : ℂ) *
        (((k₂ : ℝ) + p₀ : ℝ) : ℂ) -
        (β ^ 2 / β) * (((k₁ : ℝ) + p₀ : ℝ) : ℂ) * (relGroupVel ω ((k₂ : ℝ) + p₀) : ℂ)) /
        (Δ : ℂ) := by
    by_cases hΔ : (Δ : ℂ) = 0
    · simp [hΔ]
    · have hβ : β ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ) (Complex.exp_ne_zero _)
      field_simp [hβ, hΔ]
  rw [triadLambda1_def, hsplit, polar_sq_div ρ θ hρ, one_div_polar ρ θ]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_intCast, Complex.ofReal_one, Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf; rw [Complex.I_sq]; ring

/-- Necessary and sufficient Krein signature instability criterion (Section 3.1, Eq. (3.13)). -/
theorem triad_instability_iff_krein (ω : ℝ → ℝ) (k₁ k₂ : ℤ) (p₀ : ℝ)
    (_hk : k₂ = k₁ + 1)
    (hcg : relGroupVel ω ((k₂ : ℝ) + p₀) ≠ relGroupVel ω ((k₁ : ℝ) + p₀))
    (hk₁ : (k₁ : ℝ) + p₀ ≠ 0) (_hk₂ : (k₂ : ℝ) + p₀ ≠ 0) :
    (∃ β : ℂ, β ≠ 0 ∧ (triadFloquet1 ω k₁ k₂ p₀ β).im = 0 ∧
      0 < (triadLambda1 ω k₁ k₂ p₀ β).re) ↔
    (((k₂ : ℝ) + p₀) / ((k₁ : ℝ) + p₀)) < 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, hβ, hp1_im, hlam1_re⟩
    set ρ : ℝ := ‖β‖; set θ : ℝ := Complex.arg β
    have hρ : 0 < ρ := norm_pos_iff.mpr hβ
    have hpolar : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = β := by
      simp [ρ, θ, mul_comm Complex.I]
    rw [← hpolar, triadFloquet1_polar_im_eq_zero_iff ω k₁ k₂ p₀ ρ θ hρ hcg hk₁] at hp1_im
    rcases hp1_im with hsin | hρsq
    · have hreal : β = ((ρ * Real.cos θ : ℝ) : ℂ) := by
        rw [← hpolar, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, hsin]; simp
      rw [hreal, triad_real_beta_stable] at hlam1_re; exact absurd hlam1_re (lt_irrefl 0)
    · have hρpos : 0 < ρ ^ 2 := sq_pos_of_pos hρ; linarith
  · intro hkrein
    set q : ℝ := -(((k₂ : ℝ) + p₀) / ((k₁ : ℝ) + p₀))
    have hq : 0 < q := neg_pos.mpr hkrein
    set ρ : ℝ := Real.sqrt q
    have hρ : 0 < ρ := Real.sqrt_pos.mpr hq
    have hρsq : ρ ^ 2 = q := Real.sq_sqrt hq.le
    have hrel : ((k₂ : ℝ) + p₀) / ρ = -ρ * ((k₁ : ℝ) + p₀) := by
      have h1 : ρ ^ 2 * ((k₁ : ℝ) + p₀) = -((k₂ : ℝ) + p₀) := by
        rw [hρsq]; simp only [q]; field_simp [hk₁]
      field_simp [hρ.ne']; linarith
    set θ : ℝ := if 0 < ρ * ((k₁ : ℝ) + p₀) then Real.pi / 2 else -(Real.pi / 2)
    have hsin_prod : 0 < (ρ * ((k₁ : ℝ) + p₀)) * Real.sin θ := by
      by_cases hpos : 0 < ρ * ((k₁ : ℝ) + p₀)
      · simp [θ, hpos, Real.sin_pi_div_two]
      · have hneg : ρ * ((k₁ : ℝ) + p₀) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) (mul_ne_zero hρ.ne' hk₁)
        simp only [θ, hpos, ↓reduceIte, Real.sin_neg, Real.sin_pi_div_two]; nlinarith
    refine ⟨(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _),
      (triadFloquet1_polar_im_eq_zero_iff ω k₁ k₂ p₀ ρ θ hρ hcg hk₁).mpr (Or.inr hρsq), ?_⟩
    rw [triadLambda1_polar_split ω k₁ k₂ p₀ ρ θ hρ.ne']
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
    rw [show (ρ * ((k₁ : ℝ) + p₀) * relGroupVel ω ((k₂ : ℝ) + p₀) +
        relGroupVel ω ((k₁ : ℝ) + p₀) * ((k₂ : ℝ) + p₀) / ρ) * Real.sin θ =
        (ρ * ((k₁ : ℝ) + p₀) * Real.sin θ) *
          (relGroupVel ω ((k₂ : ℝ) + p₀) - relGroupVel ω ((k₁ : ℝ) + p₀)) by
        rw [mul_div_assoc, hrel]; ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hcg)]
    exact hsin_prod

private theorem triad_isola_polar (ω : ℝ → ℝ) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    (hcg : relGroupVel ω p₀ ≠ relGroupVel ω (p₀ - 1)) :
    triadLambda1 ω (-1) 0 p₀
      ((Real.sqrt (p₀ / (1 - p₀)) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((-Real.sqrt (p₀ * (1 - p₀)) * Real.sin θ : ℝ) : ℂ) +
      Complex.I *
        ((Real.sqrt (p₀ * (1 - p₀)) * (relGroupVel ω (p₀ - 1) + relGroupVel ω p₀) /
          (relGroupVel ω p₀ - relGroupVel ω (p₀ - 1)) * Real.cos θ : ℝ) : ℂ) := by
  have hp : 0 < p₀ := hp₀.1; have h1p : 0 < 1 - p₀ := sub_pos.mpr hp₀.2
  set ρ : ℝ := Real.sqrt (p₀ / (1 - p₀))
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (div_pos hp h1p)
  have hρsq : ρ ^ 2 = p₀ / (1 - p₀) := Real.sq_sqrt (div_pos hp h1p).le
  have hsqrt_id : ρ * (1 - p₀) = Real.sqrt (p₀ * (1 - p₀)) := by
    rw [show ρ * (1 - p₀) = Real.sqrt (p₀ / (1 - p₀)) * Real.sqrt ((1 - p₀) ^ 2) by
      rw [Real.sqrt_sq h1p.le], ← Real.sqrt_mul (div_pos hp h1p).le]
    congr 1; field_simp [h1p.ne']
  have hmul : p₀ = ρ ^ 2 * (1 - p₀) := by rw [hρsq]; field_simp [h1p.ne']
  have hrel1 : ρ * (p₀ - 1) = -Real.sqrt (p₀ * (1 - p₀)) := by linarith
  have hrel2 : p₀ / ρ = Real.sqrt (p₀ * (1 - p₀)) := by
    conv_lhs => rw [hmul]; rw [sq, mul_assoc, mul_div_cancel_left₀ _ hρ.ne', hsqrt_id]
  rw [triadLambda1_polar_split ω (-1) 0 p₀ ρ θ hρ.ne']
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_add]
  rw [show (-1 : ℝ) + p₀ = p₀ - 1 by ring,
    show (ρ * (p₀ - 1) * relGroupVel ω p₀ + relGroupVel ω (p₀ - 1) * p₀ / ρ) * Real.sin θ =
      (-Real.sqrt (p₀ * (1 - p₀)) * Real.sin θ) * (relGroupVel ω p₀ - relGroupVel ω (p₀ - 1)) by
      rw [mul_div_assoc, hrel1, hrel2]; ring,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hcg),
    show (-ρ * (p₀ - 1) * relGroupVel ω p₀ + relGroupVel ω (p₀ - 1) * p₀ / ρ) * Real.cos θ =
      (Real.sqrt (p₀ * (1 - p₀)) * (relGroupVel ω (p₀ - 1) + relGroupVel ω p₀)) * Real.cos θ by
      rw [show -ρ * (p₀ - 1) = -(ρ * (p₀ - 1)) by ring, hrel1, mul_div_assoc, hrel2]; ring,
    div_mul_eq_mul_div]

/-- Real part of $\lambda_1$ along the canonical triad isola. -/
theorem triad_isola_re (ω : ℝ → ℝ) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    (hcg : relGroupVel ω p₀ ≠ relGroupVel ω (p₀ - 1)) :
    (triadLambda1 ω (-1) 0 p₀
      ((Real.sqrt (p₀ / (1 - p₀)) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re =
      -Real.sqrt (p₀ * (1 - p₀)) * Real.sin θ := by
  rw [triad_isola_polar ω hp₀ θ hcg]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]

/-- Imaginary part of $\lambda_1$ along the canonical triad isola. -/
theorem triad_isola_im (ω : ℝ → ℝ) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    (hcg : relGroupVel ω p₀ ≠ relGroupVel ω (p₀ - 1)) :
    (triadLambda1 ω (-1) 0 p₀
      ((Real.sqrt (p₀ / (1 - p₀)) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im =
      (Real.sqrt (p₀ * (1 - p₀)) * (relGroupVel ω (p₀ - 1) + relGroupVel ω p₀) /
        (relGroupVel ω p₀ - relGroupVel ω (p₀ - 1))) * Real.cos θ := by
  rw [triad_isola_polar ω hp₀ θ hcg]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Elliptical isola equation satisfied by $\lambda_1(\theta)$ (Section 3.1, Eq. (3.15)). -/
theorem triad_isola_ellipse_eq (ω : ℝ → ℝ) {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ)
    (hcg : relGroupVel ω p₀ ≠ relGroupVel ω (p₀ - 1))
    (hsum : relGroupVel ω (p₀ - 1) + relGroupVel ω p₀ ≠ 0) :
    let lam := triadLambda1 ω (-1) 0 p₀
      ((Real.sqrt (p₀ / (1 - p₀)) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    let a := Real.sqrt (p₀ * (1 - p₀))
    let b := Real.sqrt (p₀ * (1 - p₀)) * (relGroupVel ω (p₀ - 1) + relGroupVel ω p₀) /
      (relGroupVel ω p₀ - relGroupVel ω (p₀ - 1))
    (lam.re / a) ^ 2 + (lam.im / b) ^ 2 = 1 := by
  dsimp only; rw [triad_isola_re ω hp₀ θ hcg, triad_isola_im ω hp₀ θ hcg]
  have ha : Real.sqrt (p₀ * (1 - p₀)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hp₀.1 (sub_pos.mpr hp₀.2))).ne'
  have hb : Real.sqrt (p₀ * (1 - p₀)) * (relGroupVel ω (p₀ - 1) + relGroupVel ω p₀) /
      (relGroupVel ω p₀ - relGroupVel ω (p₀ - 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha hsum) (sub_ne_zero.mpr hcg)
  rw [neg_mul, neg_div, mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb, neg_sq]
  exact Real.sin_sq_add_cos_sq θ

/-! ### Non-Vacuity Witness on Akers–Milewski ($\sigma = 2$, Figure 1 Right Panel) -/

/-- Non-vacuity witness on Akers–Milewski ($\sigma = 2, k_1 = -1, k_2 = 0$, Figure 1 right). -/
theorem exists_akersMilewski_triad_instability :
    let ω := akersMilewskiDispersion 2
    let k₁ : ℤ := -1
    let k₂ : ℤ := 0
    let p₀ : ℝ := (2 - Real.sqrt 2) / 4
    resonanceCondition ω k₁ k₂ p₀ ∧
    (((k₂ : ℝ) + p₀) / ((k₁ : ℝ) + p₀)) < 0 ∧
    ∃ β : ℂ, β ≠ 0 ∧ (triadFloquet1 ω k₁ k₂ p₀ β).im = 0 ∧
      0 < (triadLambda1 ω k₁ k₂ p₀ β).re := by
  dsimp only
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  have hk1_neg : ((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4 < 0 := by push_cast; linarith
  have hk2_pos : 0 < ((0 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4 := by push_cast; linarith
  have hω1 : akersMilewskiDispersion 2 1 = 9 := by
    rw [akersMilewskiDispersion_of_pos zero_lt_one]; norm_num
  have hres : resonanceCondition (akersMilewskiDispersion 2) (-1) 0 ((2 - Real.sqrt 2) / 4) := by
    rw [← flatEigenvalue_eq_iff_resonanceCondition]
    simp only [flatEigenvalue_apply, carrierVel_def, hω1, akersMilewskiDispersion_of_neg hk1_neg,
      akersMilewskiDispersion_of_pos hk2_pos]
    congr 1
    exact_mod_cast (by push_cast; nlinarith :
      -(1 - 2 * (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4)) ^ 2 -
        9 * (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) =
      (1 + 2 * (((0 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4)) ^ 2 -
        9 * (((0 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4))
  have hkrein : (((0 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) /
      (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) < 0 := div_neg_of_pos_of_neg hk2_pos hk1_neg
  have hderiv_neg : HasDerivAt (akersMilewskiDispersion 2)
      (4 * (1 - 2 * (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4)))
      (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) := by
    have h_eq : akersMilewskiDispersion 2 =ᶠ[𝓝 (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4)]
        fun x ↦ -(1 - 2 * x) ^ 2 := by
      filter_upwards [eventually_lt_nhds hk1_neg] with x hx
      exact akersMilewskiDispersion_of_neg hx
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2)
        (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) := by
      simpa using ((hasDerivAt_id _).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    convert (h1.pow 2).neg using 1; ring
  have hcg : relGroupVel (akersMilewskiDispersion 2) (((0 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) ≠
      relGroupVel (akersMilewskiDispersion 2) (((-1 : ℤ) : ℝ) + (2 - Real.sqrt 2) / 4) := by
    rw [relGroupVel_apply, relGroupVel_apply, hderiv_neg.deriv,
      (akersMilewski_hasDerivAt_of_pos hk2_pos).deriv, hω1]; push_cast; linarith
  exact ⟨hres, hkrein, (triad_instability_iff_krein (akersMilewskiDispersion 2) (-1) 0
    ((2 - Real.sqrt 2) / 4) rfl hcg hk1_neg.ne hk2_pos.ne').mpr hkrein⟩

end Papers.arxiv_2603_14090
