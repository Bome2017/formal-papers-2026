module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjib Dey, Andreas Fring,
   "Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative
   Hamiltonians", arXiv:2603.15395 (v1), https://arxiv.org/abs/2603.15395, DOI:
   https://doi.org/10.3390/universe12070200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15395.MadelungBohm
public import Papers.arxiv_2603_15395.GhostGaussian
public import Papers.arxiv_2603_15395.CentreSpectrum
public import Papers.arxiv_2603_15395.NormalizabilityAndFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dynamical Regimes of Gaussian Bohmian Trajectories

Under standard Lean axioms, this module formalizes the dynamical regime classification of
Section 3.1 and Table 1 of Dey and Fring (`PUBohmian.tex`, Sections 3.1.1, 3.1.2, 3.1.5):

- **Exact rigid-transport regime** (`PUBohmian.tex:383-398`, Figure 1): constant width matrix
  `A(t) = A₀` with zero chirp `B(t) = 0` and vanishing curvature mismatch `Λ = C - A₀ G A₀ = 0`,
  yields constant internal deviation `u(t) = u(0)` and globally bounded trajectories when
  `A₀ > 0` and `a ≠ b`.
- **Quasi-semiclassical regime** (`PUBohmian.tex:401-423`, Figure 2): `A(t) > 0` with nonzero
  curvature mismatch `Λ(t) ≠ 0` whose determinant `det Λ(t)` oscillates across zero while the
  packet centre, internal deviation, and Bohmian trajectories remain globally bounded.
- **Non-normalisable rigid-transport sector** (`PUBohmian.tex:473-491`, Figure 4): indefinite or
  negative-definite symmetric width `A₀'` satisfying `C - A₀' G A₀' = 0` fails `L^2(ℝ²)`
  normalisability yet defines a smooth (`ContDiff ℝ 2`) solution to the ghost Schrödinger
  equation with a globally bounded Bohmian trajectory.
-/

public section

namespace Papers.arxiv_2603_15395

open scoped InnerProductSpace

section Helpers

private lemma ghostKineticMatrix_sq :
    ghostKineticMatrix * ghostKineticMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ghostKineticMatrix_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma twoByTwo_isSymm {a b c : ℝ} :
    (Matrix.of ![![a, c], ![c, b]] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma posDef_twoByTwo_of_pos_det {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2) :
    (Matrix.of ![![a, c], ![c, b]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hherm : (Matrix.of ![![a, c], ![c, b]] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hherm, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (Matrix.of ![![a, c], ![c, b]] : Matrix (Fin 2) (Fin 2) ℝ).mulVec x =
      a * (x 0) ^ 2 + 2 * c * (x 0 * x 1) + b * (x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
    ring
  have hsq : a * (a * (x 0) ^ 2 + 2 * c * (x 0 * x 1) + b * (x 1) ^ 2) =
      (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * (x 1) ^ 2 := by ring
  have hpos : 0 < (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * (x 1) ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      rw [hx1]
      have hterm : 0 < (a * x 0 + c * 0) ^ 2 := sq_pos_of_ne_zero (by
        rw [mul_zero, add_zero]; exact mul_ne_zero ha.ne' hx0)
      linarith
    · have h1 : 0 ≤ (a * x 0 + c * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (a * b - c ^ 2) * (x 1) ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith
  rw [hquad]
  nlinarith

private lemma rigidTransport_curvature_eq {a b c : ℝ} (ha : |c| < a) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, b]]
    let ν : ℝ := √((a ^ 2 - c ^ 2) / 2)
    let Ω : ℝ := (c ^ 2 - b ^ 2) / 2
    let g : ℝ := c * (a - b)
    ghostCurvatureMatrix ν Ω g - A₀ * ghostKineticMatrix * A₀ = 0 := by
  intro A₀ ν Ω g
  have hcsq : c ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (lt_of_le_of_lt (abs_nonneg c) ha)])
  have hνsq : ν ^ 2 = (a ^ 2 - c ^ 2) / 2 := Real.sq_sqrt (by linarith)
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ghostCurvatureMatrix_apply,
    ghostKineticMatrix_apply, Matrix.zero_apply, A₀]
  fin_cases i <;> fin_cases j <;> simp [hνsq, Ω, g] <;> ring

private lemma cosine_mode_centreSol {G C : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G * G = 1) {lam : ℝ} (hlam : 0 < lam) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v = lam • v) :
    let ω := √lam
    IsGaussianCentreSol G C
      (fun t ↦ Real.cos (ω * t) • v)
      (fun t ↦ (-(ω * Real.sin (ω * t))) • Matrix.toEuclideanCLM (𝕜 := ℝ) G v) := by
  intro ω
  have hωsq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  have hmul_app : ∀ (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M₁ * M₂) w =
        Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ w) :=
    fun M₁ M₂ w ↦ by rw [map_mul]; rfl
  have hGGv : Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) G v) = v := by
    rw [← hmul_app, hG, map_one]; rfl
  have hCv : Matrix.toEuclideanCLM (𝕜 := ℝ) C v = lam • Matrix.toEuclideanCLM (𝕜 := ℝ) G v := by
    calc Matrix.toEuclideanCLM (𝕜 := ℝ) C v
        = Matrix.toEuclideanCLM (𝕜 := ℝ) ((G * G) * C) v := by rw [hG, Matrix.one_mul]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v) := by
          rw [mul_assoc, hmul_app]
      _ = lam • Matrix.toEuclideanCLM (𝕜 := ℝ) G v := by rw [hv, map_smul]
  rw [isGaussianCentreSol_iff]
  intro t
  have hmul : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_, ?_⟩
  · have hcos := (Real.hasDerivAt_cos (ω * t)).comp t hmul
    refine (hcos.smul_const v).congr_deriv ?_
    simp only [map_smul, hGGv]
    congr 1; ring
  · have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t hmul).const_mul ω |>.fun_neg
    refine (hsin.smul_const (Matrix.toEuclideanCLM (𝕜 := ℝ) G v)).congr_deriv ?_
    simp only [map_smul, hCv, smul_smul, ← neg_smul]
    congr 1; rw [← hωsq]; ring

private lemma phase_integral_hasDerivAt {ν Ω g hbar : ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hqc : Continuous qc) (hpc : Continuous pc) (hA : Continuous A) (t : ℝ) :
    let integrand : ℝ → ℝ := fun τ ↦
      (1 / 2 : ℝ) * ⟪pc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc τ)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostCurvatureMatrix ν Ω g) (qc τ)⟫_ℝ -
      (hbar / 2) * (ghostKineticMatrix * A τ).trace
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, integrand τ) (integrand t) t := by
  intro integrand
  have hcont : Continuous integrand := by
    dsimp [integrand]
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma const_width_bohmian_shift
    {G : Matrix (Fin 2) (Fin 2) ℝ} {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hqc : ∀ t, HasDerivAt qc (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t)) t)
    (u₀ : EuclideanSpace ℝ (Fin 2)) :
    IsBohmianTrajectory G (gaussianPhase (fun _ ↦ 0) qc pc θ) (fun t ↦ qc t + u₀) := by
  rw [isBohmianTrajectory_iff]
  intro t
  rw [bohmianVelocity_apply, gaussianPhase_gradient Matrix.isSymm_zero]
  refine ((hqc t).add_const u₀).congr_deriv ?_
  simp

private lemma differentiable_toEuclideanCLM_apply
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hM : Differentiable ℝ M)
    {v : ℝ → EuclideanSpace ℝ (Fin 2)} (hv : Differentiable ℝ v) :
    Differentiable ℝ (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ) (v τ)) := by
  have hcoord : ∀ i : Fin 2, Differentiable ℝ
      (fun τ ↦ ∑ j : Fin 2, M τ i j * v τ j) := by
    intro i
    refine Differentiable.fun_sum fun j _ ↦ ?_
    have hMij : Differentiable ℝ (fun τ ↦ M τ i j) :=
      differentiable_pi.mp (differentiable_pi.mp hM i) j
    have hvj : Differentiable ℝ (fun τ ↦ v τ j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp hv
    exact hMij.mul hvj
  have hpi : Differentiable ℝ (fun τ (i : Fin 2) ↦ ∑ j : Fin 2, M τ i j * v τ j) :=
    differentiable_pi.mpr hcoord
  have heq : (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M τ) (v τ)) =
      fun τ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i ↦ ∑ j : Fin 2, M τ i j * v τ j) := by
    ext τ i
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.differentiable.comp hpi

private lemma gaussianAmplitude_time_diff {N : ℝ → ℝ} {qc : ℝ → EuclideanSpace ℝ (Fin 2)}
    {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {hbar : ℝ}
    (hN : Differentiable ℝ N) (hqc : Differentiable ℝ qc) (hA : Differentiable ℝ A)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ gaussianAmplitude N qc A hbar q τ) t := by
  have heq : (fun τ ↦ gaussianAmplitude N qc A hbar q τ) =
      fun τ ↦ N τ * Real.exp (-(1 / (2 * hbar)) *
        ⟪q - qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ) (q - qc τ)⟫_ℝ) := by
    funext τ; exact gaussianAmplitude_apply N qc A hbar q τ
  rw [heq]
  have hsub : Differentiable ℝ (fun τ ↦ q - qc τ) := differentiable_const q |>.sub hqc
  have happ : Differentiable ℝ (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ) (q - qc τ)) :=
    differentiable_toEuclideanCLM_apply hA hsub
  have hquad : Differentiable ℝ
      (fun τ ↦ ⟪q - qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ) (q - qc τ)⟫_ℝ) :=
    hsub.inner ℝ happ
  exact (hN t).mul ((Real.differentiable_exp.comp
    ((differentiable_const (-(1 / (2 * hbar)))).mul hquad)) t)

private lemma gaussianPhase_time_diff {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hB : Differentiable ℝ B) (hqc : Differentiable ℝ qc)
    (hpc : Differentiable ℝ pc) (hθ : Differentiable ℝ θ)
    (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ gaussianPhase B qc pc θ q τ) t := by
  have heq : (fun τ ↦ gaussianPhase B qc pc θ q τ) =
      fun τ ↦ -(1 / 2 : ℝ) * ⟪q - qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (B τ) (q - qc τ)⟫_ℝ +
        ⟪pc τ, q - qc τ⟫_ℝ + θ τ := by
    funext τ; exact gaussianPhase_apply B qc pc θ q τ
  rw [heq]
  have hsub : Differentiable ℝ (fun τ ↦ q - qc τ) := differentiable_const q |>.sub hqc
  have happ : Differentiable ℝ (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (B τ) (q - qc τ)) :=
    differentiable_toEuclideanCLM_apply hB hsub
  have hquad : Differentiable ℝ
      (fun τ ↦ ⟪q - qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) (B τ) (q - qc τ)⟫_ℝ) :=
    hsub.inner ℝ happ
  have hlin : Differentiable ℝ (fun τ ↦ ⟪pc τ, q - qc τ⟫_ℝ) := hpc.inner ℝ hsub
  exact (((differentiable_const (-(1 / 2 : ℝ))).mul hquad).add hlin |>.add hθ) t

private lemma gaussianAmplitude_space_contDiff (N : ℝ → ℝ) (qc : ℝ → EuclideanSpace ℝ (Fin 2))
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ) (t : ℝ) :
    ContDiff ℝ 2 (fun q ↦ gaussianAmplitude N qc A hbar q t) := by
  have heq : (fun q ↦ gaussianAmplitude N qc A hbar q t) =
      fun q ↦ N t * Real.exp (-(1 / (2 * hbar)) *
        ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) := by
    funext q; exact gaussianAmplitude_apply N qc A hbar q t
  rw [heq]
  have hsub : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q - qc t) :=
    contDiff_id.sub contDiff_const
  have hlin : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)).contDiff.comp hsub
  have hquad : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦
      ⟪q - qc t, Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (q - qc t)⟫_ℝ) :=
    hsub.inner ℝ hlin
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hquad))

end Helpers

section RigidTransportRegime

/-- **Constant Riccati solution in the exact rigid-transport regime (`PUBohmian.tex:383-398`,
Table 1).** When `A₀` is symmetric and cancels the potential curvature via `C - A₀ G A₀ = 0`,
the constant pair `A(t) = A₀`, `B(t) = 0` solves both the real and complex Riccati systems. -/
theorem rigidTransport_riccati_const
    {G C A₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hΛ : C - A₀ * G * A₀ = 0) :
    IsRealRiccatiSol G C (fun _ ↦ A₀) (fun _ ↦ 0) ∧
      IsComplexRiccatiSol G C (fun _ ↦ A₀) (fun _ ↦ 0) := by
  have hreal : IsRealRiccatiSol G C (fun _ ↦ A₀) (fun _ ↦ 0) := by
    rw [isRealRiccatiSol_iff]
    intro t i j
    refine ⟨?_, ?_⟩
    · simpa using hasDerivAt_const t (A₀ i j)
    · have hentry :
          ((0 : Matrix (Fin 2) (Fin 2) ℝ) * G * (0 : Matrix (Fin 2) (Fin 2) ℝ) -
            A₀ * G * A₀ + C) i j = 0 := by
        have hmat :
            (0 : Matrix (Fin 2) (Fin 2) ℝ) * G * (0 : Matrix (Fin 2) (Fin 2) ℝ) -
              A₀ * G * A₀ + C = 0 := by
          calc (0 : Matrix (Fin 2) (Fin 2) ℝ) * G * (0 : Matrix (Fin 2) (Fin 2) ℝ) -
                  A₀ * G * A₀ + C
              = C - A₀ * G * A₀ := by simp [sub_eq_add_neg, add_comm]
            _ = 0 := hΛ
        rw [hmat, Matrix.zero_apply]
      rw [hentry]
      exact hasDerivAt_const t (0 : ℝ)
  exact ⟨hreal, complexRiccati_iff_realRiccati.mpr hreal⟩

/-- **Constant internal deviation in the chirp-free rigid-transport regime
(`PUBohmian.tex:387`).** When `B(t) = 0`, the internal flow matrix `-G B(t)` vanishes identically,
so every Bohmian trajectory maintains constant offset `u(t) = q_B(t) - q_c(t) = u(0)` from the
Gaussian packet centre. -/
theorem rigidTransport_deviation_const
    {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ}
    (hqB : IsBohmianTrajectory G (gaussianPhase (fun _ ↦ 0) qc pc θ) qB)
    (hqc : IsGaussianCentreSol G C qc pc) :
    (∀ t, internalDeviation qB qc t = internalDeviation qB qc 0) ∧
      (∀ t, qB t = qc t + (qB 0 - qc 0)) := by
  have hderiv := internalDeviation_hasDerivAt
    (fun _ ↦ Matrix.isSymm_zero) hqB (fun t ↦ (isGaussianCentreSol_iff.mp hqc t).1)
  have hzero : ∀ t, HasDerivAt (internalDeviation qB qc) 0 t := by
    intro t
    simpa [internalFlowMatrix_apply] using hderiv t
  have hconst : ∀ t, internalDeviation qB qc t = internalDeviation qB qc 0 :=
    fun t ↦ is_const_of_deriv_eq_zero (fun τ ↦ (hzero τ).differentiableAt)
      (fun τ ↦ (hzero τ).deriv) t 0
  refine ⟨hconst, fun t ↦ ?_⟩
  have ht := hconst t
  simp only [internalDeviation_apply] at ht
  exact sub_eq_iff_eq_add'.mp ht

/-- **Parametric rigid-transport family from a positive-definite Gaussian width matrix
(`PUBohmian.tex:383-398`).** Given `A₀ = [[a, c], [c, b]]` with `|c| < a`,
`0 < a b - c²`, and `a ≠ b`, matching the ghost potential parameters `ν = √((a² - c²)/2)`,
`Ω = (c² - b²)/2`, `g = c(a - b)` gives exact curvature cancellation `Λ(t) = 0`, places the
centre in the purely oscillatory spectral regime, and ensures global boundedness of the centre
`q_c`, internal deviation `u`, Bohmian trajectory `q_B`, and quantum-classical separation `Δ`. -/
theorem rigidTransport_from_matrix
    {a b c : ℝ} (ha : |c| < a)
    (hdet : 0 < a * b - c ^ 2) (hne : a ≠ b) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, b]]
    let ν : ℝ := √((a ^ 2 - c ^ 2) / 2)
    let Ω : ℝ := (c ^ 2 - b ^ 2) / 2
    let g : ℝ := c * (a - b)
    A₀.PosDef ∧
      (∀ t, curvatureMismatch (ghostCurvatureMatrix ν Ω g)
        ghostKineticMatrix (fun _ ↦ A₀) t = 0) ∧
      (0 < centreCharDiscriminant ν Ω g ∧
        0 < ν ^ 2 - Ω ∧ 0 < g ^ 2 - 4 * ν ^ 2 * Ω) ∧
      (∀ {qc pc qB qcl pcl : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ},
        IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc →
        IsBohmianTrajectory ghostKineticMatrix
          (gaussianPhase (fun _ ↦ 0) qc pc θ) qB →
        IsClassicalHamiltonianTraj (ghostHamiltonian ν Ω g) qcl pcl →
        BddAbove (Set.range fun t ↦ ‖qc t‖) ∧
          BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖) ∧
          BddAbove (Set.range fun t ↦ ‖qB t‖) ∧
          BddAbove (Set.range fun t ↦ ‖quantumClassicalSep qB qcl t‖)) := by
  intro A₀ ν Ω g
  have ha_pos : 0 < a := lt_of_le_of_lt (abs_nonneg c) ha
  have hcsq : c ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos ha_pos])
  have hνsq : ν ^ 2 = (a ^ 2 - c ^ 2) / 2 := Real.sq_sqrt (by linarith)
  have hpd : A₀.PosDef := posDef_twoByTwo_of_pos_det ha_pos hdet
  have hΛ : ∀ t, curvatureMismatch (ghostCurvatureMatrix ν Ω g)
      ghostKineticMatrix (fun _ ↦ A₀) t = 0 := fun t ↦ by
    rw [curvatureMismatch_apply]
    exact rigidTransport_curvature_eq ha
  have htr : 0 < ν ^ 2 - Ω := by
    have hid : ν ^ 2 - Ω = ((a - b) ^ 2 + 2 * (a * b - c ^ 2)) / 2 := by
      rw [hνsq]; dsimp [Ω]; ring
    rw [hid]
    have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    linarith
  have hdetC : 0 < g ^ 2 - 4 * ν ^ 2 * Ω := by
    have hid : g ^ 2 - 4 * ν ^ 2 * Ω = (a * b - c ^ 2) ^ 2 := by
      rw [hνsq]; dsimp [Ω, g]; ring
    rw [hid]
    exact sq_pos_of_pos hdet
  have hΔ : 0 < centreCharDiscriminant ν Ω g := by
    rw [centreCharDiscriminant_apply]
    have hid : (ν ^ 2 + Ω) ^ 2 - g ^ 2 =
        (a - b) ^ 2 * ((a - b) ^ 2 / 4 + (a * b - c ^ 2)) := by
      rw [hνsq]; dsimp [Ω, g]; ring
    rw [hid]
    have h1 : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have h2 : 0 ≤ (a - b) ^ 2 / 4 := by positivity
    exact mul_pos h1 (by linarith)
  refine ⟨hpd, hΛ, ⟨hΔ, htr, hdetC⟩, ?_⟩
  intro qc pc qB qcl pcl θ hqc hqB hqcl
  obtain ⟨Mc, hMc⟩ := oscillatory_centre_sol_bounded hΔ htr hdetC hqc
  have hbdd_qc : BddAbove (Set.range fun t ↦ ‖qc t‖) :=
    ⟨Mc, by rintro _ ⟨t, rfl⟩; exact (hMc t).1⟩
  obtain ⟨hu_const, _⟩ := rigidTransport_deviation_const hqB hqc
  have hbdd_u : BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖) :=
    ⟨‖internalDeviation qB qc 0‖, by rintro _ ⟨t, rfl⟩; dsimp only; rw [hu_const t]⟩
  have hbdd_qB : BddAbove (Set.range fun t ↦ ‖qB t‖) :=
    bohmianTraj_bounded_of_centre_and_deviation hbdd_qc hbdd_u
  have ⟨MB, hMB⟩ := hbdd_qB
  have hqcl_centre : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qcl pcl :=
    isGaussianCentreSol_iff_ghostHamiltonian.mpr hqcl
  obtain ⟨Mcl, hMcl⟩ := oscillatory_centre_sol_bounded hΔ htr hdetC hqcl_centre
  have hbdd_sep : BddAbove (Set.range fun t ↦ ‖quantumClassicalSep qB qcl t‖) := by
    refine ⟨MB + Mcl, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [quantumClassicalSep_apply]
    calc ‖qB t - qcl t‖ ≤ ‖qB t‖ + ‖qcl t‖ := norm_sub_le _ _
      _ ≤ MB + Mcl := add_le_add (hMB ⟨t, rfl⟩) (hMcl t).1
  exact ⟨hbdd_qc, hbdd_u, hbdd_qB, hbdd_sep⟩

/-- **Figure 1 exact rigid-transport witness (`PUBohmian.tex:388-398`, Figure 1 & Table 1).**
For `A₀ = [[25/72, 1/5], [1/5, 1/2]]` (`σ_x = 6/5`, `σ_y = 1`, `A₁₂ = 0.2`) and exact matching
parameters `ν = √(((25/72)² - (1/5)²)/2)`, `Ω = -21/200 = -0.105`, `g = -11/360`, constructs an
explicit `L^2`-normalisable Gaussian solution of the ghost Schrödinger, continuity, and quantum
Hamilton-Jacobi equations with a non-constant oscillating centre and a globally bounded Bohmian
trajectory with nonzero constant internal deviation `u(t) = u₀`. -/
theorem rigidTransport_fig1_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![25 / 72, 1 / 5], ![1 / 5, 1 / 2]]
    let ν : ℝ := √(((25 / 72 : ℝ) ^ 2 - (1 / 5 : ℝ) ^ 2) / 2)
    let Ω : ℝ := -(21 / 200 : ℝ)
    let g : ℝ := -(11 / 360 : ℝ)
    ∃ (qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2))
      (u₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ),
      A₀.PosDef ∧
      qc 0 ≠ 0 ∧ (∃ t, qc t ≠ qc 0) ∧ u₀ ≠ 0 ∧
      (∀ t, MeasureTheory.MemLp
        (fun q ↦ gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀) (fun _ ↦ 0) qc pc θ 1 q t)
        2 MeasureTheory.volume) ∧
      IsSchrodingerSol ghostKineticMatrix (ghostPotential ν Ω g) 1
        (gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀) (fun _ ↦ 0) qc pc θ 1) ∧
      SatisfiesContinuityEq ghostKineticMatrix
        (gaussianAmplitude (fun _ ↦ 1) qc (fun _ ↦ A₀) 1)
        (gaussianPhase (fun _ ↦ 0) qc pc θ) ∧
      SatisfiesQHJ ghostKineticMatrix (ghostPotential ν Ω g) 1
        (gaussianAmplitude (fun _ ↦ 1) qc (fun _ ↦ A₀) 1)
        (gaussianPhase (fun _ ↦ 0) qc pc θ) ∧
      IsBohmianTrajectory ghostKineticMatrix (gaussianPhase (fun _ ↦ 0) qc pc θ) qB ∧
      qB 0 ≠ qc 0 ∧
      (∀ t, internalDeviation qB qc t = u₀) ∧
      BddAbove (Set.range fun t ↦ ‖qB t‖) := by
  intro A₀ ν Ω g
  have ha : |(1 / 5 : ℝ)| < 25 / 72 := by norm_num
  have hdet : (0 : ℝ) < (25 / 72 : ℝ) * (1 / 2) - (1 / 5) ^ 2 := by norm_num
  have hne : (25 / 72 : ℝ) ≠ 1 / 2 := by norm_num
  have hΩ_eq : Ω = ((1 / 5 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) / 2 := by dsimp [Ω]; norm_num
  have hg_eq : g = (1 / 5 : ℝ) * (25 / 72 - 1 / 2) := by dsimp [g]; norm_num
  have hrig := rigidTransport_from_matrix ha hdet hne
  rw [← hΩ_eq, ← hg_eq] at hrig
  obtain ⟨hpd, hΛ, ⟨hΔ, htr, hdetC⟩, hbdd_all⟩ := hrig
  let Δ := centreCharDiscriminant ν Ω g
  let s := √Δ
  have hs : 0 < s := Real.sqrt_pos.mpr hΔ
  have hssq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hν2 : 0 ≤ ν ^ 2 := sq_nonneg ν
  let μ₁ := (ν ^ 2 - Ω) + s
  let μ₂ := (ν ^ 2 - Ω) - s
  have hμ₁ : 0 < μ₁ := by dsimp [μ₁, Ω]; linarith
  have hprod : μ₁ * μ₂ = g ^ 2 - 4 * ν ^ 2 * Ω := by
    dsimp [μ₁, μ₂]; nlinarith [hssq, centreCharDiscriminant_apply ν Ω g]
  have hμ₂ : 0 < μ₂ := (mul_pos_iff_of_pos_left hμ₁).mp (hprod.symm ▸ hdetC)
  have hpoly₁ : μ₁ ^ 2 - 2 * (ν ^ 2 - Ω) * μ₁ + (g ^ 2 - 4 * ν ^ 2 * Ω) = 0 := by
    dsimp [μ₁]; nlinarith [hssq, centreCharDiscriminant_apply ν Ω g]
  let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g, μ₁ - 2 * ν ^ 2]
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h00 : v₁ 0 = 0 := by simp [h0]
    simp [v₁, g] at h00
  have hv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ)
      (ghostKineticMatrix * ghostCurvatureMatrix ν Ω g) v₁ = μ₁ • v₁ := by
    ext i
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two,
      PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [v₁]; ring
    · simp [v₁]; linarith [hpoly₁]
  let ω₁ := √μ₁
  have hω₁ : 0 < ω₁ := Real.sqrt_pos.mpr hμ₁
  let qc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos (ω₁ * t) • v₁
  let pc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (-(ω₁ * Real.sin (ω₁ * t))) • Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix v₁
  have hcentre : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc :=
    cosine_mode_centreSol ghostKineticMatrix_sq hμ₁ hv₁
  have hqc0 : qc 0 ≠ 0 := by simpa [qc] using hv₁_ne
  have hqc_nonconst : ∃ t, qc t ≠ qc 0 := by
    refine ⟨Real.pi / ω₁, fun h ↦ ?_⟩
    have hpi : ω₁ * (Real.pi / ω₁) = Real.pi := mul_div_cancel₀ Real.pi hω₁.ne'
    have heq : (-1 : ℝ) • v₁ = (1 : ℝ) • v₁ := by
      simpa [qc, hpi] using h
    have h2v : (2 : ℝ) • v₁ = 0 := by
      calc (2 : ℝ) • v₁ = (1 : ℝ) • v₁ - (-1 : ℝ) • v₁ := by module
        _ = 0 := sub_eq_zero.mpr heq.symm
    exact hv₁_ne ((smul_eq_zero.mp h2v).resolve_left (by norm_num))
  let θ : ℝ → ℝ := fun s ↦ intervalIntegral
    (fun τ ↦ (1 / 2 : ℝ) * ⟪pc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc τ)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostCurvatureMatrix ν Ω g) (qc τ)⟫_ℝ -
      ((1 : ℝ) / 2) * (ghostKineticMatrix * A₀).trace)
    (0 : ℝ) s MeasureTheory.volume
  have hθ : ∀ t, HasDerivAt θ
      ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc t)⟫_ℝ -
       (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
         (ghostCurvatureMatrix ν Ω g) (qc t)⟫_ℝ -
       ((1 : ℝ) / 2) * (ghostKineticMatrix * A₀).trace) t :=
    phase_integral_hasDerivAt (by dsimp [qc]; fun_prop) (by dsimp [pc]; fun_prop) continuous_const
  have hricc := (rigidTransport_riccati_const (G := ghostKineticMatrix)
    (by have h0 := hΛ 0; rwa [curvatureMismatch_apply] at h0)).1
  have hschrod : IsSchrodingerSol ghostKineticMatrix (ghostPotential ν Ω g) 1
      (gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀) (fun _ ↦ 0) qc pc θ 1) :=
    gaussianWavepacket_schrodinger_of_odes ghostKineticMatrix_isSymm zero_lt_one
      (fun _ ↦ twoByTwo_isSymm) (fun _ ↦ Matrix.isSymm_zero) (fun _ ↦ zero_lt_one)
      hcentre hricc (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ)) hθ
  have hpol : gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀) (fun _ ↦ 0) qc pc θ 1 =
      polarWavefunction (gaussianAmplitude (fun _ ↦ 1) qc (fun _ ↦ A₀) 1)
        (gaussianPhase (fun _ ↦ 0) qc pc θ) 1 :=
    funext fun q ↦ funext fun t ↦
      gaussianWavepacket_eq_polarWavefunction (fun _ ↦ 1) (fun _ ↦ A₀) (fun _ ↦ 0) qc pc θ 1 q t
  have hmad := (polarWavefunction_schrodinger_iff_continuity_qhj ghostKineticMatrix_isSymm
    one_ne_zero (fun q t ↦ gaussianAmplitude_pos (fun _ ↦ zero_lt_one) qc (fun _ ↦ A₀) 1 q t)
    (fun q t ↦ gaussianAmplitude_time_diff (differentiable_const (1 : ℝ))
      (fun τ ↦ (isGaussianCentreSol_iff.mp hcentre τ).1.differentiableAt)
      (differentiable_const A₀) q t)
    (fun q t ↦ gaussianPhase_time_diff
      (differentiable_const (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun τ ↦ (isGaussianCentreSol_iff.mp hcentre τ).1.differentiableAt)
      (fun τ ↦ (isGaussianCentreSol_iff.mp hcentre τ).2.differentiableAt)
      (fun τ ↦ (hθ τ).differentiableAt) q t)
    (fun t ↦ gaussianAmplitude_space_contDiff (fun _ ↦ 1) qc (fun _ ↦ A₀) 1 t)
    (fun t ↦ contDiff_gaussianPhase (fun _ ↦ 0) qc pc θ t)).mp (hpol ▸ hschrod)
  let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h00 : u₀ 0 = 0 := by simp [h0]
    simp [u₀] at h00
  let qB : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ qc t + u₀
  have hqB : IsBohmianTrajectory ghostKineticMatrix (gaussianPhase (fun _ ↦ 0) qc pc θ) qB :=
    const_width_bohmian_shift (fun t ↦ (isGaussianCentreSol_iff.mp hcentre t).1) u₀
  have hqB0 : qB 0 ≠ qc 0 := by
    intro h
    have : u₀ = 0 := by simpa [qB] using h
    exact hu₀_ne this
  have hu_eq : ∀ t, internalDeviation qB qc t = u₀ := fun t ↦ by
    simp [internalDeviation_apply, qB]
  obtain ⟨_, _, hbdd_qB, _⟩ := hbdd_all hcentre hqB
    (isGaussianCentreSol_iff_ghostHamiltonian.mp hcentre)
  exact ⟨qc, pc, qB, u₀, θ, hpd, hqc0, hqc_nonconst, hu₀_ne,
    fun t ↦ (gaussianWavepacket_memLp_two_iff_posDef zero_lt_one one_ne_zero
      twoByTwo_isSymm).mpr hpd,
    hschrod, hmad.1, hmad.2, hqB, hqB0, hu_eq, hbdd_qB⟩

end RigidTransportRegime

section QuasiSemiclassicalRegime

private noncomputable def breathingD1 (t : ℝ) : ℝ :=
  5 / 4 + (3 / 4) * Real.cos (2 * t)

private noncomputable def breathingD2 (t : ℝ) : ℝ :=
  5 / 4 + (3 / 4) * Real.cos (4 * t)

private lemma breathingD1_bounds (t : ℝ) : 1 / 2 ≤ breathingD1 t ∧ breathingD1 t ≤ 2 := by
  have hc := Real.cos_le_one (2 * t)
  have hnc := Real.neg_one_le_cos (2 * t)
  dsimp [breathingD1]; constructor <;> linarith

private lemma breathingD2_bounds (t : ℝ) : 1 / 2 ≤ breathingD2 t ∧ breathingD2 t ≤ 2 := by
  have hc := Real.cos_le_one (4 * t)
  have hnc := Real.neg_one_le_cos (4 * t)
  dsimp [breathingD2]; constructor <;> linarith

private lemma breathingD1_hasDerivAt (t : ℝ) :
    HasDerivAt breathingD1 (-(3 / 2) * Real.sin (2 * t)) t := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hcos := ((Real.hasDerivAt_cos (2 * t)).comp t hmul).const_mul (3 / 4 : ℝ)
  refine ((hasDerivAt_const t (5 / 4 : ℝ)).add hcos).congr_deriv ?_
  ring

private lemma breathingD2_hasDerivAt (t : ℝ) :
    HasDerivAt breathingD2 (-3 * Real.sin (4 * t)) t := by
  have hmul : HasDerivAt (fun τ : ℝ ↦ 4 * τ) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hcos := ((Real.hasDerivAt_cos (4 * t)).comp t hmul).const_mul (3 / 4 : ℝ)
  refine ((hasDerivAt_const t (5 / 4 : ℝ)).add hcos).congr_deriv ?_
  ring

private noncomputable def breathingA (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / breathingD1 t, 0], ![0, 2 / breathingD2 t]]

private noncomputable def breathingB (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 4) * Real.sin (2 * t) / breathingD1 t, 0],
    ![0, -(3 / 2) * Real.sin (4 * t) / breathingD2 t]]

private lemma breathing_riccati_entries (t : ℝ) :
    HasDerivAt (fun τ ↦ 1 / breathingD1 τ)
      (2 * (1 / breathingD1 t) * ((3 / 4) * Real.sin (2 * t) / breathingD1 t)) t ∧
    HasDerivAt (fun τ ↦ 2 / breathingD2 τ)
      (-2 * (2 / breathingD2 t) * (-(3 / 2) * Real.sin (4 * t) / breathingD2 t)) t ∧
    HasDerivAt (fun τ ↦ (3 / 4) * Real.sin (2 * τ) / breathingD1 τ)
      (((3 / 4) * Real.sin (2 * t) / breathingD1 t) ^ 2 - (1 / breathingD1 t) ^ 2 + 1) t ∧
    HasDerivAt (fun τ ↦ -(3 / 2) * Real.sin (4 * τ) / breathingD2 τ)
      (-((-(3 / 2) * Real.sin (4 * t) / breathingD2 t) ^ 2) + (2 / breathingD2 t) ^ 2 - 4) t := by
  have hD1_pos : 0 < breathingD1 t := by linarith [(breathingD1_bounds t).1]
  have hD2_pos : 0 < breathingD2 t := by linarith [(breathingD2_bounds t).1]
  have hD1 := breathingD1_hasDerivAt t
  have hD2 := breathingD2_hasDerivAt t
  have hmul2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hmul4 : HasDerivAt (fun τ : ℝ ↦ 4 * τ) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hnum1 : HasDerivAt (fun τ ↦ (3 / 4) * Real.sin (2 * τ)) ((3 / 2) * Real.cos (2 * t)) t := by
    refine (((Real.hasDerivAt_sin (2 * t)).comp t hmul2).const_mul (3 / 4 : ℝ)).congr_deriv ?_
    ring
  have hnum2 : HasDerivAt (fun τ ↦ -(3 / 2) * Real.sin (4 * τ)) (-6 * Real.cos (4 * t)) t := by
    refine (((Real.hasDerivAt_sin (4 * t)).comp t hmul4).const_mul (-(3 / 2 : ℝ))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_const t (1 : ℝ)).div hD1 hD1_pos.ne').congr_deriv ?_
    field_simp [hD1_pos.ne']; ring
  · refine ((hasDerivAt_const t (2 : ℝ)).div hD2 hD2_pos.ne').congr_deriv ?_
    field_simp [hD2_pos.ne']; ring
  · refine (hnum1.div hD1 hD1_pos.ne').congr_deriv ?_
    have hsin : Real.sin (2 * t) ^ 2 = 1 - Real.cos (2 * t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * t)]
    field_simp [hD1_pos.ne']
    dsimp [breathingD1]
    rw [hsin]
    ring
  · refine (hnum2.div hD2 hD2_pos.ne').congr_deriv ?_
    have hsin : Real.sin (4 * t) ^ 2 = 1 - Real.cos (4 * t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (4 * t)]
    field_simp [hD2_pos.ne']
    dsimp [breathingD2]
    rw [hsin]
    ring

private lemma breathing_isRealRiccatiSol :
    IsRealRiccatiSol ghostKineticMatrix (ghostCurvatureMatrix (1 / √2) (-2) 0)
      breathingA breathingB := by
  have hνsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [isRealRiccatiSol_iff]
  intro t i j
  obtain ⟨ha1, ha2, hb1, hb2⟩ := breathing_riccati_entries t
  refine ⟨?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · refine ha1.congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply]
      ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply]
    · refine ha2.congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply]
      ring
  · fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · refine hb1.congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply, ghostCurvatureMatrix_apply]
      ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply, ghostCurvatureMatrix_apply]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply, ghostCurvatureMatrix_apply]
    · refine hb2.congr_deriv ?_
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_two]
      simp [breathingA, breathingB, ghostKineticMatrix_apply, ghostCurvatureMatrix_apply]
      ring

/-- **Exact breathing Gaussian witness in the quasi-semiclassical regime
(`PUBohmian.tex:401-423`, Figure 2 & Table 1).** For the decoupled ghost oscillator
`(ν, Ω, g) = (1/√2, -2, 0)` with natural frequencies `ω₁ = 1`, `ω₂ = 2`, constructs an exact
periodic breathing Gaussian wavepacket `(N, A, B, q_c, p_c, θ)` that is `L^2`-normalisable for all
`t`, solves the ghost Schrödinger equation, exhibits nonzero curvature mismatch `Λ(t) ≠ 0` whose
determinant `det Λ(t)` oscillates between negative (`det Λ(0) = -9/4 < 0`) and positive
(`det Λ(π/2) = 9 > 0`) values, and supports globally bounded oscillating centre and Bohmian
trajectories. -/
theorem quasiSemiclassical_breathing_gaussian_exists :
    let ν : ℝ := 1 / √2
    let Ω : ℝ := -2
    ∃ (N θ : ℝ → ℝ) (A B : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ t, 0 < N t) ∧
      (∀ t, (A t).PosDef) ∧
      (∀ t, MeasureTheory.MemLp
        (fun q ↦ gaussianWavepacket N A B qc pc θ 1 q t) 2 MeasureTheory.volume) ∧
      IsRealRiccatiSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω 0) A B ∧
      IsSchrodingerSol ghostKineticMatrix (ghostPotential ν Ω 0) 1
        (gaussianWavepacket N A B qc pc θ 1) ∧
      curvatureMismatch (ghostCurvatureMatrix ν Ω 0) ghostKineticMatrix A 0 ≠ 0 ∧
      (∃ t₁ t₂ : ℝ,
        0 < (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
          ghostKineticMatrix A t₁).det ∧
        (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
          ghostKineticMatrix A t₂).det < 0) ∧
      qc 0 ≠ 0 ∧ (∃ t, qc t ≠ qc 0) ∧
      IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω 0) qc pc ∧
      IsBohmianTrajectory ghostKineticMatrix (gaussianPhase B qc pc θ) qB ∧
      qB 0 ≠ qc 0 ∧
      BddAbove (Set.range fun t ↦ ‖qc t‖) ∧
      BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖) ∧
      BddAbove (Set.range fun t ↦ ‖qB t‖) := by
  intro ν Ω
  have hνsq : ν ^ 2 = 1 / 2 := by
    dsimp [ν]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let N : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 4 : ℝ) * Real.log (breathingD1 t * breathingD2 t))
  have hN_pos : ∀ t, 0 < N t := fun t ↦ Real.exp_pos _
  have hN_deriv : ∀ t, HasDerivAt N
      ((1 / 2 : ℝ) * (ghostKineticMatrix * breathingB t).trace * N t) t := by
    intro t
    have hD1_pos : 0 < breathingD1 t := by linarith [(breathingD1_bounds t).1]
    have hD2_pos : 0 < breathingD2 t := by linarith [(breathingD2_bounds t).1]
    have hprod_pos : 0 < breathingD1 t * breathingD2 t := mul_pos hD1_pos hD2_pos
    have hprod_d := (breathingD1_hasDerivAt t).mul (breathingD2_hasDerivAt t)
    have hlog_d := hprod_d.log hprod_pos.ne'
    have hexp_d := (hlog_d.const_mul (-(1 / 4 : ℝ))).exp
    refine hexp_d.congr_deriv ?_
    have htr : (ghostKineticMatrix * breathingB t).trace =
        (3 / 4) * Real.sin (2 * t) / breathingD1 t -
        (-(3 / 2) * Real.sin (4 * t) / breathingD2 t) := by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, ghostKineticMatrix_apply,
        breathingB]
      ring
    rw [htr]
    dsimp [N]
    field_simp [hD1_pos.ne', hD2_pos.ne']
    ring
  have hA_pd : ∀ t, (breathingA t).PosDef := fun t ↦ by
    have hD1_pos : 0 < breathingD1 t := by linarith [(breathingD1_bounds t).1]
    have hD2_pos : 0 < breathingD2 t := by linarith [(breathingD2_bounds t).1]
    exact posDef_twoByTwo_of_pos_det (div_pos zero_lt_one hD1_pos)
      (by have : 0 < (1 / breathingD1 t) * (2 / breathingD2 t) :=
            mul_pos (div_pos zero_lt_one hD1_pos) (div_pos zero_lt_two hD2_pos)
          linarith)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let qc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • e₀
  let pc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-Real.sin t) • e₀
  have hcentre : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω 0) qc pc := by
    rw [isGaussianCentreSol_iff]
    intro t
    refine ⟨?_, ?_⟩
    · refine ((Real.hasDerivAt_cos t).smul_const e₀).congr_deriv ?_
      ext i
      fin_cases i <;> simp [e₀, pc, Matrix.mulVec, ghostKineticMatrix_apply]
    · refine ((Real.hasDerivAt_sin t).neg.smul_const e₀).congr_deriv ?_
      ext i
      fin_cases i
      · simp [e₀, qc, Matrix.mulVec, ghostCurvatureMatrix_apply, hνsq]
      · simp [e₀, qc, Matrix.mulVec, ghostCurvatureMatrix_apply]
  let θ : ℝ → ℝ := fun s ↦ intervalIntegral
    (fun τ ↦ (1 / 2 : ℝ) * ⟪pc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc τ)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostCurvatureMatrix ν Ω 0) (qc τ)⟫_ℝ -
      ((1 : ℝ) / 2) * (ghostKineticMatrix * breathingA τ).trace)
    (0 : ℝ) s MeasureTheory.volume
  have hθ : ∀ t, HasDerivAt θ
      ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc t)⟫_ℝ -
       (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
         (ghostCurvatureMatrix ν Ω 0) (qc t)⟫_ℝ -
       ((1 : ℝ) / 2) * (ghostKineticMatrix * breathingA t).trace) t := by
    have hA_cont : Continuous breathingA := by
      refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
      have hD1_ne : ∀ τ, breathingD1 τ ≠ 0 := fun τ ↦ by linarith [(breathingD1_bounds τ).1]
      have hD2_ne : ∀ τ, breathingD2 τ ≠ 0 := fun τ ↦ by linarith [(breathingD2_bounds τ).1]
      have hD1_c : Continuous breathingD1 := by unfold breathingD1; fun_prop
      have hD2_c : Continuous breathingD2 := by unfold breathingD2; fun_prop
      fin_cases i <;> fin_cases j
      · change Continuous fun τ ↦ (1 : ℝ) / breathingD1 τ
        exact continuous_const.div hD1_c hD1_ne
      · change Continuous fun _ : ℝ ↦ (0 : ℝ)
        exact continuous_const
      · change Continuous fun _ : ℝ ↦ (0 : ℝ)
        exact continuous_const
      · change Continuous fun τ ↦ (2 : ℝ) / breathingD2 τ
        exact continuous_const.div hD2_c hD2_ne
    exact phase_integral_hasDerivAt (by dsimp [qc]; fun_prop) (by dsimp [pc]; fun_prop) hA_cont
  have hricc : IsRealRiccatiSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω 0)
      breathingA breathingB := breathing_isRealRiccatiSol
  have hAsym_t : ∀ t, (breathingA t).IsSymm := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [breathingA]
  have hBsym_t : ∀ t, (breathingB t).IsSymm := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [breathingB]
  have hschrod := gaussianWavepacket_schrodinger_of_odes ghostKineticMatrix_isSymm zero_lt_one
    hAsym_t hBsym_t hN_pos hcentre hricc hN_deriv hθ
  have hΛ0 : (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA 0) 0 0 = 3 / 4 ∧
      (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA 0) 1 1 = -3 ∧
      (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA 0) 0 1 = 0 ∧
      (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA 0) 1 0 = 0 := by
    have hD10 : breathingD1 0 = 2 := by simp [breathingD1]; norm_num
    have hD20 : breathingD2 0 = 2 := by simp [breathingD2]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [curvatureMismatch_apply, ghostCurvatureMatrix_def, ghostKineticMatrix_def,
        breathingA, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, hνsq, Ω, hD10, hD20] <;>
      norm_num
  have hΛ_ne : curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA 0 ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [Matrix.zero_apply, hΛ0.1] at h00
    norm_num at h00
  have hdet_neg : (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA 0).det < 0 := by
    rw [Matrix.det_fin_two, hΛ0.1, hΛ0.2.1, hΛ0.2.2.1, hΛ0.2.2.2]
    norm_num
  have hdet_pos : 0 < (curvatureMismatch (ghostCurvatureMatrix ν Ω 0)
      ghostKineticMatrix breathingA (Real.pi / 2)).det := by
    have hD1p : breathingD1 (Real.pi / 2) = 1 / 2 := by
      have : 2 * (Real.pi / 2) = Real.pi := by ring
      simp [breathingD1, this]; norm_num
    have hD2p : breathingD2 (Real.pi / 2) = 2 := by
      have : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
      simp [breathingD2, this]; norm_num
    rw [Matrix.det_fin_two]
    simp only [curvatureMismatch_apply, ghostCurvatureMatrix_def, ghostKineticMatrix_def,
      breathingA, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, hνsq, Ω, hD1p, hD2p]
    norm_num
  let u : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ √(breathingD1 t) • e₀ + √(breathingD2 t) • e₁
  let qB : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ qc t + u t
  have hu_deriv : ∀ t, HasDerivAt u
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostKineticMatrix * breathingB t) (u t))) t := by
    intro t
    have hD1_pos : 0 < breathingD1 t := by linarith [(breathingD1_bounds t).1]
    have hD2_pos : 0 < breathingD2 t := by linarith [(breathingD2_bounds t).1]
    have hs1 : √(breathingD1 t) ≠ 0 := (Real.sqrt_pos.mpr hD1_pos).ne'
    have hs2 : √(breathingD2 t) ≠ 0 := (Real.sqrt_pos.mpr hD2_pos).ne'
    have hsq1 : (√(breathingD1 t)) ^ 2 = breathingD1 t := Real.sq_sqrt hD1_pos.le
    have hsq2 : (√(breathingD2 t)) ^ 2 = breathingD2 t := Real.sq_sqrt hD2_pos.le
    refine ((((breathingD1_hasDerivAt t).sqrt hD1_pos.ne').smul_const e₀).add
      (((breathingD2_hasDerivAt t).sqrt hD2_pos.ne').smul_const e₁)).congr_deriv ?_
    ext i
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [u, Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply,
        Fin.sum_univ_two, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp [e₀, e₁, breathingB, ghostKineticMatrix_apply]
      field_simp [hs1]
      rw [hsq1]; ring
    · simp only [u, Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply,
        Fin.sum_univ_two, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp [e₀, e₁, breathingB, ghostKineticMatrix_apply]
      field_simp [hs2]
      rw [hsq2]
  have hqB : IsBohmianTrajectory ghostKineticMatrix (gaussianPhase breathingB qc pc θ) qB := by
    rw [isBohmianTrajectory_iff]
    intro t
    rw [bohmianVelocity_apply, gaussianPhase_gradient (hBsym_t t)]
    refine ((isGaussianCentreSol_iff.mp hcentre t).1.add (hu_deriv t)).congr_deriv ?_
    have hdiff : qB t - qc t = u t := by simp [qB]
    rw [hdiff, map_sub]
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostKineticMatrix * breathingB t) (u t) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (breathingB t) (u t)) := by
      ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hmul]
    abel
  have hbdd_qc : BddAbove (Set.range fun t ↦ ‖qc t‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [qc, norm_smul, Real.norm_eq_abs, e₀, PiLp.norm_single, abs_one, mul_one]
    exact Real.abs_cos_le_one t
  have hbdd_u : BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖) := by
    refine ⟨2 * √2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hD1_le : √(breathingD1 t) ≤ √2 := Real.sqrt_le_sqrt (breathingD1_bounds t).2
    have hD2_le : √(breathingD2 t) ≤ √2 := Real.sqrt_le_sqrt (breathingD2_bounds t).2
    have hD1_nonneg : 0 ≤ √(breathingD1 t) := Real.sqrt_nonneg _
    have hD2_nonneg : 0 ≤ √(breathingD2 t) := Real.sqrt_nonneg _
    simp only [internalDeviation_apply, show qB t - qc t = u t by simp [qB], u]
    calc ‖√(breathingD1 t) • e₀ + √(breathingD2 t) • e₁‖
        ≤ ‖√(breathingD1 t) • e₀‖ + ‖√(breathingD2 t) • e₁‖ := norm_add_le _ _
      _ = √(breathingD1 t) + √(breathingD2 t) := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD1_nonneg, abs_of_nonneg hD2_nonneg,
            e₀, e₁]
      _ ≤ 2 * √2 := by linarith
  have hbdd_qB : BddAbove (Set.range fun t ↦ ‖qB t‖) :=
    bohmianTraj_bounded_of_centre_and_deviation hbdd_qc hbdd_u
  have hqc0 : qc 0 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [qc, e₀] at h00
  have hqc_nc : ∃ t, qc t ≠ qc 0 := ⟨Real.pi, fun h ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [qc, e₀] at h00
    linarith⟩
  have hqB0 : qB 0 ≠ qc 0 := by
    intro h0
    have hu0 : u 0 0 = 0 := by
      have : (qB 0 - qc 0) 0 = 0 := by simp [h0]
      simpa [qB] using this
    have hD10 : breathingD1 0 = 2 := by simp [breathingD1]; norm_num
    simp [u, e₀, e₁, hD10] at hu0
  exact ⟨N, θ, breathingA, breathingB, qc, pc, qB, hN_pos, hA_pd,
    fun t ↦ (gaussianWavepacket_memLp_two_iff_posDef zero_lt_one (hN_pos t).ne'
      (hAsym_t t)).mpr (hA_pd t),
    hricc, hschrod, hΛ_ne, ⟨Real.pi / 2, 0, hdet_pos, hdet_neg⟩,
    hqc0, hqc_nc, hcentre, hqB, hqB0, hbdd_qc, hbdd_u, hbdd_qB⟩

/-- **Figure 2 quasi-semiclassical parameter regime (`PUBohmian.tex:401-423`, Figure 2).**
Keeping Figure 1's positive-definite width matrix `A₀ = [[25/72, 1/5], [1/5, 1/2]]` while
reducing `Ω` by `0.4` (`Ω = -0.505`, `ν = 0.200703`, `g = -0.0305556`) breaks exact curvature
cancellation (`Λ(0) ≠ 0`) while keeping the centre spectrum purely oscillatory so that every
Gaussian centre trajectory `(q_c, p_c)` remains globally bounded. -/
theorem quasiSemiclassical_fig2_bounded_centre :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![25 / 72, 1 / 5], ![1 / 5, 1 / 2]]
    let ν : ℝ := 200703 / 1000000
    let Ω : ℝ := -(505 / 1000)
    let g : ℝ := -(305556 / 10000000)
    A₀.PosDef ∧
      curvatureMismatch (ghostCurvatureMatrix ν Ω g)
        ghostKineticMatrix (fun _ ↦ A₀) 0 ≠ 0 ∧
      (∀ {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)},
        IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc →
        ∃ M : ℝ, ∀ t : ℝ, ‖qc t‖ ≤ M ∧ ‖pc t‖ ≤ M) := by
  intro A₀ ν Ω g
  have hpd : A₀.PosDef := posDef_twoByTwo_of_pos_det (by norm_num) (by norm_num)
  have hΛ : curvatureMismatch (ghostCurvatureMatrix ν Ω g)
      ghostKineticMatrix (fun _ ↦ A₀) 0 ≠ 0 := by
    intro h0
    have h11 := congr_fun (congr_fun h0 1) 1
    simp only [curvatureMismatch_apply, ghostCurvatureMatrix_apply, ghostKineticMatrix_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, A₀,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ν, Ω, g] at h11
    norm_num at h11
  have hΔ : 0 < centreCharDiscriminant ν Ω g := by
    rw [centreCharDiscriminant_apply]; dsimp [ν, Ω, g]; norm_num
  have htr : 0 < ν ^ 2 - Ω := by dsimp [ν, Ω]; norm_num
  have hdet : 0 < g ^ 2 - 4 * ν ^ 2 * Ω := by dsimp [ν, Ω, g]; norm_num
  exact ⟨hpd, hΛ, fun hsol ↦ oscillatory_centre_sol_bounded hΔ htr hdet hsol⟩

end QuasiSemiclassicalRegime

section NonnormalizableSector

/-- **Non-normalisable rigid-transport sector (`PUBohmian.tex:473-491`, Figure 4 & Table 1).**
For the sign-reflected width matrix `A₀' = [[-25/72, 1/5], [1/5, -1/2]]` and matched potential
parameters `ν = √(((25/72)² - (1/5)²)/2)`, `Ω = -21/200`, `g = 11/360`, the matrix `A₀'` is
symmetric and non-positive-definite (`¬ A₀'.PosDef`), so the Gaussian wavepacket fails `L^2(ℝ²)`
normalisability at every time `t`, yet remains `ContDiff ℝ 2`, solves the ghost Schrödinger
equation with `Λ(t) = 0`, and generates a globally bounded Bohmian trajectory. -/
theorem nonnormalizable_rigidTransport_exists :
    let A₀' : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![-(25 / 72 : ℝ), 1 / 5], ![1 / 5, -(1 / 2 : ℝ)]]
    let ν : ℝ := √(((25 / 72 : ℝ) ^ 2 - (1 / 5 : ℝ) ^ 2) / 2)
    let Ω : ℝ := -(21 / 200 : ℝ)
    let g : ℝ := 11 / 360
    A₀'.IsSymm ∧
      ¬ A₀'.PosDef ∧
      (∀ t, curvatureMismatch (ghostCurvatureMatrix ν Ω g)
        ghostKineticMatrix (fun _ ↦ A₀') t = 0) ∧
      ∃ (qc pc qB : ℝ → EuclideanSpace ℝ (Fin 2))
        (u₀ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ),
        qc 0 ≠ 0 ∧ (∃ t, qc t ≠ qc 0) ∧ u₀ ≠ 0 ∧
        (∀ t, ¬ MeasureTheory.MemLp
          (fun q ↦ gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀') (fun _ ↦ 0) qc pc θ 1 q t)
          2 MeasureTheory.volume) ∧
        (∀ t, ContDiff ℝ 2
          (fun q ↦ gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀') (fun _ ↦ 0) qc pc θ 1 q t)) ∧
        IsSchrodingerSol ghostKineticMatrix (ghostPotential ν Ω g) 1
          (gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀') (fun _ ↦ 0) qc pc θ 1) ∧
        IsBohmianTrajectory ghostKineticMatrix (gaussianPhase (fun _ ↦ 0) qc pc θ) qB ∧
        qB 0 ≠ qc 0 ∧
        (∀ t, internalDeviation qB qc t = u₀) ∧
        BddAbove (Set.range fun t ↦ ‖qB t‖) := by
  intro A₀' ν Ω g
  have hsymm : A₀'.IsSymm := twoByTwo_isSymm
  have hnot_pd : ¬ A₀'.PosDef := fun hpd ↦ by
    have h00 := hpd.diag_pos (i := 0)
    simp [A₀'] at h00
    norm_num at h00
  have hνsq : ν ^ 2 = ((25 / 72 : ℝ) ^ 2 - (1 / 5 : ℝ) ^ 2) / 2 :=
    Real.sq_sqrt (by norm_num)
  have hΛ : ∀ t, curvatureMismatch (ghostCurvatureMatrix ν Ω g)
      ghostKineticMatrix (fun _ ↦ A₀') t = 0 := fun t ↦ by
    ext i j
    simp only [curvatureMismatch_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      ghostCurvatureMatrix_apply, ghostKineticMatrix_apply, Matrix.zero_apply, A₀',
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fin_cases i <;> fin_cases j <;> simp only [hνsq, Ω, g] <;> norm_num
  have hΔ : 0 < centreCharDiscriminant ν Ω g := by
    rw [centreCharDiscriminant_apply, hνsq]; dsimp [Ω, g]; norm_num
  have htr : 0 < ν ^ 2 - Ω := by rw [hνsq]; dsimp [Ω]; norm_num
  have hdetC : 0 < g ^ 2 - 4 * ν ^ 2 * Ω := by rw [hνsq]; dsimp [Ω, g]; norm_num
  let Δ := centreCharDiscriminant ν Ω g
  let s := √Δ
  have hs : 0 < s := Real.sqrt_pos.mpr hΔ
  have hssq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  let μ₁ := (ν ^ 2 - Ω) + s
  let μ₂ := (ν ^ 2 - Ω) - s
  have hμ₁ : 0 < μ₁ := by linarith
  have hprod : μ₁ * μ₂ = g ^ 2 - 4 * ν ^ 2 * Ω := by
    dsimp [μ₁, μ₂]; nlinarith [hssq, centreCharDiscriminant_apply ν Ω g]
  have hμ₂ : 0 < μ₂ := (mul_pos_iff_of_pos_left hμ₁).mp (hprod.symm ▸ hdetC)
  have hpoly₁ : μ₁ ^ 2 - 2 * (ν ^ 2 - Ω) * μ₁ + (g ^ 2 - 4 * ν ^ 2 * Ω) = 0 := by
    dsimp [μ₁]; nlinarith [hssq, centreCharDiscriminant_apply ν Ω g]
  let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g, μ₁ - 2 * ν ^ 2]
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h00 : v₁ 0 = 0 := by simp [h0]
    simp [v₁, g] at h00
  have hv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ)
      (ghostKineticMatrix * ghostCurvatureMatrix ν Ω g) v₁ = μ₁ • v₁ := by
    ext i
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two,
      PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [v₁]; ring
    · simp [v₁]; linarith [hpoly₁]
  let ω₁ := √μ₁
  have hω₁ : 0 < ω₁ := Real.sqrt_pos.mpr hμ₁
  let qc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos (ω₁ * t) • v₁
  let pc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (-(ω₁ * Real.sin (ω₁ * t))) • Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix v₁
  have hcentre : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc :=
    cosine_mode_centreSol ghostKineticMatrix_sq hμ₁ hv₁
  have hqc0 : qc 0 ≠ 0 := by simpa [qc] using hv₁_ne
  have hqc_nc : ∃ t, qc t ≠ qc 0 := by
    refine ⟨Real.pi / ω₁, fun h ↦ ?_⟩
    have hpi : ω₁ * (Real.pi / ω₁) = Real.pi := mul_div_cancel₀ Real.pi hω₁.ne'
    have heq : (-1 : ℝ) • v₁ = (1 : ℝ) • v₁ := by simpa [qc, hpi] using h
    have h2v : (2 : ℝ) • v₁ = 0 := by
      calc (2 : ℝ) • v₁ = (1 : ℝ) • v₁ - (-1 : ℝ) • v₁ := by module
        _ = 0 := sub_eq_zero.mpr heq.symm
    exact hv₁_ne ((smul_eq_zero.mp h2v).resolve_left (by norm_num))
  let θ : ℝ → ℝ := fun s ↦ intervalIntegral
    (fun τ ↦ (1 / 2 : ℝ) * ⟪pc τ, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc τ)⟫_ℝ -
      (1 / 2 : ℝ) * ⟪qc τ, Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostCurvatureMatrix ν Ω g) (qc τ)⟫_ℝ -
      ((1 : ℝ) / 2) * (ghostKineticMatrix * A₀').trace)
    (0 : ℝ) s MeasureTheory.volume
  have hθ : ∀ t, HasDerivAt θ
      ((1 / 2 : ℝ) * ⟪pc t, Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (pc t)⟫_ℝ -
       (1 / 2 : ℝ) * ⟪qc t, Matrix.toEuclideanCLM (𝕜 := ℝ)
         (ghostCurvatureMatrix ν Ω g) (qc t)⟫_ℝ -
       ((1 : ℝ) / 2) * (ghostKineticMatrix * A₀').trace) t :=
    phase_integral_hasDerivAt (by dsimp [qc]; fun_prop) (by dsimp [pc]; fun_prop) continuous_const
  have hricc := (rigidTransport_riccati_const (G := ghostKineticMatrix)
    (by simpa [curvatureMismatch_apply] using hΛ 0)).1
  have hschrod : IsSchrodingerSol ghostKineticMatrix (ghostPotential ν Ω g) 1
      (gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀') (fun _ ↦ 0) qc pc θ 1) :=
    gaussianWavepacket_schrodinger_of_odes ghostKineticMatrix_isSymm zero_lt_one
      (fun _ ↦ hsymm) (fun _ ↦ Matrix.isSymm_zero) (fun _ ↦ zero_lt_one)
      hcentre hricc (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ)) hθ
  let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h00 : u₀ 0 = 0 := by simp [h0]
    simp [u₀] at h00
  let qB : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ qc t + u₀
  have hqB : IsBohmianTrajectory ghostKineticMatrix (gaussianPhase (fun _ ↦ 0) qc pc θ) qB :=
    const_width_bohmian_shift (fun t ↦ (isGaussianCentreSol_iff.mp hcentre t).1) u₀
  have hqB0 : qB 0 ≠ qc 0 := fun h ↦ hu₀_ne (by simpa [qB] using h)
  have hu_eq : ∀ t, internalDeviation qB qc t = u₀ := fun t ↦ by
    simp [internalDeviation_apply, qB]
  obtain ⟨Mc, hMc⟩ := oscillatory_centre_sol_bounded hΔ htr hdetC hcentre
  have hbdd_qc : BddAbove (Set.range fun t ↦ ‖qc t‖) :=
    ⟨Mc, by rintro _ ⟨t, rfl⟩; exact (hMc t).1⟩
  have hbdd_u : BddAbove (Set.range fun t ↦ ‖internalDeviation qB qc t‖) :=
    ⟨‖u₀‖, by rintro _ ⟨t, rfl⟩; dsimp only; rw [hu_eq t]⟩
  have hbdd_qB : BddAbove (Set.range fun t ↦ ‖qB t‖) :=
    bohmianTraj_bounded_of_centre_and_deviation hbdd_qc hbdd_u
  refine ⟨hsymm, hnot_pd, hΛ, qc, pc, qB, u₀, θ, hqc0, hqc_nc, hu₀_ne, ?_, ?_,
    hschrod, hqB, hqB0, hu_eq, hbdd_qB⟩
  · intro t
    exact (gaussianWavepacket_not_memLp_two_of_diag_nonpos zero_lt_one one_ne_zero hsymm
      (i := 0) (by simp [A₀']; norm_num)).1
  · intro t
    exact contDiff_gaussianWavepacket (fun _ ↦ 1) (fun _ ↦ A₀') (fun _ ↦ 0) qc pc θ 1 t

end NonnormalizableSector

end Papers.arxiv_2603_15395
