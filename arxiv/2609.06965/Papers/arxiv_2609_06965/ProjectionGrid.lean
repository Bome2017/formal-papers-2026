module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin,
   Xing-Long Lyu, "Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery
   for 3D Quasiperiodic Maxwell's Eigenproblems", arXiv:2609.06965,
   https://arxiv.org/abs/2609.06965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # 6D Projection Formulation and Bloch-Fourier Reciprocal Grid

This module formalizes the 6D periodic embedding of the 3D quasiperiodic Maxwell eigenproblem
from Section 2 of Sun, Li, Lin, and Lyu (`arXiv:2609.06965`):
- the full-column-rank projection matrix `P : Matrix (Fin 6) (Fin 3) ℝ`, physical-to-6D slice
  `r ↦ P *ᵥ r`, torus periodicity, rational independence of frequency generators, and uniform
  symmetric positive definiteness of the lifted permittivity;
- the projected gradient `∇_P = Pᵀ ∇_x`, projected curl `∇_P × ·`, and Bloch-shifted operator
  `∇_{P,k} = ∇_P + i q`, together with chain-rule identities along `x = P r`;
- the reciprocal Fourier index set `𝒥_v` of size `N_F = (2N)^6`, effective wave vectors
  `q_ξ = Pᵀ (k + ξ)`, skew-symmetric Fourier curl symbols `Q_ξ`, and the normalized 6D discrete
  Fourier transform `ℱ_N` with unitarity proofs.

## Main declarations

- `Papers.arxiv_2609_06965.projectedGrad`, `projectedCurl`, `projectedGrad_comp_proj`,
  `projectedCurlCurl_comp_proj`, `projectedGrad_bloch`
- `Papers.arxiv_2609_06965.FourierModeIdx`, `GridPointIdx`, `effectiveWaveVec`, `curlSymbol`
- `Papers.arxiv_2609_06965.dft6D`, `dft6D_conjTranspose_mul_self`, `dft6D_mul_conjTranspose_self`

## Source correspondence

- `main_arxiv.tex` (`\label{sec:Maxwell_problem}`,
  `\eqref{eq:P_definition}`–`\eqref{eq:effective_wave_vector_and_curl_symbol}`,
  `\eqref{eq:pseudospectral_mass_blocks}`).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Finset BigOperators

namespace Papers.arxiv_2609_06965

/-! ### 6D Projection Matrix, Torus Periodicity, and Uniform SPD Permittivity -/

/-- A `6 × 3` projection matrix `P` has full column rank (`rank(P) = 3`). -/
def HasFullColumnRank (P : Matrix (Fin 6) (Fin 3) ℝ) : Prop :=
  P.rank = 3

/-- The physical-to-6D coordinate embedding `x = P r` (`\eqref{eq:projection_relation}`). -/
def projPoint (P : Matrix (Fin 6) (Fin 3) ℝ) (r : Fin 3 → ℝ) : Fin 6 → ℝ :=
  P *ᵥ r

@[simp]
theorem projPoint_apply (P : Matrix (Fin 6) (Fin 3) ℝ) (r : Fin 3 → ℝ) (l : Fin 6) :
    projPoint P r l = ∑ c : Fin 3, P l c * r c :=
  mulVec_apply P r l

/-- Rational independence of the six physical frequency generators `{(2π / T_l) p_l}_{l=1}^6`,
where `p_l` is the `l`-th row of `P`. -/
def AreRationallyIndependentGenerators
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) : Prop :=
  ∀ m : Fin 6 → ℤ,
    (∑ l : Fin 6, ((m l : ℝ) * (2 * Real.pi / T l)) • P l) = 0 → m = 0

/-- Periodicity of the lifted permittivity `ℰ : ℝ^6 → ℝ^{3×3}` on the 6D torus with period
vector `T = (T_1, ..., T_6)` (`\eqref{eq:epsilon_lifting}`). -/
def IsTorusPeriodic
    (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (x : Fin 6 → ℝ) (l : Fin 6), E (Function.update x l (x l + T l)) = E x

/-- Uniform symmetric positive definiteness `ε_min I_3 ⪯ ℰ(x) ⪯ ε_max I_3` on `ℝ^6`
(`\eqref{eq:uniform_permittivity_bounds}`). -/
def IsUniformlySPD
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (εMin εMax : ℝ) : Prop :=
  0 < εMin ∧ ∀ x : Fin 6 → ℝ, (E x).IsHermitian ∧
    ∀ v : Fin 3 → ℝ,
      εMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E x *ᵥ v) ∧ v ⬝ᵥ (E x *ᵥ v) ≤ εMax * (v ⬝ᵥ v)

/-! ### Projected Differential Operators and Bloch Gradient Identity -/

/-- Partial derivative along the `l`-th 6D coordinate of a complex-valued scalar field. -/
noncomputable def partial6 (φ : (Fin 6 → ℝ) → ℂ) (x : Fin 6 → ℝ) (l : Fin 6) : ℂ :=
  fderiv ℝ φ x (Pi.single l 1)

/-- Partial derivative along the `c`-th physical 3D coordinate of a complex-valued scalar field. -/
noncomputable def partial3 (ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) (c : Fin 3) : ℂ :=
  fderiv ℝ ψ r (Pi.single c 1)

/-- The projected gradient `∇_P φ = Pᵀ ∇_x φ` on `ℝ^6`
(`\eqref{eq:projected_gradient_operator}`). -/
noncomputable def projectedGrad
    (P : Matrix (Fin 6) (Fin 3) ℝ) (φ : (Fin 6 → ℝ) → ℂ) (x : Fin 6 → ℝ) : Fin 3 → ℂ :=
  fun c ↦ ∑ l : Fin 6, (P l c : ℂ) * partial6 φ x l

theorem projectedGrad_apply
    (P : Matrix (Fin 6) (Fin 3) ℝ) (φ : (Fin 6 → ℝ) → ℂ) (x : Fin 6 → ℝ) (c : Fin 3) :
    projectedGrad P φ x c = ∑ l : Fin 6, (P l c : ℂ) * partial6 φ x l :=
  rfl

/-- Chain rule along the quasiperiodic cut `x = P r`: `∇_r (φ ∘ P)(r) = (∇_P φ)(P r)`
(`\eqref{eq:projected_gradient_operator}`). -/
theorem projectedGrad_comp_proj
    (P : Matrix (Fin 6) (Fin 3) ℝ) (φ : (Fin 6 → ℝ) → ℂ) (r : Fin 3 → ℝ)
    (hφ : DifferentiableAt ℝ φ (projPoint P r)) (c : Fin 3) :
    partial3 (fun r' ↦ φ (projPoint P r')) r c = projectedGrad P φ (projPoint P r) c := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 6 → ℝ) := (Matrix.mulVecLin P).toContinuousLinearMap
  have hcomp :
      fderiv ℝ (fun r' ↦ φ (L r')) r = (fderiv ℝ φ (L r)).comp L := by
    have h1 := fderiv_fun_comp (g := φ) (f := L) (x := r) hφ L.differentiableAt
    rwa [ContinuousLinearMap.fderiv] at h1
  have hL : L (Pi.single c 1) = ∑ l : Fin 6, P l c • (Pi.single l 1 : Fin 6 → ℝ) := by
    ext l
    simp [L, mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  calc
    partial3 (fun r' ↦ φ (projPoint P r')) r c
        = (fderiv ℝ φ (L r)) (L (Pi.single c 1)) := by
          change fderiv ℝ (fun r' ↦ φ (L r')) r (Pi.single c 1) = _
          rw [hcomp]
          rfl
    _ = ∑ l : Fin 6, (P l c : ℝ) • fderiv ℝ φ (L r) (Pi.single l 1) := by
          rw [hL, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul]
    _ = projectedGrad P φ (projPoint P r) c := by
          simp only [projectedGrad, partial6, Complex.real_smul, projPoint, L,
            LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]

/-- Standard 3D curl `(∇_r × u)(r)` on complex vector fields `u : ℝ^3 → ℂ^3`. -/
noncomputable def curl3 (u : (Fin 3 → ℝ) → Fin 3 → ℂ) (r : Fin 3 → ℝ) : Fin 3 → ℂ
  | 0 => partial3 (fun r' ↦ u r' 2) r 1 - partial3 (fun r' ↦ u r' 1) r 2
  | 1 => partial3 (fun r' ↦ u r' 0) r 2 - partial3 (fun r' ↦ u r' 2) r 0
  | 2 => partial3 (fun r' ↦ u r' 1) r 0 - partial3 (fun r' ↦ u r' 0) r 1

/-- Projected 3D curl `(∇_P × U)(x)` on lifted vector fields `U : ℝ^6 → ℂ^3`
(`\eqref{eq:projected_curl_curl}`). -/
noncomputable def projectedCurl
    (P : Matrix (Fin 6) (Fin 3) ℝ) (U : (Fin 6 → ℝ) → Fin 3 → ℂ) (x : Fin 6 → ℝ) : Fin 3 → ℂ
  | 0 => projectedGrad P (fun x' ↦ U x' 2) x 1 - projectedGrad P (fun x' ↦ U x' 1) x 2
  | 1 => projectedGrad P (fun x' ↦ U x' 0) x 2 - projectedGrad P (fun x' ↦ U x' 2) x 0
  | 2 => projectedGrad P (fun x' ↦ U x' 1) x 0 - projectedGrad P (fun x' ↦ U x' 0) x 1

/-- Along `x = P r`, the physical curl equals the projected curl:
`∇_r × (U ∘ P)(r) = (∇_P × U)(P r)`. -/
theorem projectedCurl_comp_proj
    (P : Matrix (Fin 6) (Fin 3) ℝ) (U : (Fin 6 → ℝ) → Fin 3 → ℂ) (r : Fin 3 → ℝ)
    (hU : ∀ i : Fin 3, DifferentiableAt ℝ (fun x ↦ U x i) (projPoint P r)) :
    curl3 (fun r' ↦ U (projPoint P r')) r = projectedCurl P U (projPoint P r) := by
  ext i
  fin_cases i <;>
    simp [curl3, projectedCurl, projectedGrad_comp_proj P _ r (hU _)]

/-- Along `x = P r`, the double curl satisfies
`∇_r × (∇_r × (U ∘ P))(r) = (∇_P × (∇_P × U))(P r)` (`\eqref{eq:projected_curl_curl}`). -/
theorem projectedCurlCurl_comp_proj
    (P : Matrix (Fin 6) (Fin 3) ℝ) (U : (Fin 6 → ℝ) → Fin 3 → ℂ) (r : Fin 3 → ℝ)
    (hU : ∀ i : Fin 3, Differentiable ℝ (fun x ↦ U x i))
    (hCurl : ∀ i : Fin 3, DifferentiableAt ℝ (fun x ↦ projectedCurl P U x i) (projPoint P r)) :
    curl3 (curl3 (fun r' ↦ U (projPoint P r'))) r =
      projectedCurl P (projectedCurl P U) (projPoint P r) := by
  have heq : curl3 (fun r' ↦ U (projPoint P r')) = fun r' ↦ projectedCurl P U (projPoint P r') := by
    ext r' i
    exact congrFun (projectedCurl_comp_proj P U r' fun j ↦ (hU j).differentiableAt) i
  rw [heq]
  exact projectedCurl_comp_proj P (projectedCurl P U) r hCurl

/-- Projected Bloch gradient identity (`\eqref{eq:projected_bloch_gradient}`):
`∇_P (e^{i k·x} φ_p(x)) = e^{i k·x} (∇_P φ_p(x) + i (Pᵀ k) φ_p(x))`. -/
theorem projectedGrad_bloch
    (P : Matrix (Fin 6) (Fin 3) ℝ) (k : Fin 6 → ℝ) (φp : (Fin 6 → ℝ) → ℂ)
    (hφ : Differentiable ℝ φp) (x : Fin 6 → ℝ) (c : Fin 3) :
    projectedGrad P
        (fun y ↦ Complex.exp (Complex.I * ∑ l : Fin 6, (k l : ℂ) * (y l : ℂ)) * φp y) x c =
      Complex.exp (Complex.I * ∑ l : Fin 6, (k l : ℂ) * (x l : ℂ)) *
        (projectedGrad P φp x c + Complex.I * ((Pᵀ *ᵥ k) c : ℂ) * φp x) := by
  let dotK : (Fin 6 → ℝ) → ℂ := fun y ↦ ∑ l : Fin 6, (k l : ℂ) * (y l : ℂ)
  let phase : (Fin 6 → ℝ) → ℂ := fun y ↦ Complex.I * dotK y
  have hdotK_diff : Differentiable ℝ dotK := by
    refine Differentiable.fun_sum fun l _ ↦ ?_
    exact (Complex.ofRealCLM.differentiable.comp (differentiable_apply l)).const_mul _
  have hphase_diff : Differentiable ℝ phase := hdotK_diff.const_mul Complex.I
  have hphase_fderiv (l : Fin 6) :
      fderiv ℝ phase x (Pi.single l 1) = Complex.I * (k l : ℂ) := by
    have h1 : fderiv ℝ dotK x (Pi.single l 1) = (k l : ℂ) := by
      have hd : ∀ m ∈ (Finset.univ : Finset (Fin 6)),
          DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ (k m : ℂ) * (y m : ℂ)) x :=
        fun m _ ↦ ((Complex.ofRealCLM.differentiableAt.comp x
          (differentiable_apply m).differentiableAt).const_mul _)
      rw [fderiv_fun_sum hd, sum_apply]
      have hterm : ∀ m : Fin 6,
          fderiv ℝ (fun y : Fin 6 → ℝ ↦ (k m : ℂ) * (y m : ℂ)) x (Pi.single l 1) =
            if m = l then (k l : ℂ) else 0 := by
        intro m
        let L_m : (Fin 6 → ℝ) →L[ℝ] ℂ :=
          (k m : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj m))
        have hlin : (fun y : Fin 6 → ℝ ↦ (k m : ℂ) * (y m : ℂ)) = L_m := by
          ext y
          simp [L_m]
        rw [hlin, ContinuousLinearMap.fderiv]
        by_cases hml : m = l <;> simp [L_m, hml]
      simp [hterm]
    rw [fderiv_const_mul hdotK_diff.differentiableAt Complex.I,
      smul_apply, h1, smul_eq_mul]
  have hpart (l : Fin 6) :
      partial6 (fun y ↦ Complex.exp (phase y) * φp y) x l =
        Complex.exp (phase x) * (partial6 φp x l + Complex.I * (k l : ℂ) * φp x) := by
    unfold partial6
    have hexp_diff : DifferentiableAt ℝ (fun y ↦ Complex.exp (phase y)) x :=
      Complex.differentiable_exp.differentiableAt.comp x hphase_diff.differentiableAt
    have hcexp : fderiv ℝ (fun y ↦ Complex.exp (phase y)) x =
        Complex.exp (phase x) • fderiv ℝ phase x :=
      ((Complex.hasDerivAt_exp (phase x)).comp_hasFDerivAt x
        hphase_diff.differentiableAt.hasFDerivAt).fderiv
    rw [fderiv_fun_mul hexp_diff hφ.differentiableAt, add_apply,
      smul_apply, smul_apply, hcexp, smul_apply, hphase_fderiv l]
    simp only [smul_eq_mul]
    ring
  have hsum_eq :
      projectedGrad P (fun y ↦ Complex.exp (phase y) * φp y) x c =
        ∑ l : Fin 6, (P l c : ℂ) * partial6 (fun y ↦ Complex.exp (phase y) * φp y) x l :=
    rfl
  rw [hsum_eq]
  simp_rw [hpart]
  have hsplit :
      (∑ l : Fin 6, (P l c : ℂ) *
        (Complex.exp (phase x) * (partial6 φp x l + Complex.I * (k l : ℂ) * φp x))) =
      Complex.exp (phase x) *
        ((∑ l : Fin 6, (P l c : ℂ) * partial6 φp x l) +
          (∑ l : Fin 6, (P l c : ℂ) * (k l : ℂ)) * Complex.I * φp x) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit]
  have hPk_real : (Pᵀ *ᵥ k) c = ∑ l : Fin 6, P l c * k l := by
    simp [mulVec, dotProduct]
  have hPk : ((Pᵀ *ᵥ k) c : ℂ) = ∑ l : Fin 6, (P l c : ℂ) * (k l : ℂ) := by
    rw [hPk_real]
    push_cast
    rfl
  rw [hPk, projectedGrad_apply]
  ring

/-! ### Reciprocal Fourier Grid, Effective Wave Vectors, Curl Symbol, and 6D DFT -/

/-- Reciprocal Fourier mode indices `{-N, ..., N-1}^6` (`\eqref{eq:reciprocal_index_set_JN}`). -/
abbrev FourierModeIdx (N : ℕ) :=
  Fin 6 → Finset.Ico (-(N : ℤ)) (N : ℤ)

/-- Tensor-product spatial grid indices `{0, ..., 2N-1}^6`. -/
abbrev GridPointIdx (N : ℕ) :=
  Fin 6 → Fin (2 * N)

/-- Total number of retained Fourier modes is `N_F = (2N)^6`
(`\eqref{eq:reciprocal_index_set_JN}`). -/
theorem card_fourierModeIdx (N : ℕ) : Fintype.card (FourierModeIdx N) = (2 * N) ^ 6 := by
  simp only [Fintype.card_pi, Fintype.card_coe, Int.card_Ico, sub_neg_eq_add]
  have h : ((N : ℤ) + (N : ℤ)).toNat = 2 * N := by omega
  simp [h]

/-- Total number of 6D tensor grid points is `(2N)^6`. -/
theorem card_gridPointIdx (N : ℕ) : Fintype.card (GridPointIdx N) = (2 * N) ^ 6 := by
  simp

/-- The 6D reciprocal wave vector `ξ = (2π j_1 / T_1, ..., 2π j_6 / T_6)^T`
(`\eqref{eq:reciprocal_index_set_JN}`). -/
noncomputable def fourierWaveVec (T : Fin 6 → ℝ) (N : ℕ) (j : FourierModeIdx N) : Fin 6 → ℝ :=
  fun l ↦ (2 * Real.pi / T l) * ((j l : ℤ) : ℝ)

/-- Effective physical wave vector `q_ξ = Pᵀ (k + ξ)`
(`\eqref{eq:effective_wave_vector_and_curl_symbol}`). -/
noncomputable def effectiveWaveVec
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (j : FourierModeIdx N) : Fin 3 → ℝ :=
  Pᵀ *ᵥ (k + fourierWaveVec T N j)

/-- The 6D tensor grid point `x_m = (m_1 T_1 / (2N), ..., m_6 T_6 / (2N))^T`. -/
noncomputable def gridPoint6D (T : Fin 6 → ℝ) (N : ℕ) (m : GridPointIdx N) : Fin 6 → ℝ :=
  fun l ↦ ((m l : ℕ) : ℝ) * T l / (2 * (N : ℝ))

/-- Skew-symmetric `3 × 3` Fourier curl symbol `Q_ξ`
(`\eqref{eq:effective_wave_vector_and_curl_symbol}`). -/
def curlSymbol (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(q 2 : ℂ), (q 1 : ℂ);
     (q 2 : ℂ), 0, -(q 0 : ℂ);
     -(q 1 : ℂ), (q 0 : ℂ), 0]

/-- Definitional expansion of `curlSymbol`. -/
theorem curlSymbol_def (q : Fin 3 → ℝ) :
    curlSymbol q =
      !![0, -(q 2 : ℂ), (q 1 : ℂ);
         (q 2 : ℂ), 0, -(q 0 : ℂ);
         -(q 1 : ℂ), (q 0 : ℂ), 0] :=
  rfl

/-- `Q_ξ^* = -Q_ξ` since `q_ξ ∈ ℝ^3` and `Q_ξ` is real skew-symmetric. -/
theorem curlSymbol_conjTranspose_eq_neg (q : Fin 3 → ℝ) :
    (curlSymbol q)ᴴ = -curlSymbol q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [curlSymbol]

/-- `Q_ξ q_ξ = 0` (`q_ξ × q_ξ = 0`). -/
theorem curlSymbol_mulVec_self (q : Fin 3 → ℝ) :
    curlSymbol q *ᵥ (fun i ↦ (q i : ℂ)) = 0 := by
  ext i
  fin_cases i <;>
    (simp [curlSymbol, mulVec, dotProduct, Fin.sum_univ_three]; ring)

/-- `Q_ξ^* Q_ξ = ‖q_ξ‖_2^2 I_3 - q_ξ q_ξ^T`. -/
theorem curlSymbol_conjTranspose_mul_self (q : Fin 3 → ℝ) :
    (curlSymbol q)ᴴ * curlSymbol q =
      ((q 0 : ℂ) ^ 2 + (q 1 : ℂ) ^ 2 + (q 2 : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        Matrix.of fun i j : Fin 3 ↦ (q i : ℂ) * (q j : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [curlSymbol, Matrix.mul_apply, Fin.sum_univ_three]; ring)

/-! ### Normalized 6D Discrete Fourier Transform and Unitarity -/

/-- One-dimensional normalized discrete Fourier transform `ℱ_{1D} ∈ ℂ^{Ico (-N) N × Fin (2N)}`. -/
noncomputable def dft1D (N : ℕ) (j : Finset.Ico (-(N : ℤ)) (N : ℤ)) (m : Fin (2 * N)) : ℂ :=
  (1 / Real.sqrt (2 * (N : ℝ))) *
    Complex.exp (-Complex.I * 2 * Real.pi * ((j : ℤ) : ℂ) * ((m : ℕ) : ℂ) / (2 * (N : ℂ)))

private theorem exp_two_pi_I_div_eq_one_iff (N : ℕ) (hN : 0 < N) (d : ℤ) (hd : |d| < 2 * (N : ℤ)) :
    Complex.exp (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ))) = 1 ↔ d = 0 := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hdiv : Complex.im (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ))) =
        (2 * Real.pi * (d : ℝ)) / (2 * (N : ℝ)) := by
      have harg : Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ)) =
          (((2 * Real.pi * (d : ℝ)) / (2 * (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.mul_I_im]
      norm_cast
    have him := congrArg Complex.im hk
    rw [hdiv] at him
    have hrhs : Complex.im ((k : ℂ) * (2 * Real.pi * Complex.I)) =
        (k : ℝ) * (2 * Real.pi) := by
      have harg : (k : ℂ) * (2 * Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      simp
    rw [hrhs] at him
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hd_eq : (d : ℝ) = (k : ℝ) * (2 * (N : ℝ)) := by
      rw [div_eq_iff h2N_pos.ne'] at him
      have : (2 * Real.pi) * (d : ℝ) = (2 * Real.pi) * ((k : ℝ) * (2 * (N : ℝ))) := by linarith
      exact mul_left_cancel₀ hpi_ne this
    have hd_int : d = k * (2 * (N : ℤ)) := by exact_mod_cast hd_eq
    have hk_zero : k = 0 := by
      by_contra hk0
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have habs : |d| = |k| * (2 * (N : ℤ)) := by
        rw [hd_int, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (N : ℤ))]
      nlinarith
    simp [hd_int, hk_zero]
  · rintro rfl
    exact ⟨0, by simp⟩

private theorem dft1D_orthog_cols (N : ℕ) (hN : 0 < N) (m₁ m₂ : Fin (2 * N)) :
    (∑ j : Finset.Ico (-(N : ℤ)) (N : ℤ), star (dft1D N j m₁) * dft1D N j m₂) =
      if m₁ = m₂ then 1 else 0 := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N_ne : (2 * (N : ℂ)) ≠ 0 := by exact_mod_cast h2N_pos.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnorm : (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) *
      (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) = 1 / (2 * (N : ℂ)) := by
    have hs : (Real.sqrt (2 * (N : ℝ)) : ℂ) * (Real.sqrt (2 * (N : ℝ)) : ℂ) = 2 * (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h2N_pos.le
    calc
      (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) * (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ))
          = 1 / ((Real.sqrt (2 * (N : ℝ)) : ℂ) * (Real.sqrt (2 * (N : ℝ)) : ℂ)) := by ring
      _ = 1 / (2 * (N : ℂ)) := by rw [hs]
  set d : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
  set ω : ℂ := Complex.exp (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ)))
  have hterm (j : ℤ) :
      star ((1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) *
        Complex.exp (-Complex.I * 2 * Real.pi * (j : ℂ) * ((m₁ : ℕ) : ℂ) / (2 * (N : ℂ)))) *
      ((1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) *
        Complex.exp (-Complex.I * 2 * Real.pi * (j : ℂ) * ((m₂ : ℕ) : ℂ) / (2 * (N : ℂ)))) =
      (1 / (2 * (N : ℂ))) * ω ^ j := by
    have hstar :
        star (Complex.exp (-Complex.I * 2 * Real.pi * (j : ℂ) * ((m₁ : ℕ) : ℂ) / (2 * (N : ℂ)))) =
          Complex.exp (Complex.I * 2 * Real.pi * (j : ℂ) * ((m₁ : ℕ) : ℂ) / (2 * (N : ℂ))) := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, map_ofNat, Complex.conj_ofReal,
        map_intCast, Complex.conj_natCast]
      ring
    have hreal_star : star (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) =
        1 / (Real.sqrt (2 * (N : ℝ)) : ℂ) := by
      rw [RCLike.star_def, map_div₀, map_one, Complex.conj_ofReal]
    rw [star_mul, hreal_star, hstar]
    calc
      _ = ((1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) *
            (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ))) *
          (Complex.exp (Complex.I * 2 * Real.pi * (j : ℂ) * ((m₁ : ℕ) : ℂ) / (2 * (N : ℂ))) *
            Complex.exp (-Complex.I * 2 * Real.pi * (j : ℂ) * ((m₂ : ℕ) : ℂ) / (2 * (N : ℂ)))) := by
            ring
      _ = (1 / (2 * (N : ℂ))) *
          Complex.exp ((j : ℂ) * (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ)))) := by
            rw [hnorm, ← Complex.exp_add]
            congr 2
            simp only [d, Int.cast_sub, Int.cast_natCast]
            ring
      _ = (1 / (2 * (N : ℂ))) * ω ^ j := by
            rw [← Complex.exp_int_mul]
  have hsum_eq :
      (∑ j : Finset.Ico (-(N : ℤ)) (N : ℤ), star (dft1D N j m₁) * dft1D N j m₂) =
        (1 / (2 * (N : ℂ))) * ω ^ (-(N : ℤ)) * ∑ k ∈ Finset.range (2 * N), ω ^ k := by
    calc
      (∑ j : Finset.Ico (-(N : ℤ)) (N : ℤ), star (dft1D N j m₁) * dft1D N j m₂)
          = ∑ j : Finset.Ico (-(N : ℤ)) (N : ℤ), (1 / (2 * (N : ℂ))) * ω ^ (j : ℤ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              unfold dft1D
              exact hterm (j : ℤ)
      _ = (1 / (2 * (N : ℂ))) * ∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ω ^ j := by
              rw [Finset.sum_coe_sort (s := Finset.Ico (-(N : ℤ)) (N : ℤ))
                (f := fun j : ℤ ↦ (1 / (2 * (N : ℂ))) * ω ^ j), ← Finset.mul_sum]
      _ = (1 / (2 * (N : ℂ))) * (ω ^ (-(N : ℤ)) * ∑ k ∈ Finset.range (2 * N), ω ^ k) := by
              congr 1
              have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
              have hcard : (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) = (N : ℤ) := by omega
              have hico : Finset.Ico (-(N : ℤ)) (N : ℤ) =
                  (Finset.range (2 * N)).image (fun k : ℕ ↦ -(N : ℤ) + (k : ℤ)) := by
                rw [← hcard, Finset.range_eq_Ico]
                ext x
                simp only [Finset.mem_Ico, Finset.mem_image]
                constructor
                · intro hx
                  refine ⟨(x - -(N : ℤ)).toNat, ⟨by omega, by omega⟩, by omega⟩
                · rintro ⟨k, hk, rfl⟩
                  omega
              rw [hico, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [zpow_add₀ hω_ne, zpow_natCast]
      _ = (1 / (2 * (N : ℂ))) * ω ^ (-(N : ℤ)) * ∑ k ∈ Finset.range (2 * N), ω ^ k := by
              ring
  rw [hsum_eq]
  split_ifs with hm
  · subst hm
    have hd0 : d = 0 := sub_self _
    have hω1 : ω = 1 := by simp [ω, hd0]
    simp only [hω1, _root_.one_zpow, mul_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [h2N_ne]
  · have hd_ne : d ≠ 0 := by
      intro h0
      apply hm
      ext
      omega
    have hd_abs : |d| < 2 * (N : ℤ) := by
      have hm1 := m₁.isLt
      have hm2 := m₂.isLt
      rw [abs_lt]
      omega
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      exact hd_ne ((exp_two_pi_I_div_eq_one_iff N hN d hd_abs).mp h1)
    have hω_pow : ω ^ (2 * N) = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * N : ℕ) : ℂ) * (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ))) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [h2N_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne1, hω_pow]
    simp

private theorem dft1D_orthog_rows (N : ℕ) (hN : 0 < N)
    (j₁ j₂ : Finset.Ico (-(N : ℤ)) (N : ℤ)) :
    (∑ m : Fin (2 * N), dft1D N j₁ m * star (dft1D N j₂ m)) =
      if j₁ = j₂ then 1 else 0 := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N_ne : (2 * (N : ℂ)) ≠ 0 := by exact_mod_cast h2N_pos.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnorm : ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) = 1 / (2 * (N : ℂ)) := by
    have hs : (Real.sqrt (2 * (N : ℝ)) : ℂ) * (Real.sqrt (2 * (N : ℝ)) : ℂ) = 2 * (N : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h2N_pos.le
    calc
      ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ)
          = 1 / ((Real.sqrt (2 * (N : ℝ)) : ℂ) * (Real.sqrt (2 * (N : ℝ)) : ℂ)) := by
              push_cast; ring
      _ = 1 / (2 * (N : ℂ)) := by rw [hs]
  set d : ℤ := (j₂ : ℤ) - (j₁ : ℤ)
  set ω : ℂ := Complex.exp (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ)))
  have hterm (m : Fin (2 * N)) :
      dft1D N j₁ m * star (dft1D N j₂ m) = (1 / (2 * (N : ℂ))) * ω ^ (m : ℕ) := by
    unfold dft1D
    have hstar :
        star (Complex.exp (-Complex.I * 2 * Real.pi * ((j₂ : ℤ) : ℂ) *
          ((m : ℕ) : ℂ) / (2 * (N : ℂ)))) =
          Complex.exp (Complex.I * 2 * Real.pi * ((j₂ : ℤ) : ℂ) *
            ((m : ℕ) : ℂ) / (2 * (N : ℂ))) := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, map_ofNat, Complex.conj_ofReal,
        map_intCast, Complex.conj_natCast]
      ring
    have hreal_star : star (1 / (Real.sqrt (2 * (N : ℝ)) : ℂ)) =
        1 / (Real.sqrt (2 * (N : ℝ)) : ℂ) := by
      rw [RCLike.star_def, map_div₀, map_one, Complex.conj_ofReal]
    rw [star_mul, hreal_star, hstar]
    calc
      _ = (((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) *
            ((1 / Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * 2 * Real.pi * ((j₁ : ℤ) : ℂ) *
            ((m : ℕ) : ℂ) / (2 * (N : ℂ))) *
            Complex.exp (Complex.I * 2 * Real.pi * ((j₂ : ℤ) : ℂ) *
              ((m : ℕ) : ℂ) / (2 * (N : ℂ)))) := by
            push_cast; ring
      _ = (1 / (2 * (N : ℂ))) *
          Complex.exp (((m : ℕ) : ℂ) * (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ)))) := by
            rw [hnorm, ← Complex.exp_add]
            congr 2
            simp only [d, Int.cast_sub]
            ring
      _ = (1 / (2 * (N : ℂ))) * ω ^ (m : ℕ) := by
            rw [← Complex.exp_nat_mul]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  split_ifs with hj
  · subst hj
    have hd0 : d = 0 := sub_self _
    have hω1 : ω = 1 := by simp [ω, hd0]
    simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp [h2N_ne]
  · have hd_ne : d ≠ 0 := by
      intro h0
      apply hj
      ext
      omega
    have hd_abs : |d| < 2 * (N : ℤ) := by
      have hj1 := Finset.mem_Ico.mp j₁.2
      have hj2 := Finset.mem_Ico.mp j₂.2
      rw [abs_lt]
      omega
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      exact hd_ne ((exp_two_pi_I_div_eq_one_iff N hN d hd_abs).mp h1)
    have hω_pow : ω ^ (2 * N) = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * N : ℕ) : ℂ) * (Complex.I * 2 * Real.pi * (d : ℂ) / (2 * (N : ℂ))) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [h2N_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne1, hω_pow]
    simp

/-- Normalized 6D tensor-product discrete Fourier transform matrix
`ℱ_N ∈ ℂ^{𝒥_v × GridPointIdx N}` (`\eqref{eq:pseudospectral_mass_blocks}`). -/
noncomputable def dft6D (N : ℕ) : Matrix (FourierModeIdx N) (GridPointIdx N) ℂ :=
  Matrix.of fun j m ↦ ∏ l : Fin 6, dft1D N (j l) (m l)

/-- Column unitarity `ℱ_N^* ℱ_N = I` of the 6D discrete Fourier transform. -/
theorem dft6D_conjTranspose_mul_self (N : ℕ) (hN : 0 < N) :
    (dft6D N)ᴴ * dft6D N = 1 := by
  ext m₁ m₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dft6D, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hprod :
      (∑ j : FourierModeIdx N,
        (∏ l : Fin 6, star (dft1D N (j l) (m₁ l))) * ∏ l : Fin 6, dft1D N (j l) (m₂ l)) =
        ∏ l : Fin 6, ∑ j_l : Finset.Ico (-(N : ℤ)) (N : ℤ),
          star (dft1D N j_l (m₁ l)) * dft1D N j_l (m₂ l) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [dft1D_orthog_cols N hN]
  by_cases hm : m₁ = m₂
  · subst hm
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hm
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right_iff.mpr fun h ↦ absurd h hl)

/-- Row unitarity `ℱ_N ℱ_N^* = I` of the 6D discrete Fourier transform. -/
theorem dft6D_mul_conjTranspose_self (N : ℕ) (hN : 0 < N) :
    dft6D N * (dft6D N)ᴴ = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dft6D, Matrix.of_apply,
    Matrix.one_apply, star_prod]
  have hprod :
      (∑ m : GridPointIdx N,
        (∏ l : Fin 6, dft1D N (j₁ l) (m l)) * ∏ l : Fin 6, star (dft1D N (j₂ l) (m l))) =
        ∏ l : Fin 6, ∑ m_l : Fin (2 * N),
          dft1D N (j₁ l) m_l * star (dft1D N (j₂ l) m_l) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [dft1D_orthog_rows N hN]
  by_cases hj : j₁ = j₂
  · subst hj
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hj
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right_iff.mpr fun h ↦ absurd h hl)

end Papers.arxiv_2609_06965
