module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2606_30487.KBKFilter
public import Papers.arxiv_2606_30487.LeastSquaresProjection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Koopman Mode Decomposition Lifting, Metric Bounds, and Lifted Value-Function Sandwich

Formalization of Subsection III-B (`\label{section_KMD}`, lines 997–1284) and **Theorem 6** of
Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"*
(`arXiv:2606.30487v1`), proved under standard Lean axioms:

* Block-lifted eigenfunction dictionary `blockLift`, multi-index KMD generator eigenvalues
  `liftedEigenvalueDiagonal`, and least-squares projection cost monotonicity
  `leastSquaresCostL2_blockLift_le` and `leastSquaresCostEmpirical_blockLift_le`;
* Lifted noise metric `liftedMetricRBar`, exact factorization `liftedMetricRBar_eq_factor`,
  block-Jacobian singular-value bounds (`norm_sq_le_norm_sq_blockB`, `norm_sq_blockB_le`),
  Loewner order `loewnerLE`, and sharp Loewner bounds `liftedMetricRBar_posSemidef` and
  `liftedMetricRBar_le_upper`;
* **Erratum 5 & 6 disproofs**: `erratum_barR_lower_bound_singular` (for every `0 < n < N`,
  `barR(x)` is singular and fails the printed `λ_min(R) I_N ≤_L barR(x)` lower bound) and
  `erratum_barR_jacobian_chain_vs_q` (bounding `‖J_{q₁ ∘ Φ}(x)‖ ≤ L` instead of
  `‖J_{q₁}(Φ(x))‖ ≤ L` fails the printed upper bound on a 2D nonlinear hyperbolic system lifted
  by a quadratic KMD monomial);
* **Theorem 6 (`\label{thm:lifted_bounds}`: `theorem3_lifted_sandwich_general`,
  `theorem3_lifted_sandwich_sharp`, `theorem3_lifted_bounds_eqdim`)**: classical HJ sub- and
  supersolutions and Crandall–Lions viscosity value-function sandwich bounds
  `V⁺(x, t) ≤ V(x, t) ≤ V⁻(x, t)`.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Subsection III-B
(lines 997–1284): Eq. (58), Assumption 5
(`\label{assume_spanhigher}`, Eq. (59)), Eq. (60), Assumption 6
(`\label{assumption_boundsbarR}`, Eqs. (61)–(63)), and Theorem 6 (`\label{thm:lifted_bounds}`,
Eqs. (64)–(68)).

## Formalization Notes

* Lines 1150–1162 & Eq. (62) (`\label{eq:Rpm_def}`, line 1188): claims `λ_min(R) I_N ⪯ barR(x)`
  when `N > n`, whereas `barR(x)` has rank at most `n < N` (disproved in
  `erratum_barR_lower_bound_singular`).
* Eq. (63) (`\label{eq:q1_grad_bound}`, line 1194): bounds `‖∂(q₁(Φ(x)))/∂x‖ ≤ L` instead of
  `‖(∂q₁/∂z)(Φ(x))‖ ≤ L` (disproved in `erratum_barR_jacobian_chain_vs_q`).
-/

@[expose] public section

open Filter MeasureTheory Module Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section BlockLiftingAndKMD

/-- Isometric continuous linear pairing `(u, v) ∈ ℝⁿ × ℝᵐ ↦ (u, v) ∈ ℝ^(n + m)`. -/
noncomputable def blockPairCLM {n m : ℕ} :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  let L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + m)) :=
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.addCases p.1.ofLp p.2.ofLp)
      map_add' := fun _ _ ↦ by ext i; induction i using Fin.addCases <;> simp
      map_smul' := fun _ _ ↦ by ext i; induction i using Fin.addCases <;> simp }
  { toLinearMap := L, cont := L.continuous_of_finiteDimensional }

theorem blockPairCLM_def {n m : ℕ} :
    (blockPairCLM : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin (n + m))) =
      fun p ↦ WithLp.toLp 2 (Fin.addCases p.1.ofLp p.2.ofLp) := rfl

theorem blockPairCLM_apply {n m : ℕ} (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    blockPairCLM (u, v) = WithLp.toLp 2 (Fin.addCases u.ofLp v.ofLp) := rfl

@[simp]
theorem blockPairCLM_ofLp_castAdd {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (blockPairCLM (u, v)).ofLp (Fin.castAdd m i) = u.ofLp i := by simp [blockPairCLM_apply]

@[simp]
theorem blockPairCLM_ofLp_natAdd {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (blockPairCLM (u, v)).ofLp (Fin.natAdd n j) = v.ofLp j := by simp [blockPairCLM_apply]

@[simp]
theorem inner_blockPairCLM {n m : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin n))
    (v₁ v₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪blockPairCLM (u₁, v₁), blockPairCLM (u₂, v₂)⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_add,
    blockPairCLM_ofLp_castAdd, blockPairCLM_ofLp_natAdd]

@[simp]
theorem norm_sq_blockPairCLM {n m : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ‖blockPairCLM (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockPairCLM,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Zero-padding embedding `c ∈ ℝⁿ ↦ (c, 0) ∈ ℝ^(n + m)`. -/
def padZero {n m : ℕ} (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.addCases c.ofLp (fun _ ↦ 0))

theorem padZero_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    padZero (m := m) c = WithLp.toLp 2 (Fin.addCases c.ofLp (fun _ ↦ 0)) := rfl

@[simp, grind =]
theorem padZero_apply {n m : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    padZero (m := m) c = blockPairCLM (c, 0) := rfl

/-- Block-lifted Koopman eigenfunction map `ΦBar(x) = (Φ(x), q₁(Φ(x))) ∈ ℝ^(n + m)`
(`eq:bardefinition`, lines 1044–1048). -/
def blockLift {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + m)) :=
  WithLp.toLp 2 (Fin.addCases (fun i ↦ (Φ x).ofLp i) (fun j ↦ (q₁ (Φ x)).ofLp j))

theorem blockLift_def {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    blockLift Φ q₁ =
      fun x ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ (Φ x).ofLp i) (fun j ↦ (q₁ (Φ x)).ofLp j)) :=
  rfl

@[simp, grind =]
theorem blockLift_apply {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    blockLift Φ q₁ x = blockPairCLM (Φ x, q₁ (Φ x)) := rfl

theorem inner_padZero_blockLift {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪padZero (m := m) c, blockLift Φ q₁ x⟫_ℝ = ⟪c, Φ x⟫_ℝ := by
  rw [padZero_apply, blockLift_apply, inner_blockPairCLM, inner_zero_left, add_zero]

theorem continuousAt_blockLift {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : ContinuousAt Φ x) (hq₁ : ContinuousAt q₁ (Φ x)) :
    ContinuousAt (blockLift Φ q₁) x := by
  change ContinuousAt (fun y ↦ blockPairCLM (Φ y, q₁ (Φ y))) x
  exact blockPairCLM.continuous.continuousAt.comp (hΦ.prodMk (hq₁.comp hΦ))

theorem continuous_blockLift {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ) (hq₁ : Continuous q₁) :
    Continuous (blockLift Φ q₁) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_blockLift hΦ.continuousAt hq₁.continuousAt

theorem differentiableAt_blockLift {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : DifferentiableAt ℝ Φ x) (hq₁ : DifferentiableAt ℝ q₁ (Φ x)) :
    DifferentiableAt ℝ (blockLift Φ q₁) x := by
  change DifferentiableAt ℝ (fun y ↦ blockPairCLM (Φ y, q₁ (Φ y))) x
  exact blockPairCLM.differentiableAt.comp x (hΦ.prodMk (hq₁.comp x hΦ))

/-- Diagonal lifted eigenvalue theorem (lines 1029–1041): connecting `koopmanMonomial` on a
multi-index set `𝒜 : Finset (Fin n → ℕ)` (`isKoopmanGenEigenfunctionOn_koopmanMonomial`) to
componentwise `IsKoopmanGenEigenfunctionOn` and the diagonal vector PDE
`J_{ΦBar}(x) f(x) = diag((∑ i, α_i λ_i)_{α ∈ 𝒜}) ΦBar(x)`. -/
theorem liftedEigenvalueDiagonal {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} {ϕ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : ∀ i : Fin n, IsKoopmanGenEigenfunctionOn f Ω (lam i) (ϕ i))
    (𝒜 : Finset (Fin n → ℕ)) (e : Fin N ≃ 𝒜) :
    let ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ WithLp.toLp 2 (fun k ↦ koopmanMonomial ϕ (e k).1 x)
    let lamBar : Fin N → ℝ := fun k ↦ ∑ i : Fin n, ((e k).1 i : ℝ) * lam i
    (∀ α ∈ 𝒜, IsKoopmanGenEigenfunctionOn f Ω
      (∑ i : Fin n, (α i : ℝ) * lam i) (koopmanMonomial ϕ α)) ∧
    (∀ k : Fin N, IsKoopmanGenEigenfunctionOn f Ω (lamBar k) (fun x ↦ (ΦBar x).ofLp k)) ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ ΦBar x ∧
      fderiv ℝ ΦBar x (f x) = matCLM (Matrix.diagonal lamBar) (ΦBar x)) := by
  intro ΦBar lamBar
  have hα : ∀ α : Fin n → ℕ, IsKoopmanGenEigenfunctionOn f Ω
      (∑ i : Fin n, (α i : ℝ) * lam i) (koopmanMonomial ϕ α) :=
    fun α ↦ isKoopmanGenEigenfunctionOn_koopmanMonomial hϕ α
  have hcomp : ∀ k : Fin N,
      IsKoopmanGenEigenfunctionOn f Ω (lamBar k) (fun x ↦ (ΦBar x).ofLp k) :=
    fun k ↦ hα (e k).1
  refine ⟨fun α _ ↦ hα α, hcomp, fun x hx ↦ ?_⟩
  let proj : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) k).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).toContinuousLinearMap
  have hdiff : DifferentiableAt ℝ ΦBar x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.differentiableAt.comp x
      (differentiableAt_pi.mpr fun k ↦ (hcomp k x hx).1)
  refine ⟨hdiff, ?_⟩
  ext k
  have hp : HasFDerivAt (fun y ↦ (ΦBar y).ofLp k) ((proj k).comp (fderiv ℝ ΦBar x)) x :=
    (proj k).hasFDerivAt.comp x hdiff.hasFDerivAt
  have hk := (hcomp k x hx).2
  rw [koopmanGen_apply, hp.fderiv, ContinuousLinearMap.comp_apply] at hk
  simpa [proj, matCLM_ofLp, Matrix.mulVec_diagonal] using hk

/-- Block-diagonal matrix `diag(A, D)` on `Fin (n + m)` (`eq:bardefinition`, line 1054). -/
def blockDiagMatrix {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.of (Fin.addCases
    (fun i ↦ Fin.addCases (fun j ↦ A i j) (fun _ ↦ 0))
    (fun i ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ D i j)))

theorem blockDiagMatrix_def {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) :
    blockDiagMatrix A D =
      Matrix.of (Fin.addCases
        (fun i ↦ Fin.addCases (fun j ↦ A i j) (fun _ ↦ 0))
        (fun i ↦ Fin.addCases (fun _ ↦ 0) (fun j ↦ D i j))) := rfl

@[simp]
theorem matCLM_blockDiagMatrix_blockPairCLM {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    matCLM (blockDiagMatrix A D) (blockPairCLM (u, v)) =
      blockPairCLM (matCLM A u, matCLM D v) := by
  ext k
  induction k using Fin.addCases <;>
    simp [blockDiagMatrix, matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem blockDiagMatrix_isSymm {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hD : D.IsSymm) :
    (blockDiagMatrix A D).IsSymm := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [blockDiagMatrix, hA.apply, hD.apply]

theorem blockDiagMatrix_posSemidef {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (blockDiagMatrix A D).PosSemidef := by
  rw [posSemidef_iff_nonneg_matCLM, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine ⟨isSymm_iff_isSelfAdjoint_matCLM.mp
    (blockDiagMatrix_isSymm (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian)
      (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian)), fun w ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w.ofLp (Fin.castAdd m i))
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ w.ofLp (Fin.natAdd n j))
  have hw : w = blockPairCLM (u, v) := by
    ext k; induction k using Fin.addCases <;> simp [u, v]
  rw [hw, ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
    matCLM_blockDiagMatrix_blockPairCLM, inner_blockPairCLM]
  have hu : 0 ≤ ⟪matCLM A u, u⟫_ℝ := by
    simpa only [RCLike.re_to_real, ContinuousLinearMap.reApplyInnerSelf_apply] using
      (posSemidef_iff_isPositive_matCLM.mp hA).re_inner_nonneg_left u
  have hv : 0 ≤ ⟪matCLM D v, v⟫_ℝ := by
    simpa only [RCLike.re_to_real, ContinuousLinearMap.reApplyInnerSelf_apply] using
      (posSemidef_iff_isPositive_matCLM.mp hD).re_inner_nonneg_left v
  linarith

/-- Generalized $L^2$ least-squares objective `∫ x, (hᵢ(x) - ⟪c, ΦBar(x)⟫)²` for lifted feature
maps `ΦBar : ℝⁿ → ℝ^N`. -/
noncomputable def leastSquaresCostL2Gen {n N : ℕ}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x, (hᵢ x - ⟪c, ΦBar x⟫_ℝ) ^ 2

theorem leastSquaresCostL2Gen_def {n N : ℕ}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) :
    leastSquaresCostL2Gen ΦBar hᵢ = fun c ↦ ∫ x, (hᵢ x - ⟪c, ΦBar x⟫_ℝ) ^ 2 := rfl

@[simp, grind =]
theorem leastSquaresCostL2Gen_apply {n N : ℕ}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin N)) :
    leastSquaresCostL2Gen ΦBar hᵢ c = ∫ x, (hᵢ x - ⟪c, ΦBar x⟫_ℝ) ^ 2 := rfl

theorem leastSquaresCostL2Gen_eq {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostL2Gen Φ hᵢ c = leastSquaresCostL2 Φ hᵢ c := rfl

theorem leastSquaresCostL2Gen_padZero {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostL2Gen (blockLift Φ q₁) hᵢ (padZero (m := m) c) =
      leastSquaresCostL2 Φ hᵢ c := by
  rw [leastSquaresCostL2Gen_apply, ← leastSquaresCostL2Gen_eq, leastSquaresCostL2Gen_apply]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [inner_padZero_blockLift])

/-- Lifting `Φ` to `blockLift Φ q₁` cannot increase the minimal $L^2$ least-squares projection
error (lines 1063–1068). -/
theorem leastSquaresCostL2_blockLift_le {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) {cBarMin : EuclideanSpace ℝ (Fin (n + m))}
    (hcBarMin : IsMinOn (leastSquaresCostL2Gen (blockLift Φ q₁) hᵢ) Set.univ cBarMin)
    (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostL2Gen (blockLift Φ q₁) hᵢ cBarMin ≤ leastSquaresCostL2 Φ hᵢ c :=
  (hcBarMin (Set.mem_univ (padZero c))).trans_eq (leastSquaresCostL2Gen_padZero Φ q₁ hᵢ c)

/-- Generalized empirical least-squares objective `(1/L) ∑_k (hᵢ(x_k) - ⟪c, ΦBar(x_k)⟫)²` for
lifted feature maps `ΦBar : ℝⁿ → ℝ^N`. -/
noncomputable def leastSquaresCostEmpiricalGen {n N L : ℕ}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l : Fin L, (hᵢ (xs l) - ⟪c, ΦBar (xs l)⟫_ℝ) ^ 2

theorem leastSquaresCostEmpiricalGen_def {n N L : ℕ}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (xs : Fin L → EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostEmpiricalGen ΦBar hᵢ xs =
      fun c ↦ (L : ℝ)⁻¹ * ∑ l : Fin L, (hᵢ (xs l) - ⟪c, ΦBar (xs l)⟫_ℝ) ^ 2 := rfl

@[simp, grind =]
theorem leastSquaresCostEmpiricalGen_apply {n N L : ℕ}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin N)) :
    leastSquaresCostEmpiricalGen ΦBar hᵢ xs c =
      (L : ℝ)⁻¹ * ∑ l : Fin L, (hᵢ (xs l) - ⟪c, ΦBar (xs l)⟫_ℝ) ^ 2 := rfl

theorem leastSquaresCostEmpiricalGen_eq {n L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostEmpiricalGen Φ hᵢ xs c = leastSquaresCostEmpirical Φ hᵢ xs c := rfl

theorem leastSquaresCostEmpiricalGen_padZero {n m L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (xs : Fin L → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostEmpiricalGen (blockLift Φ q₁) hᵢ xs (padZero (m := m) c) =
      leastSquaresCostEmpirical Φ hᵢ xs c := by
  rw [leastSquaresCostEmpiricalGen_apply, ← leastSquaresCostEmpiricalGen_eq,
    leastSquaresCostEmpiricalGen_apply]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [inner_padZero_blockLift])

/-- Lifting `Φ` to `blockLift Φ q₁` cannot increase the minimal empirical least-squares
projection error. -/
theorem leastSquaresCostEmpirical_blockLift_le {n m L : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hᵢ : EuclideanSpace ℝ (Fin n) → ℝ) (xs : Fin L → EuclideanSpace ℝ (Fin n))
    {cBarMin : EuclideanSpace ℝ (Fin (n + m))}
    (hcBarMin : IsMinOn (leastSquaresCostEmpiricalGen (blockLift Φ q₁) hᵢ xs) Set.univ cBarMin)
    (c : EuclideanSpace ℝ (Fin n)) :
    leastSquaresCostEmpiricalGen (blockLift Φ q₁) hᵢ xs cBarMin ≤
      leastSquaresCostEmpirical Φ hᵢ xs c :=
  (hcBarMin (Set.mem_univ (padZero c))).trans_eq
    (leastSquaresCostEmpiricalGen_padZero Φ q₁ hᵢ xs c)

end BlockLiftingAndKMD

section LiftedMetricAndBounds

private lemma minEigenvalue_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    Matrix.minEigenvalue A = 0 := by
  have : IsEmpty {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} := ⟨fun ⟨_, hv⟩ ↦ by simp at hv⟩
  rw [Matrix.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

private lemma maxEigenvalue_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : maxEigenvalue A = 0 := by
  rw [maxEigenvalue_def, minEigenvalue_fin_zero, neg_zero]

private lemma minEigenvalue_nonneg_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 ≤ Matrix.minEigenvalue A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [minEigenvalue_fin_zero]
  · have : NeZero d := ⟨hd.ne'⟩; exact (minEigenvalue_pos_of_posDef hA).le

private lemma maxEigenvalue_nonneg_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 ≤ maxEigenvalue A := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [maxEigenvalue_fin_zero]
  · have : NeZero d := ⟨hd.ne'⟩; exact (maxEigenvalue_pos_of_posDef hA).le

private lemma posDef_one_fin (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h))
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hpos
  simpa [v] using hpos

private lemma posSemidef_smul_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  rw [posSemidef_iff_nonneg_matCLM, matCLM_smul]
  exact smul_nonneg hc (posSemidef_iff_nonneg_matCLM.mp hA)

/-- Lifted coordinate noise metric `barR(x) = J_{ΦBar}(x) R₁(x)⁻¹ J_{ΦBar}(x)ᵀ`
(`eq:definitionbarR`, lines 1079–1089). -/
noncomputable def liftedMetricRBar {n N : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  jacobianMatrix ΦBar x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix ΦBar x)ᵀ

theorem liftedMetricRBar_def {n N : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftedMetricRBar R Φ ΦBar x =
      jacobianMatrix ΦBar x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix ΦBar x)ᵀ := rfl

theorem isSymm_liftedMetricRBar {n N : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit (jacobianMatrix Φ x)) :
    (liftedMetricRBar R Φ ΦBar x).IsSymm := by
  have hR1_symm := isSymm_koopmanMetricR1 hR_symm hR_unit Φ x
  have hdR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRinv_unit : IsUnit R⁻¹ :=
    ⟨⟨R⁻¹, R, Matrix.nonsing_inv_mul R hdR, Matrix.mul_nonsing_inv R hdR⟩, rfl⟩
  have hJT : IsUnit (jacobianMatrix Φ x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hR1_unit : IsUnit (koopmanMetricR1 R Φ x) := by
    rw [koopmanMetricR1_def]
    exact (hJT.mul hRinv_unit).mul hJ
  have _ : IsUnit (koopmanMetricR1 R Φ x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hR1_unit
  rw [Matrix.IsSymm, liftedMetricRBar_def, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hR1_symm.eq,
    ← Matrix.mul_assoc]

/-- Whenever `J_{ΦBar}(x) = B * J_Φ(x)` with `R` and `J_Φ(x)` invertible,
`barR(x) = B * R * Bᵀ` (lines 1114–1123). -/
theorem liftedMetricRBar_eq_factor {n N : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit (jacobianMatrix Φ x))
    {B : Matrix (Fin N) (Fin n) ℝ} (hB : jacobianMatrix ΦBar x = B * jacobianMatrix Φ x) :
    liftedMetricRBar R Φ ΦBar x = B * R * Bᵀ := by
  rw [liftedMetricRBar_def, hB, Matrix.transpose_mul]
  calc (B * jacobianMatrix Φ x) * (koopmanMetricR1 R Φ x)⁻¹ * ((jacobianMatrix Φ x)ᵀ * Bᵀ)
      = B * (jacobianMatrix Φ x * (koopmanMetricR1 R Φ x)⁻¹ * (jacobianMatrix Φ x)ᵀ) * Bᵀ := by
          simp only [Matrix.mul_assoc]
    _ = B * R * Bᵀ := by rw [jacobian_mul_koopmanMetricR1_inv_mul_transpose hR hJ]

/-- Vertical block concatenation of matrices `A ∈ ℝ^(n × k)` and `B ∈ ℝ^(m × k)`. -/
def blockColMatrix {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin (n + m)) (Fin k) ℝ := Matrix.of (Fin.addCases A B)

theorem blockColMatrix_def {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) : blockColMatrix A B = Matrix.of (Fin.addCases A B) := rfl

@[simp]
theorem blockColMatrix_castAdd {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    blockColMatrix A B (Fin.castAdd m i) j = A i j :=
  congrFun (Fin.addCases_left (m := n) (n := m) (motive := fun _ ↦ Fin k → ℝ) i) j

@[simp]
theorem blockColMatrix_natAdd {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    blockColMatrix A B (Fin.natAdd n i) j = B i j :=
  congrFun (Fin.addCases_right (m := n) (n := m) (motive := fun _ ↦ Fin k → ℝ) i) j

@[simp]
theorem matCLM_blockColMatrix {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    matCLM (blockColMatrix A B) w = blockPairCLM (matCLM A w, matCLM B w) := by
  ext i; induction i using Fin.addCases <;> simp [matCLM_ofLp, Matrix.mulVec, dotProduct]

/-- Block-Jacobian factorization for `blockLift Φ q₁`:
`J_{blockLift Φ q₁}(x) = [I_n; J_{q₁}(Φ x)] * J_Φ(x)` (lines 1091–1099). -/
theorem jacobianMatrix_blockLift {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : DifferentiableAt ℝ Φ x) (hq₁ : DifferentiableAt ℝ q₁ (Φ x)) :
    jacobianMatrix (blockLift Φ q₁) x =
      blockColMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (jacobianMatrix q₁ (Φ x)) *
        jacobianMatrix Φ x := by
  apply matCLM_injective
  have hcomp : HasFDerivAt (blockLift Φ q₁)
      (blockPairCLM.comp ((fderiv ℝ Φ x).prod ((fderiv ℝ q₁ (Φ x)).comp (fderiv ℝ Φ x)))) x :=
    blockPairCLM.hasFDerivAt.comp x (hΦ.hasFDerivAt.prodMk (hq₁.hasFDerivAt.comp x hΦ.hasFDerivAt))
  rw [matCLM_jacobianMatrix, hcomp.fderiv, matCLM_mul, matCLM_jacobianMatrix]
  ext v i; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    matCLM_blockColMatrix, matCLM_one, ContinuousLinearMap.id_apply, matCLM_jacobianMatrix]

/-- Exact norm-squared formula `‖blockB w‖² = ‖w‖² + ‖J_{q₁}(Φ x) w‖²` (lines 1126–1131). -/
theorem norm_sq_blockB_eq {n m : ℕ} (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z w : EuclideanSpace ℝ (Fin n)) :
    ‖matCLM (blockColMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (jacobianMatrix q₁ z)) w‖ ^ 2 =
      ‖w‖ ^ 2 + ‖matCLM (jacobianMatrix q₁ z) w‖ ^ 2 := by
  rw [matCLM_blockColMatrix, matCLM_one, ContinuousLinearMap.id_apply, norm_sq_blockPairCLM]

theorem norm_sq_le_norm_sq_blockB {n m : ℕ}
    (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (z w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ^ 2 ≤
      ‖matCLM (blockColMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (jacobianMatrix q₁ z)) w‖ ^ 2 := by
  rw [norm_sq_blockB_eq]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_sq_blockB_le {n m : ℕ} (q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (z w : EuclideanSpace ℝ (Fin n)) :
    ‖matCLM (blockColMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (jacobianMatrix q₁ z)) w‖ ^ 2 ≤
      (1 + ‖matCLM (jacobianMatrix q₁ z)‖ ^ 2) * ‖w‖ ^ 2 := by
  rw [norm_sq_blockB_eq]
  have hsq : ‖matCLM (jacobianMatrix q₁ z) w‖ ^ 2 ≤
      (‖matCLM (jacobianMatrix q₁ z)‖ * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((matCLM (jacobianMatrix q₁ z)).le_opNorm w) 2
  linarith

/-- Matrix Loewner order `A ≤_L B` defined by `(B - A).PosSemidef`. -/
def loewnerLE {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : Prop := (B - A).PosSemidef

theorem loewnerLE_def {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    loewnerLE A B = (B - A).PosSemidef := rfl

@[simp, grind =]
theorem loewnerLE_iff {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} :
    loewnerLE A B ↔ (B - A).PosSemidef := Iff.rfl

theorem loewnerLE_refl {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : loewnerLE A A := by
  rw [loewnerLE_iff, sub_self]; exact Matrix.PosSemidef.zero

theorem loewnerLE_trans {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℝ}
    (hAB : loewnerLE A B) (hBC : loewnerLE B C) : loewnerLE A C := by
  rw [loewnerLE_iff] at hAB hBC ⊢
  exact (show C - A = (C - B) + (B - A) by abel) ▸ hBC.add hAB

theorem loewnerLE.inner_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hAB : loewnerLE A B) (v : EuclideanSpace ℝ (Fin N)) :
    ⟪v, matCLM A v⟫_ℝ ≤ ⟪v, matCLM B v⟫_ℝ := by
  have hnn : 0 ≤ ⟪v, matCLM (B - A) v⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, ContinuousLinearMap.reApplyInnerSelf_apply] using
      (posSemidef_iff_isPositive_matCLM.mp hAB).re_inner_nonneg_left v
  rw [matCLM_sub, sub_apply, inner_sub_right] at hnn; linarith

theorem loewnerLE_of_inner {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : EuclideanSpace ℝ (Fin N), ⟪v, matCLM A v⟫_ℝ ≤ ⟪v, matCLM B v⟫_ℝ) :
    loewnerLE A B := by
  rw [loewnerLE_iff, posSemidef_iff_isPositive_matCLM, ContinuousLinearMap.isPositive_def']
  refine ⟨isSymm_iff_isSelfAdjoint_matCLM.mp (hB.sub hA), fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
    matCLM_sub, sub_apply, inner_sub_right]
  linarith [h v]

theorem loewnerLE_iff_inner {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    loewnerLE A B ↔ ∀ v : EuclideanSpace ℝ (Fin N), ⟪v, matCLM A v⟫_ℝ ≤ ⟪v, matCLM B v⟫_ℝ :=
  ⟨fun h ↦ h.inner_le, loewnerLE_of_inner hA hB⟩

/-- Sharp Loewner lower bound `0 ≤_L barR(x)` for every lifted dimension `N`,
positive-semidefinite invertible `R`, and invertible `J_Φ(x)` (replacing the false printed
`λ_min(R) I_N ≤_L barR(x)`). -/
theorem liftedMetricRBar_posSemidef {n N : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosSemidef) (hR_unit : IsUnit R)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit (jacobianMatrix Φ x)) :
    (liftedMetricRBar R Φ ΦBar x).PosSemidef := by
  have hR_pd : R.PosDef := posDef_iff_posSemidef_and_isUnit.mpr ⟨hR, hR_unit⟩
  have hR1_inv_psd : (koopmanMetricR1 R Φ x)⁻¹.PosSemidef :=
    (posDef_koopmanMetricR1 hR_pd hJ).inv.posSemidef
  have hcong := posSemidef_transpose_mul_self hR1_inv_psd (jacobianMatrix ΦBar x)ᵀ
  simpa only [liftedMetricRBar_def, Matrix.transpose_transpose] using hcong

theorem loewnerLE_zero_liftedMetricRBar {n N : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosSemidef) (hR_unit : IsUnit R)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit (jacobianMatrix Φ x)) :
    loewnerLE 0 (liftedMetricRBar R Φ ΦBar x) := by
  rw [loewnerLE_iff, sub_zero]
  exact liftedMetricRBar_posSemidef hR hR_unit Φ ΦBar hJ

/-- Sharp Loewner upper bound `barR(x) ≤_L λ_max(R) (1 + L²) I_{n + m}` under the corrected
hypothesis `‖J_{q₁}(Φ x)‖ ≤ L` (lines 1157–1163). -/
theorem liftedMetricRBar_le_upper {n m : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (jacobianMatrix Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) (hq₁ : DifferentiableAt ℝ q₁ (Φ x))
    {L : ℝ} (hL : ‖matCLM (jacobianMatrix q₁ (Φ x))‖ ≤ L) :
    loewnerLE (liftedMetricRBar R Φ (blockLift Φ q₁) x)
      ((maxEigenvalue R * (1 + L ^ 2)) • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)) := by
  let blockB : Matrix (Fin (n + m)) (Fin n) ℝ :=
    blockColMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (jacobianMatrix q₁ (Φ x))
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hRbar_symm := isSymm_liftedMetricRBar hR_symm hR.isUnit (blockLift Φ q₁) hJ
  have hU_symm : ((maxEigenvalue R * (1 + L ^ 2)) •
      (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)).IsSymm := Matrix.isSymm_one.smul _
  have hfac : liftedMetricRBar R Φ (blockLift Φ q₁) x = blockB * R * blockBᵀ :=
    liftedMetricRBar_eq_factor hR.isUnit hJ (jacobianMatrix_blockLift hΦ hq₁)
  refine loewnerLE_of_inner hRbar_symm hU_symm fun v ↦ ?_
  rw [hfac]
  let w : EuclideanSpace ℝ (Fin n) := matCLM blockBᵀ v
  have hquad : ⟪v, matCLM (blockB * R * blockBᵀ) v⟫_ℝ = ⟪w, matCLM R w⟫_ℝ := by
    rw [matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
  have hw_bound : ‖w‖ ^ 2 ≤ (1 + L ^ 2) * ‖v‖ ^ 2 := by
    by_cases hw0 : w = 0
    · simp only [hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      have hLsq : ‖matCLM (jacobianMatrix q₁ (Φ x))‖ ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL 2
      have hB_sq : ‖matCLM blockB w‖ ^ 2 ≤ (1 + L ^ 2) * ‖w‖ ^ 2 := by
        calc ‖matCLM blockB w‖ ^ 2
            ≤ (1 + ‖matCLM (jacobianMatrix q₁ (Φ x))‖ ^ 2) * ‖w‖ ^ 2 :=
                norm_sq_blockB_le q₁ (Φ x) w
          _ ≤ (1 + L ^ 2) * ‖w‖ ^ 2 := by gcongr
      have hcs : ‖w‖ ^ 2 ≤ ‖matCLM blockB w‖ * ‖v‖ := by
        calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
          _ = ⟪w, matCLM blockBᵀ v⟫_ℝ := rfl
          _ = ⟪matCLM blockB w, v⟫_ℝ := by
                rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]
          _ ≤ ‖matCLM blockB w‖ * ‖v‖ := real_inner_le_norm _ _
      have h4 : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ ((1 + L ^ 2) * ‖v‖ ^ 2) * ‖w‖ ^ 2 := by
        calc ‖w‖ ^ 2 * ‖w‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := (sq _).symm
          _ ≤ (‖matCLM blockB w‖ * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖w‖]
          _ = ‖matCLM blockB w‖ ^ 2 * ‖v‖ ^ 2 := by ring
          _ ≤ ((1 + L ^ 2) * ‖w‖ ^ 2) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hB_sq (sq_nonneg _)
          _ = ((1 + L ^ 2) * ‖v‖ ^ 2) * ‖w‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right h4 hnorm_pos
  have hU_apply : ⟪v, matCLM ((maxEigenvalue R * (1 + L ^ 2)) •
      (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)) v⟫_ℝ =
      maxEigenvalue R * (1 + L ^ 2) * ‖v‖ ^ 2 := by
    rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [hquad, hU_apply]
  calc ⟪w, matCLM R w⟫_ℝ
      ≤ maxEigenvalue R * ‖w‖ ^ 2 := inner_le_maxEigenvalue_mul_norm_sq R w
    _ ≤ maxEigenvalue R * ((1 + L ^ 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw_bound (maxEigenvalue_nonneg_of_posDef hR)
    _ = maxEigenvalue R * (1 + L ^ 2) * ‖v‖ ^ 2 := by ring

theorem loewnerLE_minEigenvalue_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    loewnerLE (Matrix.minEigenvalue A • (1 : Matrix (Fin n) (Fin n) ℝ)) A := by
  refine loewnerLE_of_inner (Matrix.isSymm_one.smul _) hA fun v ↦ ?_
  rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact minEigenvalue_mul_norm_sq_le_inner A v

theorem loewnerLE_maxEigenvalue_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    loewnerLE A (maxEigenvalue A • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine loewnerLE_of_inner hA (Matrix.isSymm_one.smul _) fun v ↦ ?_
  rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact inner_le_maxEigenvalue_mul_norm_sq A v

/-- **Erratum 5 disproof (lines 1150–1162 & Eq. (62) `\label{eq:Rpm_def}`, line 1188)**: for any
`0 < n < N`, positive-definite `R`, and any `ΦBar : ℝⁿ → ℝ^N`, `(J_{ΦBar}(x))ᵀ` has nontrivial
kernel, so `barR(x)` is singular and strictly violates `λ_min(R) I_N ≤_L barR(x)`. -/
theorem erratum_barR_lower_bound_singular {n N : ℕ} (hn : 0 < n) (hnN : n < N)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∃ z : EuclideanSpace ℝ (Fin N), z ≠ 0 ∧
      matCLM (liftedMetricRBar R Φ ΦBar x) z = 0 ∧
      ⟪z, matCLM (liftedMetricRBar R Φ ΦBar x) z⟫_ℝ = 0 ∧
      0 < ⟪z, matCLM (Matrix.minEigenvalue R • (1 : Matrix (Fin N) (Fin N) ℝ)) z⟫_ℝ) ∧
    ¬ loewnerLE (Matrix.minEigenvalue R • (1 : Matrix (Fin N) (Fin N) ℝ))
      (liftedMetricRBar R Φ ΦBar x) := by
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (matCLM (jacobianMatrix ΦBar x)ᵀ).toLinearMap
  have hrk : finrank ℝ (LinearMap.range L) + finrank ℝ (LinearMap.ker L) = N := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_add_finrank_ker L
  have hrange : finrank ℝ (LinearMap.range L) ≤ n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLz : matCLM (jacobianMatrix ΦBar x)ᵀ z = 0 := hz_mem
  have hbarRz : matCLM (liftedMetricRBar R Φ ΦBar x) z = 0 := by
    rw [liftedMetricRBar_def, matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hLz, map_zero, map_zero]
  have hquad0 : ⟪z, matCLM (liftedMetricRBar R Φ ΦBar x) z⟫_ℝ = 0 := by
    rw [hbarRz, inner_zero_right]
  have : NeZero n := ⟨hn.ne'⟩
  have hquad_min :
      0 < ⟪z, matCLM (Matrix.minEigenvalue R • (1 : Matrix (Fin N) (Fin N) ℝ)) z⟫_ℝ := by
    rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos (minEigenvalue_pos_of_posDef hR) (sq_pos_of_pos (norm_pos_iff.mpr hz_ne))
  refine ⟨⟨z, hz_ne, hbarRz, hquad0, hquad_min⟩, fun hle ↦ ?_⟩
  have hcmp := hle.inner_le z
  linarith

private noncomputable def lCoordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private lemma lCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    lCoordCLM n i x = x.ofLp i := rfl

private lemma lHasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) (lCoordCLM n i) x :=
  (lCoordCLM n i).hasFDerivAt

private lemma lHasFDerivAt_toLp {n m : ℕ} {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (L : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin m, HasFDerivAt (g i) (L i) x) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (fun i ↦ g i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi L)) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    x (hasFDerivAt_pi.mpr hg)

private lemma lAbs_arctan_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hbd : ∀ s : ℝ, ‖1 / (1 + s ^ 2)‖ ≤ (1 : ℝ) := fun s ↦ by
    have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs)]
    exact div_le_one_of_le₀ (by nlinarith) hs.le
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (Real.hasDerivAt_arctan s).hasDerivWithinAt) (fun s _ ↦ hbd s) (mem_univ 0)
    (mem_univ t)

private lemma lArctanPair_fderiv (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![Real.arctan (y.ofLp 0), Real.arctan (y.ofLp 1)])
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(1 / (1 + x.ofLp 0 ^ 2)) • lCoordCLM 2 0,
            (1 / (1 + x.ofLp 1 ^ 2)) • lCoordCLM 2 1])) x := by
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (y.ofLp 0))
      ((1 / (1 + x.ofLp 0 ^ 2)) • lCoordCLM 2 0) x := by
    refine ((Real.hasDerivAt_arctan (x.ofLp 0)).comp_hasFDerivAt x
      (lHasFDerivAt_coord 0 x)).congr_fderiv ?_
    ext v; simp [lCoordCLM_apply, one_div]
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (y.ofLp 1))
      ((1 / (1 + x.ofLp 1 ^ 2)) • lCoordCLM 2 1) x := by
    refine ((Real.hasDerivAt_arctan (x.ofLp 1)).comp_hasFDerivAt x
      (lHasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext v; simp [lCoordCLM_apply, one_div]
  refine lHasFDerivAt_toLp ![(1 / (1 + x.ofLp 0 ^ 2)) • lCoordCLM 2 0,
    (1 / (1 + x.ofLp 1 ^ 2)) • lCoordCLM 2 1] fun i ↦ ?_
  fin_cases i <;> [exact hd0; exact hd1]

private lemma lArctanPair_jacobian_unit (x : EuclideanSpace ℝ (Fin 2)) :
    IsUnit (jacobianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![Real.arctan (y.ofLp 0), Real.arctan (y.ofLp 1)]) x) := by
  have hJ : jacobianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![Real.arctan (y.ofLp 0), Real.arctan (y.ofLp 1)]) x =
      !![1 / (1 + x.ofLp 0 ^ 2), 0; 0, 1 / (1 + x.ofLp 1 ^ 2)] := by
    ext i j; rw [jacobianMatrix_apply, (lArctanPair_fderiv x).fderiv]
    fin_cases i <;> fin_cases j <;> simp [lCoordCLM_apply, EuclideanSpace.single]
  rw [Matrix.isUnit_iff_isUnit_det, hJ, Matrix.det_fin_two]
  have hp0 : (0 : ℝ) < 1 + x.ofLp 0 ^ 2 := by positivity
  have hp1 : (0 : ℝ) < 1 + x.ofLp 1 ^ 2 := by positivity
  exact isUnit_iff_ne_zero.mpr (by simp [hp0.ne', hp1.ne'])

/-- Concrete `n = 1, N = 2` non-vacuity witness for Erratum 5 using quadratic KMD monomial
`q₁(z) = (z₁²)` (`blockLift`). -/
theorem erratum_barR_lower_bound_witness_fin2 :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let q₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![z.ofLp 0 ^ 2]
    R.PosDef ∧ IsUnit (jacobianMatrix Φ 0) ∧
      ¬ loewnerLE (Matrix.minEigenvalue R • (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ))
        (liftedMetricRBar R Φ (blockLift Φ q₁) 0) := by
  intro R Φ q₁
  have hid : Φ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := rfl
  have hJ : jacobianMatrix Φ 0 = 1 := matCLM_injective (by
    rw [matCLM_jacobianMatrix, hid, ContinuousLinearMap.fderiv, matCLM_one])
  exact ⟨posDef_one_fin 1, hJ ▸ isUnit_one,
    (erratum_barR_lower_bound_singular (by decide) (by decide) (posDef_one_fin 1) Φ
      (blockLift Φ q₁) 0).2⟩

/-- Concrete `n = 2, N = 3` nonlinear hyperbolic `arctan` witness for Erratum 5 lifted by the
quadratic KMD monomial `q₁(z₁, z₂) = (z₁²)` (`blockLift`). -/
theorem erratum_barR_lower_bound_witness_fin3 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![Real.arctan (x.ofLp 0), Real.arctan (x.ofLp 1)]
    let q₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![z.ofLp 0 ^ 2]
    R.PosDef ∧ (∀ x, IsUnit (jacobianMatrix Φ x)) ∧
      ¬ loewnerLE (Matrix.minEigenvalue R • (1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ))
        (liftedMetricRBar R Φ (blockLift Φ q₁) 0) :=
  ⟨posDef_one_fin 2, lArctanPair_jacobian_unit,
    (erratum_barR_lower_bound_singular (by decide) (by decide) (posDef_one_fin 2) _ _ 0).2⟩

/-- **Erratum 6 disproof (Eq. (63) `\label{eq:q1_grad_bound}`, line 1194)**: the paper bounds
`‖∂(q₁(Φ(x)))/∂x‖ ≤ L` instead of `‖(∂q₁/∂z)(Φ(x))‖ ≤ L`. On the 2D nonlinear hyperbolic system
`ẋ₁ = -(1 + x₁²) arctan x₁`, `ẋ₂ = -2(1 + x₂²) arctan x₂` with principal eigenfunctions
`Φ(x₁, x₂) = (arctan x₁, arctan x₂)`, quadratic KMD monomial `q₁(z₁, z₂) = (z₁²)` (`|α| = 2`),
and `R = I₂`, the composite Jacobian satisfies `‖J_{q₁ ∘ Φ}(x)‖ ≤ 1` globally on `ℝ²`, yet at
`x₀ = (1, 0)` the lifted metric `barR(x₀)` achieves eigenvalue `1 + π²/4 > 2` and violates
`barR(x₀) ≤_L λ_max(R) (1 + 1²) I₃ = 2 I₃`. -/
theorem erratum_barR_jacobian_chain_vs_q :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2
      ![-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0),
        -2 * (1 + x.ofLp 1 ^ 2) * Real.arctan (x.ofLp 1)]
    let Lam : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![Real.arctan (x.ofLp 0), Real.arctan (x.ofLp 1)]
    let q₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ WithLp.toLp 2 ![z.ofLp 0 ^ 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    R.PosDef ∧ IsKoopmanPrincipalEigOn f Set.univ Lam Φ ∧ (∀ x, IsUnit (jacobianMatrix Φ x)) ∧
      DifferentiableAt ℝ Φ x₀ ∧ DifferentiableAt ℝ q₁ (Φ x₀) ∧
      (∀ x, ‖matCLM (jacobianMatrix (q₁ ∘ Φ) x)‖ ≤ 1) ∧
      (∃ v : EuclideanSpace ℝ (Fin (2 + 1)), v ≠ 0 ∧
        ⟪v, matCLM (liftedMetricRBar R Φ (blockLift Φ q₁) x₀) v⟫_ℝ =
          (1 + Real.pi ^ 2 / 4) * ‖v‖ ^ 2 ∧
        maxEigenvalue R * (1 + 1 ^ 2) * ‖v‖ ^ 2 = 2 * ‖v‖ ^ 2 ∧
        maxEigenvalue R * (1 + 1 ^ 2) * ‖v‖ ^ 2 <
          ⟪v, matCLM (liftedMetricRBar R Φ (blockLift Φ q₁) x₀) v⟫_ℝ) ∧
      ¬ loewnerLE (liftedMetricRBar R Φ (blockLift Φ q₁) x₀)
        ((maxEigenvalue R * (1 + 1 ^ 2)) • (1 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ)) := by
  intro f Lam R Φ q₁ x₀
  have heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ := fun x _ ↦ by
    dsimp only [Φ]
    refine ⟨(lArctanPair_fderiv x).differentiableAt, ?_⟩
    rw [(lArctanPair_fderiv x).fderiv]
    ext i; fin_cases i
    · have hp : (1 : ℝ) + x.ofLp 0 ^ 2 ≠ 0 := by positivity
      change (1 / (1 + x.ofLp 0 ^ 2)) * (-(1 + x.ofLp 0 ^ 2) * Real.arctan (x.ofLp 0)) =
        ((matCLM (Matrix.diagonal ![-1, -2])) (Φ x)).ofLp 0
      rw [matCLM_ofLp, Matrix.mulVec_diagonal]
      change _ = (-1 : ℝ) * Real.arctan (x.ofLp 0); field_simp
    · have hp : (1 : ℝ) + x.ofLp 1 ^ 2 ≠ 0 := by positivity
      change (1 / (1 + x.ofLp 1 ^ 2)) * (-2 * (1 + x.ofLp 1 ^ 2) * Real.arctan (x.ofLp 1)) =
        ((matCLM (Matrix.diagonal ![-1, -2])) (Φ x)).ofLp 1
      rw [matCLM_ofLp, Matrix.mulVec_diagonal]
      change _ = (-2 : ℝ) * Real.arctan (x.ofLp 1); field_simp
  have hq_fd : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt q₁
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(2 * z.ofLp 0) • lCoordCLM 2 0])) z := fun z ↦ by
    refine lHasFDerivAt_toLp ![(2 * z.ofLp 0) • lCoordCLM 2 0] fun i ↦ ?_
    fin_cases i
    refine ((lHasFDerivAt_coord 0 z).pow 2).congr_fderiv ?_
    ext w; simp [lCoordCLM_apply]
  have hnorm_comp : ∀ x, ‖matCLM (jacobianMatrix (q₁ ∘ Φ) x)‖ ≤ 1 := fun x ↦ by
    have hcomp_eq : q₁ ∘ Φ = fun y : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![Real.arctan (y.ofLp 0) ^ 2] := rfl
    have hk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (y.ofLp 0) ^ 2)
        ((2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2)) • lCoordCLM 2 0) x := by
      refine (((Real.hasDerivAt_arctan (x.ofLp 0)).pow 2).comp_hasFDerivAt x
        (lHasFDerivAt_coord 0 x)).congr_fderiv ?_
      ext w; simp [lCoordCLM_apply, div_eq_mul_inv]
    have hcomp_fd : HasFDerivAt (q₁ ∘ Φ)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi
            ![(2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2)) • lCoordCLM 2 0])) x := by
      rw [hcomp_eq]
      refine lHasFDerivAt_toLp
        ![(2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2)) • lCoordCLM 2 0] fun i ↦ ?_
      fin_cases i; exact hk
    have hJ : jacobianMatrix (q₁ ∘ Φ) x =
        !![2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2), 0] := by
      ext i j; rw [jacobianMatrix_apply, hcomp_fd.fderiv]
      fin_cases i; fin_cases j <;> simp [lCoordCLM_apply, EuclideanSpace.single]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    have hp : (0 : ℝ) < 1 + x.ofLp 0 ^ 2 := by positivity
    have hc : |2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hp]
      exact div_le_one_of_le₀
        (by linarith [lAbs_arctan_le (x.ofLp 0), sq_nonneg (|x.ofLp 0| - 1), sq_abs (x.ofLp 0)])
        hp.le
    have hw0 : |w.ofLp 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    have hsq : ‖matCLM (jacobianMatrix (q₁ ∘ Φ) x) w‖ ^ 2 ≤ (1 * ‖w‖) ^ 2 := by
      rw [hJ, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_one]
      have h0 : (matCLM !![2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2), 0] w).ofLp 0 =
          (2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2)) * w.ofLp 0 := by
        simp [matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, ← sq]
      have hmul : |(2 * Real.arctan (x.ofLp 0) / (1 + x.ofLp 0 ^ 2)) * w.ofLp 0| ≤ 1 * ‖w‖ := by
        rw [abs_mul]; exact mul_le_mul hc hw0 (abs_nonneg _) zero_le_one
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmul 2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hΦx₀ : (Φ x₀).ofLp 0 = Real.pi / 4 := by
    change Real.arctan 1 = Real.pi / 4; exact Real.arctan_one
  have hJq : jacobianMatrix q₁ (Φ x₀) = !![Real.pi / 2, 0] := by
    ext i j; rw [jacobianMatrix_apply, (hq_fd (Φ x₀)).fderiv]
    fin_cases i; fin_cases j
    · simp [lCoordCLM_apply, EuclideanSpace.single, hΦx₀]; ring
    · simp [lCoordCLM_apply, EuclideanSpace.single]
  let v : EuclideanSpace ℝ (Fin (2 + 1)) := WithLp.toLp 2 ![1, 0, Real.pi / 2]
  have hv_sq : ‖v‖ ^ 2 = 1 + Real.pi ^ 2 / 4 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]; simp [v]; ring
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin (2 + 1)) ↦ u.ofLp 0) h0; simp [v] at h0'
  have hΦ_diff : DifferentiableAt ℝ Φ x₀ := (lArctanPair_fderiv x₀).differentiableAt
  have hq_diff : DifferentiableAt ℝ q₁ (Φ x₀) := (hq_fd (Φ x₀)).differentiableAt
  have hfac := liftedMetricRBar_eq_factor (posDef_one_fin 2).isUnit (lArctanPair_jacobian_unit x₀)
    (jacobianMatrix_blockLift hΦ_diff hq_diff)
  have hbarR_v : matCLM (liftedMetricRBar R Φ (blockLift Φ q₁) x₀) v =
      (1 + Real.pi ^ 2 / 4 : ℝ) • v := by
    rw [hfac, hJq]
    let B : Matrix (Fin (2 + 1)) (Fin 2) ℝ :=
      blockColMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) !![Real.pi / 2, 0]
    have hBT_v : matCLM Bᵀ v = WithLp.toLp 2 ![1 + Real.pi ^ 2 / 4, 0] := by
      ext i; rw [matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
      simp only [Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, B,
        blockColMatrix_castAdd, blockColMatrix_natAdd]
      fin_cases i
      · simp [v, Matrix.one_apply]; ring
      · simp [v, Matrix.one_apply]
    calc matCLM (B * R * Bᵀ) v
        = matCLM B (matCLM R (matCLM Bᵀ v)) := by
            simp only [matCLM_mul, ContinuousLinearMap.comp_apply]
      _ = blockPairCLM (WithLp.toLp 2 ![1 + Real.pi ^ 2 / 4, 0],
            matCLM !![Real.pi / 2, 0] (WithLp.toLp 2 ![1 + Real.pi ^ 2 / 4, 0])) := by
            rw [show R = 1 from rfl, matCLM_one, ContinuousLinearMap.id_apply, hBT_v]
            simp only [B, matCLM_blockColMatrix, matCLM_one, ContinuousLinearMap.id_apply]
      _ = (1 + Real.pi ^ 2 / 4 : ℝ) • v := by
            ext i; induction i using Fin.addCases with
            | left j => rw [blockPairCLM_ofLp_castAdd]; fin_cases j <;> simp [v]
            | right j =>
              rw [blockPairCLM_ofLp_natAdd]; fin_cases j
              simp [v, matCLM_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hquad_barR : ⟪v, matCLM (liftedMetricRBar R Φ (blockLift Φ q₁) x₀) v⟫_ℝ =
      (1 + Real.pi ^ 2 / 4) * ‖v‖ ^ 2 := by
    rw [hbarR_v, inner_smul_right, real_inner_self_eq_norm_sq]
  have hquad_rhs : maxEigenvalue R * (1 + 1 ^ 2) * ‖v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    have hmaxR : maxEigenvalue R = 1 := by simp [R]
    rw [hmaxR]; ring
  have hpi : 3 ≤ Real.pi := by
    have hbd : ∀ s : ℝ, ‖Real.cos s‖ ≤ (1 : ℝ) := fun s ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one s
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (Real.hasDerivAt_sin s).hasDerivWithinAt) (fun s _ ↦ hbd s) (mem_univ 0)
      (mem_univ (Real.pi / 6))
    rw [Real.sin_pi_div_six, Real.sin_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num), abs_of_pos (by positivity)] at h
    linarith
  have hlt : maxEigenvalue R * (1 + 1 ^ 2) * ‖v‖ ^ 2 <
      ⟪v, matCLM (liftedMetricRBar R Φ (blockLift Φ q₁) x₀) v⟫_ℝ := by
    rw [hquad_rhs, hquad_barR]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by rw [hv_sq]; positivity)
  refine ⟨posDef_one_fin 2, heig, lArctanPair_jacobian_unit, hΦ_diff, hq_diff, hnorm_comp,
    ⟨v, hv_ne, hquad_barR, hquad_rhs, hlt⟩, fun hle ↦ ?_⟩
  have hle_v := hle.inner_le v
  rw [matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq] at hle_v
  linarith

end LiftedMetricAndBounds

section LiftedTheorem3

/-- Global existence and uniqueness on `[0, T]` of a symmetric positive-semidefinite solution
`(P, s, r)` of `IsKBKRiccatiSystemOn` from any positive-semidefinite `P₀` (supporting singular
initial `P₀ = diag(S₀⁻¹, 0)` and `RBar = 0` in the lifted Theorem 6 `\label{thm:lifted_bounds}`
sandwich). -/
theorem exists_kbkRiccatiSystem_posSemidef_Icc {d p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (Lam : Matrix (Fin d) (Fin d) ℝ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (C : Matrix (Fin p) (Fin d) ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin p)} (hy : ContinuousOn y (Icc 0 T))
    {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosSemidef)
    (s₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ) :
    ∃ (P : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : ℝ → EuclideanSpace ℝ (Fin d)) (r : ℝ → ℝ),
      P 0 = P₀ ∧ s 0 = s₀ ∧ r 0 = r₀ ∧
      IsKBKRiccatiSystemOn Lam R Q C y P s r (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (P t).PosSemidef) ∧
      (∀ t ∈ Icc 0 T, (P t).IsSymm) ∧
      (∀ P' s' r', P' 0 = P₀ → s' 0 = s₀ → r' 0 = r₀ →
        IsKBKRiccatiSystemOn Lam R Q C y P' s' r' (Icc 0 T) →
        EqOn P' P (Icc 0 T) ∧ EqOn s' s (Icc 0 T) ∧ EqOn r' r (Icc 0 T)) := by
  have hCTC_psd : (Cᵀ * Q⁻¹ * C).PosSemidef := posSemidef_transpose_mul_self hQ.inv.posSemidef C
  obtain ⟨P, hP0, hP_sol, hP_psd, hP_symm⟩ := exists_posSemidef_matrixRiccati_Icc hT
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ hCTC_psd) (fun _ _ ↦ hR) hP₀
  let M_lin : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ -(Lamᵀ + P t * R)
  have hM_cont : ContinuousOn M_lin (Icc 0 T) := by
    have hcont : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ -(Lamᵀ + A * R) := by fun_prop
    exact hcont.comp_continuousOn hP_sol.continuousOn
  let b_lin : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ -(matCLM (Cᵀ * Q⁻¹) (y t))
  have hb_cont : ContinuousOn b_lin (Icc 0 T) :=
    (matCLM (Cᵀ * Q⁻¹)).continuous.comp_continuousOn hy |>.neg
  obtain ⟨s, hs0, hs_sol, hs_uniq⟩ := existsUnique_linearVecODE_Icc hT hM_cont hb_cont s₀
  have hs_cont : ContinuousOn s (Icc 0 T) := fun t ht ↦ (hs_sol t ht).continuousWithinAt
  let g_r : ℝ → ℝ := fun τ ↦
    -(1 / 2 : ℝ) * ⟪s τ, matCLM R (s τ)⟫_ℝ + (1 / 2 : ℝ) * ⟪y τ, matCLM Q⁻¹ (y τ)⟫_ℝ
  have hg_cont : ContinuousOn g_r (Icc 0 T) :=
    (continuousOn_const.mul (hs_cont.inner ((matCLM R).continuous.comp_continuousOn hs_cont))).add
      (continuousOn_const.mul (hy.inner ((matCLM Q⁻¹).continuous.comp_continuousOn hy)))
  let r : ℝ → ℝ := fun t ↦ r₀ + ∫ τ in (0 : ℝ)..t, g_r τ
  have hr_sol : ∀ t ∈ Icc 0 T, HasDerivWithinAt r (g_r t) (Icc 0 T) t := by
    intro t ht
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hint : IntervalIntegrable g_r volume 0 T := hg_cont.intervalIntegrable_of_Icc hT
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
      (hint.mono_set hsub) (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont t ht)
    simpa only [r, zero_add] using (hasDerivWithinAt_const t (Icc 0 T) r₀).fun_add hftc
  have hs_sol' : ∀ t ∈ Icc 0 T, HasDerivWithinAt s
      (-(matCLM (Lamᵀ + P t * R) (s t)) - matCLM (Cᵀ * Q⁻¹) (y t)) (Icc 0 T) t := by
    intro t ht
    refine (hs_sol t ht).congr_deriv ?_
    simp only [M_lin, b_lin, matCLM_neg, neg_apply, sub_eq_add_neg]
  have huniq : ∀ P' s' r', P' 0 = P₀ → s' 0 = s₀ → r' 0 = r₀ →
      IsKBKRiccatiSystemOn Lam R Q C y P' s' r' (Icc 0 T) →
      EqOn P' P (Icc 0 T) ∧ EqOn s' s (Icc 0 T) ∧ EqOn r' r (Icc 0 T) := by
    intro P' s' r' hP'0 hs'0 hr'0 hsys'
    have hP_eq : EqOn P' P (Icc 0 T) := eqOn_Icc_of_isMatrixRiccatiSolOn
      continuousOn_const continuousOn_const hsys'.1 hP_sol (hP'0.trans hP0.symm)
    have hs'_deriv : ∀ t ∈ Icc 0 T,
        HasDerivWithinAt s' (matCLM (M_lin t) (s' t) + b_lin t) (Icc 0 T) t := by
      intro t ht
      refine (hsys'.2.1 t ht).congr_deriv ?_
      rw [hP_eq ht]
      simp only [M_lin, b_lin, matCLM_neg, neg_apply, sub_eq_add_neg]
    have hs_eq : EqOn s' s (Icc 0 T) := hs_uniq s' hs'0 hs'_deriv
    have hr_eq : EqOn r' r (Icc 0 T) := by
      intro t ht
      rcases eq_or_lt_of_le hT with rfl | hT_pos
      · have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [ht0, hr'0]; simp [r]
      · have hdiff_zero : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun u ↦ r' u - r u) 0 (Icc 0 T) τ := by
          intro τ hτ
          have h1 := hsys'.2.2 τ hτ
          have h2 := hr_sol τ hτ
          rw [hs_eq hτ] at h1
          simpa [g_r] using h1.fun_sub h2
        have hconst := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
          (fun τ hτ ↦ (hdiff_zero τ hτ).differentiableWithinAt)
          (fun τ hτ ↦ by
            have h1 := (hdiff_zero τ hτ).hasFDerivWithinAt
            rw [h1.fderivWithin (uniqueDiffOn_Icc hT_pos τ hτ)]
            simp)
          ht (left_mem_Icc.mpr hT)
        have h0 : r' 0 - r 0 = 0 := by simp [hr'0, r]
        linarith [hconst, h0]
    exact ⟨hP_eq, hs_eq, hr_eq⟩
  exact ⟨P, s, r, hP0, hs0, by simp [r], ⟨hP_sol, hs_sol', hr_sol⟩, hP_psd, hP_symm, huniq⟩

/-- Exact initial-condition matching for `blockLift`: setting `P₀ = diag(S₀⁻¹, 0)`,
`s₀ = (-S₀⁻¹ Φ(μ), 0)`, and `r₀ = (1/2) ⟪Φ(μ), S₀⁻¹ Φ(μ)⟫` yields
`V_{blockLift Φ q₁}(x, 0) = mortensenInitialCost (Φ μ) S₀ (Φ x)`. -/
theorem quadValueFunction_blockLift_zero {n m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {P : ℝ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin (n + m))} {r : ℝ → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀_symm : S₀.IsSymm) (hS₀_unit : IsUnit S₀)
    (μ x : EuclideanSpace ℝ (Fin n))
    (hP0 : P 0 = blockDiagMatrix S₀⁻¹ (0 : Matrix (Fin m) (Fin m) ℝ))
    (hs0 : s 0 = padZero (m := m) (-(matCLM S₀⁻¹ (Φ μ))))
    (hr0 : r 0 = (1 / 2 : ℝ) * ⟪Φ μ, matCLM S₀⁻¹ (Φ μ)⟫_ℝ) :
    quadValueFunction (blockLift Φ q₁) P s r x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x) := by
  have hS₀inv_symm : S₀⁻¹.IsSymm := by
    have _ : IsUnit S₀.det := (Matrix.isUnit_iff_isUnit_det S₀).mp hS₀_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS₀_symm.eq]
  have hadj : ⟪Φ μ, matCLM S₀⁻¹ (Φ x)⟫_ℝ = ⟪Φ x, matCLM S₀⁻¹ (Φ μ)⟫_ℝ := by
    conv_lhs => rw [← hS₀inv_symm.eq, ← matCLM_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hcomm : ⟪matCLM S₀⁻¹ (Φ μ), Φ x⟫_ℝ = ⟪Φ x, matCLM S₀⁻¹ (Φ μ)⟫_ℝ := real_inner_comm _ _
  have hquad : ⟪blockLift Φ q₁ x, matCLM (P 0) (blockLift Φ q₁ x)⟫_ℝ =
      ⟪Φ x, matCLM S₀⁻¹ (Φ x)⟫_ℝ := by
    rw [hP0, blockLift_apply, matCLM_blockDiagMatrix_blockPairCLM, inner_blockPairCLM,
      matCLM_zero, zero_apply, inner_zero_right, add_zero]
  have hlin : ⟪s 0, blockLift Φ q₁ x⟫_ℝ = ⟪-(matCLM S₀⁻¹ (Φ μ)), Φ x⟫_ℝ := by
    rw [hs0, inner_padZero_blockLift]
  rw [quadValueFunction_def, mortensenInitialCost_def, hquad, hlin, hr0]
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_neg_left, hadj, hcomm]
  ring

private lemma quadValueFunction_lifted_hjResidual {n N p : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {R : Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {LamBar RBar : Matrix (Fin N) (Fin N) ℝ} {CBar : Matrix (Fin p) (Fin N) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)} {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin N)} {r : ℝ → ℝ}
    (hΦBar_eig : ∀ x, DifferentiableAt ℝ ΦBar x ∧ fderiv ℝ ΦBar x (f x) = matCLM LamBar (ΦBar x))
    (hΦBar_cont : Continuous ΦBar) (hspan : ∀ x, h x = matCLM CBar (ΦBar x))
    (hQ_symm : Q.IsSymm) (hQ_unit : IsUnit Q) (hRBar_symm : RBar.IsSymm)
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hsys : IsKBKRiccatiSystemOn LamBar RBar Q CBar y P s r (Icc 0 T)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        quadValueFunction ΦBar P s r q.1 q.2) (univ ×ˢ Icc 0 T) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioc 0 T,
        ∃ (vt : ℝ) (gx : EuclideanSpace ℝ (Fin n)),
          HasDerivWithinAt (quadValueFunction ΦBar P s r x) vt (Icc 0 T) t ∧
          HasGradientAt (fun z ↦ quadValueFunction ΦBar P s r z t) gx x ∧
          vt + hjHamiltonian f h (fun z ↦ (koopmanMetricR1 R Φ z)⁻¹) Q y x gx t =
            (1 / 2 : ℝ) * ⟪matCLM (P t) (ΦBar x) + s t,
              matCLM (liftedMetricRBar R Φ ΦBar x - RBar) (matCLM (P t) (ΦBar x) + s t)⟫_ℝ := by
  have hQinv_symm : Q⁻¹.IsSymm := by
    have _ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hQ_symm.eq]
  have hP_cont : ContinuousOn P (Icc 0 T) := hsys.1.continuousOn
  have hs_cont : ContinuousOn s (Icc 0 T) := fun t ht ↦ (hsys.2.1 t ht).continuousWithinAt
  have hr_cont : ContinuousOn r (Icc 0 T) := fun t ht ↦ (hsys.2.2 t ht).continuousWithinAt
  refine ⟨?_, fun x t ht ↦ ?_⟩
  · have hΦ1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ ΦBar q.1) (univ ×ˢ Icc 0 T) :=
      (hΦBar_cont.comp continuous_fst).continuousOn
    have hP2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ P q.2) (univ ×ˢ Icc 0 T) :=
      hP_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hs2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ s q.2) (univ ×ˢ Icc 0 T) :=
      hs_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    have hr2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ r q.2) (univ ×ˢ Icc 0 T) :=
      hr_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
    exact ((continuousOn_const.mul
      (hΦ1.inner ((continuous_matCLM.comp_continuousOn hP2).clm_apply hΦ1))).add
      (hs2.inner hΦ1)).add hr2
  · have ht_Icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hPt := hP_symm t ht_Icc
    obtain ⟨hΦ_diff, heig_x⟩ := hΦBar_eig x
    have hPop := hsys.operator_hasDerivWithinAt_P ht_Icc
    let dtP : Matrix (Fin N) (Fin N) ℝ :=
      -LamBarᵀ * P t - P t * LamBar - P t * RBar * P t + CBarᵀ * Q⁻¹ * CBar
    let dts : EuclideanSpace ℝ (Fin N) :=
      -(matCLM (LamBarᵀ + P t * RBar) (s t)) - matCLM (CBarᵀ * Q⁻¹) (y t)
    let dtr : ℝ :=
      -(1 / 2 : ℝ) * ⟪s t, matCLM RBar (s t)⟫_ℝ + (1 / 2 : ℝ) * ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ
    let vt : ℝ := (1 / 2 : ℝ) * ⟪ΦBar x, matCLM dtP (ΦBar x)⟫_ℝ + ⟪dts, ΦBar x⟫_ℝ + dtr
    let gx : EuclideanSpace ℝ (Fin n) :=
      matCLM (jacobianMatrix ΦBar x)ᵀ (matCLM (P t) (ΦBar x) + s t)
    refine ⟨vt, gx, ?_, hasGradientAt_quadValueFunction r hPt hΦ_diff, ?_⟩
    · have hclmP : HasDerivWithinAt (fun τ ↦ matCLM (P τ) (ΦBar x))
          (matCLM dtP (ΦBar x)) (Icc 0 T) t := by
        simpa only [map_zero, add_zero] using
          hPop.clm_apply (hasDerivWithinAt_const t (Icc 0 T) (ΦBar x))
      have hquad : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ⟪ΦBar x, matCLM (P τ) (ΦBar x)⟫_ℝ)
          ((1 / 2 : ℝ) * ⟪ΦBar x, matCLM dtP (ΦBar x)⟫_ℝ) (Icc 0 T) t := by
        simpa only [inner_zero_left, add_zero] using
          ((hasDerivWithinAt_const t (Icc 0 T) (ΦBar x)).inner ℝ hclmP).const_mul (1 / 2 : ℝ)
      have hlin : HasDerivWithinAt (fun τ ↦ ⟪s τ, ΦBar x⟫_ℝ) ⟪dts, ΦBar x⟫_ℝ (Icc 0 T) t := by
        simpa only [inner_zero_right, zero_add] using
          (hsys.2.1 t ht_Icc).inner ℝ (hasDerivWithinAt_const t (Icc 0 T) (ΦBar x))
      exact (hquad.add hlin).add (hsys.2.2 t ht_Icc)
    · set z := ΦBar x; set Pz := matCLM (P t) z; set w := Pz + s t
      have hP_adj : (matCLM (P t)).adjoint = matCLM (P t) := by rw [matCLM_adjoint, hPt.eq]
      have hRBar_adj : (matCLM RBar).adjoint = matCLM RBar := by rw [matCLM_adjoint, hRBar_symm.eq]
      have hQinv_adj : (matCLM Q⁻¹).adjoint = matCLM Q⁻¹ := by rw [matCLM_adjoint, hQinv_symm.eq]
      have hdrift : ⟪gx, f x⟫_ℝ = ⟪w, matCLM LamBar z⟫_ℝ := by
        dsimp only [gx]
        rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left, matCLM_jacobianMatrix, heig_x]
      have hquad_term : ⟪gx, matCLM (koopmanMetricR1 R Φ x)⁻¹ gx⟫_ℝ =
          ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x) w⟫_ℝ := by
        dsimp only [gx]
        rw [liftedMetricRBar_def, matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
      have hsymm_Lam : ⟪z, matCLM (-LamBarᵀ * P t - P t * LamBar) z⟫_ℝ =
          -2 * ⟪Pz, matCLM LamBar z⟫_ℝ := by
        have h1 : ⟪z, matCLM (-LamBarᵀ * P t) z⟫_ℝ = -⟪Pz, matCLM LamBar z⟫_ℝ := by
          rw [matCLM_mul, ContinuousLinearMap.comp_apply, matCLM_neg, neg_apply, inner_neg_right,
            ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        have h2 : ⟪z, matCLM (P t * LamBar) z⟫_ℝ = ⟪Pz, matCLM LamBar z⟫_ℝ := by
          rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← hP_adj,
            ContinuousLinearMap.adjoint_inner_right]
        rw [matCLM_sub, sub_apply, inner_sub_right, h1, h2]; ring
      have hsymm_PRP : ⟪z, matCLM (P t * RBar * P t) z⟫_ℝ = ⟪Pz, matCLM RBar Pz⟫_ℝ := by
        rw [matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← hP_adj, ContinuousLinearMap.adjoint_inner_right, hP_adj]
      have hsymm_R : ⟪s t, matCLM RBar Pz⟫_ℝ = ⟪Pz, matCLM RBar (s t)⟫_ℝ := by
        rw [real_inner_comm, ← hRBar_adj, ContinuousLinearMap.adjoint_inner_left, hRBar_adj]
      have hPRs : ⟪matCLM (P t * RBar) (s t), z⟫_ℝ = ⟪Pz, matCLM RBar (s t)⟫_ℝ := by
        rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← hP_adj,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hLam_s : ⟪matCLM LamBarᵀ (s t), z⟫_ℝ = ⟪s t, matCLM LamBar z⟫_ℝ := by
        rw [← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have hCQC : ⟪z, matCLM (CBarᵀ * Q⁻¹ * CBar) z⟫_ℝ =
          ⟪matCLM CBar z, matCLM Q⁻¹ (matCLM CBar z)⟫_ℝ := by
        simp only [matCLM_mul, ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      have hCy : ⟪matCLM (CBarᵀ * Q⁻¹) (y t), z⟫_ℝ = ⟪matCLM CBar z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        rw [matCLM_mul, ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
          ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      have hyC : ⟪y t, matCLM Q⁻¹ (matCLM CBar z)⟫_ℝ = ⟪matCLM CBar z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        rw [← hQinv_adj, ContinuousLinearMap.adjoint_inner_right, real_inner_comm, hQinv_adj]
      have hdtP_val : ⟪z, matCLM dtP z⟫_ℝ = -2 * ⟪Pz, matCLM LamBar z⟫_ℝ - ⟪Pz, matCLM RBar Pz⟫_ℝ +
          ⟪matCLM CBar z, matCLM Q⁻¹ (matCLM CBar z)⟫_ℝ := by
        have h1 : matCLM dtP = matCLM (-LamBarᵀ * P t - P t * LamBar) -
            matCLM (P t * RBar * P t) + matCLM (CBarᵀ * Q⁻¹ * CBar) := by
          simp only [dtP, matCLM_add, matCLM_sub]
        rw [h1, add_apply, sub_apply, inner_add_right, inner_sub_right, hsymm_Lam, hsymm_PRP, hCQC]
      have hdts_val : ⟪dts, z⟫_ℝ = -⟪s t, matCLM LamBar z⟫_ℝ - ⟪Pz, matCLM RBar (s t)⟫_ℝ -
          ⟪matCLM CBar z, matCLM Q⁻¹ (y t)⟫_ℝ := by
        simp only [dts, matCLM_add, add_apply, inner_sub_left, inner_neg_left, inner_add_left,
          hLam_s, hPRs, hCy]; ring
      have hquad_exp : ⟪w, matCLM RBar w⟫_ℝ =
          ⟪Pz, matCLM RBar Pz⟫_ℝ + 2 * ⟪Pz, matCLM RBar (s t)⟫_ℝ + ⟪s t, matCLM RBar (s t)⟫_ℝ := by
        simp only [w, map_add, inner_add_left, inner_add_right, hsymm_R]; ring
      have hobs_exp : ⟪y t - matCLM CBar z, matCLM Q⁻¹ (y t - matCLM CBar z)⟫_ℝ =
          ⟪y t, matCLM Q⁻¹ (y t)⟫_ℝ - 2 * ⟪matCLM CBar z, matCLM Q⁻¹ (y t)⟫_ℝ +
            ⟪matCLM CBar z, matCLM Q⁻¹ (matCLM CBar z)⟫_ℝ := by
        simp only [map_sub, inner_sub_left, inner_sub_right, hyC]; ring
      have hdrift_exp : ⟪w, matCLM LamBar z⟫_ℝ =
          ⟪Pz, matCLM LamBar z⟫_ℝ + ⟪s t, matCLM LamBar z⟫_ℝ := by simp only [w, inner_add_left]
      have hdiff_mat : ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x - RBar) w⟫_ℝ =
          ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x) w⟫_ℝ - ⟪w, matCLM RBar w⟫_ℝ := by
        rw [matCLM_sub, sub_apply, inner_sub_right]
      rw [hjHamiltonian_def, hdrift, hquad_term, hspan x, hdrift_exp, hobs_exp, hdiff_mat]
      dsimp only [vt]; rw [hdtP_val, hdts_val]; dsimp only [dtr]; linarith [hquad_exp]

/-- **Theorem 6 (`\label{thm:lifted_bounds}`, general Loewner sandwich, Eqs. (64)–(68))**:
for any symmetric Loewner bounds `RBarMinus ≤_L barR(x) ≤_L RBarPlus`, the lifted KBK quadratic
value functions `V⁺` (using `RBarPlus`) and `V⁻` (using `RBarMinus`) are classical HJ sub- and
supersolutions and sandwich every Koopman-comparable Crandall–Lions viscosity solution `V`
(`IsKoopmanComparableOn ΦBar`) pointwise on `ℝⁿ × [0, T]`. -/
theorem theorem3_lifted_sandwich_general {n N p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ΦBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {LamBar RBarMinus RBarPlus : Matrix (Fin N) (Fin N) ℝ}
    {CBar : Matrix (Fin p) (Fin N) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)}
    {PPlus PMinus : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {sPlus sMinus : ℝ → EuclideanSpace ℝ (Fin N)}
    {rPlus rMinus : ℝ → ℝ}
    (hΦ_unit : ∀ x, IsUnit (jacobianMatrix Φ x))
    (hΦBar_eig : ∀ x, DifferentiableAt ℝ ΦBar x ∧ fderiv ℝ ΦBar x (f x) = matCLM LamBar (ΦBar x))
    (hΦBar_cont : Continuous ΦBar)
    (hspan : ∀ x, h x = matCLM CBar (ΦBar x))
    (hRMinus_symm : RBarMinus.IsSymm) (hRPlus_symm : RBarPlus.IsSymm)
    (hLoewner : ∀ x, loewnerLE RBarMinus (liftedMetricRBar R Φ ΦBar x) ∧
      loewnerLE (liftedMetricRBar R Φ ΦBar x) RBarPlus)
    (hPPlus_symm : ∀ t ∈ Icc 0 T, (PPlus t).IsSymm)
    (hsysPlus : IsKBKRiccatiSystemOn LamBar RBarPlus Q CBar y PPlus sPlus rPlus (Icc 0 T))
    (hPMinus_symm : ∀ t ∈ Icc 0 T, (PMinus t).IsSymm)
    (hsysMinus : IsKBKRiccatiSystemOn LamBar RBarMinus Q CBar y PMinus sMinus rMinus (Icc 0 T)) :
    IsClassicalHJSubsol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction ΦBar PPlus sPlus rPlus) ∧
    IsClassicalHJSupersol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction ΦBar PMinus sMinus rMinus) ∧
    (∀ V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T V →
      (∀ x, quadValueFunction ΦBar PPlus sPlus rPlus x 0 ≤ V x 0) →
      (∀ x, V x 0 ≤ quadValueFunction ΦBar PMinus sMinus rMinus x 0) →
      IsKoopmanComparableOn ΦBar (quadValueFunction ΦBar PPlus sPlus rPlus) V T →
      IsKoopmanComparableOn ΦBar V (quadValueFunction ΦBar PMinus sMinus rMinus) T →
      ∀ x, ∀ t ∈ Icc 0 T,
        quadValueFunction ΦBar PPlus sPlus rPlus x t ≤ V x t ∧
          V x t ≤ quadValueFunction ΦBar PMinus sMinus rMinus x t) := by
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  obtain ⟨hcontPlus, hresPlus⟩ := quadValueFunction_lifted_hjResidual (R := R) (Φ := Φ)
    hΦBar_eig hΦBar_cont hspan hQ_symm hQ.isUnit hRPlus_symm hPPlus_symm hsysPlus
  obtain ⟨hcontMinus, hresMinus⟩ := quadValueFunction_lifted_hjResidual (R := R) (Φ := Φ)
    hΦBar_eig hΦBar_cont hspan hQ_symm hQ.isUnit hRMinus_symm hPMinus_symm hsysMinus
  have hSub : IsClassicalHJSubsol
      (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction ΦBar PPlus sPlus rPlus) := by
    refine ⟨hcontPlus, fun x t ht ↦ ?_⟩
    obtain ⟨vt, gx, hdt, hdx, hres⟩ := hresPlus x t ht
    have hRbar_symm := isSymm_liftedMetricRBar hR_symm hR.isUnit ΦBar (hΦ_unit x)
    have hle := (loewnerLE_iff_inner hRbar_symm hRPlus_symm).mp (hLoewner x).2
      (matCLM (PPlus t) (ΦBar x) + sPlus t)
    rw [matCLM_sub, sub_apply, inner_sub_right] at hres
    exact ⟨vt, gx, hdt, hdx, by linarith⟩
  have hSup : IsClassicalHJSupersol
      (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
      (quadValueFunction ΦBar PMinus sMinus rMinus) := by
    refine ⟨hcontMinus, fun x t ht ↦ ?_⟩
    obtain ⟨vt, gx, hdt, hdx, hres⟩ := hresMinus x t ht
    have hRbar_symm := isSymm_liftedMetricRBar hR_symm hR.isUnit ΦBar (hΦ_unit x)
    have hge := (loewnerLE_iff_inner hRMinus_symm hRbar_symm).mp (hLoewner x).1
      (matCLM (PMinus t) (ΦBar x) + sMinus t)
    rw [matCLM_sub, sub_apply, inner_sub_right] at hres
    exact ⟨vt, gx, hdt, hdx, by linarith⟩
  have hM_psd : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).PosSemidef := fun x ↦
    (posDef_koopmanMetricR1 hR (hΦ_unit x)).inv.posSemidef
  have hM_symm : ∀ x, ((koopmanMetricR1 R Φ x)⁻¹).IsSymm := fun x ↦
    Matrix.isHermitian_iff_isSymm.mp (hM_psd x).isHermitian
  have hM_pull : ∀ x (w : EuclideanSpace ℝ (Fin N)),
      ⟪matCLM (jacobianMatrix ΦBar x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix ΦBar x)ᵀ w)⟫_ℝ ≤
        ‖matCLM RBarPlus‖ * ‖w‖ ^ 2 := fun x w ↦ by
    have heq : ⟪matCLM (jacobianMatrix ΦBar x)ᵀ w,
        matCLM (koopmanMetricR1 R Φ x)⁻¹ (matCLM (jacobianMatrix ΦBar x)ᵀ w)⟫_ℝ =
        ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x) w⟫_ℝ := by
      rw [liftedMetricRBar_def, matCLM_mul, matCLM_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← matCLM_adjoint,
        ContinuousLinearMap.adjoint_inner_left, matCLM_adjoint]
    have hRbar_symm := isSymm_liftedMetricRBar hR_symm hR.isUnit ΦBar (hΦ_unit x)
    have hle := (loewnerLE_iff_inner hRbar_symm hRPlus_symm).mp (hLoewner x).2 w
    rw [heq]
    calc ⟪w, matCLM (liftedMetricRBar R Φ ΦBar x) w⟫_ℝ
        ≤ ⟪w, matCLM RBarPlus w⟫_ℝ := hle
      _ ≤ |⟪w, matCLM RBarPlus w⟫_ℝ| := le_abs_self _
      _ ≤ ‖w‖ * ‖matCLM RBarPlus w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖matCLM RBarPlus‖ * ‖w‖) := by gcongr; exact (matCLM RBarPlus).le_opNorm _
      _ = ‖matCLM RBarPlus‖ * ‖w‖ ^ 2 := by ring
  obtain ⟨cPP, cSP, hcPP, hcSP, hgradPlus⟩ := exists_grad_linear_growth_quadValueFunction_add hT
    rPlus (fun _ ↦ 0) (fun x ↦ (hΦBar_eig x).1) hsysPlus.1.continuousOn
    (fun t ht ↦ (hsysPlus.2.1 t ht).continuousWithinAt) hPPlus_symm
  obtain ⟨cPM, cSM, hcPM, hcSM, hgradMinus⟩ := exists_grad_linear_growth_quadValueFunction_add hT
    rMinus (fun _ ↦ 0) (fun x ↦ (hΦBar_eig x).1) hsysMinus.1.continuousOn
    (fun t ht ↦ (hsysMinus.2.1 t ht).continuousWithinAt) hPMinus_symm
  refine ⟨hSub, hSup, fun V hV h0_plus h0_minus hcomp_plus hcomp_minus x t ht ↦ ?_⟩
  exact ⟨comparison_classicalSubsol_viscositySupersol_of_koopmanGrowth hSub hV.2 h0_plus
      hM_symm hM_psd hΦBar_eig hΦBar_cont (norm_nonneg _) hcPP hcSP hM_pull
      (fun z τ hτ gx hgx ↦ hgradPlus z τ hτ gx (by simpa only [add_zero] using hgx))
      hcomp_plus x t ht,
    comparison_viscositySubsol_classicalSupersol_of_koopmanGrowth hV.1 hSup h0_minus
      hM_symm hM_psd hΦBar_eig hΦBar_cont (norm_nonneg _) hcPM hcSM hM_pull
      (fun z τ hτ gx hgx ↦ hgradMinus z τ hτ gx (by simpa only [add_zero] using hgx))
      hcomp_minus x t ht⟩

/-- **Sharp Theorem 6 for `blockLift` in any dimension `N = n + m`**:
using the globally valid Loewner bounds `RBarMinus = 0` and `RBarPlus = λ_max(R) (1 + L²) I_{n + m}`
together with `P₀ = diag(S₀⁻¹, 0)`, constructs `(P^±, s^±, r^±)` matching
`mortensenInitialCost (Φ μ) S₀ (Φ x)` exactly at `t = 0` and proves the full pointwise
value-function sandwich for every `IsKoopmanComparableOn (blockLift Φ q₁)` viscosity solution. -/
theorem theorem3_lifted_sandwich_sharp {n m p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {LamBar : Matrix (Fin (n + m)) (Fin (n + m)) ℝ} {CBar : Matrix (Fin p) (Fin (n + m)) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin p)} (hy : ContinuousOn y (Icc 0 T))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {L : ℝ}
    (hΦ_diff : ∀ x, DifferentiableAt ℝ Φ x) (hΦ_unit : ∀ x, IsUnit (jacobianMatrix Φ x))
    (hq₁_diff : ∀ x, DifferentiableAt ℝ q₁ (Φ x))
    (hq₁_bound : ∀ x, ‖matCLM (jacobianMatrix q₁ (Φ x))‖ ≤ L)
    (hLam : ∀ x, fderiv ℝ (blockLift Φ q₁) x (f x) = matCLM LamBar (blockLift Φ q₁ x))
    (hspan : ∀ x, h x = matCLM CBar (blockLift Φ q₁ x)) :
    let ΦBar := blockLift Φ q₁
    let RBarPlus : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
      (maxEigenvalue R * (1 + L ^ 2)) • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    let RBarMinus : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := 0
    ∃ (PPlus PMinus : ℝ → Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
      (sPlus sMinus : ℝ → EuclideanSpace ℝ (Fin (n + m))) (rPlus rMinus : ℝ → ℝ),
      IsKBKRiccatiSystemOn LamBar RBarPlus Q CBar y PPlus sPlus rPlus (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (PPlus t).PosSemidef) ∧
      IsKBKRiccatiSystemOn LamBar RBarMinus Q CBar y PMinus sMinus rMinus (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (PMinus t).PosSemidef) ∧
      (∀ x, quadValueFunction ΦBar PPlus sPlus rPlus x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) ∧
      (∀ x, quadValueFunction ΦBar PMinus sMinus rMinus x 0 =
        mortensenInitialCost (Φ μ) S₀ (Φ x)) ∧
      IsClassicalHJSubsol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
        (quadValueFunction ΦBar PPlus sPlus rPlus) ∧
      IsClassicalHJSupersol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
        (quadValueFunction ΦBar PMinus sMinus rMinus) ∧
      (∀ V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T V →
        (∀ x, V x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) →
        IsKoopmanComparableOn ΦBar (quadValueFunction ΦBar PPlus sPlus rPlus) V T →
        IsKoopmanComparableOn ΦBar V (quadValueFunction ΦBar PMinus sMinus rMinus) T →
        ∀ x, ∀ t ∈ Icc 0 T,
          quadValueFunction ΦBar PPlus sPlus rPlus x t ≤ V x t ∧
            V x t ≤ quadValueFunction ΦBar PMinus sMinus rMinus x t) := by
  intro ΦBar RBarPlus RBarMinus
  have hRPlus_psd : RBarPlus.PosSemidef := posSemidef_smul_nonneg
    (posDef_one_fin (n + m)).posSemidef (mul_nonneg (maxEigenvalue_nonneg_of_posDef hR)
      (by positivity))
  let P₀ : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
    blockDiagMatrix S₀⁻¹ (0 : Matrix (Fin m) (Fin m) ℝ)
  let s₀ : EuclideanSpace ℝ (Fin (n + m)) := padZero (m := m) (-(matCLM S₀⁻¹ (Φ μ)))
  let r₀ : ℝ := (1 / 2 : ℝ) * ⟪Φ μ, matCLM S₀⁻¹ (Φ μ)⟫_ℝ
  have hP₀_psd : P₀.PosSemidef := blockDiagMatrix_posSemidef hS₀.inv.posSemidef .zero
  obtain ⟨PPlus, sPlus, rPlus, hPP0, hsP0, hrP0, hsysPlus, hPP_psd, hPP_symm, _⟩ :=
    exists_kbkRiccatiSystem_posSemidef_Icc hT LamBar hRPlus_psd hQ CBar hy hP₀_psd s₀ r₀
  obtain ⟨PMinus, sMinus, rMinus, hPM0, hsM0, hrM0, hsysMinus, hPM_psd, hPM_symm, _⟩ :=
    exists_kbkRiccatiSystem_posSemidef_Icc hT LamBar Matrix.PosSemidef.zero hQ CBar hy hP₀_psd s₀ r₀
  have hΦBar_eig :
      ∀ x, DifferentiableAt ℝ ΦBar x ∧ fderiv ℝ ΦBar x (f x) = matCLM LamBar (ΦBar x) :=
    fun x ↦ ⟨differentiableAt_blockLift (hΦ_diff x) (hq₁_diff x), hLam x⟩
  have hΦBar_cont : Continuous ΦBar := continuous_iff_continuousAt.mpr fun x ↦
    continuousAt_blockLift (hΦ_diff x).continuousAt (hq₁_diff x).continuousAt
  have hLoewner : ∀ x, loewnerLE RBarMinus (liftedMetricRBar R Φ ΦBar x) ∧
      loewnerLE (liftedMetricRBar R Φ ΦBar x) RBarPlus := fun x ↦
    ⟨loewnerLE_zero_liftedMetricRBar hR.posSemidef hR.isUnit Φ ΦBar (hΦ_unit x),
     liftedMetricRBar_le_upper hR (hΦ_unit x) (hΦ_diff x) (hq₁_diff x) (hq₁_bound x)⟩
  obtain ⟨hSub, hSup, hSand⟩ := theorem3_lifted_sandwich_general hT hR hQ hΦ_unit hΦBar_eig
    hΦBar_cont hspan Matrix.isSymm_zero (Matrix.isSymm_one.smul _) hLoewner hPP_symm hsysPlus
    hPM_symm hsysMinus
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hinitPlus : ∀ x, quadValueFunction ΦBar PPlus sPlus rPlus x 0 =
      mortensenInitialCost (Φ μ) S₀ (Φ x) :=
    fun x ↦ quadValueFunction_blockLift_zero hS₀_symm hS₀.isUnit μ x hPP0 hsP0 hrP0
  have hinitMinus : ∀ x, quadValueFunction ΦBar PMinus sMinus rMinus x 0 =
      mortensenInitialCost (Φ μ) S₀ (Φ x) :=
    fun x ↦ quadValueFunction_blockLift_zero hS₀_symm hS₀.isUnit μ x hPM0 hsM0 hrM0
  exact ⟨PPlus, PMinus, sPlus, sMinus, rPlus, rMinus, hsysPlus, hPP_psd, hsysMinus, hPM_psd,
    hinitPlus, hinitMinus, hSub, hSup, fun V hV hV0 hcompP hcompM x t ht ↦
      hSand V hV (fun z ↦ (hinitPlus z).trans (hV0 z).symm |>.le)
        (fun z ↦ (hV0 z).trans (hinitMinus z).symm |>.le) hcompP hcompM x t ht⟩

/-- **Equidimensional Theorem 6 (`\label{thm:lifted_bounds}`, `N = n`, `ΦBar = Φ`)**: when no
auxiliary coordinates are added, `barR(x) = R`, so the lower bound `RBarMinus = λ_min(R) I_n`
holds alongside `RBarPlus = λ_max(R) I_n`, yielding strictly positive-definite `(P^±)` and a
pointwise sandwich for every `IsKoopmanComparableOn Φ` viscosity solution. -/
theorem theorem3_lifted_bounds_eqdim {n p : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Lam : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    {C : Matrix (Fin p) (Fin n) ℝ} {y : ℝ → EuclideanSpace ℝ (Fin p)}
    (hy : ContinuousOn y (Icc 0 T))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (μ : EuclideanSpace ℝ (Fin n))
    (hspan : IsInEigenfunctionSpanOn Φ h Set.univ C)
    (heig : IsKoopmanPrincipalEigOn f Set.univ Lam Φ)
    (hΦ_unit : ∀ x, IsUnit (jacobianMatrix Φ x)) :
    let RBarPlus : Matrix (Fin n) (Fin n) ℝ := maxEigenvalue R • (1 : Matrix (Fin n) (Fin n) ℝ)
    let RBarMinus : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.minEigenvalue R • (1 : Matrix (Fin n) (Fin n) ℝ)
    ∃ (PPlus PMinus : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (sPlus sMinus : ℝ → EuclideanSpace ℝ (Fin n)) (rPlus rMinus : ℝ → ℝ),
      IsKBKRiccatiSystemOn Lam RBarPlus Q C y PPlus sPlus rPlus (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (PPlus t).PosDef) ∧
      IsKBKRiccatiSystemOn Lam RBarMinus Q C y PMinus sMinus rMinus (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (PMinus t).PosDef) ∧
      (∀ x, quadValueFunction Φ PPlus sPlus rPlus x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) ∧
      (∀ x, quadValueFunction Φ PMinus sMinus rMinus x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) ∧
      IsClassicalHJSubsol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
        (quadValueFunction Φ PPlus sPlus rPlus) ∧
      IsClassicalHJSupersol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T
        (quadValueFunction Φ PMinus sMinus rMinus) ∧
      (∀ V : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        IsViscosityHJSol (hjHamiltonian f h (fun x ↦ (koopmanMetricR1 R Φ x)⁻¹) Q y) T V →
        (∀ x, V x 0 = mortensenInitialCost (Φ μ) S₀ (Φ x)) →
        IsKoopmanComparableOn Φ (quadValueFunction Φ PPlus sPlus rPlus) V T →
        IsKoopmanComparableOn Φ V (quadValueFunction Φ PMinus sMinus rMinus) T →
        ∀ x, ∀ t ∈ Icc 0 T,
          quadValueFunction Φ PPlus sPlus rPlus x t ≤ V x t ∧
            V x t ≤ quadValueFunction Φ PMinus sMinus rMinus x t) := by
  intro RBarPlus RBarMinus
  have hRPlus_psd : RBarPlus.PosSemidef :=
    posSemidef_smul_nonneg (posDef_one_fin n).posSemidef (maxEigenvalue_nonneg_of_posDef hR)
  have hRMinus_psd : RBarMinus.PosSemidef :=
    posSemidef_smul_nonneg (posDef_one_fin n).posSemidef (minEigenvalue_nonneg_of_posDef hR)
  obtain ⟨PPlus, sPlus, rPlus, hPP0, hsP0, hrP0, hsysPlus, hPP_pd, hPP_symm, _⟩ :=
    existsUnique_kbkRiccatiSystem_Icc hT Lam hRPlus_psd hQ C hy hS₀ (Φ μ)
  obtain ⟨PMinus, sMinus, rMinus, hPM0, hsM0, hrM0, hsysMinus, hPM_pd, hPM_symm, _⟩ :=
    existsUnique_kbkRiccatiSystem_Icc hT Lam hRMinus_psd hQ C hy hS₀ (Φ μ)
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hΦ_eig : ∀ x, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = matCLM Lam (Φ x) :=
    fun x ↦ (isKoopmanPrincipalEigOn_iff.mp heig) x (mem_univ x)
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ_eig x).1.continuousAt
  have hspan' : ∀ x, h x = matCLM C (Φ x) := fun x ↦ (isInEigenfunctionSpanOn_iff.mp hspan) x ⟨⟩
  have hLoewner : ∀ x, loewnerLE RBarMinus (liftedMetricRBar R Φ Φ x) ∧
      loewnerLE (liftedMetricRBar R Φ Φ x) RBarPlus := fun x ↦ by
    rw [liftedMetricRBar_def, jacobian_mul_koopmanMetricR1_inv_mul_transpose hR.isUnit (hΦ_unit x)]
    exact ⟨loewnerLE_minEigenvalue_smul_one hR_symm, loewnerLE_maxEigenvalue_smul_one hR_symm⟩
  obtain ⟨hSub, hSup, hSand⟩ := theorem3_lifted_sandwich_general hT hR hQ hΦ_unit hΦ_eig
    hΦ_cont hspan' (Matrix.isSymm_one.smul _) (Matrix.isSymm_one.smul _) hLoewner hPP_symm
    hsysPlus hPM_symm hsysMinus
  have hS₀_symm : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  have hinitPlus : ∀ x, quadValueFunction Φ PPlus sPlus rPlus x 0 =
      mortensenInitialCost (Φ μ) S₀ (Φ x) :=
    fun x ↦ quadValueFunction_zero hS₀_symm hS₀.isUnit μ x hPP0 hsP0 hrP0
  have hinitMinus : ∀ x, quadValueFunction Φ PMinus sMinus rMinus x 0 =
      mortensenInitialCost (Φ μ) S₀ (Φ x) :=
    fun x ↦ quadValueFunction_zero hS₀_symm hS₀.isUnit μ x hPM0 hsM0 hrM0
  exact ⟨PPlus, PMinus, sPlus, sMinus, rPlus, rMinus, hsysPlus, hPP_pd, hsysMinus, hPM_pd,
    hinitPlus, hinitMinus, hSub, hSup, fun V hV hV0 hcompP hcompM x t ht ↦
      hSand V hV (fun z ↦ (hinitPlus z).trans (hV0 z).symm |>.le)
        (fun z ↦ (hV0 z).trans (hinitMinus z).symm |>.le) hcompP hcompM x t ht⟩

end LiftedTheorem3

end Papers.arxiv_2606_30487
