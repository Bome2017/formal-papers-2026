/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2604_25631.StatisticalPAC
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Application to Gate-Based Quantum Learning Models and Non-Vacuity Witnesses

This module formalizes Section 8 (`sec:quantum`, "Application to Quantum Learning Models") of
Nair & Ferrie, *Local tensor-train surrogates for quantum learning models* (`arXiv:2604.25631`),
and provides concrete non-degenerate intended-domain joint-hypothesis non-vacuity witnesses for the
main LTTS guarantees.

## Main definitions

- `opNorm`: spectral / $\ell^2$ operator norm $\|O\|_\infty$ of a complex $D \times D$ matrix.
- `QuantumGate`: a data-encoding unitary gate $e^{-i x_j H} W$ with Hermitian generator $H$ and
  optional static unitary $W$.
- `QuantumLearningModel`: finite-dimensional gate-based quantum learning model with initial density
  matrix $\rho$ ($\rho \succeq 0$, $\mathrm{Tr}(\rho) = 1$), Hermitian observable $O$, and finite
  circuit of data-encoding gates, outputting
  $g(x) = \mathrm{Tr}(O\, U(x)\,\rho\, U(x)^\dagger)$.

## Main results

- `QuantumLearningModel.unitary_mem_unitary`: $U(x)$ is unitary for every $x \in \mathbb{R}^N$.
- `QuantumLearningModel.trace_im_eq_zero`: the expectation value trace is purely real.
- `QuantumLearningModel.contDiff_expectation`: $x \mapsto g(x)$ is real-analytic ($C^\omega$),
  hence $C^{p+1}$ on every compact patch $\mathcal{B}(x_0, r)$ (`ass:smooth`).
- `QuantumLearningModel.abs_expectation_le_opNorm`: $|g(x)| \le \|O\|_\infty$ for all $x$.
- `QuantumLearningModel.toLocalRegressionModel`: finite-shot estimation ($|Y| \le \|O\|_\infty$)
  yields a `LocalRegressionModel` (`ass:regression`) with $G_{\max} = \|O\|_\infty$,
  $\sigma = 2\|O\|_\infty$, and $Y_{\max} = 3\|O\|_\infty$.
- `QuantumLearningModel.ltts_risk_bound` and `QuantumLearningModel.ltts_sample_complexity`:
  end-to-end instantiation of Theorem `thm:local_ltts` for gate-based quantum learning models.
- `quantum_ltts_nonvacuous`: concrete non-degenerate 2-input, 1-qubit Pauli-rotation quantum model
  with nonzero symmetric bounded noise jointly witnessing all hypotheses of the headline theorems.
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators ComplexOrder ENNReal Matrix Topology
open MeasureTheory ProbabilityTheory

/-! ### Operator Norm and Matrix Exponential Helpers -/

/-- Spectral / $\ell^2$ operator norm $\|A\|_\infty$ of a complex $D \times D$ matrix, defined
via Mathlib's `Matrix.toEuclideanCLM` isomorphism to endomorphisms of `EuclideanSpace ℂ (Fin D)`.
-/
noncomputable def opNorm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) A‖

lemma opNorm_nonneg {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ opNorm A :=
  norm_nonneg _

open scoped Matrix.Norms.L2Operator in
lemma opNorm_eq_l2_opNorm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    opNorm A = ‖A‖ :=
  (Matrix.cstar_norm_def A).symm

open scoped Matrix.Norms.L2Operator in
/-- Every unitary matrix has $\ell^2$ operator norm at most $1$. -/
private lemma l2_opNorm_le_one_of_unitary {D : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    ‖U‖ ≤ 1 := by
  have hmul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, hmul]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U, sq_nonneg (‖U‖ - 1)]

/-- The matrix exponential `exp (-i θ H)` of a Hermitian matrix `H` at a real angle `θ` is
unitary. -/
private lemma exp_neg_I_smul_mem_unitary {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (θ : ℝ) :
    NormedSpace.exp ((-(Complex.I * (θ : ℂ))) • H) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  open Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin D) (Fin D) ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℂ) := TauCeti.normedAlgebraRatOfReal
  let X : Matrix (Fin D) (Fin D) ℂ := (-(Complex.I * (θ : ℂ))) • H
  have hstarX : star X = -X := by
    change ((-(Complex.I * (θ : ℂ))) • H)ᴴ = -((-(Complex.I * (θ : ℂ))) • H)
    rw [Matrix.conjTranspose_smul, hH.eq]
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hstarExp : star (NormedSpace.exp X) = NormedSpace.exp (-X) := by
    rw [NormedSpace.star_exp, hstarX]
  have hcomm : Commute X (-X) := Commute.neg_right (Commute.refl X)
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp X * star (NormedSpace.exp X) = 1
  rw [hstarExp, ← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-! ### Section 8: Gate-Based Quantum Learning Models -/

/-- A single gate in a data-encoding quantum circuit on $D$-dimensional Hilbert space
$\mathbb{C}^D$ with $N$ classical inputs: $x \mapsto e^{-i x_j H} W$, where $H$ is Hermitian and
$W \in U(D)$ is an optional static unitary (taking $W = I$ yields a pure data-encoding rotation).
-/
structure QuantumGate (N D : ℕ) where
  /-- Classical input coordinate index $j \in \{0, \dots, N - 1\}$. -/
  coord : Fin N
  /-- Finite-dimensional Hermitian generator $H_{j,\ell}$. -/
  generator : Matrix (Fin D) (Fin D) ℂ
  /-- Hermiticity of the generator $H_{j,\ell}^\dagger = H_{j,\ell}$. -/
  isHermitian_generator : generator.IsHermitian
  /-- Static (data-independent) unitary gate $W_\ell \in U(D)$. -/
  fixed : Matrix (Fin D) (Fin D) ℂ
  /-- Unitarity of the static gate $W_\ell$. -/
  fixed_mem_unitary : fixed ∈ Matrix.unitaryGroup (Fin D) ℂ

/-- Evaluate a single gate `G` at classical input `x ∈ ℝ^N`:
$G(x) = e^{-i x_j H} W$. -/
noncomputable def QuantumGate.eval {N D : ℕ} (G : QuantumGate N D) (x : Fin N → ℝ) :
    Matrix (Fin D) (Fin D) ℂ :=
  NormedSpace.exp ((-(Complex.I * (x G.coord : ℂ))) • G.generator) * G.fixed

/-- Every data-encoding quantum gate evaluates to a unitary matrix. -/
theorem QuantumGate.eval_mem_unitary {N D : ℕ} (G : QuantumGate N D) (x : Fin N → ℝ) :
    G.eval x ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  Submonoid.mul_mem _ (exp_neg_I_smul_mem_unitary G.isHermitian_generator (x G.coord))
    G.fixed_mem_unitary

/-- A finite-dimensional gate-based quantum learning model (Section `sec:quantum`), consisting of
an initial quantum state (density matrix) $\rho \succeq 0$ with $\mathrm{Tr}(\rho) = 1$, a
Hermitian observable $O$, and a finite sequence of data-encoding unitary gates. -/
structure QuantumLearningModel (N D : ℕ) where
  /-- Initial quantum state (density matrix) $\rho$. -/
  state : Matrix (Fin D) (Fin D) ℂ
  /-- Positive semidefiniteness $\rho \succeq 0$. -/
  state_posSemidef : state.PosSemidef
  /-- Unit trace $\mathrm{Tr}(\rho) = 1$. -/
  state_trace : state.trace = 1
  /-- Bounded Hermitian observable $O$. -/
  observable : Matrix (Fin D) (Fin D) ℂ
  /-- Hermiticity $O^\dagger = O$. -/
  observable_isHermitian : observable.IsHermitian
  /-- Finite circuit of data-encoding and hybrid unitary gates. -/
  gates : List (QuantumGate N D)

/-- Data-dependent circuit unitary $U(x) = \prod_\ell G_\ell(x)$. -/
noncomputable def QuantumLearningModel.unitary {N D : ℕ} (Q : QuantumLearningModel N D)
    (x : Fin N → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  (Q.gates.map fun G ↦ G.eval x).prod

/-- Quantum learning model expectation value
$g(x) = \mathrm{Re}\,\mathrm{Tr}(O\, U(x)\,\rho\, U(x)^\dagger)$.
By `QuantumLearningModel.trace_im_eq_zero`, the complex trace is already purely real. -/
noncomputable def QuantumLearningModel.expectation {N D : ℕ} (Q : QuantumLearningModel N D)
    (x : Fin N → ℝ) : ℝ :=
  (Q.observable * (Q.unitary x * Q.state * (Q.unitary x)ᴴ)).trace.re

/-- The circuit operator $U(x)$ is unitary for every classical input $x \in \mathbb{R}^N$. -/
theorem QuantumLearningModel.unitary_mem_unitary {N D : ℕ} (Q : QuantumLearningModel N D)
    (x : Fin N → ℝ) :
    Q.unitary x ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  unfold QuantumLearningModel.unitary
  refine Submonoid.list_prod_mem _ fun A hA ↦ ?_
  obtain ⟨G, _, rfl⟩ := List.mem_map.mp hA
  exact G.eval_mem_unitary x

/-- The complex trace $\mathrm{Tr}(O\, U(x)\,\rho\, U(x)^\dagger)$ has zero imaginary part, so
`Q.expectation x` equals the exact trace. -/
theorem QuantumLearningModel.trace_im_eq_zero {N D : ℕ} (Q : QuantumLearningModel N D)
    (x : Fin N → ℝ) :
    (Q.observable * (Q.unitary x * Q.state * (Q.unitary x)ᴴ)).trace.im = 0 := by
  let σ : Matrix (Fin D) (Fin D) ℂ := Q.unitary x * Q.state * (Q.unitary x)ᴴ
  have hσH : σ.IsHermitian := (Q.state_posSemidef.mul_mul_conjTranspose_same (Q.unitary x)).1
  have hconj : star (Q.observable * σ).trace = (Q.observable * σ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hσH.eq, Q.observable_isHermitian.eq,
      Matrix.trace_mul_comm]
  have him : -(Q.observable * σ).trace.im = (Q.observable * σ).trace.im := by
    have := congrArg Complex.im hconj
    simpa using this
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Real-analyticity ($C^\omega$) of a single gate `x ↦ G.eval x`. -/
private lemma contDiff_quantumGate_eval {N D : ℕ} (G : QuantumGate N D) :
    let _ : NormedAlgebra ℝ (Matrix (Fin D) (Fin D) ℂ) := Matrix.l2OpNormedAlgebraReal
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ G.eval x) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin D) (Fin D) ℂ) := Matrix.l2OpNormedAlgebraReal
  have heq : (fun x : Fin N → ℝ ↦ G.eval x) =
      fun x ↦ NormedSpace.exp ((x G.coord) • ((-Complex.I) • G.generator)) * G.fixed := by
    funext x
    unfold QuantumGate.eval
    have hsm : (-(Complex.I * (x G.coord : ℂ))) • G.generator =
        (x G.coord) • ((-Complex.I) • G.generator) := by
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [hsm]
  rw [heq]
  have hexp : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun t : ℝ ↦ NormedSpace.exp (t • ((-Complex.I) • G.generator))) :=
    TauCeti.contDiff_exp_smul ((-Complex.I) • G.generator)
  have hcoord : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ x G.coord) :=
    contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) G.coord
  exact (hexp.comp hcoord).mul contDiff_const

/-- **Section `sec:quantum` (Real-analyticity of gate-based quantum models)**:
For any finite-dimensional gate-based quantum learning model $Q$, the expectation value
$g(x) = \mathrm{Tr}(O\, U(x)\,\rho\, U(x)^\dagger)$ is real-analytic ($C^\omega$) on $\mathbb{R}^N$.
-/
theorem QuantumLearningModel.contDiff_expectation {N D : ℕ} (Q : QuantumLearningModel N D) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) Q.expectation := by
  open Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin D) (Fin D) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hU : ContDiff ℝ (⊤ : WithTop ℕ∞) Q.unitary := by
    unfold QuantumLearningModel.unitary
    suffices ∀ L : List (QuantumGate N D),
        ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ (L.map fun G ↦ G.eval x).prod) from
      this Q.gates
    intro L
    induction L with
    | nil =>
      simpa using (contDiff_const :
        ContDiff ℝ (⊤ : WithTop ℕ∞) (fun _ : Fin N → ℝ ↦ (1 : Matrix (Fin D) (Fin D) ℂ)))
    | cons G Gs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (contDiff_quantumGate_eval G).mul ih
  let conjTransL : Matrix (Fin D) (Fin D) ℂ →L[ℝ] Matrix (Fin D) (Fin D) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul,
            RCLike.real_smul_eq_coe_smul (K := ℂ)]
          simp [Complex.conj_ofReal] }
  let traceReL : Matrix (Fin D) (Fin D) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.trace.re
        map_add' := fun A B ↦ by simp [Matrix.trace_add]
        map_smul' := fun r A ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.trace_smul]
          simp }
  have hUconj : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ (Q.unitary x)ᴴ) :=
    conjTransL.contDiff.comp hU
  have hprod : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin N → ℝ ↦
      Q.observable * (Q.unitary x * Q.state * (Q.unitary x)ᴴ)) :=
    contDiff_const.mul ((hU.mul contDiff_const).mul hUconj)
  exact traceReL.contDiff.comp hprod

/-- **Section `sec:quantum` ($C^{p+1}$ local smoothness, Definition `ass:smooth`)**:
For every degree $p \in \mathbb{N}$, center $x_0 \in \mathbb{R}^N$, and radius $r > 0$,
$g \in C^{p+1}(\mathcal{B}(x_0, r))$. -/
theorem QuantumLearningModel.contDiffOn_expectation {N D : ℕ} (Q : QuantumLearningModel N D)
    (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) :
    ContDiffOn ℝ (p + 1) Q.expectation (patch x₀ r) :=
  (Q.contDiff_expectation.of_le le_top).contDiffOn

/-- **Section `sec:quantum` (Operator-norm bound $|g(x)| \le \|O\|_\infty$)**:
For every classical input $x \in \mathbb{R}^N$, the expectation value of a gate-based quantum
learning model satisfies $|g(x)| \le \|O\|_\infty$. -/
theorem QuantumLearningModel.abs_expectation_le_opNorm {N D : ℕ} (Q : QuantumLearningModel N D)
    (x : Fin N → ℝ) :
    |Q.expectation x| ≤ opNorm Q.observable := by
  open Matrix.Norms.L2Operator in
  rw [opNorm_eq_l2_opNorm]
  let U := Q.unitary x
  have hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ := Q.unitary_mem_unitary x
  let σ : Matrix (Fin D) (Fin D) ℂ := U * Q.state * Uᴴ
  have hσ_psd : σ.PosSemidef := Q.state_posSemidef.mul_mul_conjTranspose_same U
  have hσ_tr : σ.trace = 1 := by
    calc σ.trace = (Uᴴ * U * Q.state).trace := by
          dsimp only [σ]
          rw [Matrix.trace_mul_cycle]
      _ = Q.state.trace := by
          have hUu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
          rw [hUu, one_mul]
      _ = 1 := Q.state_trace
  let W : Matrix (Fin D) (Fin D) ℂ := hσ_psd.1.eigenvectorUnitary
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin D) ℂ := hσ_psd.1.eigenvectorUnitary.2
  let lam : Fin D → ℝ := hσ_psd.1.eigenvalues
  have hlam_nn : ∀ k : Fin D, 0 ≤ lam k := fun k ↦ hσ_psd.eigenvalues_nonneg k
  have hlam_sum : ∑ k : Fin D, lam k = 1 := by
    have htr := hσ_psd.1.trace_eq_sum_eigenvalues
    rw [hσ_tr] at htr
    have hre := congrArg Complex.re htr
    simpa [lam] using hre.symm
  have hspec : σ = W * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * Wᴴ := by
    simpa [W, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hσ_psd.1.spectral_theorem
  have htr_eq : (Q.observable * σ).trace =
      ∑ k : Fin D, (Wᴴ * Q.observable * W) k k * (lam k : ℂ) := by
    calc (Q.observable * σ).trace
        = (Q.observable * (W * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * Wᴴ)).trace := by
            rw [hspec]
      _ = ((Q.observable * W) * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * Wᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Wᴴ * (Q.observable * W) * Matrix.diagonal (fun k ↦ (lam k : ℂ))).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = ((Wᴴ * Q.observable * W) * Matrix.diagonal (fun k ↦ (lam k : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin D, (Wᴴ * Q.observable * W) k k * (lam k : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have hexp_eq : Q.expectation x = ∑ k : Fin D, lam k * ((Wᴴ * Q.observable * W) k k).re := by
    unfold QuantumLearningModel.expectation
    change (Q.observable * σ).trace.re = _
    rw [htr_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hW_norm : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_unitary hW_mem
  have hconj_norm : ‖Wᴴ * Q.observable * W‖ ≤ ‖Q.observable‖ := by
    calc ‖Wᴴ * Q.observable * W‖
        ≤ ‖Wᴴ * Q.observable‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Wᴴ‖ * ‖Q.observable‖) * ‖W‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖W‖ * ‖Q.observable‖) * ‖W‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ (1 * ‖Q.observable‖) * 1 := by
          have h1 : ‖W‖ * ‖Q.observable‖ ≤ 1 * ‖Q.observable‖ :=
            mul_le_mul_of_nonneg_right hW_norm (norm_nonneg _)
          exact mul_le_mul h1 hW_norm (norm_nonneg _) (by positivity)
      _ = ‖Q.observable‖ := by ring
  rw [hexp_eq]
  calc |∑ k : Fin D, lam k * ((Wᴴ * Q.observable * W) k k).re|
      ≤ ∑ k : Fin D, |lam k * ((Wᴴ * Q.observable * W) k k).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin D, lam k * ‖Q.observable‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hlam_nn k)]
        refine mul_le_mul_of_nonneg_left ?_ (hlam_nn k)
        calc |((Wᴴ * Q.observable * W) k k).re|
            ≤ ‖(Wᴴ * Q.observable * W) k k‖ := Complex.abs_re_le_norm _
          _ ≤ ‖Wᴴ * Q.observable * W‖ := Matrix.norm_apply_le_l2_opNorm _ k k
          _ ≤ ‖Q.observable‖ := hconj_norm
    _ = (∑ k : Fin D, lam k) * ‖Q.observable‖ := by rw [Finset.sum_mul]
    _ = ‖Q.observable‖ := by rw [hlam_sum, one_mul]

/-- **Section `sec:quantum` (Finite-shot estimation noise bound)**:
Under finite-shot estimation where each label satisfies $|Y| \le \|O\|_\infty$, the induced noise
$\varepsilon = Y - g(X)$ satisfies $|\varepsilon| \le 2 \|O\|_\infty$. -/
theorem QuantumLearningModel.finiteShot_noise_bound {N D : ℕ} (Q : QuantumLearningModel N D)
    {x : Fin N → ℝ} {y : ℝ} (hy : |y| ≤ opNorm Q.observable) :
    |y - Q.expectation x| ≤ 2 * opNorm Q.observable := by
  have hg := Q.abs_expectation_le_opNorm x
  have htri : |y - Q.expectation x| ≤ |y| + |Q.expectation x| := abs_sub y (Q.expectation x)
  linarith

/-- **Section `sec:quantum` (`LocalRegressionModel` from finite-shot quantum data)**:
Given a gate-based quantum model $Q$, input variable $X$ supported a.e. in $\mathcal{B}(x_0, r)$,
and finite-shot unbiased estimates $Y$ with $|Y| \le \|O\|_\infty$ a.e. and
$\mathbb{E}[Y - g(X) \mid X] = 0$, the pair yields a `LocalRegressionModel` (`ass:regression`)
with $G_{\max} = \|O\|_\infty$, $\sigma = 2 \|O\|_\infty$, and $Y_{\max} = 3 \|O\|_\infty$. -/
noncomputable def QuantumLearningModel.toLocalRegressionModel {N D : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (Q : QuantumLearningModel N D) {x₀ : Fin N → ℝ} {r : ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin N → ℝ) (Y : Ω → ℝ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_patch : ∀ᵐ ω ∂μ, X ω ∈ patch x₀ r)
    (hY_bdd : ∀ᵐ ω ∂μ, |Y ω| ≤ opNorm Q.observable)
    (hUnbiased : μ[(fun ω ↦ Y ω - Q.expectation (X ω)) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) :
    LocalRegressionModel Ω x₀ r where
  μ := μ
  isProb := inferInstance
  X := X
  g := Q.expectation
  ε := fun ω ↦ Y ω - Q.expectation (X ω)
  gMax := opNorm Q.observable
  σ := 2 * opNorm Q.observable
  measurable_X := hX_meas
  measurable_g := Q.contDiff_expectation.continuous.measurable
  measurable_ε := hY_meas.sub (Q.contDiff_expectation.continuous.measurable.comp hX_meas)
  X_mem_patch_ae := hX_patch
  gMax_nonneg := opNorm_nonneg Q.observable
  σ_nonneg := by linarith [opNorm_nonneg Q.observable]
  abs_g_le := fun x _ ↦ Q.abs_expectation_le_opNorm x
  abs_ε_le_ae := by
    filter_upwards [hY_bdd] with ω hω
    exact Q.finiteShot_noise_bound hω
  condExp_ε_eq_zero := hUnbiased

lemma QuantumLearningModel.toLocalRegressionModel_yMax {N D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Q : QuantumLearningModel N D) {x₀ : Fin N → ℝ} {r : ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin N → ℝ) (Y : Ω → ℝ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_patch : ∀ᵐ ω ∂μ, X ω ∈ patch x₀ r)
    (hY_bdd : ∀ᵐ ω ∂μ, |Y ω| ≤ opNorm Q.observable)
    (hUnbiased : μ[(fun ω ↦ Y ω - Q.expectation (X ω)) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0) :
    (Q.toLocalRegressionModel μ X Y hX_meas hY_meas hX_patch hY_bdd hUnbiased).yMax =
      3 * opNorm Q.observable := by
  rw [LocalRegressionModel.yMax_eq]
  unfold QuantumLearningModel.toLocalRegressionModel
  dsimp only
  ring

/-- **Section `sec:quantum` + Theorem `thm:local_ltts` (End-to-end LTTS PAC bound for quantum
learning models)**:
Every finite-dimensional gate-based quantum learning model $Q$ observed via bounded unbiased
finite-shot estimates automatically satisfies both `ass:smooth` and `ass:regression`, and therefore
inherits the full $r$-dependent LTTS risk bound of Theorem `thm:local_ltts` (i). -/
theorem QuantumLearningModel.ltts_risk_bound {N D p χ d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Q : QuantumLearningModel N D) {x₀ : Fin N → ℝ} {r δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hχ : 1 ≤ χ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin N → ℝ) (Y : Ω → ℝ)
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_patch : ∀ᵐ ω ∂μ, X ω ∈ patch x₀ r)
    (hY_bdd : ∀ᵐ ω ∂μ, |Y ω| ≤ opNorm Q.observable)
    (hUnbiased : μ[(fun ω ↦ Y ω - Q.expectation (X ω)) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0)
    (hPdim : epseudoDim (sqLossClass (localTTHypClass Q.expectation x₀ r p χ)) ≤ d)
    (hHat : (Fin n → (Fin N → ℝ) × ℝ) → (Fin N → ℝ) → ℝ)
    (hHat_mem : ∀ S, hHat S ∈ localTTHypClass Q.expectation x₀ r p χ)
    (hHat_erm : ∀ S, ∀ h ∈ localTTHypClass Q.expectation x₀ r p χ,
      empRisk S (hHat S) ≤ empRisk S h) :
    let M := Q.toLocalRegressionModel μ X Y hX_meas hY_meas hX_patch hY_bdd hUnbiased
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
      {S : Fin n → (Fin N → ℝ) × ℝ |
        M.cleanRisk (hHat S) ≤ (localDetErrorBound Q.expectation x₀ r p χ) ^ 2 +
          2 * localSqLossBound Q.expectation x₀ r p (3 * opNorm Q.observable) *
            Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
          2 * localSqLossBound Q.expectation x₀ r p (3 * opNorm Q.observable) *
            Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} ∧
    (pseudoDim (sqLossClass (localTTHypClass Q.expectation x₀ r p χ)) : ℝ) ≤
      4 * (2 * (2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ))) + 1) *
        Real.logb 2 6 := by
  intro M
  have hy : M.yMax = 3 * opNorm Q.observable :=
    Q.toLocalRegressionModel_yMax μ X Y hX_meas hY_meas hX_patch hY_bdd hUnbiased
  rw [← hy]
  exact local_ltts_risk_bound hN hr hχ hd hdn hδ0 hδ1 M
    (Q.contDiffOn_expectation x₀ r p) hPdim hHat hHat_mem hHat_erm

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Non-Vacuity Witness -/

/-- Concrete 1-qubit Pauli-$X$ matrix $\sigma_x$. -/
private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Concrete 1-qubit Pauli-$Y$ matrix $\sigma_y$. -/
private def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Concrete 1-qubit Pauli-$Z$ observable $\sigma_z = \mathrm{diag}(1, -1)$. -/
private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

private lemma isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma isHermitian_pauliY : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

private lemma isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

private lemma opNorm_pauliZ : opNorm pauliZ = 1 := by
  open Matrix.Norms.L2Operator in
  rw [opNorm_eq_l2_opNorm, pauliZ, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![(1 : ℂ), -1]) 0

/-- Concrete 2-input, 1-qubit Pauli-rotation quantum learning model with mixed initial state
$\rho = \mathrm{diag}(3/4, 1/4) = \frac{1}{4} I + \frac{1}{2}|0\rangle\langle 0|$,
observable $O = \sigma_z$, and two data-encoding gates $e^{-i x_0 \sigma_x}$ and
$e^{-i x_1 \sigma_y}$. -/
noncomputable def pauliQuantumModel : QuantumLearningModel 2 2 where
  state := Matrix.diagonal ![(3 / 4 : ℂ), (1 / 4 : ℂ)]
  state_posSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [Complex.le_def]
  state_trace := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  observable := pauliZ
  observable_isHermitian := isHermitian_pauliZ
  gates :=
    [ { coord := 0, generator := pauliX, isHermitian_generator := isHermitian_pauliX,
        fixed := 1, fixed_mem_unitary := Submonoid.one_mem _ },
      { coord := 1, generator := pauliY, isHermitian_generator := isHermitian_pauliY,
        fixed := 1, fixed_mem_unitary := Submonoid.one_mem _ } ]

/-- Auxiliary pure-state copy of `pauliQuantumModel` with $\rho_0 = |0\rangle\langle 0|$, used to
verify $|g(x)| \le 1/2$ globally for `pauliQuantumModel`. -/
private noncomputable def pauliPureModel : QuantumLearningModel 2 2 where
  state := Matrix.diagonal ![(1 : ℂ), 0]
  state_posSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num [Complex.le_def]
  state_trace := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  observable := pauliZ
  observable_isHermitian := isHermitian_pauliZ
  gates := pauliQuantumModel.gates

private lemma abs_pauliQuantumModel_expectation_le (x : Fin 2 → ℝ) :
    |pauliQuantumModel.expectation x| ≤ 1 / 2 := by
  have hU : pauliQuantumModel.unitary x = pauliPureModel.unitary x := rfl
  have hdecomp : pauliQuantumModel.state =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 / 2 : ℂ) • pauliPureModel.state := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliQuantumModel, pauliPureModel]
    norm_num
  have htrZ : pauliZ.trace = 0 := by simp [pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hUmem := pauliQuantumModel.unitary_mem_unitary x
  have hUU : pauliQuantumModel.unitary x * (pauliQuantumModel.unitary x)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hUmem
  have hexp : pauliQuantumModel.expectation x = (1 / 2 : ℝ) * pauliPureModel.expectation x := by
    unfold QuantumLearningModel.expectation
    change (pauliZ * (pauliQuantumModel.unitary x * pauliQuantumModel.state *
      (pauliQuantumModel.unitary x)ᴴ)).trace.re = _
    rw [hdecomp, mul_add, add_mul, mul_add, Matrix.trace_add, Complex.add_re]
    have hterm1 : (pauliZ * (pauliQuantumModel.unitary x *
        ((1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (pauliQuantumModel.unitary x)ᴴ)).trace = 0 := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.trace_smul, hUU, htrZ,
        smul_zero]
    have hterm2 : (pauliZ * (pauliQuantumModel.unitary x *
        ((1 / 2 : ℂ) • pauliPureModel.state) *
        (pauliQuantumModel.unitary x)ᴴ)).trace.re =
        (1 / 2 : ℝ) * pauliPureModel.expectation x := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hU]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hterm1, Complex.zero_re, zero_add, hterm2]
    rfl
  rw [hexp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hle := pauliPureModel.abs_expectation_le_opNorm x
  have hop : opNorm pauliPureModel.observable = 1 := opNorm_pauliZ
  linarith

private lemma pauliQuantumModel_expectation_zero :
    pauliQuantumModel.expectation 0 = 1 / 2 := by
  have hU0 : pauliQuantumModel.unitary 0 = 1 := by
    unfold QuantumLearningModel.unitary pauliQuantumModel QuantumGate.eval
    simp [NormedSpace.exp_zero]
  unfold QuantumLearningModel.expectation
  rw [hU0]
  simp [pauliQuantumModel, pauliZ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  norm_num

/-- **Joint non-vacuity witness for the headline LTTS theorems**:
On the concrete non-degenerate 2-input ($N = 2$), 1-qubit ($D = 2$) Pauli-rotation quantum model
`pauliQuantumModel` over the compact patch $\mathcal{B}(0, 1/2)$ with degree $p = 2$, bond
dimension $\chi = 2$, a genuine 2-point input distribution with nonzero symmetric bounded
finite-shot noise $|\varepsilon| = 1/2$ ($\mathbb{E}[\varepsilon \mid X] = 0$,
$|Y| \le \|O\|_\infty = 1$), tolerance $\eta = 1/2$, and confidence $\delta = 1/4$:
there exist a genuine ERM selector $\hat{h}$ in $\mathcal{H}_{\mathrm{TT}}(\Lambda^\star(1/2), 2)$,
a finite pseudo-dimension upper bound $d \ge 1$, and a sample size $n \ge d$ satisfying every
hypothesis of `local_ltts_risk_bound` (`thm:local_ltts` (i)) and `local_ltts_sample_complexity`
(`thm:local_ltts` (ii)) simultaneously, yielding both the PAC risk bound and sample-complexity
guarantee. -/
theorem quantum_ltts_nonvacuous :
    ∃ (M : LocalRegressionModel (Fin 2 × Fin 2) (0 : Fin 2 → ℝ) (1 / 2))
      (d n : ℕ) (hHat : (Fin n → (Fin 2 → ℝ) × ℝ) → (Fin 2 → ℝ) → ℝ),
      M.g = pauliQuantumModel.expectation ∧
      M.g 0 = 1 / 2 ∧
      (∀ ω, |M.ε ω| = 1 / 2) ∧
      ContDiffOn ℝ (2 + 1) M.g (patch (0 : Fin 2 → ℝ) (1 / 2)) ∧
      1 ≤ d ∧ d ≤ n ∧
      (∀ S, hHat S ∈ localTTHypClass M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2) ∧
      (∀ S, ∀ h ∈ localTTHypClass M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2,
        empRisk S (hHat S) ≤ empRisk S h) ∧
      1 - (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ M.jointLaw).real
        {S : Fin n → (Fin 2 → ℝ) × ℝ |
          M.cleanRisk (hHat S) ≤
            (localDetErrorBound M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2) ^ 2 + 1 / 2} := by
  let μ : Measure (Fin 2 × Fin 2) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, Pi.smul_apply,
      Measure.count_apply_finite Set.univ Set.finite_univ, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let X : Fin 2 × Fin 2 → Fin 2 → ℝ := fun ω ↦
    if ω.1 = 0 then (0 : Fin 2 → ℝ) else ![(1 / 4 : ℝ), (-1 / 4 : ℝ)]
  let eps : Fin 2 × Fin 2 → ℝ := fun ω ↦ if ω.2 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  let Y : Fin 2 × Fin 2 → ℝ := fun ω ↦ pauliQuantumModel.expectation (X ω) + eps ω
  have hX_patch : ∀ᵐ ω ∂μ, X ω ∈ patch (0 : Fin 2 → ℝ) (1 / 2) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [mem_patch_iff (by norm_num)]
    intro i
    rw [Pi.zero_apply, sub_zero]
    dsimp only [X]
    split_ifs
    · simp
    · fin_cases i <;> norm_num
  have hY_bdd : ∀ᵐ ω ∂μ, |Y ω| ≤ opNorm pauliQuantumModel.observable := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hop : opNorm pauliQuantumModel.observable = 1 := opNorm_pauliZ
    rw [hop]
    have hg := abs_pauliQuantumModel_expectation_le (X ω)
    have he : |eps ω| = 1 / 2 := by dsimp only [eps]; split_ifs <;> norm_num
    calc |Y ω| = |pauliQuantumModel.expectation (X ω) + eps ω| := rfl
      _ ≤ |pauliQuantumModel.expectation (X ω)| + |eps ω| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by norm_num
  have hUnbiased : μ[(fun ω ↦ Y ω - pauliQuantumModel.expectation (X ω)) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
    classical
    have hdiff : (fun ω ↦ Y ω - pauliQuantumModel.expectation (X ω)) = eps := by
      funext ω; simp [Y]
    rw [hdiff]
    have hmX : MeasurableSpace.comap X inferInstance ≤
        (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) :=
      (measurable_of_countable X).comap_le
    refine ae_eq_condExp_of_forall_setIntegral_eq hmX (Integrable.of_finite)
      (fun s _ _ ↦ IntegrableOn.of_finite (Set.toFinite s)) ?_
      (stronglyMeasurable_const.aestronglyMeasurable) |>.symm
    intro s hs _
    obtain ⟨t, _, rfl⟩ := hs
    change (∫ _ in X ⁻¹' t, (0 : ℝ) ∂μ) = ∫ ω in X ⁻¹' t, eps ω ∂μ
    rw [integral_zero]
    symm
    have hsum : ∫ ω in X ⁻¹' t, eps ω ∂μ =
        ∑ ω : Fin 2 × Fin 2, if X ω ∈ t then (4 : ℝ)⁻¹ * eps ω else 0 := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Measure.real, Measure.restrict_apply (MeasurableSet.singleton ω)]
      by_cases hmem : X ω ∈ t
      · have hint : ({ω} : Set (Fin 2 × Fin 2)) ∩ X ⁻¹' t = {ω} :=
          Set.singleton_inter_of_mem hmem
        rw [hint]
        simp only [hmem, ↓reduceIte, μ, FunLike.coe_smul, Pi.smul_apply,
          Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
      · have hint : ({ω} : Set (Fin 2 × Fin 2)) ∩ X ⁻¹' t = ∅ :=
          Set.singleton_inter_of_notMem hmem
        rw [hint]
        simp [hmem]
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases ha : X (a, 0) ∈ t
    · have ha1 : X (a, 1) ∈ t := ha
      simp only [ha, ha1, ↓reduceIte, eps, Fin.one_eq_zero_iff]
      norm_num
    · have ha1 : X (a, 1) ∉ t := ha
      simp only [ha, ha1, ↓reduceIte, add_zero]
  let M : LocalRegressionModel (Fin 2 × Fin 2) (0 : Fin 2 → ℝ) (1 / 2) :=
    pauliQuantumModel.toLocalRegressionModel μ X Y
      (measurable_of_countable X) (measurable_of_countable Y) hX_patch hY_bdd hUnbiased
  -- Obtain a finite pseudo-dimension bound `d ≥ 1`
  obtain ⟨hfin, _, _⟩ := pdim_sqLoss_ttHypClass_le (0 : Fin 2 → ℝ) (1 / 2) 2
    (lambdaStar M.g (0 : Fin 2 → ℝ) (1 / 2) 2) (by norm_num : 1 ≤ 2)
  let d : ℕ := max 1 (pseudoDim (sqLossClass (localTTHypClass M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2)))
  have hd : 1 ≤ d := le_max_left _ _
  have hPdim : epseudoDim (sqLossClass (localTTHypClass M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2)) ≤ d := by
    rw [localTTHypClass_eq, ← natCast_pseudoDim hfin]
    exact_mod_cast (by dsimp only [d]; rw [localTTHypClass_eq]; exact le_max_right _ _)
  -- Choose `n ≥ d` large enough to satisfy the sample complexity condition of `thm:local_ltts` (ii)
  let C : ℝ := 10 * ((localSqLossBound M.g (0 : Fin 2 → ℝ) (1 / 2) 2 M.yMax) ^ 2 / (1 / 2 : ℝ) ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  -- Since `log(e * n / d) ≤ e * n / d` is too loose (gives linear in `n`), use `log(u) ≤ 2 √u`:
  -- `C * (d * log(e n / d) + log 8) ≤ C * (d * 2 √(e n / d) + log 8) ≤ n` for `n` large enough.
  have hex_n : ∃ n : ℕ, d ≤ n ∧
      C * ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log (2 / (1 / 4 : ℝ))) ≤
        (n : ℝ) := by
    let B : ℝ := max 1 (2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) + C * Real.log 8 + (d : ℝ))
    obtain ⟨n, hn⟩ := exists_nat_gt (B ^ 2)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_pos : 0 < B := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdn_r : (d : ℝ) ≤ (n : ℝ) := by
      have h1 : (d : ℝ) ≤ B := by
        have hmax := le_max_right (1 : ℝ)
          (2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) + C * Real.log 8 + (d : ℝ))
        have hclog : 0 ≤ C * Real.log 8 :=
          mul_nonneg hC_nn (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
        have hcsq : 0 ≤ 2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) := by positivity
        linarith
      have h2 : B ≤ B ^ 2 := by nlinarith
      linarith
    have hdn : d ≤ n := Nat.cast_le.mp hdn_r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_le : Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) ≤
        2 * Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
      have hu : 0 < Real.exp 1 * (n : ℝ) / (d : ℝ) := by positivity
      have hsq_pos : 0 < Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ)) := Real.sqrt_pos.mpr hu
      have hlog_sq : Real.log (Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ))) ≤
          Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ)) :=
        (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
      have h2 : Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) =
          2 * Real.log (Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ))) := by
        rw [Real.log_sqrt hu.le]; ring
      linarith
    have hterm1 : (d : ℝ) * Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ)) =
        Real.sqrt (Real.exp 1 * (d : ℝ)) * Real.sqrt (n : ℝ) := by
      have h1 : 0 ≤ (d : ℝ) := hd_pos.le
      have h3 : 0 ≤ Real.exp 1 * (d : ℝ) := by positivity
      calc (d : ℝ) * Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ))
          = Real.sqrt ((d : ℝ) ^ 2) * Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
              rw [Real.sqrt_sq h1]
        _ = Real.sqrt ((d : ℝ) ^ 2 * (Real.exp 1 * (n : ℝ) / (d : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((Real.exp 1 * (d : ℝ)) * (n : ℝ)) := by
              congr 1; field_simp [hd_pos.ne']
        _ = Real.sqrt (Real.exp 1 * (d : ℝ)) * Real.sqrt (n : ℝ) := Real.sqrt_mul h3 _
    have hsqrt_le : B ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq hB_pos.le]
      exact Real.sqrt_le_sqrt hn.le
    have h8 : (2 : ℝ) / (1 / 4 : ℝ) = 8 := by norm_num
    refine ⟨n, hdn, ?_⟩
    rw [h8]
    calc C * ((d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) + Real.log 8)
        ≤ C * ((d : ℝ) * (2 * Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ))) + Real.log 8) := by
          gcongr
      _ = 2 * C * ((d : ℝ) * Real.sqrt (Real.exp 1 * (n : ℝ) / (d : ℝ))) + C * Real.log 8 := by
          ring
      _ = 2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) * Real.sqrt (n : ℝ) + C * Real.log 8 := by
          rw [hterm1]; ring
      _ ≤ 2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) * Real.sqrt (n : ℝ) +
            C * Real.log 8 * Real.sqrt (n : ℝ) := by
          have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := hB1.trans hsqrt_le
          have hclog : 0 ≤ C * Real.log 8 :=
            mul_nonneg hC_nn (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
          nlinarith
      _ = (2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) + C * Real.log 8) * Real.sqrt (n : ℝ) := by
          ring
      _ ≤ B * Real.sqrt (n : ℝ) := by
          have hleB : 2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) + C * Real.log 8 ≤ B := by
            have := le_max_right 1
              (2 * C * Real.sqrt (Real.exp 1 * (d : ℝ)) + C * Real.log 8 + (d : ℝ))
            linarith
          exact mul_le_mul_of_nonneg_right hleB (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  obtain ⟨n, hdn, hn_sc⟩ := hex_n
  -- Construct a genuine ERM selector using compactness (Lemma `lem:compact`)
  have herm_ex : ∀ S : Fin n → (Fin 2 → ℝ) × ℝ,
      ∃ h ∈ localTTHypClass M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2,
        ∀ h' ∈ localTTHypClass M.g (0 : Fin 2 → ℝ) (1 / 2) 2 2,
          empRisk S h ≤ empRisk S h' := by
    intro S
    rw [localTTHypClass_eq]
    obtain ⟨h, hh, hmin⟩ := exists_erm_ttHypClass (N := 2) (p := 2) (χ := 2)
      (by norm_num : 0 < 2) (0 : Fin 2 → ℝ) (1 / 2) (lambdaStar_nonneg M.g _ _ _)
      (fun i ↦ (S i).1) (fun i ↦ (S i).2)
    refine ⟨h, hh, fun h' hh' ↦ ?_⟩
    rw [empRisk_eq, empRisk_eq]
    simpa only [empSqRisk_eq] using hmin h' hh'
  choose hHat hHat_mem hHat_erm using herm_ex
  have hpac := local_ltts_sample_complexity (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : 1 ≤ 2) hd hdn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) M (pauliQuantumModel.contDiffOn_expectation 0 (1 / 2) 2)
    hPdim hHat hHat_mem hHat_erm hn_sc
  refine ⟨M, d, n, hHat, rfl, pauliQuantumModel_expectation_zero, fun ω ↦ ?_,
    pauliQuantumModel.contDiffOn_expectation 0 (1 / 2) 2, hd, hdn, hHat_mem, hHat_erm, hpac⟩
  change |Y ω - pauliQuantumModel.expectation (X ω)| = 1 / 2
  simp only [Y, add_sub_cancel_left, eps]
  split_ifs <;> norm_num

end Papers.arxiv_2604_25631
