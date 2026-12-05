module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2605_06585.ConicEngine

/-!
# Distributionally Robust PEP Conic Duality (Sections 3.1--3.2 and Appendices A.2--A.3)

This module formalizes the finite-dimensional conic primal `(DRO-PEP-P)` and dual `(DRO-PEP-D)`
reformulations of the 1-Wasserstein distributionally robust performance estimation problem
`(DRO-PEP)`, proves their explicit conic-LP biduality relationship, and establishes **Lemma 1**,
**Lemma 2**, and **Proposition 1** of Ranjan, Park, and Stellato (*Learning Distributionally
Robust First-Order Methods for Convex Optimization*, `arXiv:2605.06585v2`), together with a
two-sample (`N = 2`, `ε = 1 / 2`) non-vacuity witness exhibiting strict separation between
empirical risk and Wasserstein DRO risk.

## Main declarations

* `Papers.«arxiv-2605.06585».norm_innerSL_eq`: self-duality of the Hilbert norm on `LiftedSpace K`.
* `Papers.«arxiv-2605.06585».DroPepDualVar`, `Papers.«arxiv-2605.06585».IsDroPepDualFeasible`,
  `Papers.«arxiv-2605.06585».IsDroPepDualStrictFeasible`,
  `Papers.«arxiv-2605.06585».exists_isDroPepDualStrictFeasible`,
  `Papers.«arxiv-2605.06585».droPepDualObj`, `Papers.«arxiv-2605.06585».droPepDualVal`:
  finite-dimensional conic dual program `(DRO-PEP-D)` and its explicit Slater point.
* `Papers.«arxiv-2605.06585».IsDroPepPrimalFeasible`, `Papers.«arxiv-2605.06585».droPepPrimalObj`,
  `Papers.«arxiv-2605.06585».droPepPrimalVal`, `Papers.«arxiv-2605.06585».IsDroPepPrimalOptimal`:
  finite-dimensional conic bidual program `(DRO-PEP-P)`.
* `Papers.«arxiv-2605.06585».droPepPrimal_conicDual_equiv`: explicit conic-LP biduality
  characterization certifying that `(DRO-PEP-P)` is the conic dual of `(DRO-PEP-D)`.
* `Papers.«arxiv-2605.06585».droPepPrimalVal_le_droRisk`,
  `Papers.«arxiv-2605.06585».droRisk_le_droPepDualVal`: unconditional weak duality bounds.
* `Papers.«arxiv-2605.06585».droRisk_eq_droPepDualVal` (**Lemma 1**),
  `Papers.«arxiv-2605.06585».droPepDualVal_eq_droPepPrimalVal` (**Lemma 2**),
  `Papers.«arxiv-2605.06585».prop_strong_duality` (**Proposition 1**).
* `Papers.«arxiv-2605.06585».exists_droPep_strong_duality_witness_fin_two`: concrete `N = 2`,
  `ε = 1 / 2` non-vacuity witness with distinct empirical samples and `empRisk < droRisk`.

## Source correspondence

* Sections 3.1--3.2 (`\label{sec:perf_guarantee}`, `prob:dro-pep`, `prob:dro-pep-primal`,
  Proposition 1 `\label{prop:strong-duality}`), Appendices A.2--A.3
  (`\label{appendix:dro-pep-dual}`, `prob:dro-pep-dual`, Lemma 1 `\label{lem:dro-d-strong-duality}`,
  Lemma 2 `\label{lem:dro-p-d-strong-duality}`), and Appendix C (`\label{rem:well-posedness}`):
  `norm_innerSL_eq`, `DroPepDualVar`, `IsDroPepDualFeasible`, `IsDroPepDualStrictFeasible`,
  `exists_isDroPepDualStrictFeasible`, `droPepDualObj`, `droPepDualVal`, `IsDroPepPrimalFeasible`,
  `droPepPrimalObj`, `droPepPrimalVal`, `IsDroPepPrimalOptimal`, `droPepPrimal_conicDual_equiv`,
  `droPepPrimalVal_le_droRisk`, `droRisk_le_droPepDualVal`, `droRisk_eq_droPepDualVal`,
  `droPepDualVal_eq_droPepPrimalVal`, `prop_strong_duality`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2605_06585

/-! ### 1. Finite-dimensional `(DRO-PEP-D)` and `(DRO-PEP-P)` formulations -/

section DroPepDuality

/-- Self-duality of the Hilbert norm on `LiftedSpace K`: the operator norm of the Riesz dual
functional `InnerProductSpace.toDual ℝ (LiftedSpace K) v` equals `‖v‖`. -/
theorem norm_innerSL_eq (K : ℕ) (v : LiftedSpace K) :
    ‖InnerProductSpace.toDual ℝ (LiftedSpace K) v‖ = ‖v‖ :=
  (InnerProductSpace.toDual ℝ (LiftedSpace K)).norm_map v

/-- Optimization variables `(s, τ, X, Y, y, lam)` for `(DRO-PEP-D)`. -/
@[ext]
structure DroPepDualVar (K M N : ℕ) where
  /-- Epigraph variables `s_i` for the `N` empirical samples. -/
  s : Fin N → ℝ
  /-- Initial-condition multipliers `τ_i ≥ 0`. -/
  τ : Fin N → ℝ
  /-- Dual matrix variables `X_i ∈ S^{K+2}`. -/
  X : Fin N → Matrix.SymmFrobenius (Fin (K + 2))
  /-- Dual vector variables `Y_i ∈ ℝ^{K+1}`. -/
  Y : Fin N → EuclideanSpace ℝ (Fin (K + 1))
  /-- Nonnegative LMI multipliers `y_i ∈ ℝ_+^M`. -/
  y : Fin N → EuclideanSpace ℝ (Fin M)
  /-- Wasserstein dual multiplier `λ ≥ 0`. -/
  lam : ℝ

/-- Dual feasibility predicate for `(DRO-PEP-D)`. -/
def IsDroPepDualFeasible {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) : Prop :=
  0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧ (∀ i, v.y i ∈ ProperCone.nonnegOrthant (Fin M)) ∧
    (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) + v.lam * ε ≤ v.s i) ∧
    (∀ i, (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj).fst ∈ ProperCone.psdCone (Fin (K + 2)) ∧
      (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj).snd = 0) ∧
    (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam)

lemma isDroPepDualFeasible_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) :
    IsDroPepDualFeasible P ξHat ε v =
      (0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧ (∀ i, v.y i ∈ ProperCone.nonnegOrthant (Fin M)) ∧
        (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
          v.lam * ε ≤ v.s i) ∧
        (∀ i, (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).fst ∈ ProperCone.psdCone (Fin (K + 2)) ∧
          (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).snd = 0) ∧
        (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam)) := by rfl

@[simp, grind =]
lemma isDroPepDualFeasible_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) :
    IsDroPepDualFeasible P ξHat ε v ↔
      0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧ (∀ i, v.y i ∈ ProperCone.nonnegOrthant (Fin M)) ∧
        (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
          v.lam * ε ≤ v.s i) ∧
        (∀ i, (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).fst ∈ ProperCone.psdCone (Fin (K + 2)) ∧
          (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).snd = 0) ∧
        (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam) := by rfl

/-- Strict interior feasibility (Slater condition) for `(DRO-PEP-D)` (`main.tex:1328, 2345`). -/
def IsDroPepDualStrictFeasible {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) : Prop :=
  0 < v.lam ∧ (∀ i, 0 < v.τ i) ∧ (∀ i m, 0 < (v.y i).ofLp m) ∧
    (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
      v.lam * ε < v.s i) ∧
    (∀ i, (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj).fst.toMatrix.PosDef ∧
      (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj).snd = 0) ∧
    (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ < v.lam)

lemma isDroPepDualStrictFeasible_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) :
    IsDroPepDualStrictFeasible P ξHat ε v =
      (0 < v.lam ∧ (∀ i, 0 < v.τ i) ∧ (∀ i m, 0 < (v.y i).ofLp m) ∧
        (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
          v.lam * ε < v.s i) ∧
        (∀ i, (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).fst.toMatrix.PosDef ∧
          (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).snd = 0) ∧
        (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ < v.lam)) := by rfl

@[simp, grind =]
lemma isDroPepDualStrictFeasible_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : DroPepDualVar K M N) :
    IsDroPepDualStrictFeasible P ξHat ε v ↔
      0 < v.lam ∧ (∀ i, 0 < v.τ i) ∧ (∀ i m, 0 < (v.y i).ofLp m) ∧
        (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
          v.lam * ε < v.s i) ∧
        (∀ i, (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).fst.toMatrix.PosDef ∧
          (-P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
            v.τ i • P.cInit - P.cObj).snd = 0) ∧
        (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ < v.lam) := by rfl

/-- Any strictly feasible dual variable for `(DRO-PEP-D)` is dual feasible. -/
theorem IsDroPepDualStrictFeasible.isDroPepDualFeasible {K M N : ℕ} {P : PepProgram K M}
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} {v : DroPepDualVar K M N}
    (hv : IsDroPepDualStrictFeasible P ξHat ε v) :
    IsDroPepDualFeasible P ξHat ε v := by
  rcases hv with ⟨hlam, hτ, hy, hs, hslack, hnorm⟩
  exact ⟨hlam.le, fun i ↦ (hτ i).le,
    fun i ↦ ProperCone.mem_nonnegOrthant_iff.mpr fun m ↦ (hy i m).le,
    fun i ↦ (hs i).le,
    fun i ↦ ⟨ProperCone.mem_psdCone_iff.mpr (hslack i).1.posSemidef, (hslack i).2⟩,
    fun i ↦ (hnorm i).le⟩

/-- Explicit Slater strict interior point for `(DRO-PEP-D)` (`main.tex:1328, 2345`). -/
theorem exists_isDroPepDualStrictFeasible {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    ∃ v : DroPepDualVar K M N, IsDroPepDualStrictFeasible P ξHat ε v := by
  let y₀ : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ ↦ 1)
  let Z₀ : Matrix.SymmFrobenius (Fin (K + 2)) :=
    Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  let W₀ : Fin N → LiftedSpace K :=
    fun _ ↦ -P.lmi.adjoint y₀ + P.cInit - WithLp.toLp 2 (Z₀, 0) - P.cObj
  let lam₀ : ℝ := 1 + ∑ j : Fin N, ‖W₀ j‖
  let v : DroPepDualVar K M N :=
    { s := fun i ↦ -P.c0 * 1 - inner ℝ (W₀ i) (ξHat i) + lam₀ * ε + 1
      τ := fun _ ↦ 1
      X := fun i ↦ (W₀ i).fst
      Y := fun i ↦ (W₀ i).snd
      y := fun _ ↦ y₀
      lam := lam₀ }
  have hW (i : Fin N) : WithLp.toLp 2 (v.X i, v.Y i) = W₀ i := liftedSpace_ext rfl rfl
  have hsum_nn : 0 ≤ ∑ j : Fin N, ‖W₀ j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨v, by dsimp only [v, lam₀]; linarith, fun _ ↦ zero_lt_one,
    fun _ _ ↦ by simp [v, y₀], fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hW i]; dsimp only [v]; linarith
  · have hslack : -P.lmi.adjoint (v.y i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj =
        WithLp.toLp 2 (Z₀, (0 : EuclideanSpace ℝ (Fin (K + 1)))) := by
      rw [hW i]; dsimp only [v, W₀]; rw [one_smul]; abel
    rw [hslack]
    refine ⟨?_, rfl⟩
    change Z₀.toMatrix.PosDef
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact Matrix.PosDef.one
  · rw [hW i]
    have hle : ‖W₀ i‖ ≤ ∑ j : Fin N, ‖W₀ j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (W₀ j)) (Finset.mem_univ i)
    dsimp only [v, lam₀]; linarith

/-- Objective value `(1 / N) ∑ i, s_i` of `(DRO-PEP-D)`. -/
noncomputable def droPepDualObj {K M N : ℕ} (v : DroPepDualVar K M N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, v.s i

lemma droPepDualObj_def {K M N : ℕ} (v : DroPepDualVar K M N) :
    droPepDualObj v = (N : ℝ)⁻¹ * ∑ i, v.s i := by rfl

@[simp, grind =]
lemma droPepDualObj_apply {K M N : ℕ} (v : DroPepDualVar K M N) :
    droPepDualObj v = (N : ℝ)⁻¹ * ∑ i, v.s i := by rfl

/-- Optimal value `inf { droPepDualObj v | IsDroPepDualFeasible P ξHat ε v }` of `(DRO-PEP-D)`. -/
noncomputable def droPepDualVal {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) : ℝ :=
  sInf (droPepDualObj '' {v : DroPepDualVar K M N | IsDroPepDualFeasible P ξHat ε v})

lemma droPepDualVal_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    droPepDualVal P ξHat ε =
      sInf (droPepDualObj '' {v : DroPepDualVar K M N | IsDroPepDualFeasible P ξHat ε v}) := by
  rfl

/-- Finite-dimensional primal feasibility predicate for `(DRO-PEP-P)`: each `ξ_i ∈ P.xiSet` and
the average transport distance `(1 / N) ∑ i, ‖ξ_i - ξHat_i‖ ≤ ε`. -/
def IsDroPepPrimalFeasible {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) : Prop :=
  (∀ i, ξ i ∈ P.xiSet) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε

lemma isDroPepPrimalFeasible_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) :
    IsDroPepPrimalFeasible P ξHat ε ξ =
      ((∀ i, ξ i ∈ P.xiSet) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε) := by rfl

@[simp, grind =]
lemma isDroPepPrimalFeasible_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) :
    IsDroPepPrimalFeasible P ξHat ε ξ ↔
      (∀ i, ξ i ∈ P.xiSet) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε := by rfl

/-- Objective value `(1 / N) ∑ i, P.obj (ξ_i)` of `(DRO-PEP-P)`. -/
noncomputable def droPepPrimalObj {K M N : ℕ} (P : PepProgram K M)
    (ξ : Fin N → LiftedSpace K) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i)

lemma droPepPrimalObj_def {K M N : ℕ} (P : PepProgram K M) (ξ : Fin N → LiftedSpace K) :
    droPepPrimalObj P ξ = (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i) := by rfl

@[simp, grind =]
lemma droPepPrimalObj_apply {K M N : ℕ} (P : PepProgram K M) (ξ : Fin N → LiftedSpace K) :
    droPepPrimalObj P ξ = (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i) := by rfl

/-- Optimal value `sup { droPepPrimalObj P ξ | IsDroPepPrimalFeasible P ξHat ε ξ }` of
`(DRO-PEP-P)`. -/
noncomputable def droPepPrimalVal {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) : ℝ :=
  sSup (droPepPrimalObj P '' {ξ | IsDroPepPrimalFeasible P ξHat ε ξ})

lemma droPepPrimalVal_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    droPepPrimalVal P ξHat ε =
      sSup (droPepPrimalObj P '' {ξ | IsDroPepPrimalFeasible P ξHat ε ξ}) := by rfl

/-- Optimality predicate for `(DRO-PEP-P)`. -/
def IsDroPepPrimalOptimal {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) : Prop :=
  IsDroPepPrimalFeasible P ξHat ε ξ ∧
    ∀ ξ', IsDroPepPrimalFeasible P ξHat ε ξ' → droPepPrimalObj P ξ' ≤ droPepPrimalObj P ξ

lemma isDroPepPrimalOptimal_def {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) :
    IsDroPepPrimalOptimal P ξHat ε ξ = (IsDroPepPrimalFeasible P ξHat ε ξ ∧
      ∀ ξ', IsDroPepPrimalFeasible P ξHat ε ξ' →
        droPepPrimalObj P ξ' ≤ droPepPrimalObj P ξ) := by rfl

@[simp, grind =]
lemma isDroPepPrimalOptimal_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) :
    IsDroPepPrimalOptimal P ξHat ε ξ ↔ IsDroPepPrimalFeasible P ξHat ε ξ ∧
      ∀ ξ', IsDroPepPrimalFeasible P ξHat ε ξ' → droPepPrimalObj P ξ' ≤ droPepPrimalObj P ξ := by
  rfl

private lemma genPepXiSet_zero {K M : ℕ} (P : PepProgram K M) :
    genPepXiSet P (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) = P.xiSet := by
  ext ξ; simp [ProperCone.mem_psdCone_iff]

private def toGenDroDualTuple {K M N : ℕ} (v : DroPepDualVar K M N) :
    GenDroDualTuple K M N 0 where
  s := v.s
  τ := v.τ
  X := v.X
  Y := v.Y
  y := v.y
  H := fun _ ↦ 0
  lam := v.lam

private def ofGenDroDualTuple {K M N : ℕ} (v : GenDroDualTuple K M N 0) :
    DroPepDualVar K M N where
  s := v.s
  τ := v.τ
  X := v.X
  Y := v.Y
  y := v.y
  lam := v.lam

private lemma genDroDualFeasible_zero_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : GenDroDualTuple K M N 0) :
    genDroDualFeasible P (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε v ↔
      IsDroPepDualFeasible P ξHat ε (ofGenDroDualTuple v) := by
  have hH : ∀ i, v.H i ∈ ProperCone.psdCone (Fin 0) := fun i ↦
    ProperCone.mem_psdCone_iff.mpr
      (Subsingleton.elim (v.H i).toMatrix 0 ▸ Matrix.PosSemidef.zero)
  simp only [genDroDualFeasible_iff, isDroPepDualFeasible_iff, ofGenDroDualTuple,
    map_zero, zero_apply, sub_zero, hH]
  tauto

private lemma droPepDualVal_eq_gen {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    droPepDualVal P ξHat ε = sInf (genDroDualObj ''
      {v : GenDroDualTuple K M N 0 |
        genDroDualFeasible P (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε v}) := by
  rw [droPepDualVal_def]
  congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨toGenDroDualTuple v, (genDroDualFeasible_zero_iff P ξHat ε _).mpr hv,
      by simp [toGenDroDualTuple]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ofGenDroDualTuple v, (genDroDualFeasible_zero_iff P ξHat ε v).mp hv,
      by simp [ofGenDroDualTuple]⟩

private lemma genDroPrimalFeasible_zero_iff {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) :
    genDroPrimalFeasible P (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε ξ ↔
      IsDroPepPrimalFeasible P ξHat ε ξ := by
  simp [genDroPrimalFeasible_iff, isDroPepPrimalFeasible_iff, genPepXiSet_zero]

private lemma droPepPrimalVal_eq_gen {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    droPepPrimalVal P ξHat ε = sSup (genDroPrimalObj P ''
      {ξ | genDroPrimalFeasible P
        (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε ξ}) := by
  rw [droPepPrimalVal_def]
  congr 1; ext r; constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, (genDroPrimalFeasible_zero_iff P ξHat ε ξ).mpr hξ, by simp⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact ⟨ξ, (genDroPrimalFeasible_zero_iff P ξHat ε ξ).mp hξ, by simp⟩

/-- **Conic-LP Biduality Equivalence for `(DRO-PEP-D)` and `(DRO-PEP-P)`.**
For `0 < N`, `(DRO-PEP-P)` is literally the conic dual
`(genDroCone K M N 0).dualFeasible (genDroOp P 0) (genDroPrimalCost P ξHat ε 0)` of `(DRO-PEP-D)`
under the variable identification `ξ_i = -(u i).fst` and auxiliary norm bounds `-(u i).snd`, with
scaled objective `(1 / N) ⟪genDroDualRHS P N, u⟫ = droPepPrimalObj P (fun i ↦ -(u i).fst)`. -/
theorem droPepPrimal_conicDual_equiv {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (hN : 0 < N) (u : GenDroDualSpace K N) :
    (u ∈ (genDroCone K M N 0).dualFeasible
        (genDroOp P (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)))
        (genDroPrimalCost P ξHat ε 0) ↔
      IsDroPepPrimalFeasible P ξHat ε (fun i ↦ -(u i).fst) ∧
        (∀ i, ‖-(u i).fst - ξHat i‖ ≤ -(u i).snd) ∧
        ∑ i : Fin N, -(u i).snd ≤ (N : ℝ) * ε) ∧
      (N : ℝ)⁻¹ * inner ℝ (genDroDualRHS P N) u = droPepPrimalObj P (fun i ↦ -(u i).fst) := by
  obtain ⟨hfeas, hobj⟩ := genDroPrimal_conicDual_equiv P
    (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε hN u
  rw [genDroPrimalFeasible_zero_iff] at hfeas
  rw [genDroPrimalObj_apply, ← droPepPrimalObj_apply] at hobj
  exact ⟨hfeas, hobj⟩

/-- Unconditional weak inequality `(DRO-PEP-P) ≤ (DRO-PEP)` for `0 < N`, `0 ≤ ε`, and
`ξHat i ∈ P.xiSet`. -/
theorem droPepPrimalVal_le_droRisk {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) :
    droPepPrimalVal P ξHat ε ≤ droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj := by
  rw [droPepPrimalVal_eq_gen, ← genPepXiSet_zero P]
  exact genDro_primalVal_le_droRisk P (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0))
    hN hε (fun i ↦ (genPepXiSet_zero P).symm ▸ hξ i)

/-- Unconditional weak inequality `(DRO-PEP) ≤ (DRO-PEP-D)` for `0 < N`, `0 ≤ ε`, and
`ξHat i ∈ P.xiSet`. -/
theorem droRisk_le_droPepDualVal {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) :
    droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj ≤ droPepDualVal P ξHat ε := by
  rw [droPepDualVal_def]
  obtain ⟨v₁, hv₁⟩ := exists_genDroDualFeasible P
    (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) ξHat ε
  have hD_ne : (droPepDualObj ''
      {v : DroPepDualVar K M N | IsDroPepDualFeasible P ξHat ε v}).Nonempty :=
    ⟨droPepDualObj (ofGenDroDualTuple v₁), ofGenDroDualTuple v₁,
      (genDroDualFeasible_zero_iff P ξHat ε v₁).mp hv₁, rfl⟩
  refine le_csInf hD_ne ?_
  rintro _ ⟨v, hv, rfl⟩
  have hle := genDro_droRisk_le_of_feasible P
    (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) hN hε
    (fun i ↦ (genPepXiSet_zero P).symm ▸ hξ i)
    ((genDroDualFeasible_zero_iff P ξHat ε (toGenDroDualTuple v)).mpr hv)
  simpa [genPepXiSet_zero, toGenDroDualTuple] using hle

/-- **Lemma 2** (`droPepDualVal_eq_droPepPrimalVal`): `(DRO-PEP-D) = (DRO-PEP-P)` and
`(DRO-PEP-P)` admits an optimal solution `ξStar` for `0 < N`, `0 ≤ ε`, and `ξHat i ∈ P.xiSet`. -/
theorem droPepDualVal_eq_droPepPrimalVal {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) :
    droPepDualVal P ξHat ε = droPepPrimalVal P ξHat ε ∧
      ∃ ξStar, IsDroPepPrimalOptimal P ξHat ε ξStar := by
  obtain ⟨hEq, ξStar, hξStar⟩ := genDro_strong_duality_core P
    (0 : LiftedSpace K →L[ℝ] Matrix.SymmFrobenius (Fin 0)) hN hε
    (fun i ↦ (genPepXiSet_zero P).symm ▸ hξ i)
  rw [genDroPrimalOptimal_iff] at hξStar
  refine ⟨?_, ξStar, ?_⟩
  · rw [droPepDualVal_eq_gen, droPepPrimalVal_eq_gen]; exact hEq
  · refine ⟨(genDroPrimalFeasible_zero_iff P ξHat ε ξStar).mp hξStar.1, fun ξ' hξ' ↦ ?_⟩
    simpa using hξStar.2 ξ' ((genDroPrimalFeasible_zero_iff P ξHat ε ξ').mpr hξ')

/-- **Lemma 1** (`droRisk_eq_droPepDualVal`): `(DRO-PEP) = (DRO-PEP-D)` for `0 < N`, `0 ≤ ε`, and
`ξHat i ∈ P.xiSet`. -/
theorem droRisk_eq_droPepDualVal {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) :
    droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj = droPepDualVal P ξHat ε := by
  have h1 := droPepPrimalVal_le_droRisk P hN hε hξ
  have h2 := droRisk_le_droPepDualVal P hN hε hξ
  have h3 := (droPepDualVal_eq_droPepPrimalVal P hN hε hξ).1
  linarith

/-- **Proposition 1** (`prop_strong_duality`): for `0 < N`, `0 < ε`, and `ξHat i ∈ P.xiSet`, all
three optimal values `(DRO-PEP-P) = (DRO-PEP) = (DRO-PEP-D)` coincide and `(DRO-PEP-P)` attains
its supremum. -/
theorem prop_strong_duality {K M N : ℕ} (P : PepProgram K M)
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε)
    (hξ : ∀ i, ξHat i ∈ P.xiSet) :
    droPepPrimalVal P ξHat ε = droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj ∧
      droRisk P.xiSet (liftedEmpMeasure ξHat) ε P.obj = droPepDualVal P ξHat ε ∧
      ∃ ξStar, IsDroPepPrimalOptimal P ξHat ε ξStar := by
  obtain ⟨h3, ξStar, hξStar⟩ := droPepDualVal_eq_droPepPrimalVal P hN hε.le hξ
  have h1 := droPepPrimalVal_le_droRisk P hN hε.le hξ
  have h2 := droRisk_le_droPepDualVal P hN hε.le hξ
  exact ⟨by linarith, by linarith, ξStar, hξStar⟩

end DroPepDuality

/-! ### 2. Concrete two-sample (`N = 2`, `ε = 1 / 2`) non-vacuity witness -/

section NonVacuityWitness

/-- Two-sample (`N = 2`, `ε = 1 / 2`) non-vacuity witness for **Proposition 1**: there exist a
bounded `(PEP)` program `P : PepProgram 0 1` and distinct feasible samples
`ξHat : Fin 2 → LiftedSpace 0` in `P.xiSet` such that strong duality holds with primal attainment
and the Wasserstein DRO risk strictly exceeds the empirical risk (`empRisk < droRisk`). -/
theorem exists_droPep_strong_duality_witness_fin_two :
    ∃ (P : PepProgram 0 1) (ξHat : Fin 2 → LiftedSpace 0),
      ξHat 0 ≠ ξHat 1 ∧
        (∀ i, ξHat i ∈ P.xiSet) ∧
        empRisk P.obj ξHat < droRisk P.xiSet (liftedEmpMeasure ξHat) (1 / 2) P.obj ∧
        droPepPrimalVal P ξHat (1 / 2) =
          droRisk P.xiSet (liftedEmpMeasure ξHat) (1 / 2) P.obj ∧
        droRisk P.xiSet (liftedEmpMeasure ξHat) (1 / 2) P.obj =
          droPepDualVal P ξHat (1 / 2) ∧
        ∃ ξStar, IsDroPepPrimalOptimal P ξHat (1 / 2) ξStar := by
  let e₀₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let ξ₁ : LiftedSpace 0 := WithLp.toLp 2 (e₀₀, u₀)
  let P : PepProgram 0 1 :=
    { Aobj := 0, bobj := u₀, A0 := e₀₀, b0 := 0, c0 := -4, A := fun _ ↦ -e₀₀, b := fun _ ↦ u₀ }
  let ξHat : Fin 2 → LiftedSpace 0 := fun i ↦ if i = 0 then 0 else ξ₁
  have h_inner_e₀₀ (X : Matrix.SymmFrobenius (Fin 2)) : inner ℝ e₀₀ X = X.toMatrix 0 0 :=
    Matrix.SymmFrobenius.inner_symmSingle_self_left 0 X
  have h_inner_u₀ (F : EuclideanSpace ℝ (Fin 1)) : inner ℝ u₀ F = F.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [u₀, RCLike.inner_apply]
  have hξ₁_mem : ξ₁ ∈ P.xiSet := by
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_, ?_⟩
    · rw [ProperCone.mem_nonnegOrthant_iff]; intro m
      rw [PepProgram.lmi_apply, liftedSpace_inner_eq]
      simp only [P, ξ₁, PepProgram.cLmi_fst, PepProgram.cLmi_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        inner_neg_left, h_inner_e₀₀, h_inner_u₀]
      simp [e₀₀, u₀]
    · rw [liftedSpace_inner_eq]
      simp only [P, ξ₁, PepProgram.cInit_fst, PepProgram.cInit_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, h_inner_e₀₀, inner_zero_left]
      simp [e₀₀]
  have hξ_mem : ∀ i : Fin 2, ξHat i ∈ P.xiSet := by
    intro i; dsimp only [ξHat]; split_ifs
    · exact ⟨(ProperCone.psdCone (Fin 2)).zero_mem,
        ProperCone.mem_nonnegOrthant_iff.mpr fun _ ↦ by simp, by simp [P]⟩
    · exact hξ₁_mem
  have hne : ξHat 0 ≠ ξHat 1 := by
    intro hEq
    have h1 := congrArg (fun ξ : LiftedSpace 0 ↦ ξ.snd.ofLp 0) hEq
    simp [ξHat, ξ₁, u₀] at h1
  obtain ⟨hP_eq, hD_eq, hopt⟩ := prop_strong_duality P (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hξ_mem
  refine ⟨P, ξHat, hne, hξ_mem, ?_, hP_eq, hD_eq, hopt⟩
  rw [← hP_eq]
  obtain ⟨ξStar, hξStar⟩ := hopt
  let ξPert : Fin 2 → LiftedSpace 0 := fun i ↦ if i = 0 then (1 / 2 : ℝ) • ξ₁ else ξ₁
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnorm_base : ‖ξ₁‖ ≤ 2 := by
    have hsq : ‖ξ₁‖ ^ 2 = 2 := by
      rw [liftedSpace_norm_sq_eq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [ξ₁, e₀₀, u₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      norm_num
    nlinarith [norm_nonneg ξ₁]
  have hPert_feas : IsDroPepPrimalFeasible P ξHat (1 / 2) ξPert := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [ξPert]; split_ifs
      · have hconv := P.convex_xiSet (hξ_mem 0) hξ₁_mem (a := 1 / 2) (b := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num)
        simpa only [ξHat, ↓reduceIte, smul_zero, zero_add] using hconv
      · exact hξ₁_mem
    · rw [Fin.sum_univ_two]
      simp only [ξPert, ξHat, ↓reduceIte, h10, sub_zero, sub_self, norm_zero, add_zero, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
  have hobj_ξ₁ : P.obj ξ₁ = 1 := by
    rw [PepProgram.obj_apply, liftedSpace_inner_eq]
    simp only [P, ξ₁, PepProgram.cObj_fst, PepProgram.cObj_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_zero_left, h_inner_u₀]
    simp [u₀]
  have hobj_0 : P.obj 0 = 0 := by simp [PepProgram.obj_apply]
  have hemp : empRisk P.obj ξHat = 1 / 2 := by
    rw [empRisk_def, Fintype.card_fin, Fin.sum_univ_two]
    simp only [ξHat, ↓reduceIte, h10, hobj_0, hobj_ξ₁]; norm_num
  have hPert_obj : droPepPrimalObj P ξPert = 3 / 4 := by
    rw [droPepPrimalObj_def, Fin.sum_univ_two]
    have hhalf : P.obj ((1 / 2 : ℝ) • ξ₁) = 1 / 2 := by
      rw [PepProgram.obj_apply, inner_smul_right, ← PepProgram.obj_apply, hobj_ξ₁]; ring
    simp only [ξPert, ↓reduceIte, h10, hobj_ξ₁, hhalf]; norm_num
  have hle_opt : droPepPrimalObj P ξPert ≤ droPepPrimalVal P ξHat (1 / 2) := by
    rw [droPepPrimalVal_def]
    refine le_csSup ⟨droPepPrimalObj P ξStar, fun _ ⟨ξ', hξ', hEq⟩ ↦ hEq ▸ hξStar.2 ξ' hξ'⟩
      ⟨ξPert, hPert_feas, rfl⟩
  linarith

end NonVacuityWitness

end Papers.arxiv_2605_06585
