module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_02325.Pauli
public import Papers.arxiv_2608_02325.RenyiEntropy
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Core Definitions for Dynamical Stabilizer Entropy (`arXiv:2608.02325`)

This module formalizes the core mathematical objects of Section 2 (`main.tex`, `arXiv:2608.02325`):

* Parametrized circuit class $\mathsf{Arc}(N, d)$ (`ParamCircuit N d`), Heisenberg-evolved
  observables $O(\bx; U)$ (`heisenbergObs`), and expectation-value functions
  $f(\bx) = \mathrm{Tr}(\rho_0 O(\bx; U))$ (`targetFn`, `targetFunctionClass`, Eq. (1)).
* Frequency modes $\Lambda = \{-1, 0, 1\}^d$ (`FreqMode`, `FreqVec d`, `hammingWeight`),
  trigonometric basis $\Phi_{\bomega}(\bx)$ (`trigBasis`), recursive mode operators $Q_{\bomega}$
  (`modeOp`), and the exact trigonometric expansion (Eq. (3) `eq:f_x_tri_expansion`).
* Uniform measure on $[-\pi, \pi]^d$ (`unifBoxMeasure`), orthogonality, Parseval's identity,
  expected risk $\mathsf{R}(h)$ (Eq. (2) `eq:prediction_error`), and second moment $\nu_f$.
* Mode weights $\tilde{p}(\bomega)$, mode entropy $\mathcal{S}^{(\alpha)}$ (`modeEntropy`),
  dynamical stabilizer entropy $\mathcal{M}^{(\alpha)}$ (`dse`, Eq. (4) `eq:SSE`), bounded-DSE
  circuit class $\mathcal{U}_\lambda$ (`boundedDSEClass`, Eq. (5) `eq:dse_circuit`), and operator
  stabilizer entropy $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}$ (`ose`).
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal

/-! ### 1. Parametrized quantum circuits `Arc(N, d)` and expectation-value functions (Eq. (1)) -/

/-- An $N$-qubit parametrized quantum circuit in $\mathsf{Arc}(N, d)$ (Eq. (1)): $d$ tunable
$\mathrm{RZ}(x_j)$ rotation gates on wires `wires j : Fin N`, interleaved with $d + 1$ fixed
unitary blocks `blocks : Fin (d + 1) → U(2^N)`. Evaluated as
$U(\bx) = V_d \mathrm{RZ}_{q_{d-1}}(x_{d-1}) V_{d-1} \cdots \mathrm{RZ}_{q_0}(x_0) V_0$. -/
@[ext]
structure ParamCircuit (N d : ℕ) where
  /-- Target qubit wire of each tunable $\mathrm{RZ}$ rotation gate. -/
  wires : Fin d → Fin N
  /-- Fixed unitary blocks interleaving the $d$ tunable rotations (`blocks 0` acts first). -/
  blocks : Fin (d + 1) → Matrix.unitaryGroup (Fin N → Bool) ℂ

namespace ParamCircuit

/-- Tail of a parametrized circuit after peeling off the first block and rotation gate. -/
def tail {N d : ℕ} (U : ParamCircuit N (d + 1)) : ParamCircuit N d where
  wires j := U.wires j.succ
  blocks j := U.blocks j.succ

@[simp]
theorem tail_wires {N d : ℕ} (U : ParamCircuit N (d + 1)) (j : Fin d) :
    U.tail.wires j = U.wires j.succ := by rfl

@[simp]
theorem tail_blocks {N d : ℕ} (U : ParamCircuit N (d + 1)) (j : Fin (d + 1)) :
    U.tail.blocks j = U.blocks j.succ := by rfl

/-- Evaluate a parametrized circuit $U \in \mathsf{Arc}(N, d)$ at parameter $\bx \in \mathbb{R}^d$.
-/
noncomputable def eval {N : ℕ} : ∀ {d : ℕ}, ParamCircuit N d → (Fin d → ℝ) →
    Matrix.unitaryGroup (Fin N → Bool) ℂ
  | 0, U, _ => U.blocks 0
  | _ + 1, U, x =>
      eval U.tail (fun j => x j.succ) * rzMatrix N (U.wires 0) (x 0) * U.blocks 0

/-- Precompose a parametrized circuit with a fixed unitary $W$ on the input side:
$(U.\mathrm{precompose}\, W)(\bx) = U(\bx) W$. -/
def precompose {N d : ℕ} (U : ParamCircuit N d)
    (W : Matrix.unitaryGroup (Fin N → Bool) ℂ) : ParamCircuit N d where
  wires := U.wires
  blocks j := if j = 0 then U.blocks 0 * W else U.blocks j

theorem eval_zero {N : ℕ} (U : ParamCircuit N 0) (x : Fin 0 → ℝ) :
    U.eval x = U.blocks 0 := by rfl

theorem eval_succ {N d : ℕ} (U : ParamCircuit N (d + 1)) (x : Fin (d + 1) → ℝ) :
    U.eval x = U.tail.eval (fun j => x j.succ) * rzMatrix N (U.wires 0) (x 0) * U.blocks 0 := by
  rfl

theorem eval_precompose {N d : ℕ} (U : ParamCircuit N d)
    (W : Matrix.unitaryGroup (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    (U.precompose W).eval x = U.eval x * W := by
  cases d with
  | zero => simp [eval, precompose]
  | succ d =>
    have htail : (U.precompose W).tail = U.tail := by
      ext j
      · rfl
      · simp [tail, precompose]
    rw [eval_succ, htail, eval_succ]
    simp [precompose, mul_assoc]

theorem precompose_one {N d : ℕ} (U : ParamCircuit N d) :
    U.precompose 1 = U := by
  ext j
  · rfl
  · by_cases hj : j = 0 <;> simp [precompose, hj]

theorem precompose_mul {N d : ℕ} (U : ParamCircuit N d)
    (W₁ W₂ : Matrix.unitaryGroup (Fin N → Bool) ℂ) :
    (U.precompose W₁).precompose W₂ = U.precompose (W₁ * W₂) := by
  ext j
  · rfl
  · by_cases hj : j = 0 <;> simp [precompose, hj, mul_assoc]

end ParamCircuit

/-- Heisenberg-evolved observable $O(\bx; U) = U(\bx)^\dagger O U(\bx)$ (Eq. (1)). -/
noncomputable def heisenbergObs {N d : ℕ} (U : ParamCircuit N d)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (U.eval x : Matrix _ _ ℂ)ᴴ * O * (U.eval x : Matrix _ _ ℂ)

theorem heisenbergObs_eq {N d : ℕ} (U : ParamCircuit N d)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    heisenbergObs U O x =
      (U.eval x : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * O *
        (U.eval x : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by rfl

theorem heisenbergObs_precompose {N d : ℕ} (U : ParamCircuit N d)
    (W : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    heisenbergObs (U.precompose W) O x =
      (W : Matrix _ _ ℂ)ᴴ * heisenbergObs U O x * (W : Matrix _ _ ℂ) := by
  simp only [heisenbergObs, ParamCircuit.eval_precompose, Submonoid.coe_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem heisenbergObs_isHermitian {N d : ℕ} (U : ParamCircuit N d)
    {O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hO : O.IsHermitian) (x : Fin d → ℝ) :
    (heisenbergObs U O x).IsHermitian := by
  rw [heisenbergObs, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]

/-- Real-valued expectation-value function $f(\bx) = \mathrm{Re}\,\mathrm{Tr}(\rho_0 O(\bx; U))$
(Eq. (1)); for Hermitian $\rho_0, O$ the trace is purely real. -/
noncomputable def targetFn {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) : ℝ :=
  (ρ₀ * heisenbergObs U O x).trace.re

theorem targetFn_eq {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    targetFn U ρ₀ O x = (ρ₀ * heisenbergObs U O x).trace.re := by rfl

theorem trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem trace_targetFn_eq_ofReal {N d : ℕ} (U : ParamCircuit N d)
    {ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hρ : ρ₀.IsHermitian) (hO : O.IsHermitian) (x : Fin d → ℝ) :
    (ρ₀ * heisenbergObs U O x).trace = (targetFn U ρ₀ O x : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [trace_mul_im_eq_zero_of_isHermitian hρ (heisenbergObs_isHermitian U hO x)]

/-- Function class $\mathcal{F}_{\mathcal{U}}$ associated with a circuit family $\mathcal{U}$
(Eq. (1), `eq:target_function_set`). -/
def targetFunctionClass {N d : ℕ} (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (Uset : Set (ParamCircuit N d)) : Set ((Fin d → ℝ) → ℝ) :=
  { f | ∃ U ∈ Uset, f = targetFn U ρ₀ O }

/-! ### 2. Frequency modes $\Lambda = \{-1, 0, 1\}^d$, trigonometric basis, and Eq. (3) -/

/-- Single-coordinate trigonometric mode in $\{0, +1, -1\}$ corresponding to $\{1, \cos, \sin\}$. -/
inductive FreqMode : Type
  | zero : FreqMode
  | cos : FreqMode
  | sin : FreqMode
  deriving DecidableEq, Repr

instance instFintypeFreqMode : Fintype FreqMode where
  elems := {.zero, .cos, .sin}
  complete m := by cases m <;> simp

instance instNonemptyFreqMode : Nonempty FreqMode := ⟨.zero⟩

@[simp]
theorem card_freqMode : Fintype.card FreqMode = 3 := rfl

/-- Multi-index frequency vector $\bomega \in \Lambda = \{-1, 0, 1\}^d$. -/
abbrev FreqVec (d : ℕ) : Type := Fin d → FreqMode

theorem card_freqVec (d : ℕ) : Fintype.card (FreqVec d) = 3 ^ d := by
  simp [FreqVec]

/-- Hamming weight $\|\bomega\|_0 = |\{j : \omega_j \ne 0\}|$. -/
def hammingWeight {d : ℕ} (ω : FreqVec d) : ℕ :=
  (Finset.univ.filter fun j : Fin d => ω j ≠ .zero).card

theorem hammingWeight_eq {d : ℕ} (ω : FreqVec d) :
    hammingWeight ω = (Finset.univ.filter fun j : Fin d => ω j ≠ .zero).card := by rfl

@[simp]
theorem hammingWeight_zero_dim (ω : FreqVec 0) : hammingWeight ω = 0 := by
  simp [hammingWeight]

theorem hammingWeight_le {d : ℕ} (ω : FreqVec d) : hammingWeight ω ≤ d := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin d))) (fun j => ω j ≠ .zero)
  simpa [hammingWeight] using h

/-- Single-coordinate trigonometric factor: $1$, $\cos(x)$, or $\sin(x)$. -/
noncomputable def trigFactor : FreqMode → ℝ → ℝ
  | .zero, _ => 1
  | .cos, x => Real.cos x
  | .sin, x => Real.sin x

@[simp]
theorem trigFactor_zero (x : ℝ) : trigFactor .zero x = 1 := by rfl

@[simp]
theorem trigFactor_cos (x : ℝ) : trigFactor .cos x = Real.cos x := by rfl

@[simp]
theorem trigFactor_sin (x : ℝ) : trigFactor .sin x = Real.sin x := by rfl

@[fun_prop]
theorem continuous_trigFactor (m : FreqMode) : Continuous (trigFactor m) := by
  cases m
  · exact continuous_const
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem abs_trigFactor_le_one (m : FreqMode) (x : ℝ) : |trigFactor m x| ≤ 1 := by
  cases m
  · simp [trigFactor]
  · exact Real.abs_cos_le_one x
  · exact Real.abs_sin_le_one x

/-- Product trigonometric basis function $\Phi_{\bomega}(\bx) = \prod_{j=1}^d \phi_{\omega_j}(x_j)$
(Eq. (3)). -/
noncomputable def trigBasis {d : ℕ} (ω : FreqVec d) (x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, trigFactor (ω j) (x j)

theorem trigBasis_eq {d : ℕ} (ω : FreqVec d) (x : Fin d → ℝ) :
    trigBasis ω x = ∏ j : Fin d, trigFactor (ω j) (x j) := by rfl

@[fun_prop]
theorem continuous_trigBasis {d : ℕ} (ω : FreqVec d) : Continuous (trigBasis ω) := by
  unfold trigBasis
  fun_prop

theorem abs_trigBasis_le_one {d : ℕ} (ω : FreqVec d) (x : Fin d → ℝ) :
    |trigBasis ω x| ≤ 1 := by
  rw [trigBasis, Finset.abs_prod]
  have haux : ∀ s : Finset (Fin d), ∏ j ∈ s, |trigFactor (ω j) (x j)| ≤ 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      calc
        |trigFactor (ω a) (x a)| * ∏ j ∈ s, |trigFactor (ω j) (x j)|
          ≤ 1 * 1 := mul_le_mul (abs_trigFactor_le_one _ _) ih
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact haux Finset.univ

/-- Single-rotation mode-splitting superoperator on $N$-qubit operators for wire `q`. -/
noncomputable def rzModeSplit {N : ℕ} (q : Fin N) (m : FreqMode)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  let Z := pauliStringMatrix N (singleZ q)
  match m with
  | .zero => (2 : ℂ)⁻¹ • (A + Z * A * Z)
  | .cos => (2 : ℂ)⁻¹ • (A - Z * A * Z)
  | .sin => (Complex.I / 2) • (Z * A - A * Z)

theorem rzModeSplit_isHermitian {N : ℕ} (q : Fin N) (m : FreqMode)
    {A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hA : A.IsHermitian) :
    (rzModeSplit q m A).IsHermitian := by
  have hZ := pauliStringMatrix_isHermitian N (singleZ q)
  cases m <;> simp only [rzModeSplit]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hZ.eq, Matrix.mul_assoc]
    simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hZ.eq, Matrix.mul_assoc]
    simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hZ.eq]
    have hstar : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [neg_div]
    rw [hstar, neg_smul, ← smul_neg, neg_sub]

/-- Recursive mode operator $Q_{\bomega}(U, O)$ appearing in the trigonometric expansion (Eq. (3)).
-/
noncomputable def modeOp {N : ℕ} : ∀ {d : ℕ}, ParamCircuit N d →
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ → FreqVec d →
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | 0, U, O, _ =>
      (U.blocks 0 : Matrix _ _ ℂ)ᴴ * O * (U.blocks 0 : Matrix _ _ ℂ)
  | _ + 1, U, O, ω =>
      let A := modeOp U.tail O (fun j => ω j.succ)
      (U.blocks 0 : Matrix _ _ ℂ)ᴴ * rzModeSplit (U.wires 0) (ω 0) A * (U.blocks 0 : Matrix _ _ ℂ)

theorem modeOp_isHermitian {N : ℕ} : ∀ {d : ℕ} (U : ParamCircuit N d)
    {O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (_ : O.IsHermitian) (ω : FreqVec d),
    (modeOp U O ω).IsHermitian
  | 0, U, O, hO, _ => by
      simp only [modeOp, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]
  | _ + 1, U, O, hO, ω => by
      have hA := modeOp_isHermitian U.tail hO (fun j => ω j.succ)
      have hS := rzModeSplit_isHermitian (U.wires 0) (ω 0) hA
      simp only [modeOp, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hS.eq, Matrix.mul_assoc]

theorem modeOp_precompose {N d : ℕ} (U : ParamCircuit N d)
    (W : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) :
    modeOp (U.precompose W) O ω =
      (W : Matrix _ _ ℂ)ᴴ * modeOp U O ω * (W : Matrix _ _ ℂ) := by
  cases d with
  | zero =>
    simp [modeOp, ParamCircuit.precompose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  | succ d =>
    have htail : (U.precompose W).tail = U.tail := by
      ext j
      · rfl
      · simp [ParamCircuit.tail, ParamCircuit.precompose]
    change ((U.precompose W).blocks 0 : Matrix _ _ ℂ)ᴴ *
      rzModeSplit ((U.precompose W).wires 0) (ω 0)
        (modeOp (U.precompose W).tail O (fun j => ω j.succ)) *
      ((U.precompose W).blocks 0 : Matrix _ _ ℂ) = _
    rw [htail]
    simp only [modeOp, ParamCircuit.precompose, ↓reduceIte, Submonoid.coe_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact trigonometric expansion of the Heisenberg-evolved observable $O(\bx; U)$ (Eq. (3)). -/
theorem heisenbergObs_eq_sum_modeOp {N : ℕ} : ∀ {d : ℕ} (U : ParamCircuit N d)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ),
    heisenbergObs U O x = ∑ ω : FreqVec d, (trigBasis ω x : ℂ) • modeOp U O ω
  | 0, U, O, x => by
      have huniq : (Finset.univ : Finset (FreqVec 0)) = {Fin.elim0} := by
        ext ω
        exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _),
          fun _ => Finset.mem_univ _⟩
      rw [huniq, Finset.sum_singleton]
      simp [heisenbergObs, ParamCircuit.eval_zero, trigBasis, modeOp]
  | d + 1, U, O, x => by
      have ih := heisenbergObs_eq_sum_modeOp U.tail O (fun j => x j.succ)
      have heval : heisenbergObs U O x =
          (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
            ((rzMatrix N (U.wires 0) (x 0) : Matrix _ _ ℂ)ᴴ *
              heisenbergObs U.tail O (fun j => x j.succ) *
              (rzMatrix N (U.wires 0) (x 0) : Matrix _ _ ℂ)) *
            (U.blocks 0 : Matrix _ _ ℂ) := by
        simp only [heisenbergObs, ParamCircuit.eval_succ, Submonoid.coe_mul,
          Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heval, ih]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hstep : ∀ ω' : FreqVec d,
          (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
            ((rzMatrix N (U.wires 0) (x 0) : Matrix _ _ ℂ)ᴴ *
              modeOp U.tail O ω' *
              (rzMatrix N (U.wires 0) (x 0) : Matrix _ _ ℂ)) *
            (U.blocks 0 : Matrix _ _ ℂ) =
          ∑ m : FreqMode, (trigFactor m (x 0) : ℂ) •
            ((U.blocks 0 : Matrix _ _ ℂ)ᴴ * rzModeSplit (U.wires 0) m (modeOp U.tail O ω') *
              (U.blocks 0 : Matrix _ _ ℂ)) := by
        intro ω'
        rw [rzMatrix_conj_eq (U.wires 0) (x 0) (modeOp U.tail O ω')]
        have hsum3 :
            (∑ m : FreqMode, (trigFactor m (x 0) : ℂ) •
              ((U.blocks 0 : Matrix _ _ ℂ)ᴴ * rzModeSplit (U.wires 0) m (modeOp U.tail O ω') *
                (U.blocks 0 : Matrix _ _ ℂ))) =
            (1 : ℂ) • ((U.blocks 0 : Matrix _ _ ℂ)ᴴ *
                rzModeSplit (U.wires 0) .zero (modeOp U.tail O ω') *
                (U.blocks 0 : Matrix _ _ ℂ)) +
            (Real.cos (x 0) : ℂ) • ((U.blocks 0 : Matrix _ _ ℂ)ᴴ *
                rzModeSplit (U.wires 0) .cos (modeOp U.tail O ω') *
                (U.blocks 0 : Matrix _ _ ℂ)) +
            (Real.sin (x 0) : ℂ) • ((U.blocks 0 : Matrix _ _ ℂ)ᴴ *
                rzModeSplit (U.wires 0) .sin (modeOp U.tail O ω') *
                (U.blocks 0 : Matrix _ _ ℂ)) := by
          have hU : (Finset.univ : Finset FreqMode) = {.zero, .cos, .sin} := rfl
          rw [hU]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton, trigFactor, Complex.ofReal_one, reduceCtorEq, or_self,
            not_false_eq_true, add_assoc]
        rw [hsum3]
        simp only [rzModeSplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          one_smul]
      have hreassoc :
          ∑ ω' : FreqVec d,
            (U.blocks 0 : Matrix _ _ ℂ)ᴴ *
              ((rzMatrix N (U.wires 0) (x 0) : Matrix _ _ ℂ)ᴴ *
                ((trigBasis ω' (fun j => x j.succ) : ℂ) • modeOp U.tail O ω') *
                (rzMatrix N (U.wires 0) (x 0) : Matrix _ _ ℂ)) *
              (U.blocks 0 : Matrix _ _ ℂ) =
          ∑ ω' : FreqVec d, ∑ m : FreqMode,
            ((trigFactor m (x 0) * trigBasis ω' (fun j => x j.succ) : ℝ) : ℂ) •
              ((U.blocks 0 : Matrix _ _ ℂ)ᴴ * rzModeSplit (U.wires 0) m (modeOp U.tail O ω') *
                (U.blocks 0 : Matrix _ _ ℂ)) := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [hstep ω', Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_smul, Complex.ofReal_mul, mul_comm]
      rw [hreassoc]
      let eqv : FreqVec (d + 1) ≃ FreqMode × FreqVec d :=
        { toFun := fun ω => (ω 0, fun j => ω j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ω => by ext j; refine Fin.cases rfl (fun _ => rfl) j
          right_inv := fun ⟨m, ω'⟩ => by ext <;> rfl }
      rw [Finset.sum_comm]
      have hprod_sum :
          (∑ p : FreqMode × FreqVec d,
            ((trigFactor p.1 (x 0) * trigBasis p.2 (fun j => x j.succ) : ℝ) : ℂ) •
              ((U.blocks 0 : Matrix _ _ ℂ)ᴴ * rzModeSplit (U.wires 0) p.1 (modeOp U.tail O p.2) *
                (U.blocks 0 : Matrix _ _ ℂ))) =
          ∑ m : FreqMode, ∑ ω' : FreqVec d,
            ((trigFactor m (x 0) * trigBasis ω' (fun j => x j.succ) : ℝ) : ℂ) •
              ((U.blocks 0 : Matrix _ _ ℂ)ᴴ * rzModeSplit (U.wires 0) m (modeOp U.tail O ω') *
                (U.blocks 0 : Matrix _ _ ℂ)) :=
        Fintype.sum_prod_type _
      rw [← hprod_sum]
      refine (Fintype.sum_equiv eqv _ _ fun ω => ?_).symm
      dsimp only [eqv, Equiv.coe_fn_mk]
      rw [trigBasis, Fin.prod_univ_succ]
      rfl

/-- Exact trigonometric expansion of the expectation-value function
$f(\bx) = \sum_{\bomega \in \Lambda} \Phi_{\bomega}(\bx) \mathrm{Tr}(\rho_0 Q_{\bomega})$
(Eq. (3), `eq:f_x_tri_expansion`). -/
theorem targetFn_eq_sum_modeOp {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    targetFn U ρ₀ O x =
      ∑ ω : FreqVec d, trigBasis ω x * (ρ₀ * modeOp U O ω).trace.re := by
  rw [targetFn, heisenbergObs_eq_sum_modeOp, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- The real mode coefficient $c_{\bomega} = \mathrm{Re}\,\mathrm{Tr}(\rho_0 Q_{\bomega})$. -/
noncomputable def modeCoeff {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) : ℝ :=
  (ρ₀ * modeOp U O ω).trace.re

theorem modeCoeff_eq {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) :
    modeCoeff U ρ₀ O ω = (ρ₀ * modeOp U O ω).trace.re := by rfl

theorem targetFn_eq_sum_modeCoeff {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (x : Fin d → ℝ) :
    targetFn U ρ₀ O x = ∑ ω : FreqVec d, modeCoeff U ρ₀ O ω * trigBasis ω x := by
  rw [targetFn_eq_sum_modeOp]
  exact Finset.sum_congr rfl fun ω _ => mul_comm _ _

@[fun_prop]
theorem continuous_targetFn {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Continuous (targetFn U ρ₀ O) := by
  have heq : targetFn U ρ₀ O = fun x => ∑ ω : FreqVec d, modeCoeff U ρ₀ O ω * trigBasis ω x :=
    funext (targetFn_eq_sum_modeCoeff U ρ₀ O)
  rw [heq]
  fun_prop

/-! ### 3. Uniform measure on $[-\pi, \pi]^d$, orthogonality, Parseval, and expected risk -/

/-- One-dimensional uniform probability measure on $(-\pi, \pi]$, reusing
`TauCeti.Probability.uniformMeasure`. -/
noncomputable def unifAngleMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-Real.pi) Real.pi

instance instIsProbabilityMeasureUnifAngle : IsProbabilityMeasure unifAngleMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith [Real.pi_pos])

/-- $d$-dimensional uniform probability measure on $[-\pi, \pi]^d$. -/
noncomputable def unifBoxMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => unifAngleMeasure

instance instIsProbabilityMeasureUnifBox (d : ℕ) : IsProbabilityMeasure (unifBoxMeasure d) := by
  unfold unifBoxMeasure
  infer_instance

theorem integral_unifAngle (g : ℝ → ℝ) :
    ∫ x, g x ∂unifAngleMeasure = (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, g x := by
  have hlt : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [unifAngleMeasure, TauCeti.Probability.integral_uniformMeasure hlt]
  have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hlen]
  ring

private theorem intervalIntegral_cos_two_mul :
    ∫ x in (-Real.pi)..Real.pi, Real.cos (2 * x) = 0 := by
  have hc := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
    (f := Real.cos) (c := (2 : ℝ)) (by norm_num)
  rw [integral_cos] at hc
  have hsin : Real.sin (2 * Real.pi) - Real.sin (2 * -Real.pi) = 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_two_pi]; ring
  rw [hsin, smul_zero] at hc
  exact hc

private theorem intervalIntegral_sin_two_mul :
    ∫ x in (-Real.pi)..Real.pi, Real.sin (2 * x) = 0 := by
  have hc := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
    (f := Real.sin) (c := (2 : ℝ)) (by norm_num)
  rw [integral_sin] at hc
  have hcos : Real.cos (2 * -Real.pi) - Real.cos (2 * Real.pi) = 0 := by
    rw [mul_neg, Real.cos_neg]; ring
  rw [hcos, smul_zero] at hc
  exact hc

theorem integral_trigFactor_mul (a b : FreqMode) :
    ∫ x, trigFactor a x * trigFactor b x ∂unifAngleMeasure =
      if a = b then (if a = .zero then 1 else (2 : ℝ)⁻¹) else 0 := by
  rw [integral_unifAngle]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 2) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => Real.cos (2 * x) / 2) volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2).intervalIntegrable
      _ _
  cases a <;> cases b <;> simp only [trigFactor, ↓reduceIte]
  · simp [intervalIntegral.integral_const, hlen]
    field_simp [h2pi]
  · have hne : FreqMode.zero ≠ FreqMode.cos := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    simp [integral_cos, Real.sin_pi, Real.sin_neg]
  · have hne : FreqMode.zero ≠ FreqMode.sin := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    simp [integral_sin, Real.cos_pi, Real.cos_neg]
  · have hne : FreqMode.cos ≠ FreqMode.zero := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    simp [integral_cos, Real.sin_pi, Real.sin_neg]
  · have hne : FreqMode.cos ≠ FreqMode.zero := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    have hsplit : (fun x : ℝ => Real.cos x * Real.cos x) =
        fun x => (1 : ℝ) / 2 + Real.cos (2 * x) / 2 := by
      funext x; have := Real.cos_two_mul x; linarith
    rw [hsplit, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_div, intervalIntegral_cos_two_mul, zero_div, add_zero,
      smul_eq_mul, hlen]
    field_simp [h2pi]
  · have hne : FreqMode.cos ≠ FreqMode.sin := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    have hcs : (fun x : ℝ => Real.cos x * Real.sin x) = fun x => Real.sin (2 * x) / 2 := by
      funext x; have := Real.sin_two_mul x; linarith
    rw [hcs, intervalIntegral.integral_div, intervalIntegral_sin_two_mul]; ring
  · have hne : FreqMode.sin ≠ FreqMode.zero := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    simp [integral_sin, Real.cos_pi, Real.cos_neg]
  · have hne : FreqMode.sin ≠ FreqMode.cos := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    have hsc : (fun x : ℝ => Real.sin x * Real.cos x) = fun x => Real.sin (2 * x) / 2 := by
      funext x; have := Real.sin_two_mul x; linarith
    rw [hsc, intervalIntegral.integral_div, intervalIntegral_sin_two_mul]; ring
  · have hne : FreqMode.sin ≠ FreqMode.zero := by decide
    rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    have hsplit : (fun x : ℝ => Real.sin x * Real.sin x) =
        fun x => (1 : ℝ) / 2 - Real.cos (2 * x) / 2 := by
      funext x
      have hc := Real.cos_two_mul' x
      have hsc := Real.sin_sq_add_cos_sq x
      nlinarith
    rw [hsplit, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_div, intervalIntegral_cos_two_mul, zero_div, sub_zero,
      smul_eq_mul, hlen]
    field_simp [h2pi]

/-- Orthogonality of the $d$-dimensional trigonometric basis under `unifBoxMeasure d`:
$\mathbb{E}_{\bx \sim [-\pi, \pi]^d}[\Phi_{\bomega}(\bx)\Phi_{\bomega'}(\bx)]
  = \delta_{\bomega, \bomega'} 2^{-\|\bomega\|_0}$. -/
theorem integral_trigBasis_mul {d : ℕ} (ω ω' : FreqVec d) :
    ∫ x, trigBasis ω x * trigBasis ω' x ∂(unifBoxMeasure d) =
      if ω = ω' then (2 : ℝ)⁻¹ ^ hammingWeight ω else 0 := by
  have hprod : (fun x : Fin d → ℝ => trigBasis ω x * trigBasis ω' x) =
      fun x => ∏ j : Fin d, (trigFactor (ω j) (x j) * trigFactor (ω' j) (x j)) := by
    funext x
    simp [trigBasis, Finset.prod_mul_distrib]
  rw [hprod, unifBoxMeasure]
  have hpi := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin d => unifAngleMeasure)
    (fun j y => trigFactor (ω j) y * trigFactor (ω' j) y)
  rw [hpi]
  simp_rw [integral_trigFactor_mul]
  by_cases h : ω = ω'
  · subst h
    rw [ite_eq_left_iff.mpr fun hc => absurd rfl hc]
    simp only [↓reduceIte]
    rw [hammingWeight]
    have hsplit : (∏ j : Fin d, if ω j = .zero then (1 : ℝ) else (2 : ℝ)⁻¹) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin d => ω j ≠ .zero), (2 : ℝ)⁻¹ := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : ω j = .zero <;> simp [hj]
    rw [hsplit, Finset.prod_const]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc h]
    have hex : ∃ j : Fin d, ω j ≠ ω' j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem integral_trigBasis_sq {d : ℕ} (ω : FreqVec d) :
    ∫ x, trigBasis ω x ^ 2 ∂(unifBoxMeasure d) = (2 : ℝ)⁻¹ ^ hammingWeight ω := by
  simpa [sq] using integral_trigBasis_mul ω ω

theorem integrable_trigBasis_mul {d : ℕ} (ω ω' : FreqVec d) :
    Integrable (fun x => trigBasis ω x * trigBasis ω' x) (unifBoxMeasure d) := by
  refine Integrable.of_bound
    ((continuous_trigBasis ω).mul (continuous_trigBasis ω')).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |trigBasis ω x| * |trigBasis ω' x| ≤ 1 * 1 :=
      mul_le_mul (abs_trigBasis_le_one ω x) (abs_trigBasis_le_one ω' x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Parseval's identity for arbitrary trigonometric polynomials on $[-\pi, \pi]^d$. -/
theorem parseval_trigPoly {d : ℕ} (c : FreqVec d → ℝ) :
    ∫ x, (∑ ω : FreqVec d, c ω * trigBasis ω x) ^ 2 ∂(unifBoxMeasure d) =
      ∑ ω : FreqVec d, (2 : ℝ)⁻¹ ^ hammingWeight ω * c ω ^ 2 := by
  have hexpand :
      (fun x : Fin d → ℝ => (∑ ω : FreqVec d, c ω * trigBasis ω x) ^ 2) =
        fun x => ∑ ω : FreqVec d, ∑ ω' : FreqVec d,
          (c ω * c ω') * (trigBasis ω x * trigBasis ω' x) := by
    funext x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => by ring
  rw [hexpand, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [MeasureTheory.integral_finsetSum]
    · simp_rw [integral_const_mul, integral_trigBasis_mul]
      rw [Finset.sum_eq_single ω]
      · simp [sq]; ring
      · intro ω' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ ω) h
    · intro ω' _
      exact (integrable_trigBasis_mul ω ω').const_mul _
  · intro ω _
    exact MeasureTheory.integrable_finsetSum _ fun ω' _ =>
      (integrable_trigBasis_mul ω ω').const_mul _

/-- Expected prediction error / risk $\mathsf{R}(h) = \mathbb{E}_{\bx \sim \mathbb{D}}|h(\bx) -
f(\bx)|^2$ (Eq. (2), `eq:prediction_error`). -/
noncomputable def expectedRisk {d : ℕ} (μ : Measure (Fin d → ℝ))
    (f h : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, (h x - f x) ^ 2 ∂μ

theorem expectedRisk_eq {d : ℕ} (μ : Measure (Fin d → ℝ))
    (f h : (Fin d → ℝ) → ℝ) :
    expectedRisk μ f h = ∫ x, (h x - f x) ^ 2 ∂μ := by rfl

theorem expectedRisk_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (f h : (Fin d → ℝ) → ℝ) :
    0 ≤ expectedRisk μ f h :=
  integral_nonneg fun _ => sq_nonneg _

/-- Second moment $\nu_f = \mathbb{E}_{\bx \sim [-\pi, \pi]^d}[f(\bx)^2]$ (Lemma 1 & Theorem 2). -/
noncomputable def secondMoment {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂(unifBoxMeasure d)

theorem secondMoment_eq {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    secondMoment f = ∫ x, f x ^ 2 ∂(unifBoxMeasure d) := by rfl

theorem secondMoment_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) : 0 ≤ secondMoment f :=
  integral_nonneg fun _ => sq_nonneg _

theorem secondMoment_targetFn {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    secondMoment (targetFn U ρ₀ O) =
      ∑ ω : FreqVec d, (2 : ℝ)⁻¹ ^ hammingWeight ω * modeCoeff U ρ₀ O ω ^ 2 := by
  have heq : targetFn U ρ₀ O = fun x => ∑ ω : FreqVec d, modeCoeff U ρ₀ O ω * trigBasis ω x :=
    funext (targetFn_eq_sum_modeCoeff U ρ₀ O)
  rw [secondMoment, heq, parseval_trigPoly]

/-! ### 4. Mode entropy, Dynamical Stabilizer Entropy (Eq. (4)–(5)), and OSE -/

/-- Unnormalized mode weight
$\tilde{p}(\bomega) = \mathbb{E}_{\bx \sim \mathbb{D}}[\Phi_{\bomega}(\bx)^2] \cdot
(\mathrm{Re}\,\mathrm{Tr}(\rho_0 Q_{\bomega}))^2$ (Section 2.2, L257). -/
noncomputable def modeWeight {N d : ℕ} (μ : Measure (Fin d → ℝ)) (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) : ℝ :=
  (∫ x, trigBasis ω x ^ 2 ∂μ) * modeCoeff U ρ₀ O ω ^ 2

theorem modeWeight_nonneg {N d : ℕ} (μ : Measure (Fin d → ℝ)) (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) :
    0 ≤ modeWeight μ U ρ₀ O ω :=
  mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)

theorem modeWeight_unif {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) :
    modeWeight (unifBoxMeasure d) U ρ₀ O ω =
      (2 : ℝ)⁻¹ ^ hammingWeight ω * modeCoeff U ρ₀ O ω ^ 2 := by
  rw [modeWeight, integral_trigBasis_sq]

theorem sum_modeWeight_unif {N d : ℕ} (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ∑ ω : FreqVec d, modeWeight (unifBoxMeasure d) U ρ₀ O ω =
      secondMoment (targetFn U ρ₀ O) := by
  simp_rw [modeWeight_unif]
  exact (secondMoment_targetFn U ρ₀ O).symm

/-- Normalized mode distribution $p(\bomega) = \tilde{p}(\bomega) / \sum_{\bomega'}
\tilde{p}(\bomega')$ (returning `0` when the total weight vanishes). -/
noncomputable def modeProb {N d : ℕ} (μ : Measure (Fin d → ℝ)) (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) : ℝ :=
  let Z := ∑ ω' : FreqVec d, modeWeight μ U ρ₀ O ω'
  if Z ≤ 0 then 0 else modeWeight μ U ρ₀ O ω / Z

theorem modeProb_eq {N d : ℕ} (μ : Measure (Fin d → ℝ)) (U : ParamCircuit N d)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ω : FreqVec d) :
    modeProb μ U ρ₀ O ω =
      if ∑ ω' : FreqVec d, modeWeight μ U ρ₀ O ω' ≤ 0 then 0
      else modeWeight μ U ρ₀ O ω / ∑ ω' : FreqVec d, modeWeight μ U ρ₀ O ω' := by rfl

/-- Order-$\alpha$ mode Rényi entropy $\mathcal{S}^{(\alpha)}[O(\bx; U)]$ (Section 2.2, L257). -/
noncomputable def modeEntropy {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : ℝ :=
  renyiEntropy α (modeWeight μ U ρ₀ O)

theorem modeEntropy_eq {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    modeEntropy α μ U ρ₀ O = renyiEntropy α (modeWeight μ U ρ₀ O) := by rfl

theorem modeEntropy_nonneg {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    0 ≤ modeEntropy α μ U ρ₀ O :=
  renyiEntropy_nonneg hα (modeWeight_nonneg μ U ρ₀ O)

theorem modeEntropy_le_mul_logb_three {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    modeEntropy α μ U ρ₀ O ≤ (d : ℝ) * Real.logb 2 3 := by
  have hle := renyiEntropy_le_logb_card (ι := FreqVec d) hα (modeWeight_nonneg μ U ρ₀ O)
  rw [card_freqVec, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow] at hle
  exact hle

/-- The special unitary group $\mathbb{SU}(2^N)$ on $N$ qubits. -/
def specialUnitaryGroup (N : ℕ) : Set (Matrix.unitaryGroup (Fin N → Bool) ℂ) :=
  { V | (V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ).det = 1 }

theorem one_mem_specialUnitaryGroup (N : ℕ) : (1 : Matrix.unitaryGroup (Fin N → Bool) ℂ) ∈
    specialUnitaryGroup N := by
  simp [specialUnitaryGroup]

/-- Dynamical stabilizer entropy (DSE) of order $\alpha$:
$$\mathcal{M}^{(\alpha)}[O(\bx; U)] = \sup_{V \in \mathbb{SU}(2^N)}
  \mathcal{S}^{(\alpha)}[V^\dagger O(\bx; U) V]$$
(Eq. (4), `eq:SSE`). -/
noncomputable def dse {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ V ∈ specialUnitaryGroup N, r = modeEntropy α μ (U.precompose V) ρ₀ O }

/-- Every unitary $W \in \mathbb{U}(2^N)$ differs from an element of $\mathbb{SU}(2^N)$ by a
global unit-modulus phase $e^{i\theta}$, which cancels under conjugation $V^\dagger (\cdot) V$. -/
theorem exists_specialUnitary_conj_eq (N : ℕ) (W : Matrix.unitaryGroup (Fin N → Bool) ℂ) :
    ∃ V ∈ specialUnitaryGroup N,
      ∀ A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
        (V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
          (V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
          (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
            (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  let Wm : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := W
  have hWW : Wm * Wmᴴ = 1 := by
    simpa [Wm, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.2
  have hdet_norm : ‖Wm.det‖ = 1 := by
    have hmul : Wm.det * star Wm.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hWW, Matrix.det_one]
    have hnsq : ‖Wm.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg Wm.det]
  have hdet_ne : Wm.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdet_norm; norm_num at hdet_norm
  let θ : ℝ := Complex.arg Wm.det / ((2 : ℝ) ^ N)
  let c : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    dsimp only [c]
    have : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hc_mul_star : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
    norm_num
  have hdet_eq : Complex.exp (Complex.I * (Complex.arg Wm.det : ℂ)) = Wm.det := by
    have h := Complex.norm_mul_exp_arg_mul_I Wm.det
    rw [hdet_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hc_pow : c ^ Fintype.card (Fin N → Bool) * Wm.det = 1 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    dsimp only [c]
    rw [← Complex.exp_nat_mul]
    have hexp_eq : ((2 ^ N : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)) =
        -(Complex.I * (Complex.arg Wm.det : ℂ)) := by
      dsimp only [θ]
      have h2N : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      push_cast
      field_simp [h2N]
    rw [hexp_eq, Complex.exp_neg, hdet_eq, inv_mul_cancel₀ hdet_ne]
  let V : Matrix.unitaryGroup (Fin N → Bool) ℂ :=
    ⟨c • Wm, by
      rw [Matrix.mem_unitaryGroup_iff]
      simp only [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hWW]
      rw [mul_comm, hc_mul_star, one_smul]⟩
  refine ⟨V, ?_, fun A => ?_⟩
  · change (c • Wm).det = 1
    rw [Matrix.det_smul]
    exact hc_pow
  · change (c • Wm)ᴴ * A * (c • Wm) = Wmᴴ * A * Wm
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc_mul_star, one_smul]

theorem modeEntropy_congr_conj {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (V W : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hVW : ∀ A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ,
      (V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (V : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * A *
        (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) :
    modeEntropy α μ (U.precompose V) ρ₀ O = modeEntropy α μ (U.precompose W) ρ₀ O := by
  unfold modeEntropy modeWeight modeCoeff
  have hmode : ∀ ω, modeOp (U.precompose V) O ω = modeOp (U.precompose W) O ω := fun ω => by
    rw [modeOp_precompose, modeOp_precompose, hVW]
  simp_rw [hmode]

/-- `dse` equals the supremum over the full unitary group $\mathbb{U}(2^N)$. -/
theorem dse_eq_sSup_unitary {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    dse α μ U ρ₀ O =
      sSup { r : ℝ | ∃ V : Matrix.unitaryGroup (Fin N → Bool) ℂ,
        r = modeEntropy α μ (U.precompose V) ρ₀ O } := by
  unfold dse
  congr 1
  ext r
  constructor
  · rintro ⟨V, _, rfl⟩; exact ⟨V, rfl⟩
  · rintro ⟨W, rfl⟩
    obtain ⟨V, hV, hconj⟩ := exists_specialUnitary_conj_eq N W
    exact ⟨V, hV, (modeEntropy_congr_conj α μ U V W ρ₀ O hconj).symm⟩

private theorem dse_set_nonempty {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    { r : ℝ | ∃ V ∈ specialUnitaryGroup N,
      r = modeEntropy α μ (U.precompose V) ρ₀ O }.Nonempty :=
  ⟨modeEntropy α μ (U.precompose 1) ρ₀ O, 1, one_mem_specialUnitaryGroup N, rfl⟩

private theorem dse_set_bddAbove {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    BddAbove { r : ℝ | ∃ V ∈ specialUnitaryGroup N,
      r = modeEntropy α μ (U.precompose V) ρ₀ O } := by
  refine ⟨(d : ℝ) * Real.logb 2 3, ?_⟩
  rintro r ⟨V, _, rfl⟩
  exact modeEntropy_le_mul_logb_three hα μ (U.precompose V) ρ₀ O

/-- The mode entropy $\mathcal{S}^{(\alpha)}$ is upper-bounded by the dynamical stabilizer
entropy $\mathcal{M}^{(\alpha)}$. -/
theorem modeEntropy_le_dse {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    modeEntropy α μ U ρ₀ O ≤ dse α μ U ρ₀ O := by
  have hmem : modeEntropy α μ U ρ₀ O ∈
      { r : ℝ | ∃ V ∈ specialUnitaryGroup N, r = modeEntropy α μ (U.precompose V) ρ₀ O } :=
    ⟨1, one_mem_specialUnitaryGroup N, by rw [ParamCircuit.precompose_one]⟩
  exact le_csSup (dse_set_bddAbove hα μ U ρ₀ O) hmem

/-- Non-negativity of DSE: $\mathcal{M}^{(\alpha)}[O(\bx; U)] \ge 0$ for all $\alpha > 0$
(Theorem 1). -/
theorem dse_nonneg {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    0 ≤ dse α μ U ρ₀ O :=
  (modeEntropy_nonneg hα μ U ρ₀ O).trans (modeEntropy_le_dse hα μ U ρ₀ O)

/-- Linear-in-$d$ upper bound on DSE:
$\mathcal{M}^{(\alpha)}[O(\bx; U)] \le (\log_2 3) \cdot d$ for every $U \in \mathsf{Arc}(N, d)$
(Theorem 1). -/
theorem dse_le_mul_logb_three {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    dse α μ U ρ₀ O ≤ (d : ℝ) * Real.logb 2 3 := by
  refine csSup_le (dse_set_nonempty α μ U ρ₀ O) ?_
  rintro r ⟨V, _, rfl⟩
  exact modeEntropy_le_mul_logb_three hα μ (U.precompose V) ρ₀ O

/-- Worst-case DSE over the entire circuit class $\mathsf{Arc}(N, d)$ is bounded by
$(\log_2 3) \cdot d$ (Theorem 1). -/
theorem sSup_dse_le_mul_logb_three {N d : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin d → ℝ))
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    sSup { r : ℝ | ∃ U : ParamCircuit N d, r = dse α μ U ρ₀ O } ≤ (d : ℝ) * Real.logb 2 3 := by
  by_cases hne : { r : ℝ | ∃ U : ParamCircuit N d, r = dse α μ U ρ₀ O }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨U, rfl⟩
    exact dse_le_mul_logb_three hα μ U ρ₀ O
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (Nat.cast_nonneg d) (Real.logb_nonneg one_lt_two (by norm_num))

/-- Fixed-gate invariance of DSE: precomposing $U(\bx)$ by any fixed unitary $W \in \mathbb{U}(2^N)$
leaves $\mathcal{M}^{(\alpha)}[O(\bx; U)]$ invariant (Theorem 1). -/
theorem dse_precompose_fixed {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (W : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    dse α μ (U.precompose W) ρ₀ O = dse α μ U ρ₀ O := by
  rw [dse_eq_sSup_unitary, dse_eq_sSup_unitary]
  congr 1
  ext r
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨W * V, by rw [ParamCircuit.precompose_mul]⟩
  · rintro ⟨V, rfl⟩
    exact ⟨W⁻¹ * V, by rw [ParamCircuit.precompose_mul, mul_inv_cancel_left]⟩

/-- State-side unitary invariance of DSE: conjugating $\rho_0$ by any fixed unitary $W$ leaves
$\mathcal{M}^{(\alpha)}$ unchanged. -/
theorem dse_conj_state_fixed {N d : ℕ} (α : ℝ) (μ : Measure (Fin d → ℝ))
    (U : ParamCircuit N d) (W : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    dse α μ U ((W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
      (W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) O = dse α μ U ρ₀ O := by
  rw [dse_eq_sSup_unitary, dse_eq_sSup_unitary]
  let Wm : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := W
  have hcoeff : ∀ (V : Matrix.unitaryGroup (Fin N → Bool) ℂ) (ω : FreqVec d),
      modeCoeff (U.precompose V) (Wm * ρ₀ * Wmᴴ) O ω =
        modeCoeff (U.precompose (V * W)) ρ₀ O ω := fun V ω => by
    let Vm : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := V
    simp only [modeCoeff, modeOp_precompose, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    change (Wm * ρ₀ * Wmᴴ * (Vmᴴ * modeOp U O ω * Vm)).trace.re =
      (ρ₀ * (Wmᴴ * Vmᴴ * modeOp U O ω * (Vm * Wm))).trace.re
    congr 1
    calc
      (Wm * ρ₀ * Wmᴴ * (Vmᴴ * modeOp U O ω * Vm)).trace
        = (Wm * (ρ₀ * Wmᴴ * Vmᴴ * modeOp U O ω * Vm)).trace := by simp [Matrix.mul_assoc]
      _ = (ρ₀ * Wmᴴ * Vmᴴ * modeOp U O ω * Vm * Wm).trace := Matrix.trace_mul_comm _ _
      _ = (ρ₀ * (Wmᴴ * Vmᴴ * modeOp U O ω * (Vm * Wm))).trace := by simp [Matrix.mul_assoc]
  have hmode : ∀ V : Matrix.unitaryGroup (Fin N → Bool) ℂ,
      modeEntropy α μ (U.precompose V) (Wm * ρ₀ * Wmᴴ) O =
        modeEntropy α μ (U.precompose (V * W)) ρ₀ O := fun V => by
    unfold modeEntropy modeWeight
    simp_rw [hcoeff V]
  congr 1
  ext r
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨V * W, hmode V⟩
  · rintro ⟨V, rfl⟩
    refine ⟨V * W⁻¹, ?_⟩
    rw [hmode (V * W⁻¹), inv_mul_cancel_right]

/-- Circuits with zero tunable rotation gates ($d = 0$, fixed gates only) have zero DSE. -/
theorem dse_eq_zero_of_zero_rotations {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Measure (Fin 0 → ℝ))
    (U : ParamCircuit N 0) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    dse α μ U ρ₀ O = 0 := by
  have hle := dse_le_mul_logb_three hα μ U ρ₀ O
  have hge := dse_nonneg hα μ U ρ₀ O
  simp at hle
  linarith

/-- Bounded-DSE circuit family $\mathcal{U}_\lambda = \{U \in \mathsf{Arc}(N, d) :
\mathcal{M}^{(1)}[O(\bx; U)] \le \mathcal{M}_\lambda\}$ (Eq. (5), `eq:dse_circuit`). -/
def boundedDSEClass {N d : ℕ} (μ : Measure (Fin d → ℝ))
    (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (M_lam : ℝ) :
    Set (ParamCircuit N d) :=
  { U | dse 1 μ U ρ₀ O ≤ M_lam }

theorem mem_boundedDSEClass {N d : ℕ} {μ : Measure (Fin d → ℝ)}
    {ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {M_lam : ℝ} {U : ParamCircuit N d} :
    U ∈ boundedDSEClass μ ρ₀ O M_lam ↔ dse 1 μ U ρ₀ O ≤ M_lam := by rfl

/-- Operator Stabilizer Entropy (OSE) $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[A]$ of an $N$-qubit
operator $A$ (Dowling et al. 2025; Theorem 1 `lem:ose_upper_bound`). -/
noncomputable def ose {N : ℕ} (α : ℝ) (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : ℝ :=
  renyiEntropy α (fun P : PauliString N => ‖pauliCoeff A P‖ ^ 2)

theorem ose_eq_renyiEntropy {N : ℕ} (α : ℝ) (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ose α A = renyiEntropy α (fun P : PauliString N => ‖pauliCoeff A P‖ ^ 2) := by rfl

theorem half_ose_two_le {N : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    ose 2 A / 2 ≤ ose α A :=
  half_renyiEntropy_two_le hα fun _ => sq_nonneg _

theorem ose_nonneg {N : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    0 ≤ ose α A :=
  renyiEntropy_nonneg hα fun _ => sq_nonneg _

theorem ose_pauliStringMatrix {N : ℕ} {α : ℝ} (hα : 0 < α) (P : PauliString N) :
    ose α (pauliStringMatrix N P) = 0 := by
  unfold ose
  have hwt : (fun Q : PauliString N => ‖pauliCoeff (pauliStringMatrix N P) Q‖ ^ 2) =
      fun Q => if Q ∈ ({P} : Finset (PauliString N)) then (1 : ℝ) else 0 := by
    funext Q
    rw [pauliCoeff_pauliStringMatrix]
    by_cases hQP : Q = P
    · subst hQP; simp
    · simp [hQP]
  rw [hwt, renyiEntropy_uniform_on hα {P} (Finset.singleton_nonempty P) zero_lt_one]
  simp

end Papers.arxiv_2608_02325
