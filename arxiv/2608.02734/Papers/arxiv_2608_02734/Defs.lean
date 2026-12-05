module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Qubitized Hamiltonian Simulation Degree Bounds

This module defines the mathematical objects of Matthew Pocrnic and Danial Motlagh,
*Improved constant factors for qubitized Hamiltonian simulation* (`arXiv:2608.02734`):

* the truncated Jacobi--Anger polynomial approximation and its uniform truncation error
  $\mathcal{T}_\epsilon(\tau, d)$ on $[-1, 1]$ (`jacobiAngerApprox`, `jacobiAngerTruncationError`);
* the analytic degree bounds derived from Kapteyn's and Watson's inequalities
  (`theta0`, `thetaUp`, `kapteynDegreeReal`, `kapteynDegree`, `thetaLoArg`, `thetaLo`,
  `thetaWatson`, `watsonDegree`);
* $(\alpha, m, \epsilon)$ block encodings on $m$ ancilla qubits and $n$ system qubits
  (`topLeftBlock`, `IsBlockEncoding`);
* $H$-independent unitary oracle query circuits with controlled access to $U_H$ and $U_H^\dagger$
  (`OracleOp`, `OracleCircuit`, `OracleCircuit.queryCount`, `OracleCircuit.eval`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2608_02734

/-! ### Jacobi--Anger Truncation Error -/

/-- The truncated Jacobi--Anger Chebyshev series
$J_0(\tau) + 2 \sum_{k=1}^{d-1} i^k J_k(\tau) T_k(x)$ of degree at most $d - 1$. -/
noncomputable def jacobiAngerApprox (τ : ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  Complex.besselJ 0 τ +
    2 * ∑ k ∈ Finset.Ico 1 d,
      Complex.I ^ k * Complex.besselJ (k : ℂ) τ *
        (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)

theorem jacobiAngerApprox_eq (τ : ℝ) (d : ℕ) (x : ℝ) :
    jacobiAngerApprox τ d x =
      Complex.besselJ 0 τ +
        2 * ∑ k ∈ Finset.Ico 1 d,
          Complex.I ^ k * Complex.besselJ (k : ℂ) τ *
            (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) := by
  rfl

/-- The uniform Jacobi--Anger truncation error
$\mathcal{T}_\epsilon(\tau, d) := \max_{x \in [-1, 1]}
|e^{i \tau x} - J_0(\tau) - 2 \sum_{k=1}^{d-1} i^k J_k(\tau) T_k(x)|$
from Eq. (6) (`eq:max_dev`) of `arXiv:2608.02734`. -/
noncomputable def jacobiAngerTruncationError (τ : ℝ) (d : ℕ) : ℝ :=
  sSup ((fun x : ℝ => ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖) ''
    Set.Icc (-1 : ℝ) 1)

@[fun_prop]
theorem continuous_jacobiAngerApprox (τ : ℝ) (d : ℕ) :
    Continuous (jacobiAngerApprox τ d) := by
  unfold jacobiAngerApprox
  fun_prop

@[fun_prop]
theorem continuous_jacobiAngerErr (τ : ℝ) (d : ℕ) :
    Continuous (fun x : ℝ => ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖) := by
  have h1 : Continuous (fun x : ℝ => Complex.exp (Complex.I * τ * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact (h1.sub (continuous_jacobiAngerApprox τ d)).norm

theorem jacobiAngerTruncationError_nonneg (τ : ℝ) (d : ℕ) :
    0 ≤ jacobiAngerTruncationError τ d := by
  have hbdd : BddAbove ((fun x : ℝ =>
      ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image (continuous_jacobiAngerErr τ d)).bddAbove
  exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)

theorem jacobiAngerTruncationError_le_iff {τ B : ℝ} {d : ℕ} :
    jacobiAngerTruncationError τ d ≤ B ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖ ≤ B := by
  have hne : ((fun x : ℝ =>
      ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖) ''
      Set.Icc (-1 : ℝ) 1).Nonempty :=
    ⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddAbove ((fun x : ℝ =>
      ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖) '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image (continuous_jacobiAngerErr τ d)).bddAbove
  rw [jacobiAngerTruncationError, csSup_le_iff hbdd hne]
  simp only [Set.forall_mem_image]

theorem norm_sub_jacobiAngerApprox_le {τ x : ℝ} {d : ℕ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖ ≤
      jacobiAngerTruncationError τ d :=
  jacobiAngerTruncationError_le_iff.mp le_rfl x hx

theorem exists_isMax_jacobiAngerTruncationError (τ : ℝ) (d : ℕ) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖Complex.exp (Complex.I * τ * x) - jacobiAngerApprox τ d x‖ =
        jacobiAngerTruncationError τ d := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_jacobiAngerErr τ d).continuousOn
  refine ⟨x, hx, le_antisymm (norm_sub_jacobiAngerApprox_le hx) ?_⟩
  exact jacobiAngerTruncationError_le_iff.mpr fun y hy => hmax hy

/-! ### Kapteyn and Watson Analytic Degree Parameters -/

/-- Auxiliary angle $\theta_0(\tau, \epsilon) := \left[\frac{3}{\tau} \ln\left(\frac{2}{\epsilon}
\right)\right]^{1/3}$ from Theorem 1 and Lemmas 2--3 of `arXiv:2608.02734`. -/
noncomputable def theta0 (τ ε : ℝ) : ℝ :=
  ((3 / τ) * Real.log (2 / ε)) ^ ((1 : ℝ) / 3)

theorem theta0_eq (τ ε : ℝ) :
    theta0 τ ε = ((3 / τ) * Real.log (2 / ε)) ^ ((1 : ℝ) / 3) := by rfl

/-- Upper-bound angle $\theta_{\mathrm{up}}(\tau, \epsilon) := \left[\frac{3}{\tau}
\ln\left(\frac{2}{\epsilon (1 - e^{-\theta_0(\tau, \epsilon)})}\right)\right]^{1/3}$
from Lemma 2 and Lemma 3 of `arXiv:2608.02734`. -/
noncomputable def thetaUp (τ ε : ℝ) : ℝ :=
  ((3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))) ^ ((1 : ℝ) / 3)

theorem thetaUp_eq (τ ε : ℝ) :
    thetaUp τ ε =
      ((3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-theta0 τ ε))))) ^ ((1 : ℝ) / 3) := by
  rfl

/-- Unrounded Kapteyn degree expression $\tau \cosh(\theta_{\mathrm{up}}(\tau, \epsilon))$. -/
noncomputable def kapteynDegreeReal (τ ε : ℝ) : ℝ :=
  τ * Real.cosh (thetaUp τ ε)

theorem kapteynDegreeReal_eq (τ ε : ℝ) :
    kapteynDegreeReal τ ε = τ * Real.cosh (thetaUp τ ε) := by rfl

/-- Kapteyn polynomial degree bound $d(\tau, \epsilon) = \lceil \tau \cosh(\theta_{\mathrm{up}}
(\tau, \epsilon)) \rceil$ from Theorem 1 and Lemma 2 of `arXiv:2608.02734`. -/
noncomputable def kapteynDegree (τ ε : ℝ) : ℕ :=
  ⌈kapteynDegreeReal τ ε⌉₊

theorem kapteynDegree_eq (τ ε : ℝ) :
    kapteynDegree τ ε = ⌈kapteynDegreeReal τ ε⌉₊ := by rfl

/-- Logarithm argument inside $\theta_{\mathrm{lo}}(\tau, \epsilon)$ in Theorem 2 and Lemma 3 of
`arXiv:2608.02734`:
$\frac{2}{\epsilon (1 - e^{-\theta_{\mathrm{up}}}) \sqrt{2\pi \tau \sinh(\theta_{\mathrm{up}})}}.$
Positivity of $\theta_{\mathrm{lo}}$ requires this quantity to exceed $1$. -/
noncomputable def thetaLoArg (τ ε : ℝ) : ℝ :=
  2 / (ε * (1 - Real.exp (-thetaUp τ ε)) *
    Real.sqrt (2 * Real.pi * τ * Real.sinh (thetaUp τ ε)))

theorem thetaLoArg_eq (τ ε : ℝ) :
    thetaLoArg τ ε = 2 / (ε * (1 - Real.exp (-thetaUp τ ε)) *
      Real.sqrt (2 * Real.pi * τ * Real.sinh (thetaUp τ ε))) := by rfl

/-- Lower-bound angle $\theta_{\mathrm{lo}}(\tau, \epsilon)$ from Theorem 2 and Lemma 3 of
`arXiv:2608.02734`. -/
noncomputable def thetaLo (τ ε : ℝ) : ℝ :=
  ((3 / τ) * Real.log (thetaLoArg τ ε)) ^ ((1 : ℝ) / 3)

theorem thetaLo_eq (τ ε : ℝ) :
    thetaLo τ ε = ((3 / τ) * Real.log (thetaLoArg τ ε)) ^ ((1 : ℝ) / 3) := by rfl

/-- Final angle inside the hyperbolic cosine in the Watson degree bound (Theorem 2 and Lemma 3 of
`arXiv:2608.02734`). -/
noncomputable def thetaWatson (τ ε : ℝ) : ℝ :=
  ((3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
    Real.sqrt (2 * Real.pi * τ * Real.sinh (thetaLo τ ε))))) ^ ((1 : ℝ) / 3)

theorem thetaWatson_eq (τ ε : ℝ) :
    thetaWatson τ ε = ((3 / τ) * Real.log (2 / (ε * (1 - Real.exp (-thetaLo τ ε)) *
      Real.sqrt (2 * Real.pi * τ * Real.sinh (thetaLo τ ε))))) ^ ((1 : ℝ) / 3) := by rfl

/-- Unrounded Watson degree expression $\tau \cosh(\theta_{\mathrm{Watson}}(\tau, \epsilon))$. -/
noncomputable def watsonDegreeReal (τ ε : ℝ) : ℝ :=
  τ * Real.cosh (thetaWatson τ ε)

theorem watsonDegreeReal_eq (τ ε : ℝ) :
    watsonDegreeReal τ ε = τ * Real.cosh (thetaWatson τ ε) := by rfl

/-- Watson polynomial degree bound $d(\tau, \epsilon)$ from Theorem 2 and Lemma 3 of
`arXiv:2608.02734`. -/
noncomputable def watsonDegree (τ ε : ℝ) : ℕ :=
  ⌈watsonDegreeReal τ ε⌉₊

theorem watsonDegree_eq (τ ε : ℝ) :
    watsonDegree τ ε = ⌈watsonDegreeReal τ ε⌉₊ := by rfl

/-! ### Block Encodings and Unitary Oracle Query Circuits -/

/-- Canonical all-zeros basis state $|0^m\rangle$ on $m$ qubits. -/
def zeroBits (m : ℕ) : Fin m → Bool := Function.const (Fin m) false

theorem zeroBits_apply (m : ℕ) (i : Fin m) : zeroBits m i = false := by rfl

/-- Extract the top-left $(\langle 0^m | \otimes I_{2^n}) U (|0^m\rangle \otimes I_{2^n})$ block
of an operator on $m$ ancilla qubits and $n$ system qubits. -/
def topLeftBlock {m n : ℕ}
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun i j => U (zeroBits m, i) (zeroBits m, j)

theorem topLeftBlock_apply {m n : ℕ}
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (i j : Fin n → Bool) :
    topLeftBlock U i j = U (zeroBits m, i) (zeroBits m, j) := by rfl

/-- A unitary $U \in U(2^{m+n})$ is an $(\alpha, m, \epsilon)$-block encoding of
$A \in \mathbb{C}^{2^n \times 2^n}$ if $\alpha > 0$, $\epsilon \ge 0$, and
$\| A - \alpha (\langle 0^m | \otimes I_{2^n}) U (|0^m\rangle \otimes I_{2^n}) \| \le \epsilon$
in the spectral ($L^2$-operator) norm. -/
def IsBlockEncoding {m n : ℕ} (α : ℝ) (ε : ℝ)
    (U : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  0 < α ∧ 0 ≤ ε ∧ ‖A - (α : ℂ) • topLeftBlock U.1‖ ≤ ε

theorem isBlockEncoding_iff {m n : ℕ} {α ε : ℝ}
    {U : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsBlockEncoding α ε U A ↔
      0 < α ∧ 0 ≤ ε ∧ ‖A - (α : ℂ) • topLeftBlock U.1‖ ≤ ε := by rfl

theorem isBlockEncoding_zero_iff {m n : ℕ} {α : ℝ}
    {U : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsBlockEncoding α 0 U A ↔ 0 < α ∧ topLeftBlock U.1 = ((α⁻¹ : ℝ) : ℂ) • A := by
  constructor
  · rintro ⟨hα, _, hnorm⟩
    have hsub : A - (α : ℂ) • topLeftBlock U.1 = 0 := norm_le_zero_iff.mp hnorm
    have hEq : (α : ℂ) • topLeftBlock U.1 = A := (sub_eq_zero.mp hsub).symm
    refine ⟨hα, ?_⟩
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    calc
      topLeftBlock U.1 = (α : ℂ)⁻¹ • ((α : ℂ) • topLeftBlock U.1) := by
        rw [inv_smul_smul₀ hαc]
      _ = ((α⁻¹ : ℝ) : ℂ) • A := by rw [hEq, Complex.ofReal_inv]
  · rintro ⟨hα, hblk⟩
    refine ⟨hα, le_rfl, ?_⟩
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [hblk, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hαc, one_smul, sub_self, norm_zero]

/-- Canonical equivalence splitting an $(m + k)$-qubit ancilla register into $k$ fresh ancilla
qubits and $m$ base ancilla qubits, mapping `zeroBits (m + k)` to `(zeroBits k, zeroBits m)`. -/
def ancillaSplitEquiv (m k : ℕ) :
    (Fin (m + k) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) where
  toFun a := (fun j => a (Fin.natAdd m j), fun i => a (Fin.castAdd k i))
  invFun p i := if h : i.1 < m then p.2 ⟨i.1, h⟩ else p.1 ⟨i.1 - m, by omega⟩
  left_inv a := by
    funext i
    dsimp only
    split_ifs with h
    · congr 1
    · congr 1
      ext
      dsimp only [Fin.natAdd]
      omega
  right_inv p := by
    ext j
    · dsimp only [Fin.natAdd]
      have h : ¬ (m + j.1 < m) := by omega
      simp [h]
    · dsimp only [Fin.castAdd]
      simp [j.2]

@[simp]
theorem ancillaSplitEquiv_zeroBits (m k : ℕ) :
    ancillaSplitEquiv m k (zeroBits (m + k)) = (zeroBits k, zeroBits m) := by
  rfl

@[simp]
theorem ancillaSplitEquiv_symm_zeroBits (m k : ℕ) :
    (ancillaSplitEquiv m k).symm (zeroBits k, zeroBits m) = zeroBits (m + k) := by
  funext i
  simp [ancillaSplitEquiv, zeroBits]

/-- A single gate in an $H$-independent unitary query circuit on $m + k$ ancilla qubits (where $k$
fresh ancillas control queries to an $m$-ancilla block encoding $U_H$ or $U_H^\dagger$):
* `ancilla V` applies a unitary $V \in U(2^{m+k})$ strictly on the ancilla register (tensored with
  $I_{2^n}$ on the system register, hence independent of $n$, $H$, and $U_H$);
* `query ctrl` applies $U_H$ on the $(m, n)$ registers conditioned on `ctrl` evaluated on the $k$
  fresh ancilla qubits (an uncontrolled query when `ctrl = fun _ => true`);
* `queryAdj ctrl` applies $U_H^\dagger$ conditioned on `ctrl`. -/
inductive OracleOp (m k : ℕ) where
  | ancilla (V : Matrix.unitaryGroup (Fin (m + k) → Bool) ℂ) : OracleOp m k
  | query (ctrl : (Fin k → Bool) → Bool) : OracleOp m k
  | queryAdj (ctrl : (Fin k → Bool) → Bool) : OracleOp m k

/-- Whether an `OracleOp` queries $U_H$ or $U_H^\dagger$. -/
def OracleOp.isQuery {m k : ℕ} : OracleOp m k → Bool
  | .ancilla _ => false
  | .query _ => true
  | .queryAdj _ => true

/-- An $H$-independent unitary oracle circuit is a list of `OracleOp m k` steps applied in order
(from right to left in matrix multiplication, or equivalently step-by-step to state vectors). -/
abbrev OracleCircuit (m k : ℕ) := List (OracleOp m k)

/-- Total number of queries to (controlled-)$U_H$ or $U_H^\dagger$ in an `OracleCircuit`. -/
def OracleCircuit.queryCount {m k : ℕ} (C : OracleCircuit m k) : ℕ :=
  (C.filter OracleOp.isQuery).length

@[simp]
theorem OracleCircuit.queryCount_nil {m k : ℕ} :
    OracleCircuit.queryCount ([] : OracleCircuit m k) = 0 := by
  rfl

@[simp]
theorem OracleCircuit.queryCount_cons {m k : ℕ} (op : OracleOp m k) (C : OracleCircuit m k) :
    OracleCircuit.queryCount (op :: C) =
      (if op.isQuery then 1 else 0) + OracleCircuit.queryCount C := by
  simp only [OracleCircuit.queryCount, List.filter_cons]
  cases op.isQuery <;> simp [Nat.add_comm]

theorem OracleCircuit.queryCount_append {m k : ℕ} (C₁ C₂ : OracleCircuit m k) :
    OracleCircuit.queryCount (C₁ ++ C₂) =
      OracleCircuit.queryCount C₁ + OracleCircuit.queryCount C₂ := by
  simp [OracleCircuit.queryCount, List.filter_append]

/-- Matrix of a pure-ancilla gate $V \otimes I_{2^n}$ on $(m + k)$ ancilla and $n$ system qubits. -/
def ancillaGateMatrix {m k n : ℕ}
    (V : Matrix (Fin (m + k) → Bool) (Fin (m + k) → Bool) ℂ) :
    Matrix ((Fin (m + k) → Bool) × (Fin n → Bool))
      ((Fin (m + k) → Bool) × (Fin n → Bool)) ℂ :=
  fun p q => if p.2 = q.2 then V p.1 q.1 else 0

/-- Matrix of a controlled-$U$ gate on $(m + k)$ ancilla and $n$ system qubits, applying $U$ on the
$(m, n)$ registers whenever `ctrl` holds on the $k$ fresh ancilla qubits. -/
def controlledOracleMatrix {m k n : ℕ}
    (ctrl : (Fin k → Bool) → Bool)
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    Matrix ((Fin (m + k) → Bool) × (Fin n → Bool))
      ((Fin (m + k) → Bool) × (Fin n → Bool)) ℂ :=
  fun p q =>
    let ap := ancillaSplitEquiv m k p.1
    let aq := ancillaSplitEquiv m k q.1
    if ap.1 = aq.1 then
      if ctrl ap.1 then U (ap.2, p.2) (aq.2, q.2)
      else if ap.2 = aq.2 ∧ p.2 = q.2 then 1 else 0
    else 0

theorem ancillaGateMatrix_conjTranspose {m k n : ℕ}
    (V : Matrix (Fin (m + k) → Bool) (Fin (m + k) → Bool) ℂ) :
    (ancillaGateMatrix (n := n) V)ᴴ = ancillaGateMatrix Vᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, ancillaGateMatrix]
  by_cases h : p.2 = q.2
  · simp [h]
  · have h' : q.2 ≠ p.2 := Ne.symm h
    simp [h, h']

theorem ancillaGateMatrix_mul {m k n : ℕ}
    (V W : Matrix (Fin (m + k) → Bool) (Fin (m + k) → Bool) ℂ) :
    ancillaGateMatrix (n := n) V * ancillaGateMatrix (n := n) W =
      ancillaGateMatrix (V * W) := by
  ext p q
  simp only [Matrix.mul_apply, ancillaGateMatrix]
  rw [Fintype.sum_prod_type]
  by_cases hpq : p.2 = q.2
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hpb : p.2 = b
    · have hbq : b ≠ q.2 := fun h => hpq (hpb.trans h)
      simp [hpb, hbq]
    · simp [hpb]

theorem ancillaGateMatrix_one {m k n : ℕ} :
    ancillaGateMatrix (m := m) (k := k) (n := n) 1 = 1 := by
  ext p q
  simp only [ancillaGateMatrix, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> tauto

theorem ancillaGateMatrix_mem_unitaryGroup {m k n : ℕ}
    (V : Matrix.unitaryGroup (Fin (m + k) → Bool) ℂ) :
    ancillaGateMatrix (n := n) V.1 ∈
      Matrix.unitaryGroup ((Fin (m + k) → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (ancillaGateMatrix (n := n) V.1)ᴴ * ancillaGateMatrix (n := n) V.1 = 1
  rw [ancillaGateMatrix_conjTranspose, ancillaGateMatrix_mul]
  have hV : V.1ᴴ * V.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp V.2
  rw [hV, ancillaGateMatrix_one]

theorem controlledOracleMatrix_conjTranspose {m k n : ℕ}
    (ctrl : (Fin k → Bool) → Bool)
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    (controlledOracleMatrix ctrl U)ᴴ = controlledOracleMatrix ctrl Uᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, controlledOracleMatrix]
  by_cases h : (ancillaSplitEquiv m k p.1).1 = (ancillaSplitEquiv m k q.1).1
  · simp only [h, ↓reduceIte]
    cases ctrl (ancillaSplitEquiv m k q.1).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp_all [eq_comm]
    · rfl
  · rw [ite_eq_right (fun hc => absurd hc.symm h), ite_eq_right (fun hc => absurd hc h), star_zero]

theorem controlledOracleMatrix_mul {m k n : ℕ}
    (ctrl : (Fin k → Bool) → Bool)
    (U V : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    controlledOracleMatrix ctrl U * controlledOracleMatrix ctrl V =
      controlledOracleMatrix ctrl (U * V) := by
  ext p q
  simp only [Matrix.mul_apply, controlledOracleMatrix]
  rw [Fintype.sum_prod_type]
  rw [← (ancillaSplitEquiv m k).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  by_cases hpq : (ancillaSplitEquiv m k p.1).1 = (ancillaSplitEquiv m k q.1).1
  · simp only [hpq, ↓reduceIte]
    rw [Finset.sum_eq_single (ancillaSplitEquiv m k q.1).1]
    · cases hc : ctrl (ancillaSplitEquiv m k q.1).1
      · simp only [↓reduceIte, Bool.false_eq_true]
        by_cases h2 : (ancillaSplitEquiv m k p.1).2 = (ancillaSplitEquiv m k q.1).2 ∧ p.2 = q.2
        · simp only [h2, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (ancillaSplitEquiv m k q.1).2]
          · rw [Finset.sum_eq_single q.2]
            · simp
            · intro s _ hs; simp [hs]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb
            refine Finset.sum_eq_zero fun s _ => ?_
            simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
          split_ifs with h1 h3
          · exact absurd ⟨h1.1.trans h3.1, h1.2.trans h3.2⟩ h2
          · simp
          · simp
          · simp
      · simp only [↓reduceIte]
        exact (Fintype.sum_prod_type
          (f := fun j : (Fin m → Bool) × (Fin n → Bool) =>
            U ((ancillaSplitEquiv m k p.1).2, p.2) j *
              V j ((ancillaSplitEquiv m k q.1).2, q.2))).symm
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
      simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun s _ => ?_
    by_cases hpa : (ancillaSplitEquiv m k p.1).1 = a
    · have haq : a ≠ (ancillaSplitEquiv m k q.1).1 := fun h => hpq (hpa.trans h)
      simp [hpa, haq]
    · simp [hpa]

theorem controlledOracleMatrix_one {m k n : ℕ} (ctrl : (Fin k → Bool) → Bool) :
    controlledOracleMatrix (m := m) (k := k) (n := n) ctrl 1 = 1 := by
  ext p q
  simp only [controlledOracleMatrix, Matrix.one_apply, Prod.ext_iff]
  have heq : p.1 = q.1 ↔
      (ancillaSplitEquiv m k p.1).1 = (ancillaSplitEquiv m k q.1).1 ∧
      (ancillaSplitEquiv m k p.1).2 = (ancillaSplitEquiv m k q.1).2 := by
    rw [← Prod.ext_iff, (ancillaSplitEquiv m k).apply_eq_iff_eq]
  by_cases h1 : (ancillaSplitEquiv m k p.1).1 = (ancillaSplitEquiv m k q.1).1
  · by_cases h2 : (ancillaSplitEquiv m k p.1).2 = (ancillaSplitEquiv m k q.1).2 ∧ p.2 = q.2
    · have hpq : p.1 = q.1 ∧ p.2 = q.2 := ⟨heq.mpr ⟨h1, h2.1⟩, h2.2⟩
      simp [h2, hpq]
    · have hpq : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨a, b⟩ => h2 ⟨(heq.mp a).2, b⟩
      simp [h2, hpq]
  · have hpq : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨a, _⟩ => h1 (heq.mp a).1
    simp [h1, hpq]

theorem controlledOracleMatrix_mem_unitaryGroup {m k n : ℕ}
    (ctrl : (Fin k → Bool) → Bool)
    (U : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    controlledOracleMatrix ctrl U.1 ∈
      Matrix.unitaryGroup ((Fin (m + k) → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (controlledOracleMatrix ctrl U.1)ᴴ * controlledOracleMatrix ctrl U.1 = 1
  rw [controlledOracleMatrix_conjTranspose, controlledOracleMatrix_mul]
  have hU : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [hU, controlledOracleMatrix_one]

/-- Evaluate a single `OracleOp m k` against an oracle unitary $U_H$, producing a unitary on
$(m + k)$ ancilla qubits and $n$ system qubits. -/
def OracleOp.eval {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    OracleOp m k → Matrix.unitaryGroup ((Fin (m + k) → Bool) × (Fin n → Bool)) ℂ
  | .ancilla V => ⟨ancillaGateMatrix V.1, ancillaGateMatrix_mem_unitaryGroup V⟩
  | .query ctrl => ⟨controlledOracleMatrix ctrl U_H.1,
      controlledOracleMatrix_mem_unitaryGroup ctrl U_H⟩
  | .queryAdj ctrl => ⟨controlledOracleMatrix ctrl U_H.1ᴴ,
      controlledOracleMatrix_mem_unitaryGroup ctrl ⟨U_H.1ᴴ, by
        rw [Matrix.mem_unitaryGroup_iff']
        change (U_H.1ᴴ)ᴴ * U_H.1ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff).mp U_H.2⟩⟩

theorem ancillaGateMatrix_apply {m k n : ℕ}
    (V : Matrix (Fin (m + k) → Bool) (Fin (m + k) → Bool) ℂ)
    (p q : (Fin (m + k) → Bool) × (Fin n → Bool)) :
    ancillaGateMatrix V p q = if p.2 = q.2 then V p.1 q.1 else 0 := by rfl

theorem controlledOracleMatrix_apply {m k n : ℕ}
    (ctrl : (Fin k → Bool) → Bool)
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (p q : (Fin (m + k) → Bool) × (Fin n → Bool)) :
    controlledOracleMatrix ctrl U p q =
      let ap := ancillaSplitEquiv m k p.1
      let aq := ancillaSplitEquiv m k q.1
      if ap.1 = aq.1 then
        if ctrl ap.1 then U (ap.2, p.2) (aq.2, q.2)
        else if ap.2 = aq.2 ∧ p.2 = q.2 then 1 else 0
      else 0 := by rfl

@[simp]
theorem OracleOp.isQuery_ancilla {m k : ℕ}
    (V : Matrix.unitaryGroup (Fin (m + k) → Bool) ℂ) :
    (OracleOp.ancilla V).isQuery = false := by rfl

@[simp]
theorem OracleOp.isQuery_query {m k : ℕ} (ctrl : (Fin k → Bool) → Bool) :
    (OracleOp.query (m := m) ctrl).isQuery = true := by rfl

@[simp]
theorem OracleOp.isQuery_queryAdj {m k : ℕ} (ctrl : (Fin k → Bool) → Bool) :
    (OracleOp.queryAdj (m := m) ctrl).isQuery = true := by rfl

@[simp]
theorem OracleOp.eval_ancilla {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (V : Matrix.unitaryGroup (Fin (m + k) → Bool) ℂ) :
    ((OracleOp.ancilla V).eval U_H).1 = ancillaGateMatrix V.1 := by rfl

@[simp]
theorem OracleOp.eval_query {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (ctrl : (Fin k → Bool) → Bool) :
    ((OracleOp.query ctrl).eval U_H).1 = controlledOracleMatrix ctrl U_H.1 := by rfl

@[simp]
theorem OracleOp.eval_queryAdj {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (ctrl : (Fin k → Bool) → Bool) :
    ((OracleOp.queryAdj ctrl).eval U_H).1 = controlledOracleMatrix ctrl U_H.1ᴴ := by rfl

/-- Evaluate an `OracleCircuit m k` against an oracle unitary $U_H$ by applying gates sequentially
from the head of the list to the tail (`eval (op :: C) = eval C * op.eval`). -/
def OracleCircuit.eval {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    OracleCircuit m k → Matrix.unitaryGroup ((Fin (m + k) → Bool) × (Fin n → Bool)) ℂ
  | [] => 1
  | op :: C => OracleCircuit.eval U_H C * op.eval U_H

@[simp]
theorem OracleCircuit.eval_nil {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ) :
    OracleCircuit.eval U_H ([] : OracleCircuit m k) = 1 := by
  rfl

@[simp]
theorem OracleCircuit.eval_cons {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (op : OracleOp m k) (C : OracleCircuit m k) :
    OracleCircuit.eval U_H (op :: C) = OracleCircuit.eval U_H C * op.eval U_H := by
  rfl

theorem OracleCircuit.eval_append {m k n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (C₁ C₂ : OracleCircuit m k) :
    OracleCircuit.eval U_H (C₁ ++ C₂) =
      OracleCircuit.eval U_H C₂ * OracleCircuit.eval U_H C₁ := by
  induction C₁ with
  | nil => simp
  | cons op rest ih => simp [ih, mul_assoc]

end Papers.arxiv_2608_02734
