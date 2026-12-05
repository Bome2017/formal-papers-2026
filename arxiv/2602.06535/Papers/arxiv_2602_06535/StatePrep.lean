module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Belli, Michele Amoretti, "Algebraic
   Reduction to Improve an Optimally Bounded Quantum State Preparation Algorithm",
   arXiv:2602.06535, https://arxiv.org/abs/2602.06535. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Foundations.Quantum.Bell
public import Papers.arxiv_2602_06535.Decomposition
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OSUN Quantum State Preparation, Walsh–Hadamard `Λ_n` Expansion, and the 2-Qubit Circuit

This module formalizes the complete state-preparation algorithm and circuit constructions of
Sections 2–4 of Belli and Amoretti (`arXiv:2602.06535`, `main.tex`):

- The two-unitary OSUN decomposition `|ψ⟩ = D_{ph} U_{mod} |0⟩^{⊗ n}` (Figure 4,
  `fig:qsp_structure_reduced`, `main.tex:212-270`), where `U_{mod}` is the ladder of `R_y`-based
  UCGs parameterized by the Binary Search Tree (BST) recursive scheme (`main.tex:267`) and
  `D_{ph} = e^{i φ_0} Λ_n(φ*)` applies the complex phases (`main.tex:269`).
- Exact single-`Λ` OSUN circuit equivalence (`osun_single_lambda_correct`): `U_{mod}` uses one
  uncontrolled `R_y` at level `j = 1` (`main.tex:361`) and a single `Λ_k` block at each level
  `k = 2, …, n`, followed by one final `Λ_n` block for `D_{ph}`.
- Special case for states with nonnegative real amplitudes (`uMod_prepares_nonneg_real`,
  `main.tex:391`): `U_{mod}` alone prepares `|ψ⟩` without `D_{ph}`.
- Boolean Fourier / Walsh–Hadamard parity-phase representation of every `Λ_n(θ)` operator
  (`lambdaOp_walsh_hadamard`, `main.tex:162`).
- Literal 6-qubit (2 data + 4 ancilla) `Cslib.Quantum.Circuit 6` implementation of Figure 7
  (`fig:qsp_total-n2`, `main.tex:271-303`): `lambda2Circuit` (21 gates, 18 CNOTs), `uMod2Circuit`
  (26 gates, 18 CNOTs), and `osun2Circuit` (47 gates, 36 CNOTs), matching Table 1
  (`main.tex:402-408`), together with exact ancilla uncomputation, universal 2-qubit state
  preparation correctness, and Bell-state (`|Φ_+⟩` via `Cslib.Quantum.bell` and `|Φ_-⟩`) witnesses.

## Main definitions

- `Papers.arxiv_2602_06535.modulusState`, `dPhase`: real-modulus state and diagonal phase
  unitary `D_{ph}`.
- `Papers.arxiv_2602_06535.AngleTable`, `uMod`, `bstAngles`, `osunSingleLambdaUnitary`:
  angle tables, the `R_y`-UCG ladder `U_{mod}`, BST angle generator, and single-`Λ` OSUN unitary.
- `Papers.arxiv_2602_06535.walshWeight`, `parityBit`: Boolean Fourier / Walsh–Hadamard
  coefficients for `Λ_n` (`main.tex:162`).
- `Papers.arxiv_2602_06535.lambda2Circuit`, `uMod2Circuit`, `osun2Circuit`: exact 6-qubit
  `Cslib.Quantum.Circuit 6` circuits from Figure 7 (`main.tex:272-303`).

## Main results

- `Papers.arxiv_2602_06535.uMod_prepares_moduli`: `U_{mod} |0⟩^{⊗ n} = ∑_x |c_x| |x⟩`.
- `Papers.arxiv_2602_06535.osun_state_preparation`: `D_{ph} U_{mod} |0⟩^{⊗ n} = |ψ⟩` for every
  normalized `n`-qubit state `ψ` (`main.tex:212-270`).
- `Papers.arxiv_2602_06535.osun_single_lambda_correct`: single-`Λ` OSUN unitary prepares `ψ`
  up to an explicit global phase (`main.tex:229-270`).
- `Papers.arxiv_2602_06535.lambdaOp_walsh_hadamard`: Fourier/parity-phase factorization of
  `Λ_n(θ)` (`main.tex:162`).
- `Papers.arxiv_2602_06535.osun2Circuit_prepares_state`: exact correctness and ancilla
  uncomputation of the 6-qubit circuit in Figure 7 (`main.tex:272-303`), instantiated on the
  Bell states `|Φ_+⟩` and `|Φ_-⟩`.
-/

public section

namespace Papers.arxiv_2602_06535

open Matrix Complex Cslib.Quantum Finset

/-! ### Real-modulus state `|ψ_mod⟩` and phase unitary `D_{ph}` -/

/-- The nonnegative real-modulus state `∑_x |c_x| |x⟩` associated to an `n`-qubit state `ψ`
(`main.tex:212, 269`). -/
noncomputable def modulusState {n : ℕ} (ψ : Qubits n) : Qubits n :=
  WithLp.toLp 2 fun x => (‖ψ.ofLp x‖ : ℂ)

/-- Coordinate evaluation of `modulusState`. -/
@[simp]
theorem modulusState_apply {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    (modulusState ψ).ofLp x = (‖ψ.ofLp x‖ : ℂ) := by
  rfl

/-- Taking coordinatewise moduli preserves the `ℓ₂`-norm. -/
@[simp]
theorem norm_modulusState {n : ℕ} (ψ : Qubits n) : ‖modulusState ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [modulusState_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The diagonal phase unitary `D_{ph}(ψ) = diag(e^{i arg(c_x)})` (`main.tex:212, 269`). -/
noncomputable def dPhase {n : ℕ} (ψ : Qubits n) : Gate n :=
  diagPhase fun x => Complex.arg (ψ.ofLp x)

/-- Applying `D_{ph}(ψ)` to `modulusState ψ` recovers `ψ` exactly (`main.tex:212, 269`). -/
theorem dPhase_eval_modulusState {n : ℕ} (ψ : Qubits n) :
    unitaryEquiv (dPhase ψ) (modulusState ψ) = ψ := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [dPhase, diagPhase_apply, modulusState_apply]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    rw [mul_comm, mul_comm I, Complex.norm_mul_exp_arg_mul_I]
  · intro x _ hx; simp [Ne.symm hx]
  · intro hy; exact absurd (Finset.mem_univ _) hy

/-- **Factoring `D_{ph}(ψ)` into a global phase times a single `Λ_n` operator**
(`main.tex:269`): `D_{ph}(ψ) = e^{i φ_0} Λ_n(φ_x - φ_0)` where `φ_x = arg(c_x)`. -/
theorem dPhase_eq_scalar_mul_lambdaOp {n : ℕ} (ψ : Qubits n) :
    (dPhase ψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Complex.exp (I * (Complex.arg (ψ.ofLp (allZero n)) : ℂ)) •
        (lambdaOp n (fun x =>
            Complex.arg (ψ.ofLp x.1) - Complex.arg (ψ.ofLp (allZero n))) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  diagPhase_eq_scalar_mul_lambdaOp _

/-! ### `R_y`-UCG ladder `U_{mod}` and Binary Search Tree (BST) angle construction -/

/-- Recursive table of `R_y`-rotation angles for an `n`-qubit UCG ladder:
at level `n + 1`, the top layer assigns an angle `γ : (Fin n → Bool) → ℝ` for each `n`-qubit
control prefix, paired with an angle table for the preceding `n` levels. -/
@[expose] def AngleTable : ℕ → Type
  | 0 => PUnit
  | n + 1 => ((Fin n → Bool) → ℝ) × AngleTable n

/-- The `n`-qubit `R_y`-UCG ladder `U_{mod} = U_n · U_{n-1} ⋯ U_1` (`main.tex:221, 267`):
at level `1`, `U_1` is a single uncontrolled `R_y` gate; at level `k + 1`, `U_{k+1}` is an
`R_y`-UCG on the first `k + 1` qubits controlled on the first `k` qubits. -/
noncomputable def uMod : (n : ℕ) → AngleTable n → Gate n
  | 0, _ => 1
  | n + 1, (γ, rest) => ucgRotY γ * place (initWires n) (uMod n rest)

/-- Base case `uMod 0 = 1`. -/
@[simp]
theorem uMod_zero (angles : AngleTable 0) : uMod 0 angles = 1 := by
  rfl

/-- Recursive step of `uMod`. -/
theorem uMod_succ (n : ℕ) (γ : (Fin n → Bool) → ℝ) (rest : AngleTable n) :
    uMod (n + 1) (γ, rest) = ucgRotY γ * place (initWires n) (uMod n rest) := by
  rfl

/-- At `n = 1` (level `j = 1`), `U_{mod}` reduces to a single uncontrolled `R_y` gate
(`main.tex:361`). -/
theorem uMod_one (γ : (Fin 0 → Bool) → ℝ) (rest : AngleTable 0) :
    uMod 1 (γ, rest) = rotYGate (γ (allZero 0)) := by
  rw [uMod_succ, uMod_zero, map_one, mul_one]
  apply Subtype.ext
  ext y x
  rw [ucgRotY_apply]
  have hinit : Fin.init y = Fin.init x := funext fun i => Fin.elim0 i
  have hzero : Fin.init x = allZero 0 := funext fun i => Fin.elim0 i
  simp only [hinit, ↓reduceIte, hzero]
  rw [← liftGate1_rotYUnitary, liftGate1_apply, coe_rotYUnitary]
  rfl

/-- Parent-node `ℓ₂`-norms in the Binary Search Tree (BST) angle recursion (`main.tex:267`):
`p(y) = √(r(y, 0)² + r(y, 1)²)`. -/
noncomputable def parentAmps {n : ℕ} (r : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  Real.sqrt ((r (Fin.snoc y false)) ^ 2 + (r (Fin.snoc y true)) ^ 2)

/-- Last-layer `R_y` angles in the BST recursion (`main.tex:267`):
`γ(y) = 2 arccos(r(y, 0) / p(y))` when `p(y) ≠ 0`, and `0` otherwise. -/
noncomputable def lastLayerAngle {n : ℕ} (r : (Fin (n + 1) → Bool) → ℝ) (y : Fin n → Bool) : ℝ :=
  if parentAmps r y = 0 then 0 else 2 * Real.arccos (r (Fin.snoc y false) / parentAmps r y)

/-- Complete Binary Search Tree (BST) angle table for an `n`-qubit nonnegative amplitude vector
`r : (Fin n → Bool) → ℝ` (`main.tex:267`). -/
noncomputable def bstAngles : (n : ℕ) → ((Fin n → Bool) → ℝ) → AngleTable n
  | 0, _ => PUnit.unit
  | n + 1, r => (lastLayerAngle r, bstAngles n (parentAmps r))

private lemma place_initWires_eval_ket_allZero {n : ℕ} (U : Gate n) (y : Fin (n + 1) → Bool) :
    (unitaryEquiv (place (initWires n) U) (ket (allZero (n + 1)))).ofLp y =
      if y (Fin.last n) = false then
        (unitaryEquiv U (ket (allZero n))).ofLp (Fin.init y)
      else 0 := by
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, place_apply]
  have hcomp_y : y ∘ initWires n = Fin.init y :=
    funext fun i => by simp [initWires_apply, Fin.init]
  have hcomp_0 : allZero (n + 1) ∘ initWires n = allZero n :=
    funext fun i => by simp [allZero_apply]
  rw [hcomp_y, hcomp_0]
  have hiff : (∀ j : Fin (n + 1), (¬ ∃ i : Fin n, initWires n i = j) →
      y j = allZero (n + 1) j) ↔ y (Fin.last n) = false := by
    constructor
    · intro h
      have hlast := h (Fin.last n) fun ⟨i, hi⟩ => by
        simp [initWires_apply] at hi
      simpa [allZero_apply] using hlast
    · intro h j hj
      revert hj
      refine Fin.lastCases (fun _ => by simpa [allZero_apply] using h) ?_ j
      intro k hk
      exfalso
      exact hk ⟨k, initWires_apply n k⟩
  exact if_congr hiff rfl rfl

/-- **BST `U_{mod}` preparation theorem for nonnegative real amplitude vectors** (`main.tex:212,
267`): for any `r : (Fin n → Bool) → ℝ` with `r x ≥ 0` and `∑ x, r x ^ 2 = 1`, the `R_y`-UCG
ladder `uMod n (bstAngles n r)` maps `|0⟩^{⊗ n}` to `∑ x, r x |x⟩`. -/
theorem uMod_prepares_nonneg :
    ∀ {n : ℕ} (r : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ r x) →
      (∑ x : Fin n → Bool, r x ^ 2 = 1) →
      unitaryEquiv (uMod n (bstAngles n r)) (ket (allZero n)) =
        WithLp.toLp 2 (fun x => (r x : ℂ))
  | 0, r, hr_nn, hr_sum => by
      ext y
      have hy : y = allZero 0 := funext fun i => Fin.elim0 i
      have hsq : r (allZero 0) ^ 2 = 1 := by
        rw [← hr_sum, Finset.sum_eq_single (allZero 0)]
        · intro x _ hx; exact absurd (funext fun i => Fin.elim0 i) hx
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hr1 : r (allZero 0) = 1 := by nlinarith [hr_nn (allZero 0)]
      subst hy
      simp [uMod_zero, ket_apply, hr1]
  | n + 1, r, hr_nn, hr_sum => by
      let p := parentAmps r
      have hp_nn : ∀ y, 0 ≤ p y := fun y => Real.sqrt_nonneg _
      have hp_sum : ∑ y : Fin n → Bool, p y ^ 2 = 1 := by
        have hsq (y : Fin n → Bool) :
            p y ^ 2 = r (Fin.snoc y false) ^ 2 + r (Fin.snoc y true) ^ 2 :=
          Real.sq_sqrt (by positivity)
        simp_rw [hsq]
        have heq := Fintype.sum_equiv (splitLastEquiv n)
          (fun x : Fin (n + 1) → Bool => r x ^ 2)
          (fun q : (Fin n → Bool) × Bool => r (Fin.snoc q.1 q.2) ^ 2)
          (fun x => by
            rw [splitLastEquiv_apply_fst, splitLastEquiv_apply_snd, Fin.snoc_init_self])
        rw [← hr_sum, heq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fintype.sum_bool, add_comm]
      have ih := uMod_prepares_nonneg (parentAmps r) hp_nn hp_sum
      rw [bstAngles, uMod_succ, unitaryEquiv_mul]
      ext x
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      simp_rw [ucgRotY_apply, place_initWires_eval_ket_allZero, ih]
      let z0 : Fin (n + 1) → Bool := Fin.snoc (Fin.init x) false
      have hterm :
          (∑ z : Fin (n + 1) → Bool,
            (if Fin.init x = Fin.init z then
                rotY (lastLayerAngle r (Fin.init z)) (x (Fin.last n)) (z (Fin.last n)) else 0) *
              (if z (Fin.last n) = false then (p (Fin.init z) : ℂ) else 0)) =
            rotY (lastLayerAngle r (Fin.init x)) (x (Fin.last n)) false * (p (Fin.init x) : ℂ) := by
        rw [Finset.sum_eq_single z0]
        · have hz_init : Fin.init z0 = Fin.init x := Fin.init_snoc false (Fin.init x)
          have hz_last : z0 (Fin.last n) = false := Fin.snoc_last false (Fin.init x)
          simp [hz_init, hz_last]
        · intro z _ hz
          by_cases hiz : Fin.init x = Fin.init z
          · by_cases hlz : z (Fin.last n) = false
            · exfalso
              apply hz
              rw [← Fin.snoc_init_self z, ← hiz, hlz]
            · simp [hlz]
          · simp [hiz]
        · intro hz0; exact absurd (Finset.mem_univ _) hz0
      rw [hterm]
      change rotY (lastLayerAngle r (Fin.init x)) (x (Fin.last n)) false * (p (Fin.init x) : ℂ) =
        (r x : ℂ)
      let y := Fin.init x
      let b := x (Fin.last n)
      have hx_eq : x = Fin.snoc y b := (Fin.snoc_init_self x).symm
      rw [hx_eq, Fin.init_snoc, Fin.snoc_last]
      change rotY (lastLayerAngle r y) b false * (p y : ℂ) = (r (Fin.snoc y b) : ℂ)
      by_cases hp0 : p y = 0
      · have hsq0 : r (Fin.snoc y false) ^ 2 + r (Fin.snoc y true) ^ 2 = 0 := by
          have := Real.sq_sqrt (show 0 ≤ r (Fin.snoc y false) ^ 2 + r (Fin.snoc y true) ^ 2 by
            positivity)
          change p y ^ 2 = _ at this
          rw [hp0] at this
          linarith
        have hr0 : r (Fin.snoc y b) = 0 := by
          cases b <;> nlinarith [sq_nonneg (r (Fin.snoc y false)), sq_nonneg (r (Fin.snoc y true))]
        rw [hp0, hr0, Complex.ofReal_zero, mul_zero]
      · have hp_pos : 0 < p y := lt_of_le_of_ne (hp_nn y) (Ne.symm hp0)
        have hangle : lastLayerAngle r y / 2 = Real.arccos (r (Fin.snoc y false) / p y) := by
          simp only [lastLayerAngle, hp0, ↓reduceIte, p]
          ring
        have hratio_nn : 0 ≤ r (Fin.snoc y false) / p y :=
          div_nonneg (hr_nn _) (le_of_lt hp_pos)
        have hratio_le : r (Fin.snoc y false) / p y ≤ 1 := by
          rw [div_le_one hp_pos]
          have hsq_le : r (Fin.snoc y false) ^ 2 ≤ p y ^ 2 := by
            have := Real.sq_sqrt (show 0 ≤ r (Fin.snoc y false) ^ 2 + r (Fin.snoc y true) ^ 2 by
              positivity)
            change p y ^ 2 = _ at this
            nlinarith [sq_nonneg (r (Fin.snoc y true))]
          nlinarith [hr_nn (Fin.snoc y false), hp_nn y]
        have hcos : Real.cos (lastLayerAngle r y / 2) = r (Fin.snoc y false) / p y := by
          rw [hangle, Real.cos_arccos (by linarith) hratio_le]
        have hsin : Real.sin (lastLayerAngle r y / 2) = r (Fin.snoc y true) / p y := by
          rw [hangle, Real.sin_arccos]
          have hpy_sq : p y ^ 2 = r (Fin.snoc y false) ^ 2 + r (Fin.snoc y true) ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hsub : 1 - (r (Fin.snoc y false) / p y) ^ 2 = (r (Fin.snoc y true) / p y) ^ 2 := by
            field_simp [ne_of_gt hp_pos]
            linarith
          rw [hsub, Real.sqrt_sq (div_nonneg (hr_nn _) (le_of_lt hp_pos))]
        cases b
        · simp only [rotY_apply, hcos]
          rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (ne_of_gt hp_pos)]
        · simp only [rotY_apply, hsin]
          rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (ne_of_gt hp_pos)]

/-- **Real-modulus state preparation (`main.tex:212, 267`)**: for every normalized `n`-qubit state
`ψ`, `U_{mod} |0⟩^{⊗ n} = ∑_x |c_x| |x⟩`. -/
theorem uMod_prepares_moduli {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    unitaryEquiv (uMod n (bstAngles n fun x => ‖ψ.ofLp x‖)) (ket (allZero n)) =
      modulusState ψ := by
  have hsum : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow]
  exact uMod_prepares_nonneg (fun x => ‖ψ.ofLp x‖) (fun _ => norm_nonneg _) hsum

/-- **Reduced circuit for nonnegative real states (`main.tex:391`)**: if `ψ` is normalized with
nonnegative real amplitudes, `U_{mod}` alone prepares `ψ` without needing `D_{ph}`. -/
theorem uMod_prepares_nonneg_real {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (hreal : ∀ x, (ψ.ofLp x).im = 0 ∧ 0 ≤ (ψ.ofLp x).re) :
    unitaryEquiv (uMod n (bstAngles n fun x => ‖ψ.ofLp x‖)) (ket (allZero n)) = ψ := by
  rw [uMod_prepares_moduli ψ hψ]
  ext x
  simp only [modulusState_apply]
  have ⟨him, hre⟩ := hreal x
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    have h1 : ψ.ofLp x = ((ψ.ofLp x).re : ℂ) := Complex.ext rfl (by simp [him])
    conv_lhs => rw [h1]
    simp [abs_of_nonneg hre]
  · simp [him]

/-- **Main OSUN state-preparation theorem (Figure 4, `fig:qsp_structure_reduced`,
`main.tex:212-270`)**: for EVERY normalized `n`-qubit quantum state `ψ` (`‖ψ‖ = 1`),
`D_{ph}(ψ) · U_{mod}(bstAngles |ψ|) |0⟩^{⊗ n} = |ψ⟩`. -/
theorem osun_state_preparation {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    unitaryEquiv (dPhase ψ * uMod n (bstAngles n fun x => ‖ψ.ofLp x‖)) (ket (allZero n)) = ψ := by
  rw [unitaryEquiv_mul, uMod_prepares_moduli ψ hψ, dPhase_eval_modulusState]

/-! ### Explicit Single-`Λ` OSUN Unitary Construction (`main.tex:229-270, 361-370`) -/

/-- The OSUN `U_{mod}` unitary written explicitly in single-`Λ` form:
at level `j = 1`, a single uncontrolled `R_y` gate (`main.tex:361`);
at each level `j ∈ {2, …, n}`, one `Λ_j` operator conjugated by `H S†` and `S H` (Figure 6,
`main.tex:258`). -/
noncomputable def uModSingleLambda : (n : ℕ) → AngleTable n → Gate n
  | 0, _ => 1
  | 1, (γ, _) => rotYGate (γ (allZero 0))
  | n + 2, (γ, rest) =>
      (place (lastWire (n + 1)) (phaseSGate * Gate.hadamard) *
        lambdaOp (n + 2) (rotZLambdaParams γ) *
        place (lastWire (n + 1)) (Gate.hadamard * phaseSDagGate)) *
      place (initWires (n + 1)) (uModSingleLambda (n + 1) rest)

/-- Accumulated global phase extracted from levels `j = 2, …, n` in `uModSingleLambda`. -/
noncomputable def uModGlobalPhase : (n : ℕ) → AngleTable n → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, (γ, rest) => -(γ (allZero (n + 1)) / 2) + uModGlobalPhase (n + 1) rest

private lemma place_smul_matrix {k n : ℕ} (A : Fin k ↪ Fin n) (U V : Gate k) (c : ℂ)
    (h : (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      c • (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)) :
    (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      c • (place A V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  simp only [place_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · exact congrFun (congrFun h (y ∘ A)) (x ∘ A)
  · simp

/-- `uMod` equals `e^{i Φ_{mod}} · uModSingleLambda` for every `n` and every angle table. -/
theorem uMod_eq_scalar_mul_singleLambda :
    ∀ (n : ℕ) (angles : AngleTable n),
      (uMod n angles : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Complex.exp (I * (uModGlobalPhase n angles : ℂ)) •
          (uModSingleLambda n angles : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | 0, _ => by simp [uMod_zero, uModSingleLambda, uModGlobalPhase]
  | 1, (γ, rest) => by simp [uMod_one, uModSingleLambda, uModGlobalPhase]
  | n + 2, (γ, rest) => by
      rw [uMod_succ]
      simp only [uModSingleLambda, uModGlobalPhase, Submonoid.coe_mul]
      have h1 := ucgRotY_eq_single_lambda γ
      have ih := uMod_eq_scalar_mul_singleLambda (n + 1) rest
      have h2 := place_smul_matrix (initWires (n + 1))
        (uMod (n + 1) rest) (uModSingleLambda (n + 1) rest)
        (Complex.exp (I * (uModGlobalPhase (n + 1) rest : ℂ))) ih
      rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Complete single-`Λ` OSUN unitary (without global phase): one uncontrolled `R_y` at level 1,
one `Λ_j` block per level `j = 2, …, n` for `U_{mod}`, and one final `Λ_n` block for `D_{ph}`
(`main.tex:229-270, 361-370`). -/
noncomputable def osunSingleLambdaUnitary {n : ℕ} (ψ : Qubits n) : Gate n :=
  lambdaOp n (fun x => Complex.arg (ψ.ofLp x.1) - Complex.arg (ψ.ofLp (allZero n))) *
    uModSingleLambda n (bstAngles n fun x => ‖ψ.ofLp x‖)

/-- Total global phase of the single-`Λ` OSUN circuit for target state `ψ`. -/
noncomputable def osunGlobalPhase {n : ℕ} (ψ : Qubits n) : ℝ :=
  Complex.arg (ψ.ofLp (allZero n)) + uModGlobalPhase n (bstAngles n fun x => ‖ψ.ofLp x‖)

/-- **Exact correctness of the single-`Λ` OSUN circuit (`main.tex:229-270`)**:
for every normalized `n`-qubit state `ψ`, `e^{i Φ} · osunSingleLambdaUnitary ψ |0⟩^{⊗ n} = |ψ⟩`. -/
theorem osun_single_lambda_correct {n : ℕ} (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    Complex.exp (I * (osunGlobalPhase ψ : ℂ)) •
        unitaryEquiv (osunSingleLambdaUnitary ψ) (ket (allZero n)) = ψ := by
  have hmain := osun_state_preparation ψ hψ
  have hmat :
      ((dPhase ψ * uMod n (bstAngles n fun x => ‖ψ.ofLp x‖) : Gate n) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Complex.exp (I * (osunGlobalPhase ψ : ℂ)) •
          (osunSingleLambdaUnitary ψ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simp only [osunSingleLambdaUnitary, osunGlobalPhase, Submonoid.coe_mul]
    rw [dPhase_eq_scalar_mul_lambdaOp ψ,
      uMod_eq_scalar_mul_singleLambda n (bstAngles n fun x => ‖ψ.ofLp x‖),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  conv_rhs => rw [← hmain]
  ext y
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, hmat,
    Matrix.smul_mulVec]

/-! ### Boolean Fourier / Walsh–Hadamard Representation of `Λ_n` (`main.tex:162`) -/

/-- Boolean character `χ_s(x) = (-1)^{⟨s, x⟩}` on `{0, 1}^n`. -/
def boolChar {n : ℕ} (s x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if s i && x i then (-1 : ℝ) else 1

/-- Parity bit `(⟨s, x⟩ mod 2) = (1 - χ_s(x)) / 2 ∈ {0, 1}`. -/
noncomputable def parityBit {n : ℕ} (s x : Fin n → Bool) : ℝ :=
  (1 - boolChar s x) / 2

private lemma boolChar_mul {n : ℕ} (s x y : Fin n → Bool) :
    boolChar s x * boolChar s y = boolChar s (fun i => xor (x i) (y i)) := by
  simp only [boolChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hbool : ∀ a b c : Bool,
      ((if a && b then (-1 : ℝ) else 1) * (if a && c then (-1 : ℝ) else 1)) =
        if a && xor b c then (-1 : ℝ) else 1 := by
    intro a b c; cases a <;> cases b <;> cases c <;> norm_num
  exact hbool (s i) (x i) (y i)

private lemma sum_boolChar {n : ℕ} (z : Fin n → Bool) :
    ∑ s : Fin n → Bool, boolChar s z = if z = allZero n then (2 : ℝ) ^ n else 0 := by
  simp only [boolChar]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b && z i then (-1 : ℝ) else 1)]
  have hfac (i : Fin n) :
      (∑ b : Bool, if b && z i then (-1 : ℝ) else 1) = if z i then 0 else 2 := by
    rw [Fintype.sum_bool]
    cases z i <;> norm_num
  simp_rw [hfac]
  by_cases hz : z = allZero n
  · subst hz
    simp [allZero_apply]
  · simp only [hz, ↓reduceIte]
    have hex : ∃ i : Fin n, z i = true := by
      by_contra hall
      push Not at hall
      apply hz
      funext i
      rw [allZero_apply]
      exact Bool.eq_false_iff.mpr (hall i)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Walsh–Hadamard parity-phase weights `θ̂_s` for `Λ_n(θ)` (`main.tex:162`):
`θ̂_s = -(2 / 2^n) ∑_y θ(y) (-1)^{⟨s, y⟩}`. -/
noncomputable def walshWeight (n : ℕ) (θ : {x : Fin n → Bool // x ≠ allZero n} → ℝ)
    (s : {s : Fin n → Bool // s ≠ allZero n}) : ℝ :=
  -(2 / (2 : ℝ) ^ n) *
    ∑ y : Fin n → Bool, (if hy : y = allZero n then 0 else θ ⟨y, hy⟩) * boolChar s.1 y

/-- **Boolean Fourier / Walsh–Hadamard factorization of `Λ_n(θ)`** (`main.tex:162`):
every `Λ_n(θ)` operator decomposes on the computational basis as a product of `2^n - 1` commuting
parity-phase shifts `exp(i θ̂_s · parityBit s x)`. -/
theorem lambdaOp_walsh_hadamard (n : ℕ) (θ : {x : Fin n → Bool // x ≠ allZero n} → ℝ)
    (x : Fin n → Bool) :
    (lambdaOp n θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x =
      ∏ s : {s : Fin n → Bool // s ≠ allZero n},
        Complex.exp (I * ((walshWeight n θ s * parityBit s.1 x : ℝ) : ℂ)) := by
  classical
  let f : (Fin n → Bool) → ℝ := fun y => if hy : y = allZero n then 0 else θ ⟨y, hy⟩
  have hf0 : f (allZero n) = 0 := by simp [f]
  have hsum_real :
      ∑ s : {s : Fin n → Bool // s ≠ allZero n}, walshWeight n θ s * parityBit s.1 x = f x := by
    have hzero_term :
        (-(2 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, f y * boolChar (allZero n) y) *
          parityBit (allZero n) x = 0 := by
      have hch : boolChar (allZero n) x = 1 := by simp [boolChar, allZero_apply]
      simp [parityBit, hch]
    have hfull :
        ∑ s : {s : Fin n → Bool // s ≠ allZero n}, walshWeight n θ s * parityBit s.1 x =
          ∑ s : Fin n → Bool,
            (-(2 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, f y * boolChar s y) * parityBit s x := by
      let g : (Fin n → Bool) → ℝ := fun s =>
        (-(2 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, f y * boolChar s y) * parityBit s x
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s : Fin n → Bool => s ≠ allZero n) g).symm
      have hcompl :
          ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool => ¬ s ≠ allZero n), g s = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs0 : s = allZero n := by
          have := (Finset.mem_filter.mp hs).2
          push Not at this
          exact this
        subst hs0
        exact hzero_term
      have hsub :
          ∑ s : {s : Fin n → Bool // s ≠ allZero n}, walshWeight n θ s * parityBit s.1 x =
            ∑ s ∈ Finset.univ.filter (fun s : Fin n → Bool => s ≠ allZero n), g s := by
        have hw : ∀ s : {s : Fin n → Bool // s ≠ allZero n},
            walshWeight n θ s * parityBit s.1 x = g s.1 := fun _ => rfl
        simp_rw [hw]
        exact (Finset.sum_subtype (Finset.univ.filter (fun s : Fin n → Bool => s ≠ allZero n))
          (fun _ => Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩) g).symm
      rw [hsub, hsplit, hcompl, add_zero]
    rw [hfull]
    have hrewrite :
        ∑ s : Fin n → Bool,
            (-(2 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, f y * boolChar s y) * parityBit s x =
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ y : Fin n → Bool, f y *
              (∑ s : Fin n → Bool, boolChar s (fun i => xor (y i) (x i)) -
                ∑ s : Fin n → Bool, boolChar s y) := by
      have hterm (s : Fin n → Bool) :
          (-(2 / (2 : ℝ) ^ n) * ∑ y : Fin n → Bool, f y * boolChar s y) * parityBit s x =
            ((2 : ℝ) ^ n)⁻¹ * ∑ y : Fin n → Bool,
              f y * (boolChar s (fun i => xor (y i) (x i)) - boolChar s y) := by
        rw [parityBit, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← boolChar_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hrewrite]
    simp_rw [sum_boolChar]
    have hxor_iff (y : Fin n → Bool) :
        ((fun i => xor (y i) (x i)) = allZero n) ↔ y = x := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        rw [allZero_apply] at hi
        cases hy : y i <;> cases hx : x i <;> simp_all
      · intro h; subst h; funext i; simp [allZero_apply]
    have hsum_y :
        ∑ y : Fin n → Bool, f y *
            ((if (fun i => xor (y i) (x i)) = allZero n then (2 : ℝ) ^ n else 0) -
              (if y = allZero n then (2 : ℝ) ^ n else 0)) =
          f x * (2 : ℝ) ^ n := by
      have hsplit :
          ∑ y : Fin n → Bool, f y *
              ((if (fun i => xor (y i) (x i)) = allZero n then (2 : ℝ) ^ n else 0) -
                (if y = allZero n then (2 : ℝ) ^ n else 0)) =
            (∑ y : Fin n → Bool,
              f y * (if y = x then (2 : ℝ) ^ n else 0)) -
            (∑ y : Fin n → Bool,
              f y * (if y = allZero n then (2 : ℝ) ^ n else 0)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [if_congr (hxor_iff y) rfl rfl, mul_sub]
      rw [hsplit]
      have h1 : ∑ y : Fin n → Bool, f y * (if y = x then (2 : ℝ) ^ n else 0) =
          f x * (2 : ℝ) ^ n := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      have h2 : ∑ y : Fin n → Bool, f y * (if y = allZero n then (2 : ℝ) ^ n else 0) = 0 := by
        rw [Finset.sum_eq_single (allZero n)]
        · simp [hf0]
        · intro y _ hy; simp [hy]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [h1, h2, sub_zero]
    rw [hsum_y]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  have hcast :
      (∑ s : {s : Fin n → Bool // s ≠ allZero n},
        ((walshWeight n θ s * parityBit s.1 x : ℝ) : ℂ)) = (f x : ℂ) := by
    rw [← Complex.ofReal_sum, hsum_real]
  rw [hcast, lambdaOp_apply]
  simp only [↓reduceIte, f]
  split_ifs with hx
  · simp
  · rfl

/-! ### Exact 2-Qubit (4-Ancilla) Circuit from Figure 7 (`fig:qsp_total-n2`, `main.tex:272-303`) -/

/-- Helper embedding placing a 1-qubit gate on wire `q : Fin 6`. -/
def wire1 (q : Fin 6) : Fin 1 ↪ Fin 6 :=
  ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

private lemma wire1_apply (q : Fin 6) (i : Fin 1) : wire1 q i = q := rfl

/-- Helper embedding placing a 2-qubit gate on distinct wires `c ≠ t : Fin 6`. -/
def wire2 (c t : Fin 6) (h : c ≠ t) : Fin 2 ↪ Fin 6 :=
  ⟨fun i => if i = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

private lemma wire2_apply (c t : Fin 6) (h : c ≠ t) (i : Fin 2) :
    wire2 c t h i = if i = 0 then c else t := rfl

/-- A placed single-qubit gate on wire `q` of a 6-qubit register. -/
noncomputable def singleAt6 (q : Fin 6) (G : Gate 1) : PlacedGate 6 :=
  ⟨1, G, wire1 q⟩

/-- A placed CNOT gate with control `c` and target `t` (`c ≠ t`) on a 6-qubit register. -/
noncomputable def cnotAt6 (c t : Fin 6) (h : c ≠ t) : PlacedGate 6 :=
  ⟨2, Gate.cnot, wire2 c t h⟩

/-- Embedding of the 2 data qubits into the 6-qubit register (wires `0, 1`; ancillas on `2, 3, 4,
5`). -/
def dataWires2 : Fin 2 ↪ Fin 6 := wire2 0 1 (by decide)

/-- Angle table constructor for a 2-qubit `U_{mod}` ladder (`γ₀` on wire `0`, `γ₁₀`/`γ₁₁` on wire
`1` controlled on wire `0`). -/
def angles2 (γ₀ γ₁₀ γ₁₁ : ℝ) : AngleTable 2 :=
  (fun b => if b 0 then γ₁₁ else γ₁₀, (fun _ => γ₀, PUnit.unit))

/-- **Exact 6-qubit `Λ_2` circuit from Figure 7 (`fig:qsp_total-n2`, `main.tex:293-299`)**:
18 CNOT gates and 3 diagonal phase gates `R_{φ₁}, R_{φ₂}, R_{φ₃}` on data wires `0, 1` and
ancilla wires `2, 3, 4, 5` (total 21 gates). -/
noncomputable def lambda2Circuit (φ₁ φ₂ φ₃ : ℝ) : Circuit 6 :=
  [ cnotAt6 0 2 (by decide),
    cnotAt6 2 3 (by decide),
    cnotAt6 2 5 (by decide),
    cnotAt6 2 3 (by decide),
    singleAt6 5 (phaseGate1 φ₁),
    cnotAt6 0 2 (by decide),
    cnotAt6 1 2 (by decide),
    cnotAt6 2 3 (by decide),
    cnotAt6 2 4 (by decide),
    cnotAt6 2 5 (by decide),
    singleAt6 4 (phaseGate1 φ₂),
    singleAt6 5 (phaseGate1 φ₃),
    cnotAt6 2 5 (by decide),
    cnotAt6 2 4 (by decide),
    cnotAt6 2 3 (by decide),
    cnotAt6 1 2 (by decide),
    cnotAt6 0 2 (by decide),
    cnotAt6 2 3 (by decide),
    cnotAt6 2 5 (by decide),
    cnotAt6 2 3 (by decide),
    cnotAt6 0 2 (by decide) ]

/-- **Exact 6-qubit `U_{mod}` circuit from Figure 7 (`fig:qsp_total-n2`, `main.tex:280-285`)**:
uncontrolled `R_y(γ₀)` on wire `0`, `S†` and `H` on wire `1`, one `Λ_2` block with parity weights
`(0, (γ₁₀ + γ₁₁)/2, (γ₁₀ - γ₁₁)/2)`, and `H`, `S` on wire `1` (26 gates, 18 CNOTs). -/
noncomputable def uMod2Circuit (γ₀ γ₁₀ γ₁₁ : ℝ) : Circuit 6 :=
  [ singleAt6 0 (rotYGate γ₀),
    singleAt6 1 phaseSDagGate,
    singleAt6 1 Gate.hadamard ] ++
  lambda2Circuit 0 ((γ₁₀ + γ₁₁) / 2) ((γ₁₀ - γ₁₁) / 2) ++
  [ singleAt6 1 Gate.hadamard,
    singleAt6 1 phaseSGate ]

/-- **Exact 6-qubit full OSUN circuit `U_{mod} ++ D_{ph}` from Figure 7 (`main.tex:272-303`)**
(47 gates, 36 CNOTs, matching Table 1 `main.tex:402-408`). -/
noncomputable def osun2Circuit (γ₀ γ₁₀ γ₁₁ θ₀₁ θ₁₀ θ₁₁ : ℝ) : Circuit 6 :=
  uMod2Circuit γ₀ γ₁₀ γ₁₁ ++
    lambda2Circuit ((θ₁₀ + θ₁₁ - θ₀₁) / 2) ((θ₀₁ + θ₁₁ - θ₁₀) / 2) ((θ₀₁ + θ₁₀ - θ₁₁) / 2)

/-- Gate count of `lambda2Circuit` is 21 (18 CNOTs + 3 `R_φ`). -/
theorem lambda2Circuit_length (φ₁ φ₂ φ₃ : ℝ) : (lambda2Circuit φ₁ φ₂ φ₃).length = 21 := by
  rfl

/-- Gate count of `uMod2Circuit` is 26 (matching Table 1, `main.tex:402, 406`). -/
theorem uMod2Circuit_length (γ₀ γ₁₀ γ₁₁ : ℝ) : (uMod2Circuit γ₀ γ₁₀ γ₁₁).length = 26 := by
  rfl

/-- Gate count of `osun2Circuit` is 47 (matching Table 1, `main.tex:404, 408`). -/
theorem osun2Circuit_length (γ₀ γ₁₀ γ₁₁ θ₀₁ θ₁₀ θ₁₁ : ℝ) :
    (osun2Circuit γ₀ γ₁₀ γ₁₁ θ₀₁ θ₁₀ θ₁₁).length = 47 := by
  rfl

/-- CNOT count of `uMod2Circuit` is 18 (matching Table 1, `main.tex:402, 406`). -/
theorem uMod2Circuit_cnot_count (γ₀ γ₁₀ γ₁₁ : ℝ) :
    ((uMod2Circuit γ₀ γ₁₀ γ₁₁).filter fun g => g.arity == 2).length = 18 := by
  rfl

/-- CNOT count of `osun2Circuit` is 36 (matching Table 1, `main.tex:404, 408`). -/
theorem osun2Circuit_cnot_count (γ₀ γ₁₀ γ₁₁ θ₀₁ θ₁₀ θ₁₁ : ℝ) :
    ((osun2Circuit γ₀ γ₁₀ γ₁₁ θ₀₁ θ₁₀ θ₁₁).filter fun g => g.arity == 2).length = 36 := by
  rfl

private lemma cnotAt6_eval_ket (c t : Fin 6) (h : c ≠ t) (x : Fin 6 → Bool) :
    (cnotAt6 c t h).eval (ket x) = ket (Function.update x t (xor (x t) (x c))) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j : Fin 6, (¬ ∃ i : Fin 2, wire2 c t h i = j) → y j = x j then
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ wire2 c t h) (x ∘ wire2 c t h)
    else 0) = if y = Function.update x t (xor (x t) (x c)) then 1 else 0
  have hcnot : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (y ∘ wire2 c t h) (x ∘ wire2 c t h) =
      if y c = x c ∧ y t = xor (x t) (x c) then 1 else 0 := by
    rw [Gate.cnot_apply]
    have hiff : ((y ∘ wire2 c t h) =
        Function.update (x ∘ wire2 c t h) 1 (xor ((x ∘ wire2 c t h) 1) ((x ∘ wire2 c t h) 0))) ↔
        (y c = x c ∧ y t = xor (x t) (x c)) := by
      simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, Function.update_apply,
        wire2_apply, ↓reduceIte]
      rfl
    exact if_congr hiff rfl rfl
  rw [hcnot]
  have heq_iff :
      ((∀ j : Fin 6, (¬ ∃ i : Fin 2, wire2 c t h i = j) → y j = x j) ∧
        (y c = x c ∧ y t = xor (x t) (x c))) ↔
      y = Function.update x t (xor (x t) (x c)) := by
    constructor
    · rintro ⟨hoff, hc, ht⟩
      funext j
      by_cases hjt : j = t
      · subst hjt; simp [ht]
      · simp only [Function.update_apply, hjt, ↓reduceIte]
        by_cases hjc : j = c
        · subst hjc; exact hc
        · exact hoff j fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hjc hi.symm
            · exact hjt hi.symm
    · intro hy
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · have hjt : j ≠ t := fun heq => hj ⟨1, heq.symm⟩
        rw [hy, Function.update_of_ne hjt]
      · rw [hy, Function.update_of_ne h]
      · rw [hy, Function.update_self]
  rw [← ite_and]
  exact if_congr heq_iff rfl rfl

private lemma phaseGate1_at6_eval_ket (q : Fin 6) (φ : ℝ) (x : Fin 6 → Bool) :
    (singleAt6 q (phaseGate1 φ)).eval (ket x) =
      (if x q then Complex.exp (I * (φ : ℂ)) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  change (if ∀ j : Fin 6, (¬ ∃ i : Fin 1, wire1 q i = j) → y j = x j then
      (phaseGate1 φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (y ∘ wire1 q) (x ∘ wire1 q)
    else 0) = _
  simp only [← liftGate1_phaseGateUnitary, liftGate1_apply, coe_phaseGateUnitary, phaseGate_apply,
    Function.comp_apply, wire1_apply]
  have hiff : ((∀ j : Fin 6, (¬ ∃ _ : Fin 1, q = j) → y j = x j) ∧ y q = x q) ↔ y = x := by
    constructor
    · rintro ⟨hoff, hq⟩
      funext j
      by_cases hj : j = q
      · subst hj; exact hq
      · exact hoff j fun ⟨_, hi⟩ => hj hi.symm
    · intro h; subst h; exact ⟨fun _ _ => rfl, rfl⟩
  rw [← ite_and, if_congr hiff rfl rfl]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

private def vec6 (b₀ b₁ a₀ a₁ a₂ a₃ : Bool) : Fin 6 → Bool
  | 0 => b₀
  | 1 => b₁
  | 2 => a₀
  | 3 => a₁
  | 4 => a₂
  | 5 => a₃

private lemma glue_dataWires2_allZero (x : Fin 2 → Bool) :
    glue dataWires2 x (allZero 6) = vec6 (x 0) (x 1) false false false false := by
  funext j
  fin_cases j
  · change glue dataWires2 x (allZero 6) (dataWires2 0) = x 0
    rw [glue_apply_emb]
  · change glue dataWires2 x (allZero 6) (dataWires2 1) = x 1
    rw [glue_apply_emb]
  · rw [glue_of_not _ _ _ fun i => by fin_cases i <;> decide]; rfl
  · rw [glue_of_not _ _ _ fun i => by fin_cases i <;> decide]; rfl
  · rw [glue_of_not _ _ _ fun i => by fin_cases i <;> decide]; rfl
  · rw [glue_of_not _ _ _ fun i => by fin_cases i <;> decide]; rfl

private lemma update_vec6_02 (b₀ b₁ a₀ a₁ a₂ a₃ : Bool) :
    Function.update (vec6 b₀ b₁ a₀ a₁ a₂ a₃) 2
        (xor (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 2) (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 0)) =
      vec6 b₀ b₁ (xor a₀ b₀) a₁ a₂ a₃ := by
  funext j; fin_cases j <;> rfl

private lemma update_vec6_12 (b₀ b₁ a₀ a₁ a₂ a₃ : Bool) :
    Function.update (vec6 b₀ b₁ a₀ a₁ a₂ a₃) 2
        (xor (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 2) (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 1)) =
      vec6 b₀ b₁ (xor a₀ b₁) a₁ a₂ a₃ := by
  funext j; fin_cases j <;> rfl

private lemma update_vec6_23 (b₀ b₁ a₀ a₁ a₂ a₃ : Bool) :
    Function.update (vec6 b₀ b₁ a₀ a₁ a₂ a₃) 3
        (xor (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 3) (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 2)) =
      vec6 b₀ b₁ a₀ (xor a₁ a₀) a₂ a₃ := by
  funext j; fin_cases j <;> rfl

private lemma update_vec6_24 (b₀ b₁ a₀ a₁ a₂ a₃ : Bool) :
    Function.update (vec6 b₀ b₁ a₀ a₁ a₂ a₃) 4
        (xor (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 4) (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 2)) =
      vec6 b₀ b₁ a₀ a₁ (xor a₂ a₀) a₃ := by
  funext j; fin_cases j <;> rfl

private lemma update_vec6_25 (b₀ b₁ a₀ a₁ a₂ a₃ : Bool) :
    Function.update (vec6 b₀ b₁ a₀ a₁ a₂ a₃) 5
        (xor (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 5) (vec6 b₀ b₁ a₀ a₁ a₂ a₃ 2)) =
      vec6 b₀ b₁ a₀ a₁ a₂ (xor a₃ a₀) := by
  funext j; fin_cases j <;> rfl

private lemma xor_xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

/-- **Exact ket-level semantics and ancilla uncomputation of `lambda2Circuit`** (Figure 7,
`main.tex:293-299`): on any 2-qubit basis state `x` tensored with `|0⟩^{⊗ 4}`, `lambda2Circuit`
applies the exact parity phase `e^{i (φ₁ x₀ + φ₂ x₁ + φ₃ (x₀ ⊕ x₁))}` and restores all four
ancillas to `|0⟩^{⊗ 4}`. -/
theorem lambda2Circuit_eval_ket (φ₁ φ₂ φ₃ : ℝ) (x : Fin 2 → Bool) :
    (lambda2Circuit φ₁ φ₂ φ₃).eval (embedState dataWires2 (allZero 6) (ket x)) =
      Complex.exp (I * (((if x 0 then φ₁ else 0) + (if x 1 then φ₂ else 0) +
          (if xor (x 0) (x 1) then φ₃ else 0) : ℝ) : ℂ)) •
        embedState dataWires2 (allZero 6) (ket x) := by
  rw [embedState_ket, glue_dataWires2_allZero]
  simp only [lambda2Circuit, Circuit.eval_cons, Circuit.eval_nil,
    cnotAt6_eval_ket, phaseGate1_at6_eval_ket, map_smul, smul_smul,
    update_vec6_02, update_vec6_12, update_vec6_23, update_vec6_24, update_vec6_25,
    Bool.false_xor, Bool.xor_self, xor_xor_cancel]
  cases x 0 <;> cases x 1 <;>
    simp [vec6, ← Complex.exp_add, mul_add, add_comm]

/-- `lambda2Circuit` implements `Λ_2` on the embedded 2-qubit subspace (`main.tex:272-303`). -/
theorem lambda2Circuit_implements_lambdaOp
    (θ : {x : Fin 2 → Bool // x ≠ allZero 2} → ℝ) (ψ : Qubits 2) :
    let b01 : {x : Fin 2 → Bool // x ≠ allZero 2} :=
      ⟨fun i => if i = 0 then false else true, by decide⟩
    let b10 : {x : Fin 2 → Bool // x ≠ allZero 2} :=
      ⟨fun i => if i = 0 then true else false, by decide⟩
    let b11 : {x : Fin 2 → Bool // x ≠ allZero 2} :=
      ⟨fun _ => true, by decide⟩
    let φ₁ := (θ b10 + θ b11 - θ b01) / 2
    let φ₂ := (θ b01 + θ b11 - θ b10) / 2
    let φ₃ := (θ b01 + θ b10 - θ b11) / 2
    (lambda2Circuit φ₁ φ₂ φ₃).eval (embedState dataWires2 (allZero 6) ψ) =
      embedState dataWires2 (allZero 6) (unitaryEquiv (lambdaOp 2 θ) ψ) := by
  dsimp only
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, lambda2Circuit_eval_ket]
  have hket :
      unitaryEquiv (lambdaOp 2 θ) (ket x) =
        (lambdaOp 2 θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) x x • ket x := by
    ext y
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, lambdaOp_apply]
  rw [hket, map_smul]
  congr 1
  rw [lambdaOp_apply]
  simp only [↓reduceIte]
  have hx01 : ∀ (a b : Bool), x 0 = a → x 1 = b → x = fun i : Fin 2 => if i = 0 then a else b := by
    intro a b ha hb; funext i; fin_cases i <;> assumption
  cases h0 : x 0 <;> cases h1 : x 1
  · have hx0 : x = allZero 2 := by funext i; fin_cases i <;> simp [allZero_apply, h0, h1]
    simp [hx0]
  · have hx : x = fun i : Fin 2 => if i = 0 then false else true := hx01 false true h0 h1
    have hne : x ≠ allZero 2 := by rw [hx]; decide
    have heq : (⟨x, hne⟩ : {x : Fin 2 → Bool // x ≠ allZero 2}) =
        ⟨fun i => if i = 0 then false else true, by decide⟩ := Subtype.ext hx
    simp only [hne, ↓reduceDIte, Bool.false_eq_true, eq_self, ↓reduceIte,
      Bool.false_xor, zero_add, heq]
    congr 1; refine congrArg (fun r : ℝ => Complex.exp (I * (r : ℂ))) ?_; ring
  · have hx : x = fun i : Fin 2 => if i = 0 then true else false := hx01 true false h0 h1
    have hne : x ≠ allZero 2 := by rw [hx]; decide
    have heq : (⟨x, hne⟩ : {x : Fin 2 → Bool // x ≠ allZero 2}) =
        ⟨fun i => if i = 0 then true else false, by decide⟩ := Subtype.ext hx
    simp only [hne, ↓reduceDIte, Bool.false_eq_true, eq_self, ↓reduceIte,
      Bool.xor_false, add_zero, heq]
    congr 1; refine congrArg (fun r : ℝ => Complex.exp (I * (r : ℂ))) ?_; ring
  · have hx : x = fun _ : Fin 2 => true := by
      funext i; fin_cases i <;> simp [h0, h1]
    have hne : x ≠ allZero 2 := by rw [hx]; decide
    have heq : (⟨x, hne⟩ : {x : Fin 2 → Bool // x ≠ allZero 2}) =
        ⟨fun _ => true, by decide⟩ := Subtype.ext hx
    simp only [hne, ↓reduceDIte, eq_self, Bool.xor_self, Bool.false_eq_true,
      ↓reduceIte, add_zero, heq]
    congr 1; refine congrArg (fun r : ℝ => Complex.exp (I * (r : ℂ))) ?_; ring

private lemma singleAt6_data0_eval (G : Gate 1) (ψ : Qubits 2) :
    (singleAt6 0 G).eval (embedState dataWires2 (allZero 6) ψ) =
      embedState dataWires2 (allZero 6) (unitaryEquiv (place (initWires 1) G) ψ) := by
  have hmap : singleAt6 0 G = (PlacedGate.mk 1 G (initWires 1)).mapWires dataWires2 := by
    simp only [singleAt6, PlacedGate.mapWires]
    congr 1
    ext i
    fin_cases i
    simp [wire1_apply, initWires_apply, dataWires2, wire2_apply]
  have hcirc : [singleAt6 0 G] = Circuit.mapWires dataWires2 [PlacedGate.mk 1 G (initWires 1)] := by
    simp [Circuit.mapWires, hmap]
  have h := Circuit.eval_mapWires_embedState [PlacedGate.mk 1 G (initWires 1)]
    dataWires2 (allZero 6) ψ
  rw [← hcirc] at h
  simpa [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix] using h

private lemma singleAt6_data1_eval (G : Gate 1) (ψ : Qubits 2) :
    (singleAt6 1 G).eval (embedState dataWires2 (allZero 6) ψ) =
      embedState dataWires2 (allZero 6) (unitaryEquiv (place (lastWire 1) G) ψ) := by
  have hmap : singleAt6 1 G = (PlacedGate.mk 1 G (lastWire 1)).mapWires dataWires2 := by
    simp only [singleAt6, PlacedGate.mapWires]
    congr 1
    ext i
    fin_cases i
    simp [wire1_apply, lastWire_apply, dataWires2, wire2_apply]
  have hcirc : [singleAt6 1 G] = Circuit.mapWires dataWires2 [PlacedGate.mk 1 G (lastWire 1)] := by
    simp [Circuit.mapWires, hmap]
  have h := Circuit.eval_mapWires_embedState [PlacedGate.mk 1 G (lastWire 1)]
    dataWires2 (allZero 6) ψ
  rw [← hcirc] at h
  simpa [Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix] using h

private lemma uMod_angles2 (γ₀ γ₁₀ γ₁₁ : ℝ) :
    uMod 2 (angles2 γ₀ γ₁₀ γ₁₁) =
      ucgRotY (fun b : Fin 1 → Bool => if b 0 then γ₁₁ else γ₁₀) *
        place (initWires 1) (rotYGate γ₀) := by
  exact congrArg (ucgRotY (fun b : Fin 1 → Bool => if b 0 then γ₁₁ else γ₁₀) *
    place (initWires 1) ·) (uMod_one (fun _ => γ₀) PUnit.unit)

/-- **Exact correctness of `uMod2Circuit` (Figure 7, `main.tex:280-285`)**:
running the 26-gate 6-qubit circuit `uMod2Circuit γ₀ γ₁₀ γ₁₁` on `|0⟩^{⊗ 6}` prepares
`e^{i γ₁₀ / 2} · (U_{mod} |00⟩) ⊗ |0⟩^{⊗ 4}` with all four ancillas cleanly uncomputed. -/
theorem uMod2Circuit_eval_allZero (γ₀ γ₁₀ γ₁₁ : ℝ) :
    (uMod2Circuit γ₀ γ₁₀ γ₁₁).run (allZero 6) =
      Complex.exp (I * ((γ₁₀ / 2 : ℝ) : ℂ)) •
        embedState dataWires2 (allZero 6)
          (unitaryEquiv (uMod 2 (angles2 γ₀ γ₁₀ γ₁₁)) (ket (allZero 2))) := by
  have hket0 : ket (allZero 6) = embedState dataWires2 (allZero 6) (ket (allZero 2)) := by
    rw [embedState_ket, glue_dataWires2_allZero]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [Circuit.run, hket0, uMod2Circuit, Circuit.eval_append, Circuit.eval_append]
  simp only [Circuit.eval_cons, Circuit.eval_nil]
  rw [singleAt6_data0_eval, singleAt6_data1_eval, singleAt6_data1_eval]
  let γ₁ : (Fin 1 → Bool) → ℝ := fun b => if b 0 then γ₁₁ else γ₁₀
  have hγ1_0 : γ₁ (allZero 1) = γ₁₀ := by simp [γ₁, allZero_apply]
  have hlam := lambda2Circuit_implements_lambdaOp (rotZLambdaParams γ₁)
    (unitaryEquiv (place (lastWire 1) Gate.hadamard)
      (unitaryEquiv (place (lastWire 1) phaseSDagGate)
        (unitaryEquiv (place (initWires 1) (rotYGate γ₀)) (ket (allZero 2)))))
  have hp01 : rotZLambdaParams γ₁ ⟨fun i => if i = 0 then false else true, by decide⟩ = γ₁₀ := by
    rw [rotZLambdaParams_apply]; simp [γ₁, Fin.init, allZero_apply]
  have hp10 : rotZLambdaParams γ₁ ⟨fun i => if i = 0 then true else false, by decide⟩ =
      -(γ₁₁ / 2) + γ₁₀ / 2 := by
    rw [rotZLambdaParams_apply]; simp [γ₁, Fin.init, allZero_apply]
  have hp11 : rotZLambdaParams γ₁ ⟨fun _ => true, by decide⟩ = γ₁₁ / 2 + γ₁₀ / 2 := by
    rw [rotZLambdaParams_apply]; simp [γ₁, Fin.init, allZero_apply]
  have hφ1 :
      (rotZLambdaParams γ₁ ⟨fun i => if i = 0 then true else false, by decide⟩ +
        rotZLambdaParams γ₁ ⟨fun _ => true, by decide⟩ -
        rotZLambdaParams γ₁ ⟨fun i => if i = 0 then false else true, by decide⟩) / 2 = 0 := by
    rw [hp01, hp10, hp11]; ring
  have hφ2 :
      (rotZLambdaParams γ₁ ⟨fun i => if i = 0 then false else true, by decide⟩ +
        rotZLambdaParams γ₁ ⟨fun _ => true, by decide⟩ -
        rotZLambdaParams γ₁ ⟨fun i => if i = 0 then true else false, by decide⟩) / 2 =
        (γ₁₀ + γ₁₁) / 2 := by
    rw [hp01, hp10, hp11]; ring
  have hφ3 :
      (rotZLambdaParams γ₁ ⟨fun i => if i = 0 then false else true, by decide⟩ +
        rotZLambdaParams γ₁ ⟨fun i => if i = 0 then true else false, by decide⟩ -
        rotZLambdaParams γ₁ ⟨fun _ => true, by decide⟩) / 2 =
        (γ₁₀ - γ₁₁) / 2 := by
    rw [hp01, hp10, hp11]; ring
  dsimp only at hlam
  rw [hφ1, hφ2, hφ3] at hlam
  rw [hlam, singleAt6_data1_eval, singleAt6_data1_eval, ← map_smul]
  congr 1
  rw [uMod_angles2]
  simp only [← unitaryEquiv_mul, ← map_mul, ← mul_assoc]
  have hsingle := ucgRotY_eq_single_lambda γ₁
  rw [hγ1_0] at hsingle
  have hinv :
      ((place (lastWire 1) (phaseSGate * Gate.hadamard) *
          lambdaOp 2 (rotZLambdaParams γ₁) *
          place (lastWire 1) (Gate.hadamard * phaseSDagGate) : Gate 2) :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Complex.exp (I * ((γ₁₀ / 2 : ℝ) : ℂ)) •
        (ucgRotY γ₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
    rw [hsingle, smul_smul, ← Complex.exp_add]
    have h0 : I * ((γ₁₀ / 2 : ℝ) : ℂ) + I * ((-(γ₁₀ / 2) : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  ext y
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, Submonoid.coe_mul]
  rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, hinv, Matrix.smul_mul, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

/-- **Complete 2-qubit (4-ancilla) OSUN circuit correctness (Figure 7, `main.tex:272-303`)**:
for EVERY normalized 2-qubit state `ψ` (`‖ψ‖ = 1`), the 47-gate (36-CNOT) 6-qubit circuit
`osun2Circuit` prepares `ψ ⊗ |0⟩^{⊗ 4}` up to the explicit global phase
`e^{i (γ₁₀ / 2 - φ₀)}` with all four ancilla qubits uncomputed to `|0⟩^{⊗ 4}`. -/
theorem osun2Circuit_prepares_state (ψ : Qubits 2) (hψ : ‖ψ‖ = 1) :
    let angles := bstAngles 2 fun x => ‖ψ.ofLp x‖
    let γ₀ := angles.2.1 (allZero 0)
    let γ₁₀ := angles.1 (fun _ => false)
    let γ₁₁ := angles.1 (fun _ => true)
    let φ : (Fin 2 → Bool) → ℝ := fun x => Complex.arg (ψ.ofLp x)
    let θ₀₁ := φ (fun i => if i = 0 then false else true) - φ (allZero 2)
    let θ₁₀ := φ (fun i => if i = 0 then true else false) - φ (allZero 2)
    let θ₁₁ := φ (fun _ => true) - φ (allZero 2)
    (osun2Circuit γ₀ γ₁₀ γ₁₁ θ₀₁ θ₁₀ θ₁₁).run (allZero 6) =
      Complex.exp (I * ((γ₁₀ / 2 - φ (allZero 2) : ℝ) : ℂ)) •
        embedState dataWires2 (allZero 6) ψ := by
  intro angles γ₀ γ₁₀ γ₁₁ φ θ₀₁ θ₁₀ θ₁₁
  rw [Circuit.run, osun2Circuit, Circuit.eval_append]
  have h1 := uMod2Circuit_eval_allZero γ₀ γ₁₀ γ₁₁
  have hangles_eq : angles2 γ₀ γ₁₀ γ₁₁ = angles := by
    rcases angles with ⟨g1, g0, ⟨⟩⟩
    apply Prod.ext
    · funext b
      cases hb : b 0
      · have hbf : b = fun _ => false := funext fun i => by rw [Fin.eq_zero i, hb]
        subst hbf; rfl
      · have hbt : b = fun _ => true := funext fun i => by rw [Fin.eq_zero i, hb]
        subst hbt; rfl
    · apply Prod.ext
      · funext b
        have hb : b = allZero 0 := funext fun i => Fin.elim0 i
        subst hb; rfl
      · rfl
  rw [hangles_eq] at h1
  change (lambda2Circuit ((θ₁₀ + θ₁₁ - θ₀₁) / 2) ((θ₀₁ + θ₁₁ - θ₁₀) / 2)
      ((θ₀₁ + θ₁₀ - θ₁₁) / 2)).eval ((uMod2Circuit γ₀ γ₁₀ γ₁₁).run (allZero 6)) = _
  rw [h1, uMod_prepares_moduli ψ hψ, map_smul]
  have hlam := lambda2Circuit_implements_lambdaOp
    (fun x : {x : Fin 2 → Bool // x ≠ allZero 2} => φ x.1 - φ (allZero 2)) (modulusState ψ)
  dsimp only at hlam
  rw [hlam]
  have hphase :
      unitaryEquiv (lambdaOp 2 fun x => φ x.1 - φ (allZero 2)) (modulusState ψ) =
        Complex.exp (I * ((-φ (allZero 2) : ℝ) : ℂ)) • ψ := by
    have hd := dPhase_eq_scalar_mul_lambdaOp ψ
    have heval := dPhase_eval_modulusState ψ
    conv_rhs => rw [← heval]
    ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, hd,
      Matrix.smul_mulVec, ← mul_assoc, ← Complex.exp_add]
    have h0 : I * ((-φ (allZero 2) : ℝ) : ℂ) + I * (φ (allZero 2) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  rw [hphase, map_smul, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### Concrete Non-Degenerate Bell-State Witnesses (Table 1, `main.tex:391, 402-404`) -/

/-- The 2-qubit Bell state `|Φ_+⟩ = (|00⟩ + |11⟩)/√2` on `Qubits 2` (Table 1, `main.tex:402`). -/
noncomputable def bellPlus : Qubits 2 :=
  WithLp.toLp 2 fun x => if x 0 = x 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The 2-qubit Bell state `|Φ_-⟩ = (|00⟩ - |11⟩)/√2` on `Qubits 2` (Table 1, `main.tex:404`). -/
noncomputable def bellMinus : Qubits 2 :=
  WithLp.toLp 2 fun x =>
    if x 0 = x 1 then
      if x 0 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else 0

/-- `bellPlus` agrees coordinatewise with `Cslib.Quantum.bell` under
`Fin 2 → Bool ≃ Bool × Bool`. -/
theorem bellPlus_eq_cslib_bell (x : Fin 2 → Bool) :
    bellPlus.ofLp x = Cslib.Quantum.bell.ofLp (x 0, x 1) := by
  rw [Cslib.Quantum.bell_apply]
  rfl

/-- `|Φ_+⟩` is a normalized 2-qubit state. -/
theorem norm_bellPlus : ‖bellPlus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hsum : (∑ x : Fin 2 → Bool, ‖bellPlus.ofLp x‖ ^ 2) =
      ∑ p : Bool × Bool, ‖Cslib.Quantum.bell.ofLp p‖ ^ 2 := by
    exact Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ fun x => by
      simp [bellPlus_eq_cslib_bell, finTwoArrowEquiv]
  rw [hsum, ← EuclideanSpace.norm_sq_eq, Cslib.Quantum.norm_bell, one_pow]

/-- `|Φ_-⟩` is a normalized 2-qubit state. -/
theorem norm_bellMinus : ‖bellMinus‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hpoint (x : Fin 2 → Bool) : ‖bellMinus.ofLp x‖ ^ 2 = ‖bellPlus.ofLp x‖ ^ 2 := by
    simp only [bellMinus, bellPlus]
    split_ifs <;> simp
  simp_rw [hpoint, ← EuclideanSpace.norm_sq_eq, norm_bellPlus, one_pow]

/-- **Concrete witness (`main.tex:391, 402`)**: the 26-gate (18-CNOT) reduced circuit
`uMod2Circuit (π/2) 0 π` prepares `|Φ_+⟩ ⊗ |0⟩^{⊗ 4}` on the nose (global phase `1`, no `D_{ph}`
needed). -/
theorem uMod2Circuit_prepares_bellPlus :
    (uMod2Circuit (Real.pi / 2) 0 Real.pi).run (allZero 6) =
      embedState dataWires2 (allZero 6) bellPlus := by
  have h := uMod2Circuit_eval_allZero (Real.pi / 2) 0 Real.pi
  rw [h]
  have hphase : Complex.exp (I * ((0 / 2 : ℝ) : ℂ)) = 1 := by simp
  rw [hphase, one_smul]
  congr 1
  rw [uMod_angles2, unitaryEquiv_mul]
  ext x
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp_rw [ucgRotY_apply, place_initWires_eval_ket_allZero]
  have hcos4 : Real.cos (Real.pi / 2 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    linarith
  have hsin4 : Real.sin (Real.pi / 2 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    linarith
  have hrot1 (b : Bool) :
      (unitaryEquiv (rotYGate (Real.pi / 2)) (ket (allZero 1))).ofLp (fun _ => b) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← liftGate1_rotYUnitary,
      liftGate1_apply, coe_rotYUnitary, allZero_apply]
    cases b <;> simp [rotY_apply, hcos4, hsin4]
  have hsum :
      (∑ z : Fin 2 → Bool,
        (if Fin.init x = Fin.init z then
            rotY (if Fin.init z 0 then Real.pi else 0) (x 1) (z 1) else 0) *
          (if z 1 = false then
            (unitaryEquiv (rotYGate (Real.pi / 2)) (ket (allZero 1))).ofLp (Fin.init z) else 0)) =
        rotY (if x 0 then Real.pi else 0) (x 1) false * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    let z0 : Fin 2 → Bool := fun i => if i = 0 then x 0 else false
    rw [Finset.sum_eq_single z0]
    · have hinit : Fin.init x = Fin.init z0 := by
        funext i; rw [Fin.eq_zero i]; rfl
      have hinit_eq : Fin.init z0 = fun _ => x 0 := by funext i; rw [Fin.eq_zero i]; rfl
      have hz1 : z0 1 = false := rfl
      simp only [hinit, hz1, ↓reduceIte, hinit_eq, hrot1 (x 0)]
    · intro z _ hz
      by_cases hi : Fin.init x = Fin.init z
      · by_cases hl : z 1 = false
        · exfalso; apply hz; funext i
          fin_cases i
          · exact (congrFun hi 0).symm
          · exact hl
        · simp [hl]
      · simp [hi]
    · intro hz0; exact absurd (Finset.mem_univ _) hz0
  change (∑ z : Fin 2 → Bool,
        (if Fin.init x = Fin.init z then
            rotY (if Fin.init z 0 then Real.pi else 0) (x 1) (z 1) else 0) *
          (if z 1 = false then
            (unitaryEquiv (rotYGate (Real.pi / 2)) (ket (allZero 1))).ofLp (Fin.init z) else 0)) =
      bellPlus.ofLp x
  rw [hsum]
  change rotY (if x 0 then Real.pi else 0) (x 1) false * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
    if x 0 = x 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
  cases x 0 <;> cases x 1 <;> simp [rotY_apply]

/-- **Concrete witness (`main.tex:404`)**: the 47-gate (36-CNOT) full OSUN circuit
`osun2Circuit (π/2) 0 π 0 0 π` prepares `|Φ_-⟩ ⊗ |0⟩^{⊗ 4}` on the nose (global phase `1`). -/
theorem osun2Circuit_prepares_bellMinus :
    (osun2Circuit (Real.pi / 2) 0 Real.pi 0 0 Real.pi).run (allZero 6) =
      embedState dataWires2 (allZero 6) bellMinus := by
  rw [Circuit.run, osun2Circuit, Circuit.eval_append]
  change (lambda2Circuit ((0 + Real.pi - 0) / 2) ((0 + Real.pi - 0) / 2)
      ((0 + 0 - Real.pi) / 2)).eval ((uMod2Circuit (Real.pi / 2) 0 Real.pi).run (allZero 6)) = _
  rw [uMod2Circuit_prepares_bellPlus]
  let θ : {x : Fin 2 → Bool // x ≠ allZero 2} → ℝ :=
    fun x => if x.1 0 && x.1 1 then Real.pi else 0
  have hlam := lambda2Circuit_implements_lambdaOp θ bellPlus
  dsimp only at hlam
  have h1 : θ ⟨fun i => if i = 0 then false else true, by decide⟩ = 0 := by simp [θ]
  have h2 : θ ⟨fun i => if i = 0 then true else false, by decide⟩ = 0 := by simp [θ]
  have h3 : θ ⟨fun _ => true, by decide⟩ = Real.pi := by simp [θ]
  rw [h1, h2, h3] at hlam
  rw [hlam]
  congr 1
  ext x
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, lambdaOp_apply, bellPlus, bellMinus]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    cases h0 : x 0 <;> cases h1 : x 1
    · have hx0 : x = allZero 2 := by funext i; fin_cases i <;> simp [allZero_apply, h0, h1]
      simp [hx0]
    · simp
    · simp
    · have hne : x ≠ allZero 2 := by
        intro h; have := congrFun h 0; simp [allZero_apply, h0] at this
      simp only [hne, ↓reduceDIte, θ, h0, h1, Bool.and_self, ↓reduceIte]
      have hexp : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      rw [hexp]; ring
  · intro z _ hz; simp [Ne.symm hz]
  · intro hx; exact absurd (Finset.mem_univ _) hx

end Papers.arxiv_2602_06535
