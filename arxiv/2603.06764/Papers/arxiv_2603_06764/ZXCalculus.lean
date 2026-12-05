module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ZX-Calculus Spiders, Parity Maps, and Graph-Like ZX-Diagrams

Formalization of Section 2.1 of Fedor Kuyanov and Aleks Kissinger,
*Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus*
(`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.zSpider`, `Papers.arxiv_2603_06764.xSpider`: `n`-input, `m`-output
  Z- and X-spiders with real phase `α`.
* `Papers.arxiv_2603_06764.hadamardTensor`: tensor power `H^{⊗ n}` of the Hadamard matrix
  `Cslib.Quantum.Gate.hadamardMatrix`.
* `Papers.arxiv_2603_06764.parityMap`: linear operator `|x⟩ ↦ |x A⟩` associated with an
  `𝔽₂`-matrix `A : Matrix (Fin n) (Fin m) (ZMod 2)`.
* `Papers.arxiv_2603_06764.GraphLikeZX`: a graph-like ZX-diagram `(G, α)` on a vertex type `V`,
  together with its unnormalized sum-over-states `GraphLikeZX.evalUnnorm`, exact closed scalar
  `GraphLikeZX.evalClosed`, and open-subdiagram functional `GraphLikeZX.cutFunctional`.
* `Papers.arxiv_2603_06764.GraphLikeZX.IsCliffordPhase`,
  `Papers.arxiv_2603_06764.GraphLikeZX.IsPauliPhase`: Clifford (`k · π / 2`) and Pauli (`k · π`)
  phase predicates.

## Main results

* `Papers.arxiv_2603_06764.xSpider_eq_hadamardTensor_mul_zSpider`: color-change identity
  `X_{n,m}(α) = H^{⊗ m} · Z_{n,m}(α) · H^{⊗ n}`.
* `hadamard_eq_euler_spiders`: Euler decomposition of the Hadamard gate: `H = e^{-iπ/4} Z(π/2)
  X(π/2) Z(π/2)`.
* `Papers.arxiv_2603_06764.parityMap_comp`: composition law `P(B) · P(A) = P(A · B)`.
* `Papers.arxiv_2603_06764.bipartiteParityDiagram_eq_parityMap`: bipartite ZX-diagram
  correspondence for parity maps.
-/

public section

namespace Papers.arxiv_2603_06764

open Matrix Complex
open scoped Real

/-! ### Bit-sign helpers over `ZMod 2` and `Bool` -/

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The `±1` sign `(-1)^b ∈ ℂ` of a binary element `b : ZMod 2`. -/
def bitSign (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else -1

@[simp] theorem bitSign_zero : bitSign 0 = 1 := by
  unfold bitSign; simp

@[simp] theorem bitSign_one : bitSign 1 = -1 := by
  unfold bitSign; simp

theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem bitSign_mul_self (a : ZMod 2) : bitSign a * bitSign a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

theorem bitSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]

/-- Summing a function over `ZMod 2` equals evaluating at `0` and `1`. -/
theorem sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

theorem sum_bitSign_mul (a : ZMod 2) :
    (∑ x : ZMod 2, bitSign (x * a)) = if a = 0 then 2 else 0 := by
  rw [sum_zmod2]
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp; norm_num
  · simp

theorem sum_bitSign_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2) :
    (∑ x : ι → ZMod 2, bitSign (x ⬝ᵥ u)) = if u = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  have hprod : (∑ x : ι → ZMod 2, bitSign (x ⬝ᵥ u)) =
      ∏ i : ι, ∑ b : ZMod 2, bitSign (b * u i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [dotProduct, bitSign_sum]
  rw [hprod]
  by_cases hu : u = 0
  · subst hu
    simp
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
    simp only [hu, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [sum_bitSign_mul]
    simp [hi]

/-- The phase factor `(e^{i α})^b ∈ ℂ` for `b : ZMod 2` (`1` when `b = 0`, `e^{i α}` when `b = 1`).
-/
noncomputable def phaseFactor (α : ℝ) (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else Complex.exp (Complex.I * (α : ℂ))

@[simp] theorem phaseFactor_zero (α : ℝ) : phaseFactor α 0 = 1 := by
  unfold phaseFactor; simp

@[simp] theorem phaseFactor_one (α : ℝ) :
    phaseFactor α 1 = Complex.exp (Complex.I * (α : ℂ)) := by
  unfold phaseFactor; simp

theorem phaseFactor_add (α β : ℝ) (b : ZMod 2) :
    phaseFactor (α + β) b = phaseFactor α b * phaseFactor β b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp only [phaseFactor_one, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phaseFactor_zero_phase (b : ZMod 2) : phaseFactor 0 b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

theorem phaseFactor_pi (b : ZMod 2) : phaseFactor Real.pi b = bitSign b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [mul_comm Complex.I]

theorem phaseFactor_natMul_pi (k : ℕ) (b : ZMod 2) :
    phaseFactor ((k : ℝ) * Real.pi) b = bitSign ((k : ZMod 2) * b) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp only [phaseFactor_one, mul_one]
    have hexp : Complex.exp (Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast,
        show Complex.I * ((k : ℂ) * (Real.pi : ℂ)) = (k : ℂ) * (Real.pi * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hexp]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have h2 : ((2 * m : ℕ) : ZMod 2) = 0 := by
        push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      rw [h2, bitSign_zero, pow_mul]
      norm_num
    · have h2 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      rw [h2, bitSign_one, pow_add, pow_mul]
      norm_num

/-- Convert `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by
  unfold boolToZMod2; rfl

@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by
  unfold boolToZMod2; rfl

/-- Equivalence `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> simp
  right_inv x := by rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

@[simp] theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by
  unfold boolEquivZMod2; simp

@[simp] theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by
  unfold boolEquivZMod2; simp

/-! ### Z-spiders, X-spiders, and the Hadamard Euler decomposition (Section 2.1) -/

/-- The `n`-qubit tensor power `H^{⊗ n}` of the single-qubit Hadamard matrix
`Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable def hadamardTensor (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => ∏ i : Fin n, Cslib.Quantum.Gate.hadamardMatrix (y i) (x i)

theorem hadamardTensor_apply (n : ℕ) (y x : Fin n → Bool) :
    hadamardTensor n y x =
      ∏ i : Fin n, Cslib.Quantum.Gate.hadamardMatrix (y i) (x i) := by
  unfold hadamardTensor; rfl

theorem hadamardTensor_eq_sign_sum (n : ℕ) (y x : Fin n → Bool) :
    hadamardTensor n y x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        bitSign (∑ i : Fin n, boolToZMod2 (y i) * boolToZMod2 (x i)) := by
  rw [hadamardTensor_apply, bitSign_sum,
    show (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ∏ _i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) by
      simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases y i <;> cases x i <;> simp [Cslib.Quantum.Gate.hadamardMatrix]

theorem hadamardTensor_mul_self (n : ℕ) : hadamardTensor n * hadamardTensor n = 1 := by
  have h1 := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup.2
  rw [Cslib.Quantum.Gate.star_hadamardMatrix] at h1
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hprod :
      (∑ z : Fin n → Bool, hadamardTensor n y z * hadamardTensor n z x) =
        ∏ i : Fin n, ∑ b : Bool,
          Cslib.Quantum.Gate.hadamardMatrix (y i) b *
            Cslib.Quantum.Gate.hadamardMatrix b (x i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [hadamardTensor_apply, Finset.prod_mul_distrib]
  rw [hprod]
  have hentry : ∀ i : Fin n,
      (∑ b : Bool,
        Cslib.Quantum.Gate.hadamardMatrix (y i) b *
          Cslib.Quantum.Gate.hadamardMatrix b (x i)) = if y i = x i then 1 else 0 := fun i => by
    have hi := congrFun (congrFun h1 (y i)) (x i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hi
  simp_rw [hentry]
  by_cases hyx : y = x
  · subst hyx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
    simp only [hyx, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Single-qubit Pauli-`X` eigenstate `|+⟩` (`b = false`) or `|-⟩` (`b = true`), given by
`|±⟩ = H |0/1⟩`. -/
noncomputable def xBasisVec (b : Bool) (c : Bool) : ℂ :=
  Cslib.Quantum.Gate.hadamardMatrix c b

/-- The **Z-spider** with `n` inputs, `m` outputs, and phase `α : ℝ`
(Definition "Z- and X-spiders", `main.tex:73-78`):
`|0⋯0⟩_m ⟨0⋯0|_n + e^{i α} |1⋯1⟩_m ⟨1⋯1|_n`. -/
noncomputable def zSpider (n m : ℕ) (α : ℝ) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x =>
    (if (∀ i, x i = false) ∧ (∀ j, y j = false) then (1 : ℂ) else 0) +
    (if (∀ i, x i = true) ∧ (∀ j, y j = true) then Complex.exp (Complex.I * (α : ℂ)) else 0)

/-- The **X-spider** with `n` inputs, `m` outputs, and phase `α : ℝ`
(Definition "Z- and X-spiders", `main.tex:73-78`):
`|+⋯+⟩_m ⟨+⋯+|_n + e^{i α} |-⋯-⟩_m ⟨-⋯-|_n`. -/
noncomputable def xSpider (n m : ℕ) (α : ℝ) :
    Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x =>
    (∏ j : Fin m, xBasisVec false (y j)) * (∏ i : Fin n, xBasisVec false (x i)) +
    Complex.exp (Complex.I * (α : ℂ)) *
      ((∏ j : Fin m, xBasisVec true (y j)) * (∏ i : Fin n, xBasisVec true (x i)))

/-- Color-change law: every X-spider equals the Z-spider conjugated by Hadamard layers
`X_{n,m}(α) = H^{⊗ m} · Z_{n,m}(α) · H^{⊗ n}`. -/
theorem xSpider_eq_hadamardTensor_mul_zSpider (n m : ℕ) (α : ℝ) :
    xSpider n m α = hadamardTensor m * zSpider n m α * hadamardTensor n := by
  have hsymm : ∀ a b, Cslib.Quantum.Gate.hadamardMatrix a b =
      Cslib.Quantum.Gate.hadamardMatrix b a := fun a b => by
    cases a <;> cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix]
  ext y x
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, zSpider, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
    add_mul]
  have hconst_zero : (fun _ : Fin m => false) ∈ (Finset.univ : Finset (Fin m → Bool)) :=
    Finset.mem_univ _
  have hconst_one : (fun _ : Fin m => true) ∈ (Finset.univ : Finset (Fin m → Bool)) :=
    Finset.mem_univ _
  have h0 :
      (∑ z : Fin n → Bool,
        (∑ w : Fin m → Bool,
          hadamardTensor m y w *
            if (∀ i, z i = false) ∧ (∀ j, w j = false) then (1 : ℂ) else 0) *
          hadamardTensor n z x) =
      (∏ j : Fin m, xBasisVec false (y j)) * (∏ i : Fin n, xBasisVec false (x i)) := by
    have hinner : ∀ z : Fin n → Bool,
        (∑ w : Fin m → Bool,
          hadamardTensor m y w *
            if (∀ i, z i = false) ∧ (∀ j, w j = false) then (1 : ℂ) else 0) =
        if z = fun _ => false then hadamardTensor m y (fun _ => false) else 0 := fun z => by
      by_cases hz : z = fun _ => false
      · subst hz
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp
        · intro w _ hw
          have hnot : ¬ ∀ j, w j = false := fun h => hw (funext h)
          simp [hnot]
        · intro h; exact absurd hconst_zero h
      · simp only [hz, ↓reduceIte]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hnot : ¬ ∀ i, z i = false := fun h => hz (funext h)
        simp [hnot]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp only [↓reduceIte, hadamardTensor_apply, xBasisVec]
      congr 1
      refine Finset.prod_congr rfl fun i _ => hsymm false (x i)
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 :
      (∑ z : Fin n → Bool,
        (∑ w : Fin m → Bool,
          hadamardTensor m y w *
            if (∀ i, z i = true) ∧ (∀ j, w j = true)
            then Complex.exp (Complex.I * (α : ℂ)) else 0) *
          hadamardTensor n z x) =
      Complex.exp (Complex.I * (α : ℂ)) *
        ((∏ j : Fin m, xBasisVec true (y j)) * (∏ i : Fin n, xBasisVec true (x i))) := by
    have hinner : ∀ z : Fin n → Bool,
        (∑ w : Fin m → Bool,
          hadamardTensor m y w *
            if (∀ i, z i = true) ∧ (∀ j, w j = true)
            then Complex.exp (Complex.I * (α : ℂ)) else 0) =
        if z = fun _ => true
        then hadamardTensor m y (fun _ => true) * Complex.exp (Complex.I * (α : ℂ))
        else 0 := fun z => by
      by_cases hz : z = fun _ => true
      · subst hz
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun _ => true)]
        · simp
        · intro w _ hw
          have hnot : ¬ ∀ j, w j = true := fun h => hw (funext h)
          simp [hnot]
        · intro h; exact absurd hconst_one h
      · simp only [hz, ↓reduceIte]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hnot : ¬ ∀ i, z i = true := fun h => hz (funext h)
        simp [hnot]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (fun _ => true)]
    · simp only [↓reduceIte, hadamardTensor_apply, xBasisVec]
      have heq : (∏ i : Fin n, Cslib.Quantum.Gate.hadamardMatrix true (x i)) =
          ∏ i : Fin n, Cslib.Quantum.Gate.hadamardMatrix (x i) true :=
        Finset.prod_congr rfl fun i _ => hsymm true (x i)
      rw [heq]; ring
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [xSpider, Matrix.of_apply]
  rw [h0, h1]

/-- Equation (1) (`\label{eq:had-gate}`, `main.tex:83-86`): Euler decomposition of the Hadamard gate
`Cslib.Quantum.Gate.hadamard` into `Z(π/2)` and `X(π/2)` spiders:
`H = e^{-iπ/4} · Z_{1,1}(π/2) · X_{1,1}(π/2) · Z_{1,1}(π/2)`. -/
theorem hadamard_eq_euler_spiders :
    (Cslib.Quantum.Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (-Complex.I * (Real.pi / 4 : ℝ)) •
        (zSpider 1 1 (Real.pi / 2) * xSpider 1 1 (Real.pi / 2) * zSpider 1 1 (Real.pi / 2)) := by
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  have hpi4 : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - Complex.I) := by
    have harg : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (-(Real.pi / 4) : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hdiv : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hpos]
      norm_num
    rw [hdiv]
    push_cast
    ring
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := fun f => by
    rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
      (fun b => f (fun _ => b)) f (fun _ => rfl)]
    simp [add_comm]
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) by simp [c], hsq]
  have hc3 : c ^ 3 * 2 = c := by
    calc c ^ 3 * 2 = c * (c ^ 2 * 2) := by ring
      _ = c * ((1 / 2) * 2) := by rw [hc2]
      _ = c := by ring
  ext y x
  have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
  have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
  rw [hy, hx]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hsum,
    Cslib.Quantum.Gate.hadamard_apply, zSpider, xSpider, xBasisVec, Matrix.of_apply,
    Cslib.Quantum.Gate.hadamardMatrix, hpi2, hpi4]
  cases y 0 <;> cases x 0 <;>
    simp only [Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, ofReal_inv, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_mul,
      mul_neg, neg_neg, implies_true, and_self, and_true, and_false, forall_const,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_inv_distrib,
      Finset.prod_const, Finset.card_singleton, pow_one]
  · change c = c * (1 - Complex.I) * (c * c + Complex.I * (c * c))
    linear_combination -hc3 + c ^ 3 * Complex.I_sq
  · change c = c * (1 - Complex.I) * ((c * c + -(Complex.I * (c * c))) * Complex.I)
    linear_combination -hc3 + c ^ 3 * (2 - Complex.I) * Complex.I_sq
  · change c = c * (1 - Complex.I) * (Complex.I * (c * c + -(Complex.I * (c * c))))
    linear_combination -hc3 + c ^ 3 * (2 - Complex.I) * Complex.I_sq
  · change -c = c * (1 - Complex.I) * (Complex.I * (c * c + Complex.I * (c * c)) * Complex.I)
    linear_combination hc3 - c ^ 3 * (1 - Complex.I) * (1 + Complex.I) * Complex.I_sq -
      c ^ 3 * Complex.I_sq

/-! ### Parity maps and bipartite ZX representation (Section 2.1, `main.tex:99-115`) -/

/-- The **parity map** `|x⟩ ↦ |x A⟩` associated with an `𝔽₂`-matrix
`A : Matrix (Fin n) (Fin m) (ZMod 2)` acting on row vectors `x : Fin n → ZMod 2`
(`main.tex:99`). -/
def parityMap {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun y x => if y = x ᵥ* A then 1 else 0

theorem parityMap_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    parityMap A y x = if y = x ᵥ* A then 1 else 0 := by
  unfold parityMap; rfl

/-- Composition law for parity maps (`main.tex:99`):
composing `ϕ` (`A`) followed by `ψ` (`B`) gives the parity map of `A * B`. -/
theorem parityMap_comp {n m k : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2))
    (B : Matrix (Fin m) (Fin k) (ZMod 2)) :
    parityMap B * parityMap A = parityMap (A * B) := by
  ext z x
  rw [Matrix.mul_apply, parityMap_apply]
  simp only [parityMap_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.vecMul_vecMul]

/-- Matrix of the bipartite ZX-diagram on `n` green inputs and `m` Hadamard-output green vertices
with biadjacency matrix `A : Matrix (Fin n) (Fin m) (ZMod 2)` (`main.tex:99`), where each
Hadamard edge contributes `(-1)^{x_i z_j}` and the output
Hadamard layer contributes `2^{-m} ∑_z (-1)^{z · y}`. -/
noncomputable def bipartiteParityDiagram {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun y x =>
    ((2 : ℂ) ^ m)⁻¹ * ∑ z : Fin m → ZMod 2, bitSign (z ⬝ᵥ y + (x ᵥ* A) ⬝ᵥ z)

/-- The bipartite ZX-diagram of `A` realizes `parityMap A` exactly (`main.tex:99`). -/
theorem bipartiteParityDiagram_eq_parityMap {n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    bipartiteParityDiagram A = parityMap A := by
  ext y x
  simp only [bipartiteParityDiagram, parityMap_apply, Matrix.of_apply]
  have hsum :
      (∑ z : Fin m → ZMod 2, bitSign (z ⬝ᵥ y + (x ᵥ* A) ⬝ᵥ z)) =
        ∑ z : Fin m → ZMod 2, bitSign (z ⬝ᵥ (y + x ᵥ* A)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [dotProduct_add, dotProduct_comm (x ᵥ* A) z]
  rw [hsum, sum_bitSign_dotProduct, Fintype.card_fin]
  have hzero : (y + x ᵥ* A = 0) ↔ y = x ᵥ* A := by
    constructor
    · intro h
      ext j
      have hj := congrFun h j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      rcases zmod2_eq_zero_or_one (y j) with ha | ha <;>
        rcases zmod2_eq_zero_or_one ((x ᵥ* A) j) with hb | hb <;>
        simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
    · intro h; subst h
      ext j
      simp only [Pi.add_apply, Pi.zero_apply]
      rcases zmod2_eq_zero_or_one ((x ᵥ* A) j) with ha | ha <;>
        simp [ha, show (1 : ZMod 2) + 1 = 0 by decide]
  by_cases h : y = x ᵥ* A
  · have h0 : y + x ᵥ* A = 0 := hzero.mpr h
    rw [show (if y + x ᵥ* A = 0 then (2 : ℂ) ^ m else 0) = (2 : ℂ) ^ m by simp [h0],
      show (if y = x ᵥ* A then (1 : ℂ) else 0) = 1 by simp [h]]
    exact inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0))
  · have hne : y + x ᵥ* A ≠ 0 := fun h0 => h (hzero.mp h0)
    simp [h, hne]

/-! ### Graph-like ZX-diagrams and exact semantics (Sections 2.1 and 4.1) -/

/-- A **graph-like ZX-diagram** `D = (G, α)` on vertex type `V` with no inputs or outputs
(Proposition `sim-proposition`, `main.tex:228`): `G` is a simple undirected graph of green spiders
connected by Hadamard edges, and `α v : ℝ` is the phase of spider `v`. -/
@[ext]
structure GraphLikeZX (V : Type*) where
  /-- Underlying simple undirected graph of Hadamard edges. -/
  graph : SimpleGraph V
  /-- Real phase `α_v` of each green spider `v : V`. -/
  phase : V → ℝ

namespace GraphLikeZX

/-- A phase `θ : ℝ` is **Clifford** if it is an integer multiple of `π / 2`. -/
def IsCliffordPhase (θ : ℝ) : Prop :=
  ∃ k : ℤ, θ = (k : ℝ) * (Real.pi / 2)

/-- A phase `θ : ℝ` is **Pauli** if it is an integer multiple of `π`. -/
def IsPauliPhase (θ : ℝ) : Prop :=
  ∃ k : ℤ, θ = (k : ℝ) * Real.pi

/-- A phase `θ : ℝ` is a **proper Clifford** (`±π/2`) phase if it is an odd multiple of `π / 2`. -/
def IsProperCliffordPhase (θ : ℝ) : Prop :=
  ∃ k : ℤ, θ = ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2)

theorem isCliffordPhase_of_isPauliPhase {θ : ℝ} (h : IsPauliPhase θ) : IsCliffordPhase θ := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k, by push_cast; ring⟩

theorem isCliffordPhase_of_isProperCliffordPhase {θ : ℝ} (h : IsProperCliffordPhase θ) :
    IsCliffordPhase θ := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k + 1, rfl⟩

theorem isPauliPhase_or_isProperCliffordPhase {θ : ℝ} (h : IsCliffordPhase θ) :
    IsPauliPhase θ ∨ IsProperCliffordPhase θ := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; exact ⟨m, by push_cast; ring⟩
  · right; exact ⟨m, by push_cast; ring⟩

theorem isCliffordPhase_add_iff_right {θ φ : ℝ} (hφ : IsCliffordPhase φ) :
    IsCliffordPhase (θ + φ) ↔ IsCliffordPhase θ := by
  obtain ⟨m, rfl⟩ := hφ
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - m, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + m, by push_cast; ring⟩

theorem isPauliPhase_add_iff_right {θ φ : ℝ} (hφ : IsPauliPhase φ) :
    IsPauliPhase (θ + φ) ↔ IsPauliPhase θ := by
  obtain ⟨m, rfl⟩ := hφ
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - m, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + m, by push_cast; ring⟩

theorem isCliffordPhase_iff (θ : ℝ) :
    IsCliffordPhase θ ↔ ∃ k : ℤ, θ = (k : ℝ) * (Real.pi / 2) := by
  exact Iff.rfl

theorem isPauliPhase_iff (θ : ℝ) :
    IsPauliPhase θ ↔ ∃ k : ℤ, θ = (k : ℝ) * Real.pi := by
  exact Iff.rfl

theorem isProperCliffordPhase_iff (θ : ℝ) :
    IsProperCliffordPhase θ ↔ ∃ k : ℤ, θ = ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
  exact Iff.rfl

theorem isPauliPhase_zero : IsPauliPhase 0 :=
  ⟨0, by simp⟩

theorem isCliffordPhase_zero : IsCliffordPhase 0 :=
  isCliffordPhase_of_isPauliPhase isPauliPhase_zero

theorem isPauliPhase_pi : IsPauliPhase Real.pi :=
  ⟨1, by simp⟩

theorem isCliffordPhase_pi_div_two : IsCliffordPhase (Real.pi / 2) :=
  ⟨1, by simp⟩

theorem not_isCliffordPhase_pi_div_four : ¬ IsCliffordPhase (Real.pi / 4) := by
  rintro ⟨k, hk⟩
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2k : (2 : ℝ) * (k : ℝ) = 1 := by nlinarith
  have hk_int : (2 : ℤ) * k = 1 := by exact_mod_cast h2k
  omega

theorem isPauliPhase_exp_eq {θ : ℝ} (h : IsPauliPhase θ) :
    ∃ a : ZMod 2, Complex.exp (Complex.I * (θ : ℂ)) = bitSign a := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨0, ?_⟩
    rw [bitSign_zero]
    have harg : Complex.I * (((m + m : ℤ) : ℝ) * Real.pi : ℝ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  · refine ⟨1, ?_⟩
    rw [bitSign_one]
    have harg : Complex.I * (((2 * m + 1 : ℤ) : ℝ) * Real.pi : ℝ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]

theorem isProperCliffordPhase_exp_eq {θ : ℝ} (h : IsProperCliffordPhase θ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Complex.exp (Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * ((s * (Real.pi / 2) : ℝ) : ℂ)) := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    have harg : Complex.I * ((((2 * (m + m) + 1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) +
          Complex.I * (((1 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have harg : Complex.I * ((((2 * (2 * m + 1) + 1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
        ((m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          Complex.I * (((-1 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Pairwise edge-phase contribution `∏_{e ∈ E(G[S])} (-1)^{x_u x_v}` on a vertex subset `S`. -/
noncomputable def edgePhase {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (x : V → ZMod 2) : ℂ :=
  let _ := Classical.decRel G.Adj
  let _ := Classical.decEq V
  ∏ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
    Sym2.lift ⟨fun u v => bitSign (x u * x v), fun u v => by dsimp only; rw [mul_comm]⟩ e

/-- Semantic formula for `edgePhase` with caller-supplied decidability instances. -/
theorem edgePhase_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (x : V → ZMod 2) :
    edgePhase G S x =
      ∏ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
        Sym2.lift ⟨fun u v => bitSign (x u * x v), fun u v => by dsimp only; rw [mul_comm]⟩ e := by
  unfold edgePhase
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Internal weight `Φ̃_S(x) = (∏_{v ∈ S} e^{i α_v x_v}) · ∏_{e ∈ E(G[S])} (-1)^{x_u x_v}` of an
assignment `x : V → ZMod 2` on a vertex subset `S : Finset V`. -/
noncomputable def subdiagramWeight {V : Type*} [Fintype V] (D : GraphLikeZX V)
    (S : Finset V) (x : V → ZMod 2) : ℂ :=
  (∏ v ∈ S, phaseFactor (D.phase v) (x v)) * edgePhase D.graph S x

/-- Semantic formula for `subdiagramWeight` factoring into vertex phases and edge phases. -/
theorem subdiagramWeight_eq {V : Type*} [Fintype V] (D : GraphLikeZX V)
    (S : Finset V) (x : V → ZMod 2) :
    D.subdiagramWeight S x =
      (∏ v ∈ S, phaseFactor (D.phase v) (x v)) * edgePhase D.graph S x := by
  unfold subdiagramWeight; rfl

/-- Exact unnormalized scalar evaluation `∑_{x : V → 𝔽₂} Φ̃_V(x)` of a closed graph-like
ZX-diagram `D = (G, α)`. -/
noncomputable def evalUnnorm {V : Type*} [Fintype V] (D : GraphLikeZX V) : ℂ :=
  let _ := Classical.decEq V
  ∑ x : V → ZMod 2, D.subdiagramWeight Finset.univ x

/-- Semantic sum formula for `evalUnnorm` with caller-supplied `[DecidableEq V]`. -/
theorem evalUnnorm_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (D : GraphLikeZX V) :
    D.evalUnnorm = ∑ x : V → ZMod 2, D.subdiagramWeight Finset.univ x := by
  unfold evalUnnorm
  convert rfl

/-- Exact normalized scalar evaluation `2^{-|E(G)|/2} · evalUnnorm D` of a closed graph-like
ZX-diagram `D = (G, α)` where each Hadamard edge carries `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def evalClosed {V : Type*} [Fintype V] (D : GraphLikeZX V) : ℂ :=
  let _ := Classical.decRel D.graph.Adj
  let _ := Classical.decEq V
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ D.graph.edgeFinset.card * D.evalUnnorm

/-- Semantic formula for `evalClosed` with caller-supplied edge-set finiteness instance. -/
theorem evalClosed_eq {V : Type*} [Fintype V] (D : GraphLikeZX V)
    [Fintype D.graph.edgeSet] :
    D.evalClosed =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ D.graph.edgeFinset.card * D.evalUnnorm := by
  unfold evalClosed
  dsimp only
  congr 2
  exact Finset.card_bij (fun e _ => e)
    (fun e he => by simpa [SimpleGraph.mem_edgeFinset] using he)
    (fun _ _ _ _ h => h)
    (fun e he => ⟨e, by simpa [SimpleGraph.mem_edgeFinset] using he, rfl⟩)

/-- Biadjacency matrix over `ZMod 2` between subsets `S` and `T` of vertices of `G`. -/
noncomputable def biadjMatrix {V : Type*} (G : SimpleGraph V) (S T : Finset V) :
    Matrix {v // v ∈ S} {w // w ∈ T} (ZMod 2) :=
  let _ := Classical.decRel G.Adj
  Matrix.of fun u v => if G.Adj u.1 v.1 then 1 else 0

theorem biadjMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (u : {v // v ∈ S}) (v : {w // w ∈ T}) :
    biadjMatrix G S T u v = if G.Adj u.1 v.1 then 1 else 0 := by
  unfold biadjMatrix
  simp only [Matrix.of_apply]
  congr

/-- Splitting `edgePhase G (S ∪ T) x` across two disjoint subsets `S` and `T` into internal edges
of `S`, internal edges of `T`, and cross-edges between `S` and `T`. -/
theorem edgePhase_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S T : Finset V} (hST : Disjoint S T) (x : V → ZMod 2) :
    edgePhase G (S ∪ T) x =
      edgePhase G S x * edgePhase G T x *
        bitSign (∑ u : {v // v ∈ S}, ∑ w : {v // v ∈ T},
          x u.1 * biadjMatrix G S T u w * x w.1) := by
  classical
  let f : Sym2 V → ℂ :=
    Sym2.lift ⟨fun u v => bitSign (x u * x v), fun u v => by dsimp only; rw [mul_comm]⟩
  have hedge : ∀ R : Finset V,
      edgePhase G R x = ∏ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ R), f e := fun R => by
    unfold edgePhase
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [hedge (S ∪ T), hedge S, hedge T]
  let E_all := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S ∪ T)
  let E_S := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  let E_T := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ T)
  let E_cross := E_all.filter (fun e => (∃ u ∈ S, u ∈ e) ∧ (∃ w ∈ T, w ∈ e))
  have hpart : E_all = E_S ∪ E_T ∪ E_cross := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E_all, E_S, E_T, E_cross, Finset.mem_union, Finset.mem_filter,
        Sym2.mem_iff]
      constructor
      · rintro ⟨he, huv⟩
        have hu := huv u (Or.inl rfl)
        have hv := huv v (Or.inr rfl)
        rcases hu with huS | huT <;> rcases hv with hvS | hvT
        · left; left; exact ⟨he, fun z hz => by rcases hz with rfl | rfl <;> assumption⟩
        · right; exact ⟨⟨he, huv⟩, ⟨u, huS, Or.inl rfl⟩, ⟨v, hvT, Or.inr rfl⟩⟩
        · right; exact ⟨⟨he, huv⟩, ⟨v, hvS, Or.inr rfl⟩, ⟨u, huT, Or.inl rfl⟩⟩
        · left; right; exact ⟨he, fun z hz => by rcases hz with rfl | rfl <;> assumption⟩
      · rintro ((⟨he, hS⟩ | ⟨he, hT⟩) | ⟨⟨he, huv⟩, _, _⟩)
        · exact ⟨he, fun z hz => Or.inl (hS z hz)⟩
        · exact ⟨he, fun z hz => Or.inr (hT z hz)⟩
        · exact ⟨he, huv⟩
  have hdisj_ST : Disjoint E_S E_T := by
    rw [Finset.disjoint_left]
    intro e heS heT
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E_S, E_T, Finset.mem_filter] at heS heT
      exact Finset.disjoint_left.mp hST (heS.2 u (Sym2.mem_mk_left u v))
        (heT.2 u (Sym2.mem_mk_left u v))
  have hdisj_cross : Disjoint (E_S ∪ E_T) E_cross := by
    rw [Finset.disjoint_left]
    intro e heST heC
    simp only [Finset.mem_union, E_S, E_T, E_cross, Finset.mem_filter] at heST heC
    rcases heST with ⟨_, hS⟩ | ⟨_, hT⟩
    · obtain ⟨w, hwT, hwe⟩ := heC.2.2
      exact Finset.disjoint_left.mp hST (hS w hwe) hwT
    · obtain ⟨u, huS, hue⟩ := heC.2.1
      exact Finset.disjoint_left.mp hST huS (hT u hue)
  change (∏ e ∈ E_all, f e) = (∏ e ∈ E_S, f e) * (∏ e ∈ E_T, f e) * _
  rw [hpart, Finset.prod_union hdisj_cross, Finset.prod_union hdisj_ST]
  congr 1
  let φ : {v // v ∈ S} × {v // v ∈ T} → Sym2 V := fun p => s(p.1.1, p.2.1)
  have hφ_inj : Set.InjOn φ (Set.univ : Set ({v // v ∈ S} × {v // v ∈ T})) := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨w₁, hw₁⟩⟩ _ ⟨⟨u₂, hu₂⟩, ⟨w₂, hw₂⟩⟩ _ heq
    have h := Sym2.eq_iff.mp heq
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hu₁ (Finset.disjoint_right.mp hST hw₂)
  let P_adj : Finset ({v // v ∈ S} × {v // v ∈ T}) :=
    Finset.univ.filter fun p => G.Adj p.1.1 p.2.1
  have himg : P_adj.image φ = E_cross := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_image, P_adj, E_cross, E_all, Finset.mem_filter, Finset.mem_univ,
        true_and, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, φ]
      constructor
      · rintro ⟨⟨⟨u, hu⟩, ⟨w, hw⟩⟩, hadj, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hadj, fun z hz => by
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact Finset.mem_union_left _ hu
              · exact Finset.mem_union_right _ hw⟩,
            ⟨u, hu, Sym2.mem_mk_left _ _⟩, ⟨w, hw, Sym2.mem_mk_right _ _⟩⟩
        · exact ⟨⟨hadj.symm, fun z hz => by
              rcases Sym2.mem_iff.mp hz with rfl | rfl
              · exact Finset.mem_union_right _ hw
              · exact Finset.mem_union_left _ hu⟩,
            ⟨u, hu, Sym2.mem_mk_right _ _⟩, ⟨w, hw, Sym2.mem_mk_left _ _⟩⟩
      · rintro ⟨⟨hadj, _⟩, ⟨u, hu, hue⟩, ⟨w, hw, hwe⟩⟩
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact absurd hu (Finset.disjoint_right.mp hST hw)
          · exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), hadj, rfl⟩
        · rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), hadj.symm, Sym2.eq_swap⟩
          · exact absurd hu (Finset.disjoint_right.mp hST hw)
  rw [← himg, Finset.prod_image (fun x _ y _ h => hφ_inj (Set.mem_univ _) (Set.mem_univ _) h)]
  rw [bitSign_sum]
  simp_rw [bitSign_sum]
  rw [← Fintype.prod_prod_type']
  have hfilter :
      (∏ p : {v // v ∈ S} × {v // v ∈ T},
        bitSign (x p.1.1 * biadjMatrix G S T p.1 p.2 * x p.2.1)) =
      ∏ p ∈ P_adj, f (φ p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : {v // v ∈ S} × {v // v ∈ T} => G.Adj p.1.1 p.2.1)]
    have hnot : (∏ p ∈ Finset.univ.filter
        (fun p : {v // v ∈ S} × {v // v ∈ T} => ¬ G.Adj p.1.1 p.2.1),
        bitSign (x p.1.1 * biadjMatrix G S T p.1 p.2 * x p.2.1)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hna : ¬ G.Adj p.1.1 p.2.1 := (Finset.mem_filter.mp hp).2
      simp [biadjMatrix_apply, hna]
    rw [hnot, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have ha : G.Adj p.1.1 p.2.1 := (Finset.mem_filter.mp hp).2
    simp [f, φ, biadjMatrix_apply, ha]
  exact hfilter.symm

/-- `subdiagramWeight` depends only on the values of `x` on `S`. -/
theorem subdiagramWeight_congr {V : Type*} [Fintype V] (D : GraphLikeZX V) (S : Finset V)
    {x y : V → ZMod 2} (hxy : ∀ v ∈ S, x v = y v) :
    D.subdiagramWeight S x = D.subdiagramWeight S y := by
  classical
  unfold subdiagramWeight edgePhase
  congr 1
  · exact Finset.prod_congr rfl fun v hv => by rw [hxy v hv]
  · refine Finset.prod_congr rfl fun e he => ?_
    have hmem : ∀ v ∈ e, v ∈ S := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      rw [hxy u (hmem u (Sym2.mem_mk_left _ _)), hxy v (hmem v (Sym2.mem_mk_right _ _))]

/-- Factoring `subdiagramWeight` over a disjoint union `S ∪ T`. -/
theorem subdiagramWeight_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) {S T : Finset V} (hST : Disjoint S T) (x : V → ZMod 2) :
    D.subdiagramWeight (S ∪ T) x =
      D.subdiagramWeight S x * D.subdiagramWeight T x *
        bitSign (∑ u : {v // v ∈ S}, ∑ w : {v // v ∈ T},
          x u.1 * biadjMatrix D.graph S T u w * x w.1) := by
  unfold subdiagramWeight
  rw [Finset.prod_union hST, edgePhase_union_disjoint D.graph hST x]
  ring

/-- The **cross-cut functional** presented by the subdiagram `D|_S` to its complement `Sᶜ`:
for any exterior assignment `y : {v // v ∈ Sᶜ} → ZMod 2`,
`cutFunctional D S y = ∑_{x : S → 𝔽₂} Φ̃_S(x) · (-1)^{x A_S yᵀ}`
(`main.tex:241-249`). -/
noncomputable def cutFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) (S : Finset V) (y : {v // v ∈ Sᶜ} → ZMod 2) : ℂ :=
  ∑ x : {v // v ∈ S} → ZMod 2,
    D.subdiagramWeight S (fun v => if h : v ∈ S then x ⟨v, h⟩ else 0) *
      bitSign (∑ u : {v // v ∈ S}, ∑ w : {v // v ∈ Sᶜ},
        x u * biadjMatrix D.graph S Sᶜ u w * y w)

/-- Semantic sum formula for `cutFunctional`. -/
theorem cutFunctional_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) (S : Finset V) (y : {v // v ∈ Sᶜ} → ZMod 2) :
    D.cutFunctional S y =
      ∑ x : {v // v ∈ S} → ZMod 2,
        D.subdiagramWeight S (fun v => if h : v ∈ S then x ⟨v, h⟩ else 0) *
          bitSign (∑ u : {v // v ∈ S}, ∑ w : {v // v ∈ Sᶜ},
            x u * biadjMatrix D.graph S Sᶜ u w * y w) := by
  unfold cutFunctional; rfl

/-- At `S = Finset.univ`, `cutFunctional D Finset.univ` recovers `D.evalUnnorm`. -/
theorem cutFunctional_univ {V : Type*} [Fintype V] [DecidableEq V]
    (D : GraphLikeZX V) (y : {v // v ∈ (Finset.univ : Finset V)ᶜ} → ZMod 2) :
    D.cutFunctional Finset.univ y = D.evalUnnorm := by
  unfold cutFunctional evalUnnorm
  have hsum_eq : (let _ := Classical.decEq V;
      ∑ x : V → ZMod 2, D.subdiagramWeight Finset.univ x) =
      ∑ x : V → ZMod 2, D.subdiagramWeight Finset.univ x := by
    convert rfl
  rw [hsum_eq]
  let e : ({v : V // v ∈ (Finset.univ : Finset V)} → ZMod 2) ≃ (V → ZMod 2) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _) (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hempty : ∀ w : {v : V // v ∈ (Finset.univ : Finset V)ᶜ}, False := fun ⟨v, hv⟩ => by
    simp at hv
  have hzero : (∑ u : {v : V // v ∈ (Finset.univ : Finset V)},
      ∑ w : {v : V // v ∈ (Finset.univ : Finset V)ᶜ},
        x u * biadjMatrix D.graph Finset.univ Finset.univᶜ u w * y w) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => (hempty w).elim
  rw [hzero, bitSign_zero, mul_one]
  exact D.subdiagramWeight_congr Finset.univ fun v _ => by simp [e]

end GraphLikeZX

end Papers.arxiv_2603_06764
