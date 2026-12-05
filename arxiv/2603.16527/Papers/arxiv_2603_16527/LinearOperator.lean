module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.CircuitDepth
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Diagonal Operator, Pauli Decomposition, and PREPARE States

This module formalizes Appendix B.1–B.2.1 (`main.tex` lines 431–579) of `arXiv:2603.16527`:
the binary grid `B_n`, the linear diagonal operator `L_n`, its `n`-term Pauli-`Z` decomposition,
the constant-depth initial state `|α_n⟩` and circuit `A_n`, the target one-hot state `|β_n⟩`, the
overlap probability `p_n` together with the uniform lower bound `p_n ≥ 1/3 ≥ 1/6`, the orthogonal
complement `|γ_n⟩`, and the flagged state `|ψ_n⟩`.

## Main definitions

* `Papers.arxiv_2603_16527.dyadic`: binary fraction `0.x_1...x_n ∈ [0, 1 - 2^{-n}]`.
* `Papers.arxiv_2603_16527.positionOp`, `linearOp`: `∑ x |x⟩⟨x|` and `L_n`.
* `Papers.arxiv_2603_16527.alphaState`, `circuitAn`, `betaState`, `overlapProb`, `gammaState`,
  `psiState`: the PREPARE states `|α_n⟩`, `|β_n⟩`, `|γ_n⟩`, `|ψ_n⟩`, the depth-1 circuit `A_n`,
  and the overlap probability `p_n`.

## Main results

* `Papers.arxiv_2603_16527.prop_pauli_decomposition`: Proposition `prop:pauli_decomposition`,
  `(1 - 2^{-n})⁻¹ ∑_{k=1}^n Z_k / 2^k = 1 - 2 L_n`.
* `Papers.arxiv_2603_16527.prop_circuitAn`: `A_n` has depth `≤ 1`, size `n`, and
  `A_n |0⟩ = |α_n⟩`.
* `Papers.arxiv_2603_16527.prop_projection`: Proposition `prop:projection`, orthogonal
  projection of `|α_n⟩` onto `span{|1/2^k⟩}` is `√p_n |β_n⟩`.
* `Papers.arxiv_2603_16527.prop_overlapProb_ge_one_sixth`: Proposition `eq:pn`,
  `p_n = ∑_k |⟨1/2^k | α_n⟩|^2 ≥ 1/6` (in fact strictly increasing from `p_1 = 1/3`).
-/

public section

namespace Papers.arxiv_2603_16527

open Matrix Cslib.Quantum Finset

/-! ### Binary grid `B_n`, Hamming weight, and one-hot basis states -/

/-- The dyadic value `0.x_1...x_n = ∑_{k=0}^{n-1} x_k / 2^{k+1}` of an `n`-bit string. -/
noncomputable def dyadic {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ k : Fin n, if x k then ((2 : ℝ)⁻¹) ^ (k.1 + 1) else 0

/-- Geometric sum identity `∑_{k=0}^{n-1} 2^{-(k+1)} = 1 - 2^{-n}`. -/
theorem sum_inv_two_pow (n : ℕ) :
    ∑ k : Fin n, ((2 : ℝ)⁻¹) ^ (k.1 + 1) = 1 - ((2 : ℝ)⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

/-- Every dyadic point in `B_n` is nonnegative. -/
theorem dyadic_nonneg {n : ℕ} (x : Fin n → Bool) : 0 ≤ dyadic x := by
  unfold dyadic
  apply Finset.sum_nonneg
  intro k _
  split_ifs <;> positivity

/-- Every dyadic point in `B_n` is at most `1 - 2^{-n}`. -/
theorem dyadic_le {n : ℕ} (x : Fin n → Bool) : dyadic x ≤ 1 - ((2 : ℝ)⁻¹) ^ n := by
  rw [← sum_inv_two_pow]
  unfold dyadic
  apply Finset.sum_le_sum
  intro k _
  split_ifs
  · exact le_rfl
  · positivity

/-- Every dyadic point in `B_n` is strictly less than `1`. -/
theorem dyadic_lt_one {n : ℕ} (x : Fin n → Bool) : dyadic x < 1 := by
  have hle := dyadic_le x
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
  linarith

/-- Normalization denominator `1 - 2^{-n}` is positive for `n ≥ 1`. -/
theorem one_sub_inv_two_pow_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < 1 - ((2 : ℝ)⁻¹) ^ n := by
  have hle : ((2 : ℝ)⁻¹) ^ n ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  linarith [show ((2 : ℝ)⁻¹) ^ 1 = (1 : ℝ) / 2 by norm_num]

/-- Integer value of a big-endian bitstring `∑_{k=0}^{n-1} x_k 2^{n-1-k} < 2^n`. -/
def bitstringToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ k : Fin n, if x k then 2 ^ (n - 1 - k.1) else 0

/-- Relation between `dyadic x` and `bitstringToNat x / 2^n`. -/
theorem dyadic_eq_bitstringToNat_div {n : ℕ} (x : Fin n → Bool) :
    dyadic x = (bitstringToNat x : ℝ) / (2 : ℝ) ^ n := by
  unfold dyadic bitstringToNat
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · push_cast
    have hk : k.1 + 1 + (n - 1 - k.1) = n := by omega
    have h2 : (2 : ℝ) ^ (k.1 + 1) ≠ 0 := by positivity
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [inv_pow, eq_div_iff h2n, inv_mul_eq_div, div_eq_iff h2, ← pow_add, add_comm, hk]
  · simp

/-- `bitstringToNat x < 2 ^ n`. -/
theorem bitstringToNat_lt {n : ℕ} (x : Fin n → Bool) : bitstringToNat x < 2 ^ n := by
  have hlt := dyadic_lt_one x
  rw [dyadic_eq_bitstringToNat_div] at hlt
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (bitstringToNat x : ℝ) < (2 : ℝ) ^ n := (div_lt_one hpos).mp hlt
  exact_mod_cast h1

/-- Equivalence between `Fin n → Bool` and `Fin (2 ^ n)` sending `x` to `bitstringToNat x`. -/
noncomputable def bitstringEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) := by
  have hinj : Function.Injective (fun x : Fin n → Bool =>
      (⟨bitstringToNat x, bitstringToNat_lt x⟩ : Fin (2 ^ n))) := by
    induction n with
    | zero =>
      intro x y _; ext i; exact Fin.elim0 i
    | succ n ih =>
      intro x y hxy
      have hval : bitstringToNat x = bitstringToNat y := congrArg Fin.val hxy
      have split : ∀ z : Fin (n + 1) → Bool,
          bitstringToNat z =
            (if z 0 then 2 ^ n else 0) + bitstringToNat (fun i : Fin n => z i.succ) := by
        intro z
        unfold bitstringToNat
        rw [Fin.sum_univ_succ]
        have hhead : (if z 0 = true then 2 ^ (n + 1 - 1 - (0 : Fin (n + 1)).1) else 0) =
            if z 0 = true then 2 ^ n else 0 := by simp
        rw [hhead]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have hidx : n + 1 - 1 - (i.succ : ℕ) = n - 1 - i.1 := by
          simp only [Fin.val_succ]; omega
        rw [hidx]
      rw [split x, split y] at hval
      have hxlt : bitstringToNat (fun i : Fin n => x i.succ) < 2 ^ n := bitstringToNat_lt _
      have hylt : bitstringToNat (fun i : Fin n => y i.succ) < 2 ^ n := bitstringToNat_lt _
      have h0 : x 0 = y 0 := by
        cases hx0 : x 0 <;> cases hy0 : y 0
        · rfl
        · simp only [hx0, hy0, Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
        · simp only [hx0, hy0, Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
        · rfl
      have htail : bitstringToNat (fun i : Fin n => x i.succ) =
          bitstringToNat (fun i : Fin n => y i.succ) := by
        rw [h0] at hval; omega
      have hsub : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) :=
        ih (Fin.ext htail)
      ext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun hsub j
  have hbij : Function.Bijective (fun x : Fin n → Bool =>
      (⟨bitstringToNat x, bitstringToNat_lt x⟩ : Fin (2 ^ n))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp
  exact Equiv.ofBijective _ hbij

/-- `dyadic ((bitstringEquivFin n).symm m) = m / 2^n`. -/
theorem dyadic_bitstringEquivFin_symm {n : ℕ} (m : Fin (2 ^ n)) :
    dyadic ((bitstringEquivFin n).symm m) = (m.1 : ℝ) / (2 : ℝ) ^ n := by
  rw [dyadic_eq_bitstringToNat_div]
  have h := (bitstringEquivFin n).apply_symm_apply m
  have hval : bitstringToNat ((bitstringEquivFin n).symm m) = m.1 := by
    exact congrArg Fin.val h
  rw [hval]

/-- Hamming weight of an `n`-bit string. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

theorem hammingWeight_eq_card {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  rfl

/-- The `k`-th one-hot bitstring `|1/2^{k+1}⟩` (1 at position `k`, 0 elsewhere). -/
def oneHot {n : ℕ} (k : Fin n) : Fin n → Bool :=
  fun j => decide (j = k)

/-- `oneHot k` has value `true` at `k` and `false` elsewhere. -/
@[simp] theorem oneHot_self {n : ℕ} (k : Fin n) : oneHot k k = true := by
  simp [oneHot]

@[simp] theorem oneHot_of_ne {n : ℕ} {k j : Fin n} (h : j ≠ k) : oneHot k j = false := by
  simp [oneHot, h]

/-- `oneHot` is injective. -/
theorem oneHot_injective (n : ℕ) : Function.Injective (oneHot (n := n)) := by
  intro i j hij
  have h := congrFun hij i
  simpa [oneHot] using h

/-- `dyadic (oneHot k) = 2^{-(k+1)}`. -/
theorem dyadic_oneHot {n : ℕ} (k : Fin n) :
    dyadic (oneHot k) = ((2 : ℝ)⁻¹) ^ (k.1 + 1) := by
  unfold dyadic
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- `hammingWeight (oneHot k) = 1`. -/
@[simp] theorem hammingWeight_oneHot {n : ℕ} (k : Fin n) : hammingWeight (oneHot k) = 1 := by
  unfold hammingWeight
  have h : Finset.univ.filter (fun i : Fin n => oneHot k i = true) = {k} := by
    ext i; simp [oneHot]
  rw [h, Finset.card_singleton]

/-- A bitstring has Hamming weight 1 iff it is `oneHot k` for some `k`. -/
theorem hammingWeight_eq_one_iff {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = 1 ↔ ∃ k : Fin n, x = oneHot k := by
  constructor
  · intro h
    rcases Finset.card_eq_one.mp h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    ext j
    have hmem : j ∈ Finset.univ.filter (fun i : Fin n => x i = true) ↔ j = k := by
      rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hjk : j = k
    · subst hjk; simp [hmem.mpr rfl]
    · simp only [oneHot_of_ne hjk]
      cases hxj : x j
      · rfl
      · exact (hjk (hmem.mp hxj)).elim
  · rintro ⟨k, rfl⟩
    exact hammingWeight_oneHot k

/-! ### Linear diagonal operator `L_n` and Pauli decomposition -/

/-- Unnormalized diagonal position operator `X_n = ∑_{x ∈ B_n} x |x⟩⟨x|`. -/
noncomputable def positionOp (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => (dyadic x : ℂ)

/-- Linear diagonal operator `L_n = (1 - 2^{-n})⁻¹ ∑_{x ∈ B_n} x |x⟩⟨x|` (`main.tex` line 437). -/
noncomputable def linearOp (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) • positionOp n

/-- Diagonal entry of `positionOp n`. -/
theorem positionOp_apply {n : ℕ} (y x : Fin n → Bool) :
    positionOp n y x = if y = x then (dyadic x : ℂ) else 0 := by
  unfold positionOp
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Diagonal entry of `linearOp n`. -/
theorem linearOp_apply {n : ℕ} (y x : Fin n → Bool) :
    linearOp n y x =
      if y = x then (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ * dyadic x : ℝ) : ℂ) else 0 := by
  unfold linearOp
  rw [Matrix.smul_apply, positionOp_apply]
  by_cases h : y = x
  · subst h; simp [Complex.ofReal_mul]
  · simp [h]

/-- `positionOp n` is Hermitian. -/
theorem positionOp_isHermitian (n : ℕ) : (positionOp n).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, positionOp_apply, RCLike.star_def]
  by_cases h : y = x
  · subst h; simp [Complex.conj_ofReal]
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

/-- `linearOp n` is Hermitian. -/
theorem linearOp_isHermitian (n : ℕ) : (linearOp n).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, linearOp_apply, RCLike.star_def]
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl, Complex.conj_ofReal]
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

/-- Single-qubit Pauli-`Z` operator `Z_k` acting on the `k`-th qubit of an `n`-qubit register. -/
noncomputable def pauliZOn (n : ℕ) (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => if x k then (-1 : ℂ) else 1

/-- `pauliZOn n k` coincides with the unitary matrix of `placedZ k`. -/
theorem pauliZOn_eq_placedZ (n : ℕ) (k : Fin n) :
    pauliZOn n k = ((placedZ k).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  have hket := congrArg (fun ψ : Qubits n => ψ.ofLp y) (eval_placedZ_ket k x)
  rw [PlacedGate.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply] at hket
  rw [hket]
  unfold pauliZOn
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- **Proposition `prop:pauli_decomposition`** (`main.tex` lines 443–466):
For every integer `n ≥ 1`, `(1 - 2^{-n})⁻¹ ∑_{k=1}^n Z_k / 2^k = 1 - 2 L_n`. -/
theorem prop_pauli_decomposition {n : ℕ} (hn : 1 ≤ n) :
    (((1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ : ℝ) : ℂ) •
      ∑ k : Fin n, (((2 : ℝ)⁻¹) ^ (k.1 + 1) : ℂ) • pauliZOn n k =
    1 - (2 : ℂ) • linearOp n := by
  have hden : (1 - ((2 : ℝ)⁻¹) ^ n : ℝ) ≠ 0 := ne_of_gt (one_sub_inv_two_pow_pos hn)
  have hdenC : ((1 - ((2 : ℝ)⁻¹) ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
  ext y x
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply,
    linearOp_apply, pauliZOn, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    have hsplit :
        ∑ k : Fin n, ((((2 : ℝ)⁻¹) : ℝ) : ℂ) ^ (k.1 + 1) *
            (if y k = true then (-1 : ℂ) else 1) =
        ((1 - ((2 : ℝ)⁻¹) ^ n : ℝ) : ℂ) - 2 * (dyadic y : ℂ) := by
      have hterm : ∀ k : Fin n,
          ((((2 : ℝ)⁻¹) : ℝ) : ℂ) ^ (k.1 + 1) * (if y k = true then (-1 : ℂ) else 1) =
          ((((2 : ℝ)⁻¹) : ℝ) : ℂ) ^ (k.1 + 1) -
            2 * (if y k = true then ((((2 : ℝ)⁻¹) : ℝ) : ℂ) ^ (k.1 + 1) else 0) := by
        intro k; cases y k <;> simp; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · exact_mod_cast sum_inv_two_pow n
      · unfold dyadic
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro k _; cases y k <;> simp
    rw [hsplit, mul_sub, Complex.ofReal_inv, inv_mul_cancel₀ hdenC, Complex.ofReal_mul,
      Complex.ofReal_inv]
    ring
  · simp only [hyx, ↓reduceIte, Matrix.diagonal_apply_ne _ hyx, mul_zero, Finset.sum_const_zero,
      sub_zero]

/-! ### PREPARE states `|α_n⟩`, `|β_n⟩`, `|γ_n⟩`, `|ψ_n⟩`, circuit `A_n`, and overlap `p_n` -/

/-- Single-qubit amplitude for qubit `k` of `|α_n⟩` (`main.tex` line 485). -/
noncomputable def alphaAmp {n : ℕ} (k : Fin n) (b : Bool) : ℝ :=
  if b then Real.sqrt (1 / ((2 : ℝ) ^ (k.1 + 1) + 1))
  else Real.sqrt (1 - 1 / ((2 : ℝ) ^ (k.1 + 1) + 1))

private theorem alphaAmp_sq_sum {n : ℕ} (k : Fin n) :
    alphaAmp k false ^ 2 + alphaAmp k true ^ 2 = 1 := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 1) + 1 := by positivity
  have hle : 1 / ((2 : ℝ) ^ (k.1 + 1) + 1) ≤ 1 := by
    rw [div_le_one hd]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k.1 + 1) := one_le_pow₀ (by norm_num)
    linarith
  simp only [alphaAmp, Bool.false_eq_true, ↓reduceIte]
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
  ring

/-- The `n`-qubit product state `|α_n⟩` (`main.tex` Definition at line 483). -/
noncomputable def alphaState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x => ∏ k : Fin n, (alphaAmp k (x k) : ℂ)

/-- Entrywise amplitude of `|α_n⟩`. -/
theorem alphaState_apply {n : ℕ} (x : Fin n → Bool) :
    (alphaState n).ofLp x = ∏ k : Fin n, (alphaAmp k (x k) : ℂ) := by
  rfl

/-- `|α_n⟩` is a unit vector (`‖|α_n⟩‖ = 1`). -/
theorem norm_alphaState (n : ℕ) : ‖alphaState n‖ = 1 := by
  have hsq : ‖alphaState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(alphaState n).ofLp x‖ ^ 2 = ∏ k : Fin n, alphaAmp k (x k) ^ 2 := by
      intro x
      rw [alphaState_apply, norm_prod, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro k _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    have hprod := Fintype.prod_sum (fun (k : Fin n) (b : Bool) => alphaAmp k b ^ 2)
    rw [← hprod]
    apply Finset.prod_eq_one
    intro k _
    rw [Fintype.sum_bool, add_comm]
    exact alphaAmp_sq_sum k
  nlinarith [norm_nonneg (alphaState n)]

/-- Rotation angle `θ_k = 2 arcsin(√(1/(2^{k+1} + 1)))` for `A_n`. -/
noncomputable def alphaAngle {n : ℕ} (k : Fin n) : ℝ :=
  2 * Real.arcsin (Real.sqrt (1 / ((2 : ℝ) ^ (k.1 + 1) + 1)))

/-- The depth-`1`, size-`n` parallel `R_Y` circuit `A_n` preparing `|α_n⟩`
(`main.tex` Proposition at line 489). -/
noncomputable def circuitAn (n : ℕ) : LayeredCircuit n :=
  if _ : n = 0 then LayeredCircuit.empty n
  else
    LayeredCircuit.ofLayer
      ⟨(List.finRange n).map fun k => placedRY (alphaAngle k) k,
        fun g hg => by
          rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
          rw [placedRY_arity]; decide,
        by
          rw [List.pairwise_map]
          exact (List.nodup_finRange n).imp fun {a b} hab => by
            rw [placedGateDisjoint_iff]
            intro i j hij
            rw [placedRY_wires, placedRY_wires] at hij
            exact hab hij⟩

private theorem eval_placedRY_alphaAngle_of_false {n : ℕ} (k : Fin n) (ψ : Qubits n)
    (hψ : ∀ z, ψ.ofLp z ≠ 0 → z k = false) (y : Fin n → Bool) :
    ((placedRY (alphaAngle k) k).eval ψ).ofLp y =
      (alphaAmp k (y k) : ℂ) * ψ.ofLp (Function.update y k false) := by
  have hrot :
      gateRY (alphaAngle k) =
        gateRealRot (alphaAmp k false) (alphaAmp k true) (alphaAmp_sq_sum k) := by
    have hd : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 1) + 1 := by positivity
    have hs1 : Real.sqrt (1 / ((2 : ℝ) ^ (k.1 + 1) + 1)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hd]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k.1 + 1) := one_le_pow₀ (by norm_num)
      linarith
    have hc : 0 ≤ alphaAmp k false := by
      unfold alphaAmp; simp only [Bool.false_eq_true, ↓reduceIte]; exact Real.sqrt_nonneg _
    exact gateRY_two_arcsin hc
      (by linarith [Real.sqrt_nonneg (1 / ((2 : ℝ) ^ (k.1 + 1) + 1))]) hs1 (alphaAmp_sq_sum k)
  change ((placedRY (alphaAngle k) k).matrix : Matrix _ _ ℂ).mulVec ψ.ofLp y = _
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Function.update y k false)]
  · rw [placedRY_matrix_apply, hrot, gateRealRot_apply]
    have hoff : ∀ j, j ≠ k → y j = Function.update y k false j := by
      intro j hj; rw [Function.update_of_ne hj]
    rw [ite_eq_left hoff]
    simp only [Function.update_self, ↓reduceIte]
    cases y k <;> simp
  · intro z _ hne
    by_cases hzk : z k = false
    · have hnotoff : ¬∀ j, j ≠ k → y j = z j := by
        intro hoff
        apply hne
        ext j
        by_cases hj : j = k
        · subst hj; simp [hzk]
        · rw [Function.update_of_ne hj]; exact (hoff j hj).symm
      rw [placedRY_matrix_apply, ite_eq_right hnotoff, zero_mul]
    · have hzero : ψ.ofLp z = 0 := by
        by_contra hnz
        exact hzk (hψ z hnz)
      rw [hzero, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Proposition (`A_n`)** (`main.tex` lines 489–501): `A_n` has constant depth (`≤ 1`),
size `n`, and maps `|0⟩` to `|α_n⟩`. -/
theorem prop_circuitAn (n : ℕ) :
    (circuitAn n).depth ≤ 1 ∧
      (circuitAn n).size = n ∧
      (circuitAn n).eval (ket fun _ => false) = alphaState n := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨by simp [circuitAn], by simp [circuitAn], ?_⟩
    ext x
    have hx : x = fun _ => false := by ext i; exact Fin.elim0 i
    subst hx
    simp [circuitAn, ket_apply, alphaState_apply]
  · refine ⟨by simp [circuitAn, hn], by simp [circuitAn, hn], ?_⟩
    have haux : ∀ (ks : List (Fin n)) (hnd : ks.Nodup) (ψ : Qubits n)
        (_ : ∀ z, ψ.ofLp z ≠ 0 → ∀ k ∈ ks, z k = false) (y : Fin n → Bool),
        (Circuit.eval (ks.map fun k => placedRY (alphaAngle k) k) ψ).ofLp y =
          (∏ k ∈ ks.toFinset, (alphaAmp k (y k) : ℂ)) *
            ψ.ofLp (fun j => if j ∈ ks then false else y j) := by
      intro ks
      induction ks with
      | nil =>
        intro _ ψ _ y
        simp [Circuit.eval_nil]
      | cons k ks ih =>
        intro hnd ψ hψ y
        rcases List.nodup_cons.mp hnd with ⟨hknot, hnd'⟩
        rw [List.map_cons, Circuit.eval_cons]
        have hstep_supp : ∀ z, ((placedRY (alphaAngle k) k).eval ψ).ofLp z ≠ 0 →
            ∀ k' ∈ ks, z k' = false := by
          intro z hz k' hk'
          rw [eval_placedRY_alphaAngle_of_false k ψ
            (fun w hw => hψ w hw k (List.mem_cons_self ..)) z] at hz
          have hnz : ψ.ofLp (Function.update z k false) ≠ 0 := right_ne_zero_of_mul hz
          have hne : k' ≠ k := fun h => hknot (h ▸ hk')
          have := hψ (Function.update z k false) hnz k' (List.mem_cons_of_mem k hk')
          simpa [Function.update_of_ne hne] using this
        rw [ih hnd' ((placedRY (alphaAngle k) k).eval ψ) hstep_supp y]
        rw [eval_placedRY_alphaAngle_of_false k ψ
          (fun w hw => hψ w hw k (List.mem_cons_self ..))]
        have hnotmem : k ∉ ks.toFinset := by simpa using hknot
        rw [List.toFinset_cons, Finset.prod_insert hnotmem]
        have heq_y : (if k ∈ ks then false else y k) = y k := by simp [hknot]
        have heq_fn :
            Function.update (fun j => if j ∈ ks then false else y j) k false =
              fun j => if j ∈ k :: ks then false else y j := by
          ext j
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        rw [heq_y, heq_fn]
        ring
    ext y
    have hcircuit : (circuitAn n).toCircuit =
        (List.finRange n).map fun k => placedRY (alphaAngle k) k := by
      simp [circuitAn, hn]
    rw [LayeredCircuit.eval_eq_circuit_eval, hcircuit,
      haux (List.finRange n) (List.nodup_finRange n)
      (ket fun _ => false) (fun z hz k _ => by
        rw [ket_apply] at hz
        have hzeq : z = fun _ => false := by
          by_contra hne; exact hz (by simp [hne])
        simp [hzeq]) y]
    have hfinset : (List.finRange n).toFinset = Finset.univ := by
      ext k; simp
    have hfn : (fun j : Fin n => if j ∈ List.finRange n then false else y j) =
        (fun _ => false) := by
      ext j; simp
    rw [hfinset, hfn, ket_apply, ite_eq_left rfl, mul_one, alphaState_apply]

/-- The target one-hot state `|β_n⟩ = (1 - 2^{-n})^{-1/2} ∑_{k=1}^n 2^{-k/2} |1/2^k⟩`
(`main.tex` Definition at line 505). -/
noncomputable def betaState (n : ℕ) : Qubits n :=
  (((Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ : ℝ) : ℂ) •
    ∑ k : Fin n, (((Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1))) : ℝ) : ℂ) • ket (oneHot k)

private theorem ofLp_finset_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) (x : ι) :
    (∑ k ∈ s, f k).ofLp x = ∑ k ∈ s, (f k).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Entrywise amplitude of `|β_n⟩` on a one-hot basis state. -/
theorem betaState_apply_oneHot {n : ℕ} (k : Fin n) :
    (betaState n).ofLp (oneHot k) =
      (((Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ *
        Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) : ℝ) : ℂ) := by
  unfold betaState
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  rw [ofLp_finset_sum, Finset.sum_eq_single k]
  · simp [ket_apply]
  · intro j _ hjk
    have hne : oneHot k ≠ oneHot j := fun h => hjk (oneHot_injective n h).symm
    simp [ket_apply, hne]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- `|β_n⟩` vanishes outside Hamming weight `1`. -/
theorem betaState_apply_of_hammingWeight_ne_one {n : ℕ} {x : Fin n → Bool}
    (hx : hammingWeight x ≠ 1) :
    (betaState n).ofLp x = 0 := by
  unfold betaState
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [ofLp_finset_sum, Finset.sum_eq_zero, mul_zero]
  intro k _
  have hne : x ≠ oneHot k := fun h => hx (h ▸ hammingWeight_oneHot k)
  simp [ket_apply, hne]

/-- Summing a function supported on Hamming-weight-1 bitstrings reduces to summing over `oneHot`. -/
theorem sum_of_support_oneHot {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Bool) → M) (hf : ∀ x, hammingWeight x ≠ 1 → f x = 0) :
    ∑ x : Fin n → Bool, f x = ∑ k : Fin n, f (oneHot k) := by
  have hsub : ∑ x : Fin n → Bool, f x = ∑ x ∈ Finset.univ.image (oneHot (n := n)), f x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    apply hf
    intro h1
    rcases (hammingWeight_eq_one_iff x).mp h1 with ⟨k, rfl⟩
    exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  rw [hsub, Finset.sum_image (fun i _ j _ hij => oneHot_injective n hij)]

/-- `|β_n⟩` is a unit vector for `n ≥ 1`. -/
theorem norm_betaState {n : ℕ} (hn : 1 ≤ n) : ‖betaState n‖ = 1 := by
  have hden : 0 < 1 - ((2 : ℝ)⁻¹) ^ n := one_sub_inv_two_pow_pos hn
  have hsq : ‖betaState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [sum_of_support_oneHot _ (fun x hx => by
      rw [betaState_apply_of_hammingWeight_ne_one hx]; simp)]
    have hterm : ∀ k : Fin n,
        ‖(betaState n).ofLp (oneHot k)‖ ^ 2 =
          (1 - ((2 : ℝ)⁻¹) ^ n)⁻¹ * ((2 : ℝ)⁻¹) ^ (k.1 + 1) := by
      intro k
      rw [betaState_apply_oneHot, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (le_of_lt hden), Real.sq_sqrt (by positivity)]
    simp_rw [hterm, ← Finset.mul_sum, sum_inv_two_pow]
    exact inv_mul_cancel₀ (ne_of_gt hden)
  nlinarith [norm_nonneg (betaState n)]

/-- Closed-form overlap probability `p_n = (1 - 2^{-n}) ∏_{j=1}^n (1 - 1/(2^j + 1))`
(`main.tex` Definition at line 529 and Proposition `eq:pn` at line 538). -/
noncomputable def overlapProb (n : ℕ) : ℝ :=
  (1 - ((2 : ℝ)⁻¹) ^ n) * ∏ j : Fin n, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1))

private theorem one_sub_inv_two_pow_add_one (m : ℕ) :
    1 - 1 / ((2 : ℝ) ^ (m + 1) + 1) = (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) + 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) + 1 := by positivity
  field_simp [ne_of_gt hpos]
  ring

private theorem prod_alphaAmp_false_nonneg (n : ℕ) :
    0 ≤ ∏ j : Fin n, alphaAmp j false := by
  apply Finset.prod_nonneg
  intro j _
  unfold alphaAmp
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Real.sqrt_nonneg _

/-- Exact formula for `⟨1/2^k | α_n⟩` (`main.tex` line 519). -/
theorem inner_oneHot_alphaState {n : ℕ} (k : Fin n) :
    inner ℂ (ket (oneHot k)) (alphaState n) =
      (((Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) * ∏ j : Fin n, alphaAmp j false) : ℝ) : ℂ) := by
  have hinner : inner ℂ (ket (oneHot k)) (alphaState n) = (alphaState n).ofLp (oneHot k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (oneHot k)]
    · simp [ket_apply]
    · intro x _ hx; simp [ket_apply, hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hinner, alphaState_apply]
  have hreal :
      ∏ j : Fin n, alphaAmp j (oneHot k j) =
        Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) * ∏ j : Fin n, alphaAmp j false := by
    have hratio : alphaAmp k true = Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) * alphaAmp k false := by
      unfold alphaAmp
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      rw [one_sub_inv_two_pow_add_one]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 1) := by positivity
      have h21 : (0 : ℝ) < (2 : ℝ) ^ (k.1 + 1) + 1 := by positivity
      rw [inv_pow]
      field_simp [ne_of_gt h2, ne_of_gt h21]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun j => alphaAmp j false) (Finset.mem_univ k),
      oneHot_self, hratio, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [oneHot_of_ne (Finset.ne_of_mem_erase hj)]
  calc
    ∏ j : Fin n, (alphaAmp j (oneHot k j) : ℂ)
      = ((∏ j : Fin n, alphaAmp j (oneHot k j) : ℝ) : ℂ) := by push_cast; rfl
    _ = (((Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) * ∏ j : Fin n, alphaAmp j false) : ℝ) : ℂ) := by
      rw [hreal]

/-- `overlapProb n = (1 - 2^{-n}) * (∏ j, alphaAmp j false)^2`. -/
theorem overlapProb_eq_prod_sq (n : ℕ) :
    overlapProb n = (1 - ((2 : ℝ)⁻¹) ^ n) * (∏ j : Fin n, alphaAmp j false) ^ 2 := by
  unfold overlapProb
  congr 1
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  unfold alphaAmp
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Real.sq_sqrt]
  rw [one_sub_inv_two_pow_add_one]
  positivity

/-- `overlapProb n` is nonnegative for all `n`. -/
theorem overlapProb_nonneg (n : ℕ) : 0 ≤ overlapProb n := by
  rw [overlapProb_eq_prod_sq]
  have h1 : (0 : ℝ) ≤ 1 - ((2 : ℝ)⁻¹) ^ n := by
    have : ((2 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  positivity

/-- **Proposition `prop:projection`** (`main.tex` lines 513–525):
The orthogonal projection of `|α_n⟩` onto `span{|1/2^k⟩}_{k=1}^n` is `√p_n |β_n⟩`. -/
theorem prop_projection {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin n, (inner ℂ (ket (oneHot k)) (alphaState n)) • ket (oneHot k) =
      ((Real.sqrt (overlapProb n) : ℝ) : ℂ) • betaState n := by
  have hden : 0 < 1 - ((2 : ℝ)⁻¹) ^ n := one_sub_inv_two_pow_pos hn
  have hsqrt :
      Real.sqrt (overlapProb n) =
        Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n) * ∏ j : Fin n, alphaAmp j false := by
    rw [overlapProb_eq_prod_sq, Real.sqrt_mul (le_of_lt hden),
      Real.sqrt_sq (prod_alphaAmp_false_nonneg n)]
  unfold betaState
  rw [smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_oneHot_alphaState k, smul_smul]
  congr 1
  have hcancel :
      Real.sqrt (overlapProb n) * (Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ =
        ∏ j : Fin n, alphaAmp j false := by
    rw [hsqrt, mul_comm (Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n)), mul_assoc,
      mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hden)), mul_one]
  calc
    (((Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) * ∏ j : Fin n, alphaAmp j false) : ℝ) : ℂ)
      = (((∏ j : Fin n, alphaAmp j false) * Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) : ℝ) : ℂ) := by
        rw [mul_comm]
    _ = (((Real.sqrt (overlapProb n) * (Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ *
          Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) : ℝ)) : ℂ) := by rw [hcancel]
    _ = ((Real.sqrt (overlapProb n) : ℝ) : ℂ) *
          (((Real.sqrt (1 - ((2 : ℝ)⁻¹) ^ n))⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (((2 : ℝ)⁻¹) ^ (k.1 + 1)) : ℝ) : ℂ) := by push_cast; rfl

/-- `p_n = ∑_{k=1}^n |⟨1/2^k | α_n⟩|^2`. -/
theorem overlapProb_eq_sum_norm_sq (n : ℕ) :
    overlapProb n = ∑ k : Fin n, ‖inner ℂ (ket (oneHot k)) (alphaState n)‖ ^ 2 := by
  rw [overlapProb_eq_prod_sq, ← sum_inv_two_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_oneHot_alphaState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity)]

/-- `p_1 = 1 / 3`. -/
theorem overlapProb_one : overlapProb 1 = 1 / 3 := by
  unfold overlapProb
  simp only [Fin.prod_univ_one, Fin.val_zero]
  norm_num

/-- `p_n` is strictly increasing for `n ≥ 1`. -/
theorem overlapProb_lt_succ {n : ℕ} (hn : 1 ≤ n) : overlapProb n < overlapProb (n + 1) := by
  unfold overlapProb
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hprod_pos : 0 < ∏ j : Fin n, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1)) := by
    apply Finset.prod_pos
    intro j _
    rw [one_sub_inv_two_pow_add_one]
    positivity
  rw [← mul_assoc, mul_comm (1 - ((2 : ℝ)⁻¹) ^ (n + 1)), mul_assoc]
  rw [mul_comm (1 - ((2 : ℝ)⁻¹) ^ n)]
  apply mul_lt_mul_of_pos_left _ hprod_pos
  rw [one_sub_inv_two_pow_add_one]
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow1 : ((2 : ℝ)⁻¹) ^ n = 1 / (2 : ℝ) ^ n := by rw [inv_pow, one_div]
  have hpow2 : ((2 : ℝ)⁻¹) ^ (n + 1) = 1 / ((2 : ℝ) * (2 : ℝ) ^ n) := by
    rw [inv_pow, one_div, pow_succ, mul_comm]
  rw [hpow1, hpow2, pow_succ, mul_comm ((2 : ℝ) ^ n) 2]
  have hden' : (0 : ℝ) < 2 * (2 : ℝ) ^ n + 1 := by linarith
  have h2mul : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
  have hdiff :
      (1 - 1 / (2 * (2 : ℝ) ^ n)) * (2 * (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n + 1)) -
        (1 - 1 / (2 : ℝ) ^ n) =
      1 / ((2 : ℝ) ^ n * (2 * (2 : ℝ) ^ n + 1)) := by
    field_simp [ne_of_gt h2n_pos, ne_of_gt h2mul, ne_of_gt hden']
    ring
  have hpos_diff : 0 < 1 / ((2 : ℝ) ^ n * (2 * (2 : ℝ) ^ n + 1)) := by positivity
  linarith

/-- Uniform lower bound `p_n ≥ 1 / 3` for every `n ≥ 1`. -/
theorem overlapProb_ge_one_third {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) / 3 ≤ overlapProb n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [overlapProb_one]
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      exact le_of_lt (lt_of_le_of_lt (ih hk) (overlapProb_lt_succ hk))

/-- **Proposition `eq:pn`** (`main.tex` lines 538–570):
For every integer `n ≥ 1`, `p_n = ∑_{k=1}^n |⟨1/2^k | α_n⟩|^2 ≥ 1/6`. -/
theorem prop_overlapProb_ge_one_sixth {n : ℕ} (hn : 1 ≤ n) :
    overlapProb n = ∑ k : Fin n, ‖inner ℂ (ket (oneHot k)) (alphaState n)‖ ^ 2 ∧
      (1 : ℝ) / 6 ≤ overlapProb n :=
  ⟨overlapProb_eq_sum_norm_sq n, by linarith [overlapProb_ge_one_third hn]⟩

/-- Uniform upper bound `p_n ≤ 2 / 3` for every `n ≥ 1`. -/
theorem overlapProb_le_two_thirds {n : ℕ} (hn : 1 ≤ n) : overlapProb n ≤ (2 : ℝ) / 3 := by
  unfold overlapProb
  have h1 : 1 - ((2 : ℝ)⁻¹) ^ n ≤ 1 := by
    have : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n := by positivity
    linarith
  have hprod_le : ∏ j : Fin n, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1)) ≤ 2 / 3 := by
    let j0 : Fin n := ⟨0, hn⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have h0 : 1 - 1 / ((2 : ℝ) ^ (j0.1 + 1) + 1) = 2 / 3 := by
      simp only [j0]; norm_num
    rw [h0]
    have hrest : ∏ j ∈ Finset.univ.erase j0, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1)) ≤ 1 := by
      have hboth :
          0 ≤ ∏ j ∈ Finset.univ.erase j0, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1)) ∧
          ∏ j ∈ Finset.univ.erase j0, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1)) ≤ 1 := by
        refine Finset.prod_induction _ (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ?_ ⟨by norm_num, le_rfl⟩ ?_
        · rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
          exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩
        · intro j _
          refine ⟨by rw [one_sub_inv_two_pow_add_one]; positivity, ?_⟩
          have : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ (j.1 + 1) + 1) := by positivity
          linarith
      exact hboth.2
    nlinarith
  have hprod_nonneg : 0 ≤ ∏ j : Fin n, (1 - 1 / ((2 : ℝ) ^ (j.1 + 1) + 1)) := by
    apply Finset.prod_nonneg
    intro j _; rw [one_sub_inv_two_pow_add_one]; positivity
  nlinarith

/-- Normalized orthogonal complement `|γ_n⟩` (`main.tex` line 531): supported outside Hamming
weight `1`. -/
noncomputable def gammaState (n : ℕ) : Qubits n :=
  (((Real.sqrt (1 - overlapProb n))⁻¹ : ℝ) : ℂ) •
    WithLp.toLp 2 (fun x => if hammingWeight x = 1 then 0 else (alphaState n).ofLp x)

/-- `|γ_n⟩` vanishes on all one-hot basis states. -/
theorem gammaState_apply_oneHot {n : ℕ} (k : Fin n) :
    (gammaState n).ofLp (oneHot k) = 0 := by
  unfold gammaState
  simp [hammingWeight_oneHot]

/-- Entrywise amplitude of `|γ_n⟩` outside Hamming weight `1`. -/
theorem gammaState_apply_of_ne_one {n : ℕ} {x : Fin n → Bool} (hx : hammingWeight x ≠ 1) :
    (gammaState n).ofLp x =
      (((Real.sqrt (1 - overlapProb n))⁻¹ : ℝ) : ℂ) * (alphaState n).ofLp x := by
  unfold gammaState
  simp [hx]

/-- Decomposition `|α_n⟩ = √p_n |β_n⟩ + √(1 - p_n) |γ_n⟩` (`main.tex` Definition at line 529). -/
theorem alphaState_decomp {n : ℕ} (hn : 1 ≤ n) :
    alphaState n =
      ((Real.sqrt (overlapProb n) : ℝ) : ℂ) • betaState n +
      ((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • gammaState n := by
  have hp1 : 0 < 1 - overlapProb n := by linarith [overlapProb_le_two_thirds hn]
  have hsq : Real.sqrt (1 - overlapProb n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp1)
  have hproj := prop_projection hn
  ext x
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hx : hammingWeight x = 1
  · rcases (hammingWeight_eq_one_iff x).mp hx with ⟨k, rfl⟩
    rw [gammaState_apply_oneHot, mul_zero, add_zero]
    have hcoeff := congrArg (fun ψ : Qubits n => ψ.ofLp (oneHot k)) hproj
    rw [PiLp.smul_apply, smul_eq_mul, ofLp_finset_sum] at hcoeff
    rw [← hcoeff, Finset.sum_eq_single k]
    · simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (oneHot k)]
      · simp [ket_apply]
      · intro y _ hy; simp [ket_apply, hy]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j _ hjk
      have hne : oneHot k ≠ oneHot j := fun h => hjk (oneHot_injective n h).symm
      simp [ket_apply, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [betaState_apply_of_hammingWeight_ne_one hx, mul_zero, zero_add,
      gammaState_apply_of_ne_one hx, ← mul_assoc]
    have h1 : ((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) *
        (((Real.sqrt (1 - overlapProb n))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one]
    rw [h1, one_mul]

/-- `|β_n⟩` and `|γ_n⟩` are orthogonal (`⟨β_n | γ_n⟩ = 0`). -/
theorem inner_betaState_gammaState (n : ℕ) :
    inner ℂ (betaState n) (gammaState n) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : hammingWeight x = 1
  · rcases (hammingWeight_eq_one_iff x).mp hx with ⟨k, rfl⟩
    rw [gammaState_apply_oneHot, zero_mul]
  · simp [betaState_apply_of_hammingWeight_ne_one hx]

private theorem norm_add_sq_of_inner_zero {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) (h : inner ℂ u v = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h1 := norm_add_sq (𝕜 := ℂ) u v
  rw [h, RCLike.zero_re, mul_zero, add_zero] at h1
  simpa [sq] using h1

/-- `|γ_n⟩` is a unit vector for `n ≥ 1`. -/
theorem norm_gammaState {n : ℕ} (hn : 1 ≤ n) : ‖gammaState n‖ = 1 := by
  have hp0 : 0 ≤ overlapProb n := overlapProb_nonneg n
  have hp1 : 0 < 1 - overlapProb n := by linarith [overlapProb_le_two_thirds hn]
  have hdecomp := alphaState_decomp hn
  have horth : inner ℂ (((Real.sqrt (overlapProb n) : ℝ) : ℂ) • betaState n)
      (((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • gammaState n) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_betaState_gammaState, mul_zero, mul_zero]
  have hnorm_sq : ‖alphaState n‖ ^ 2 =
      ‖((Real.sqrt (overlapProb n) : ℝ) : ℂ) • betaState n‖ ^ 2 +
      ‖((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • gammaState n‖ ^ 2 := by
    rw [hdecomp]
    exact norm_add_sq_of_inner_zero _ _ horth
  rw [norm_alphaState, one_pow, norm_smul, norm_smul, norm_betaState hn, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, sq_abs, sq_abs, Real.sq_sqrt hp0, Real.sq_sqrt (le_of_lt hp1)] at hnorm_sq
  have hgsq : ‖gammaState n‖ ^ 2 = 1 := by nlinarith
  nlinarith [norm_nonneg (gammaState n)]

/-- Embed an `n`-qubit state `ψ` with flag qubit (at index `Fin.last n`) set to `|b⟩`. -/
noncomputable def withFlag {n : ℕ} (ψ : Qubits n) (b : Bool) : Qubits (n + 1) :=
  WithLp.toLp 2 fun y => if y (Fin.last n) = b then ψ.ofLp (y ∘ Fin.castSucc) else 0

/-- Entrywise amplitude of `withFlag ψ b`. -/
theorem withFlag_apply {n : ℕ} (ψ : Qubits n) (b : Bool) (y : Fin (n + 1) → Bool) :
    (withFlag ψ b).ofLp y = if y (Fin.last n) = b then ψ.ofLp (y ∘ Fin.castSucc) else 0 := by
  rfl

/-- `withFlag` preserves norm. -/
theorem norm_withFlag {n : ℕ} (ψ : Qubits n) (b : Bool) : ‖withFlag ψ b‖ = ‖ψ‖ := by
  have hsq : ‖withFlag ψ b‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun y => (y (Fin.last n), y ∘ Fin.castSucc)
        invFun := fun p => Fin.snoc (α := fun _ => Bool) p.2 p.1
        left_inv := fun y => by
          ext i; cases i using Fin.lastCases <;> simp [Fin.snoc]
        right_inv := fun p => by
          ext
          · simp [Fin.snoc]
          · simp [Fin.snoc] }
    rw [Fintype.sum_equiv e _
      (fun p : Bool × (Fin n → Bool) =>
        ‖(withFlag ψ b).ofLp (e.symm p)‖ ^ 2)
      (fun y => by rw [e.symm_apply_apply])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hsnoc : ∀ (f : Bool) (x : Fin n → Bool),
        (withFlag ψ b).ofLp (e.symm (f, x)) = if f = b then ψ.ofLp x else 0 := by
      intro f x
      rw [withFlag_apply]
      have hlast : e.symm (f, x) (Fin.last n) = f := by simp [e, Fin.snoc]
      have hcast : e.symm (f, x) ∘ Fin.castSucc = x := by ext i; simp [e, Fin.snoc]
      rw [hlast, hcast]
    simp_rw [hsnoc]
    cases b <;> simp
  nlinarith [norm_nonneg (withFlag ψ b), norm_nonneg ψ]

/-- The flagged `(n+1)`-qubit state `|ψ_n⟩ = √p_n |β_n⟩|1⟩ + √(1-p_n) |γ_n⟩|0⟩`
(`main.tex` Definition at line 575). -/
noncomputable def psiState (n : ℕ) : Qubits (n + 1) :=
  ((Real.sqrt (overlapProb n) : ℝ) : ℂ) • withFlag (betaState n) true +
  ((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • withFlag (gammaState n) false

/-- Equivalent EXACT-one characterization of `|ψ_n⟩`:
`⟨x, f | ψ_n⟩ = ⟨x | α_n⟩` if `f = (hammingWeight x == 1)` and `0` otherwise. -/
theorem psiState_apply {n : ℕ} (hn : 1 ≤ n) (y : Fin (n + 1) → Bool) :
    (psiState n).ofLp y =
      if y (Fin.last n) = decide (hammingWeight (y ∘ Fin.castSucc) = 1) then
        (alphaState n).ofLp (y ∘ Fin.castSucc)
      else 0 := by
  have hdecomp := congrArg (fun ψ : Qubits n => ψ.ofLp (y ∘ Fin.castSucc)) (alphaState_decomp hn)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hdecomp
  unfold psiState
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, withFlag_apply]
  by_cases hw : hammingWeight (y ∘ Fin.castSucc) = 1
  · rcases (hammingWeight_eq_one_iff (y ∘ Fin.castSucc)).mp hw with ⟨k, hk⟩
    have hgam : (gammaState n).ofLp (y ∘ Fin.castSucc) = 0 := by
      rw [hk]; exact gammaState_apply_oneHot k
    rw [hgam, mul_zero, add_zero] at hdecomp
    cases hf : y (Fin.last n)
    · simp [hw, hgam]
    · simp [hw, hdecomp]
  · have hbet : (betaState n).ofLp (y ∘ Fin.castSucc) = 0 :=
      betaState_apply_of_hammingWeight_ne_one hw
    rw [hbet, mul_zero, zero_add] at hdecomp
    cases hf : y (Fin.last n)
    · simp [hw, hdecomp]
    · simp [hw, hbet]

/-- `|ψ_n⟩` is a unit vector for `n ≥ 1`. -/
theorem norm_psiState {n : ℕ} (hn : 1 ≤ n) : ‖psiState n‖ = 1 := by
  have hp0 : 0 ≤ overlapProb n := overlapProb_nonneg n
  have hp1 : 0 < 1 - overlapProb n := by linarith [overlapProb_le_two_thirds hn]
  have horth : inner ℂ (withFlag (betaState n) true) (withFlag (gammaState n) false) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero
    intro y _
    cases hf : y (Fin.last n) <;> simp [withFlag_apply, hf]
  have hsmul_orth : inner ℂ
      (((Real.sqrt (overlapProb n) : ℝ) : ℂ) • withFlag (betaState n) true)
      (((Real.sqrt (1 - overlapProb n) : ℝ) : ℂ) • withFlag (gammaState n) false) = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hsq : ‖psiState n‖ ^ 2 = 1 := by
    unfold psiState
    rw [norm_add_sq_of_inner_zero _ _ hsmul_orth, norm_smul, norm_smul, norm_withFlag,
      norm_withFlag, norm_betaState hn, norm_gammaState hn, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt hp0, Real.sq_sqrt (le_of_lt hp1)]
    ring
  nlinarith [norm_nonneg (psiState n)]

end Papers.arxiv_2603_16527
