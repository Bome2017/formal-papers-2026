module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Fauber, Alireza Moradzadeh, "Structure
   of the Circular-Dyadic Convolution Error", arXiv:2607.15293 (v1),
   https://arxiv.org/abs/2607.15293v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement

/-!
# Preliminaries: Circular and Dyadic Convolutions, Transforms, and Error Operators

This module formalizes Section 3 (Preliminaries) and the Section 4 operator setup of
Fauber and Moradzadeh, *Structure of the Circular-Dyadic Convolution Error*
(`arXiv:2607.15293v1`), for real signals of length $N = 2^m$ on `Fin (2 ^ m) → ℝ`.

## Main declarations

- **Bitwise XOR and modular index arithmetic on `Fin (2 ^ m)`**:
  `finXor`, `finXorEquiv`, `val_sub_fin_twoPow`, `val_sub_fin_twoPow_nat`.
- **Circular convolution and DFT convolution theorem**:
  `circConv`, `dftVec`, `idftVec`, `dftVec_circConv`, `circConv_eq_idftVec_dftVec_mul`.
- **Normalized Walsh–Hadamard matrix and dyadic convolution theorem**:
  `bitInner`, `hadamardMatrix`, `hadamardMatrix_transpose`, `hadamardMatrix_mul_self`,
  `dyadicConv`, `dyadicConv_eq_sqrt_mul_hadamard`.
- **Non-isomorphism of $\mathbb{Z}_{2^m}$ and $(\mathbb{Z}_2)^m$ for $m \ge 2$**:
  `isEmpty_addEquiv_zmod_twoPow_boolVec`.
- **Error signal, structured matrices, filter difference, and mismatch permutation**:
  `errorSignal`, `circMatrix`, `dyadicMatrix`, `errorMatrix`, `errorSignal_eq_mulVec`,
  `filterDiff`, `errorSignal_eq_dotProduct`, `rho`.

## Source correspondence

- Equation `(1)`: `circConv`, `circConv_apply`.
- Section 3.1 (Discrete Fourier Transform): `dftVec`, `idftVec`, `dftVec_circConv`,
  `circConv_eq_idftVec_dftVec_mul`.
- Equation `(2)` and Section 3.2: `bitInner`, `hadamardMatrix`,
  `hadamardMatrix_transpose`, `hadamardMatrix_mul_self`.
- Equations `(3)`–`(4)` and Section 3.3:
  `dyadicConv`, `dyadicConv_eq_sqrt_mul_hadamard`.
- Section 3.4 (Difference in Algebraic Structures): `isEmpty_addEquiv_zmod_twoPow_boolVec`.
- Section 4 preamble, Equation `(6)`, and Definition 3: `errorSignal`, `circMatrix`, `dyadicMatrix`,
  `errorMatrix`, `errorSignal_eq_mulVec`, `filterDiff`, `errorSignal_eq_dotProduct`, `rho`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2607_15293

/-! ### Bitwise XOR and modular index arithmetic on `Fin (2 ^ m)` -/

section IndexArithmetic

variable {m : ℕ}

/-- Bitwise XOR on `Fin (2 ^ m)` indices, lifting `Nat.xor`. -/
def finXor (n k : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨n.val ^^^ k.val, Nat.xor_lt_two_pow n.isLt k.isLt⟩

/-- Definitional unfolding of `finXor`. -/
theorem finXor_def (n k : Fin (2 ^ m)) :
    finXor n k = ⟨n.val ^^^ k.val, Nat.xor_lt_two_pow n.isLt k.isLt⟩ := rfl

/-- Underlying natural number of `finXor n k`. -/
@[simp, grind =]
theorem val_finXor (n k : Fin (2 ^ m)) : (finXor n k).val = n.val ^^^ k.val := rfl

/-- Commutativity of `finXor`. -/
theorem finXor_comm (n k : Fin (2 ^ m)) : finXor n k = finXor k n :=
  Fin.ext (Nat.xor_comm n.val k.val)

/-- Associativity of `finXor`. -/
theorem finXor_assoc (a b c : Fin (2 ^ m)) : finXor (finXor a b) c = finXor a (finXor b c) :=
  Fin.ext (Nat.xor_assoc a.val b.val c.val)

/-- Self-cancellation of `finXor`. -/
@[simp, grind =]
theorem finXor_self (n : Fin (2 ^ m)) : finXor n n = 0 :=
  Fin.ext (Nat.xor_self n.val)

/-- Right identity of `finXor`. -/
@[simp, grind =]
theorem finXor_zero (n : Fin (2 ^ m)) : finXor n 0 = n :=
  Fin.ext (Nat.xor_zero n.val)

/-- Left identity of `finXor`. -/
@[simp, grind =]
theorem zero_finXor (n : Fin (2 ^ m)) : finXor 0 n = n :=
  Fin.ext (Nat.zero_xor n.val)

/-- Left cancellation of `finXor`. -/
@[simp]
theorem finXor_cancel_left (n k : Fin (2 ^ m)) : finXor n (finXor n k) = k := by
  rw [← finXor_assoc, finXor_self, zero_finXor]

/-- Right cancellation of `finXor`. -/
@[simp]
theorem finXor_cancel_right (n k : Fin (2 ^ m)) : finXor (finXor n k) k = n := by
  rw [finXor_assoc, finXor_self, finXor_zero]

/-- Bijection `k ↦ n ⊕ k` on `Fin (2 ^ m)` as an involutive permutation. -/
def finXorEquiv (n : Fin (2 ^ m)) : Equiv.Perm (Fin (2 ^ m)) where
  toFun := finXor n
  invFun := finXor n
  left_inv := finXor_cancel_left n
  right_inv := finXor_cancel_left n

/-- Evaluation of `finXorEquiv`. -/
@[simp, grind =]
theorem finXorEquiv_apply (n k : Fin (2 ^ m)) : finXorEquiv n k = finXor n k := rfl

/-- Inverse of `finXorEquiv` equals itself. -/
@[simp, grind =]
theorem finXorEquiv_symm (n : Fin (2 ^ m)) : (finXorEquiv n).symm = finXorEquiv n := rfl

/-- Exact natural-number residue formula for `Fin (2 ^ m)` subtraction. -/
theorem val_sub_fin_twoPow_nat (n k : Fin (2 ^ m)) :
    (n - k : Fin (2 ^ m)).val = (n.val + (2 ^ m - k.val)) % 2 ^ m := by
  rw [Fin.sub_def, Nat.add_comm]

/-- Exact integer modulo formula `((n - k : ℤ) % 2^m)` for `Fin (2 ^ m)` subtraction. -/
theorem val_sub_fin_twoPow (n k : Fin (2 ^ m)) :
    ((n - k : Fin (2 ^ m)).val : ℤ) = ((n.val : ℤ) - (k.val : ℤ)) % (2 ^ m : ℤ) := by
  have hk : k.val ≤ 2 ^ m := k.isLt.le
  rw [val_sub_fin_twoPow_nat, Int.natCast_emod]
  push_cast [hk]
  have heq : (n.val : ℤ) + ((2 ^ m : ℤ) - (k.val : ℤ)) =
      ((n.val : ℤ) - (k.val : ℤ)) + (2 ^ m : ℤ) * 1 := by ring
  rw [heq, Int.add_mul_emod_self_left]

end IndexArithmetic

/-! ### Circular Convolution and Discrete Fourier Transform -/

section CircularAndDFT

variable {m : ℕ}

/-- The $N$-point circular convolution $y_{\mathrm{C}}[n] = \sum_{k=0}^{N-1} u[k]\,v[(n-k)\bmod N]$
for $N = 2^m$. -/
def circConv (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) : ℝ :=
  ∑ k : Fin (2 ^ m), u k * v (n - k)

/-- Definitional unfolding of `circConv`. -/
theorem circConv_def (u v : Fin (2 ^ m) → ℝ) :
    circConv u v = fun n ↦ ∑ k : Fin (2 ^ m), u k * v (n - k) := rfl

/-- Pointwise evaluation of `circConv`. -/
@[simp, grind =]
theorem circConv_apply (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) :
    circConv u v n = ∑ k : Fin (2 ^ m), u k * v (n - k) := rfl

/-- Commutativity of circular convolution: `circConv u v = circConv v u`. -/
theorem circConv_comm (u v : Fin (2 ^ m) → ℝ) : circConv u v = circConv v u := by
  ext n
  simp only [circConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft n) _ _ fun k ↦ ?_
  simp [mul_comm]

/-- Left additivity of `circConv`. -/
theorem circConv_add_left (u₁ u₂ v : Fin (2 ^ m) → ℝ) :
    circConv (u₁ + u₂) v = circConv u₁ v + circConv u₂ v := by
  ext n
  simp [circConv_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `circConv`. -/
theorem circConv_add_right (u v₁ v₂ : Fin (2 ^ m) → ℝ) :
    circConv u (v₁ + v₂) = circConv u v₁ + circConv u v₂ := by
  ext n
  simp [circConv_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar compatibility of `circConv`. -/
theorem circConv_smul_left (c : ℝ) (u v : Fin (2 ^ m) → ℝ) :
    circConv (c • u) v = c • circConv u v := by
  ext n
  simp [circConv_apply, mul_assoc, Finset.mul_sum]

/-- Right scalar compatibility of `circConv`. -/
theorem circConv_smul_right (c : ℝ) (u v : Fin (2 ^ m) → ℝ) :
    circConv u (c • v) = c • circConv u v := by
  ext n
  simp [circConv_apply, mul_left_comm, Finset.mul_sum]

/-- Complex $N$-point discrete Fourier transform $(\mathcal{F}\{x\})[\xi] =
\sum_{j=0}^{N-1} x[j]\,e^{-2\pi \mathrm{i}\xi j / N}$ on `Fin (2 ^ m) → ℝ`, defined via
`ZMod.dft`. -/
noncomputable def dftVec (x : Fin (2 ^ m) → ℝ) (ξ : Fin (2 ^ m)) : ℂ :=
  ZMod.dft (fun j : ZMod (2 ^ m) ↦ (x ((ZMod.finEquiv (2 ^ m)).symm j) : ℂ))
    (ZMod.finEquiv (2 ^ m) ξ)

/-- Inverse $N$-point discrete Fourier transform $\mathcal{F}^{-1}$ on `Fin (2 ^ m) → ℂ`,
defined via `ZMod.dft.symm`. -/
noncomputable def idftVec (y : Fin (2 ^ m) → ℂ) (n : Fin (2 ^ m)) : ℂ :=
  ZMod.dft.symm (fun ξ : ZMod (2 ^ m) ↦ y ((ZMod.finEquiv (2 ^ m)).symm ξ))
    (ZMod.finEquiv (2 ^ m) n)

/-- Explicit exponential-sum formula for `dftVec`. -/
theorem dftVec_apply (x : Fin (2 ^ m) → ℝ) (ξ : Fin (2 ^ m)) :
    dftVec x ξ = ∑ j : Fin (2 ^ m),
      (x j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (ξ.val : ℂ) /
        ((2 ^ m : ℕ) : ℂ)) := by
  let e := ZMod.finEquiv (2 ^ m)
  rw [dftVec, ZMod.dft_apply]
  refine (Fintype.sum_equiv e.toEquiv
    (fun j : Fin (2 ^ m) ↦
      (x j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (ξ.val : ℂ) /
        ((2 ^ m : ℕ) : ℂ)))
    (fun j : ZMod (2 ^ m) ↦
      ZMod.stdAddChar (-(j * e ξ)) * (x (e.symm j) : ℂ))
    fun j ↦ ?_).symm
  change _ = ZMod.stdAddChar (-(e j * e ξ)) * (x (e.symm (e j)) : ℂ)
  rw [RingEquiv.symm_apply_apply]
  simp only [mul_comm (x j : ℂ)]
  congr 1
  symm
  have hval : ∀ (N : ℕ) [NeZero N] (x : Fin N), ZMod.finEquiv N x = (x.val : ZMod N) := by
    rintro (_ | k) _ x
    · exact absurd rfl (NeZero.ne 0)
    · apply ZMod.val_injective (k + 1)
      simp only [ZMod.finEquiv, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
      rfl
  have he : e j * e ξ = ((j.val * ξ.val : ℕ) : ZMod (2 ^ m)) := by
    rw [hval (2 ^ m) j, hval (2 ^ m) ξ, Nat.cast_mul]
  have hneg : -(e j * e ξ) = ((-(j.val * ξ.val : ℤ) : ℤ) : ZMod (2 ^ m)) := by
    rw [he]
    push_cast
    rfl
  rw [hneg, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- DFT convolution theorem: $\mathcal{F}\{y_{\mathrm{C}}\}[\xi] = \mathcal{F}\{u\}[\xi] \cdot
\mathcal{F}\{v\}[\xi]$. -/
theorem dftVec_circConv (u v : Fin (2 ^ m) → ℝ) (ξ : Fin (2 ^ m)) :
    dftVec (circConv u v) ξ = dftVec u ξ * dftVec v ξ := by
  let e := ZMod.finEquiv (2 ^ m)
  rw [dftVec, dftVec, dftVec, ZMod.dft_apply, ZMod.dft_apply, ZMod.dft_apply]
  simp only [smul_eq_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsub : ∀ (k : Fin (2 ^ m)) (j : ZMod (2 ^ m)),
      e.symm (j + e k) - k = e.symm j := by
    intro k j
    apply e.injective
    simp [map_add]
  have hrhs : ∑ a : ZMod (2 ^ m), ∑ b : ZMod (2 ^ m),
      ZMod.stdAddChar (-(a * e ξ)) * (u (e.symm a) : ℂ) *
        (ZMod.stdAddChar (-(b * e ξ)) * (v (e.symm b) : ℂ)) =
      ∑ k : Fin (2 ^ m), ∑ b : ZMod (2 ^ m),
        ZMod.stdAddChar (-(e k * e ξ)) * (u k : ℂ) *
          (ZMod.stdAddChar (-(b * e ξ)) * (v (e.symm b) : ℂ)) := by
    refine Fintype.sum_equiv e.toEquiv.symm
      (fun a : ZMod (2 ^ m) ↦ ∑ b : ZMod (2 ^ m),
        ZMod.stdAddChar (-(a * e ξ)) * (u (e.symm a) : ℂ) *
          (ZMod.stdAddChar (-(b * e ξ)) * (v (e.symm b) : ℂ)))
      (fun k : Fin (2 ^ m) ↦ ∑ b : ZMod (2 ^ m),
        ZMod.stdAddChar (-(e k * e ξ)) * (u k : ℂ) *
          (ZMod.stdAddChar (-(b * e ξ)) * (v (e.symm b) : ℂ)))
      fun a ↦ ?_
    simp
  rw [hrhs]
  have hinner : ∀ k : Fin (2 ^ m), ∑ j : ZMod (2 ^ m),
      ZMod.stdAddChar (-(j * e ξ)) * ((u k * v (e.symm j - k) : ℝ) : ℂ) =
      ∑ j : ZMod (2 ^ m),
        ZMod.stdAddChar (-(e k * e ξ)) * (u k : ℂ) *
          (ZMod.stdAddChar (-(j * e ξ)) * (v (e.symm j) : ℂ)) := by
    intro k
    refine (Equiv.sum_comp (Equiv.addRight (e k))
      (fun j ↦ ZMod.stdAddChar (-(j * e ξ)) * ((u k * v (e.symm j - k) : ℝ) : ℂ))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.coe_addRight, hsub k j, Complex.ofReal_mul]
    have hchar : ZMod.stdAddChar (-((j + e k) * e ξ)) =
        ZMod.stdAddChar (-(e k * e ξ)) * ZMod.stdAddChar (-(j * e ξ)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hchar]
    ring
  simp_rw [← hinner, circConv_apply, Complex.ofReal_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Inverse-DFT reconstruction of circular convolution:
$y_{\mathrm{C}} = \mathcal{F}^{-1}\{\mathcal{F}\{u\} \odot \mathcal{F}\{v\}\}$. -/
theorem circConv_eq_idftVec_dftVec_mul (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) :
    (circConv u v n : ℂ) = idftVec (fun ξ ↦ dftVec u ξ * dftVec v ξ) n := by
  let e := ZMod.finEquiv (2 ^ m)
  have hfun : (fun ξ : ZMod (2 ^ m) ↦ dftVec u (e.symm ξ) * dftVec v (e.symm ξ)) =
      ZMod.dft (fun j : ZMod (2 ^ m) ↦ (circConv u v (e.symm j) : ℂ)) := by
    ext ξ
    rw [← dftVec_circConv u v (e.symm ξ), dftVec]
    simp [e]
  rw [idftVec, hfun, LinearEquiv.symm_apply_apply]
  simp [e]

end CircularAndDFT

/-! ### Walsh–Hadamard Matrix and Dyadic Convolution -/

section HadamardAndDyadic

/-- Bitwise inner product $\sum_{r=0}^{m-1} k_r n_r$ of the lowest $m$ bits of `k` and `n`. -/
def bitInner (k n m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range m, (k.testBit r).toNat * (n.testBit r).toNat

/-- Definitional unfolding of `bitInner`. -/
theorem bitInner_def (k n m : ℕ) :
    bitInner k n m = ∑ r ∈ Finset.range m, (k.testBit r).toNat * (n.testBit r).toNat := rfl

@[simp]
theorem bitInner_zero (k n : ℕ) : bitInner k n 0 = 0 := by
  simp [bitInner_def]

theorem bitInner_succ (k n m : ℕ) :
    bitInner k n (m + 1) = bitInner k n m + (k.testBit m).toNat * (n.testBit m).toNat := by
  simp [bitInner_def, Finset.sum_range_succ]

theorem bitInner_comm (k n m : ℕ) : bitInner k n m = bitInner n k m := by
  simp only [bitInner_def]
  exact Finset.sum_congr rfl fun r _ ↦ Nat.mul_comm _ _

private lemma neg_one_pow_bit_mul (a b : Bool) :
    (-1 : ℝ) ^ (a.toNat * b.toNat) = if a && b then -1 else 1 := by
  cases a <;> cases b <;> norm_num

private lemma neg_one_pow_bitInner_xor (k l n m : ℕ) :
    (-1 : ℝ) ^ bitInner k n m * (-1 : ℝ) ^ bitInner l n m =
      (-1 : ℝ) ^ bitInner (k ^^^ l) n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [bitInner_succ, bitInner_succ, bitInner_succ, pow_add, pow_add, pow_add]
    have hmul : ((-1 : ℝ) ^ bitInner k n m * (-1) ^ ((k.testBit m).toNat * (n.testBit m).toNat)) *
        ((-1 : ℝ) ^ bitInner l n m * (-1) ^ ((l.testBit m).toNat * (n.testBit m).toNat)) =
        ((-1 : ℝ) ^ bitInner k n m * (-1) ^ bitInner l n m) *
        ((-1 : ℝ) ^ ((k.testBit m).toNat * (n.testBit m).toNat) *
         (-1 : ℝ) ^ ((l.testBit m).toNat * (n.testBit m).toNat)) := by ring
    rw [hmul, ih]
    congr 1
    simp only [Nat.testBit_xor, neg_one_pow_bit_mul]
    cases k.testBit m <;> cases l.testBit m <;> cases n.testBit m <;> norm_num

private lemma sum_neg_one_pow_bitInner (c m : ℕ) (hc : c < 2 ^ m) :
    ∑ n : Fin (2 ^ m), (-1 : ℝ) ^ bitInner c n.val m = if c = 0 then (2 : ℝ) ^ m else 0 := by
  induction m generalizing c with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp
  | succ m ih =>
    have hsplit : ∑ n : Fin (2 ^ (m + 1)), (-1 : ℝ) ^ bitInner c n.val (m + 1) =
        ∑ n : Fin (2 ^ m), ((-1 : ℝ) ^ bitInner c n.val (m + 1) +
          (-1 : ℝ) ^ bitInner c (n.val + 2 ^ m) (m + 1)) := by
      have heq : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have h1 : ∑ n : Fin (2 ^ (m + 1)), (-1 : ℝ) ^ bitInner c n.val (m + 1) =
          ∑ n : Fin (2 ^ m + 2 ^ m), (-1 : ℝ) ^ bitInner c n.val (m + 1) :=
        Fin.sum_congr' (fun i ↦ (-1 : ℝ) ^ bitInner c i (m + 1)) heq
      rw [h1, Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [Fin.castAdd, Fin.natAdd, add_comm]
    rw [hsplit]
    have hlow : ∀ n : Fin (2 ^ m), bitInner c (n.val + 2 ^ m) m = bitInner c n.val m := by
      intro n
      simp only [bitInner_def]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m := Finset.mem_range.mp hr
      have hbit : (n.val + 2 ^ m).testBit r = n.val.testBit r := by
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hrlt]
      rw [hbit]
    have hhi0 : ∀ n : Fin (2 ^ m), n.val.testBit m = false := by
      intro n
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt n.isLt]
      decide
    have hhi1 : ∀ n : Fin (2 ^ m), (n.val + 2 ^ m).testBit m = true := by
      intro n
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hhi0 n]
      rfl
    have hterm : ∀ n : Fin (2 ^ m),
        (-1 : ℝ) ^ bitInner c n.val (m + 1) + (-1 : ℝ) ^ bitInner c (n.val + 2 ^ m) (m + 1) =
        (-1 : ℝ) ^ bitInner c n.val m * (1 + (-1 : ℝ) ^ (c.testBit m).toNat) := by
      intro n
      rw [bitInner_succ, bitInner_succ, hlow n, hhi0 n, hhi1 n]
      simp only [Bool.toNat_false, mul_zero, mul_one, Bool.toNat_true]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    have hmod_lt : c % 2 ^ m < 2 ^ m := Nat.mod_lt c (by positivity)
    have hmod_inner : ∀ n : Fin (2 ^ m), bitInner c n.val m = bitInner (c % 2 ^ m) n.val m := by
      intro n
      simp only [bitInner_def]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < m := Finset.mem_range.mp hr
      rw [Nat.testBit_mod_two_pow]
      simp [hrlt]
    simp_rw [hmod_inner]
    rw [ih (c % 2 ^ m) hmod_lt]
    have hdiv_lt : c / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by omega)
    by_cases hbit : c.testBit m = true
    · simp only [hbit, Bool.toNat_true, pow_one]
      have hc_ne : c ≠ 0 := by
        intro h0
        subst h0
        simp at hbit
      simp [hc_ne]
    · simp only [Bool.not_eq_true] at hbit
      simp only [hbit, Bool.toNat_false, pow_zero]
      have hdiv0 : c / 2 ^ m = 0 := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit
        have hq := hdiv_lt
        revert hbit
        generalize c / 2 ^ m = q at hq ⊢
        interval_cases q <;> simp
      have hc_eq : c = c % 2 ^ m := by
        have hdm := Nat.div_add_mod c (2 ^ m)
        rw [hdiv0, mul_zero, zero_add] at hdm
        exact hdm.symm
      by_cases hc0 : c = 0
      · subst hc0
        simp [pow_succ]
        ring
      · have hmod_ne : c % 2 ^ m ≠ 0 := by omega
        simp [hc0, hmod_ne]

/-- The $N \times N$ normalized Walsh–Hadamard matrix
$(\mathcal{H}_m)_{k, n} = 2^{-m/2} (-1)^{\sum_{r=0}^{m-1} k_r n_r}$ for $N = 2^m$. -/
noncomputable def hadamardMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun k n ↦ (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner k.val n.val m

/-- Definitional unfolding of `hadamardMatrix`. -/
theorem hadamardMatrix_def (m : ℕ) :
    hadamardMatrix m = Matrix.of fun k n ↦
      (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner k.val n.val m := rfl

/-- Entrywise evaluation of `hadamardMatrix`. -/
@[simp, grind =]
theorem hadamardMatrix_apply (m : ℕ) (k n : Fin (2 ^ m)) :
    hadamardMatrix m k n = (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner k.val n.val m := rfl

/-- Symmetry of the Walsh–Hadamard matrix: $\mathcal{H}_m^\top = \mathcal{H}_m$. -/
@[simp]
theorem hadamardMatrix_transpose (m : ℕ) : (hadamardMatrix m)ᵀ = hadamardMatrix m := by
  ext k n
  simp [hadamardMatrix_apply, bitInner_comm]

/-- Involution property of the normalized Walsh–Hadamard matrix: $\mathcal{H}_m^2 = I_{2^m}$. -/
@[simp]
theorem hadamardMatrix_mul_self (m : ℕ) : hadamardMatrix m * hadamardMatrix m = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ n : Fin (2 ^ m),
      hadamardMatrix m k n * hadamardMatrix m n l =
        ((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInner (k.val ^^^ l.val) n.val m := by
    intro n
    simp only [hadamardMatrix_apply, bitInner_comm n.val l.val]
    have hpow : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2) = ((2 : ℝ) ^ m)⁻¹ := by
      rw [← Real.rpow_add two_pos]
      have hexp : -(m : ℝ) / 2 + -(m : ℝ) / 2 = -(m : ℝ) := by ring
      rw [hexp, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    calc
      ((2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner k.val n.val m) *
          ((2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner l.val n.val m)
        = ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2)) *
            ((-1 : ℝ) ^ bitInner k.val n.val m * (-1 : ℝ) ^ bitInner l.val n.val m) := by ring
      _ = ((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInner (k.val ^^^ l.val) n.val m := by
          rw [hpow, neg_one_pow_bitInner_xor]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_neg_one_pow_bitInner (k.val ^^^ l.val) m (Nat.xor_lt_two_pow k.isLt l.isLt)]
  have hxor_eq : k.val ^^^ l.val = 0 ↔ k = l := by
    constructor
    · intro h
      ext
      have h1 : (k.val ^^^ l.val) ^^^ l.val = 0 ^^^ l.val := congrArg (· ^^^ l.val) h
      simpa [Nat.xor_assoc] using h1
    · rintro rfl
      exact Nat.xor_self k.val
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ (by positivity)
  · exact False.elim (h2 (hxor_eq.mp h1))
  · exact False.elim (h1 (hxor_eq.mpr h2))
  · simp

/-- The $N$-point dyadic (XOR) convolution
$y_{\mathrm{D}}[n] = \sum_{k=0}^{N-1} u[k]\,v[n \oplus k]$ for $N = 2^m$. -/
def dyadicConv {m : ℕ} (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) : ℝ :=
  ∑ k : Fin (2 ^ m), u k * v (finXor n k)

/-- Definitional unfolding of `dyadicConv`. -/
theorem dyadicConv_def {m : ℕ} (u v : Fin (2 ^ m) → ℝ) :
    dyadicConv u v = fun n ↦ ∑ k : Fin (2 ^ m), u k * v (finXor n k) := rfl

/-- Pointwise evaluation of `dyadicConv`. -/
@[simp, grind =]
theorem dyadicConv_apply {m : ℕ} (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) :
    dyadicConv u v n = ∑ k : Fin (2 ^ m), u k * v (finXor n k) := rfl

/-- Commutativity of dyadic convolution: `dyadicConv u v = dyadicConv v u`. -/
theorem dyadicConv_comm {m : ℕ} (u v : Fin (2 ^ m) → ℝ) : dyadicConv u v = dyadicConv v u := by
  ext n
  simp only [dyadicConv_apply]
  refine Fintype.sum_equiv (finXorEquiv n) _ _ fun k ↦ ?_
  simp [mul_comm]

/-- Left additivity of `dyadicConv`. -/
theorem dyadicConv_add_left {m : ℕ} (u₁ u₂ v : Fin (2 ^ m) → ℝ) :
    dyadicConv (u₁ + u₂) v = dyadicConv u₁ v + dyadicConv u₂ v := by
  ext n
  simp [dyadicConv_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `dyadicConv`. -/
theorem dyadicConv_add_right {m : ℕ} (u v₁ v₂ : Fin (2 ^ m) → ℝ) :
    dyadicConv u (v₁ + v₂) = dyadicConv u v₁ + dyadicConv u v₂ := by
  ext n
  simp [dyadicConv_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar compatibility of `dyadicConv`. -/
theorem dyadicConv_smul_left {m : ℕ} (c : ℝ) (u v : Fin (2 ^ m) → ℝ) :
    dyadicConv (c • u) v = c • dyadicConv u v := by
  ext n
  simp [dyadicConv_apply, mul_assoc, Finset.mul_sum]

/-- Right scalar compatibility of `dyadicConv`. -/
theorem dyadicConv_smul_right {m : ℕ} (c : ℝ) (u v : Fin (2 ^ m) → ℝ) :
    dyadicConv u (c • v) = c • dyadicConv u v := by
  ext n
  simp [dyadicConv_apply, mul_left_comm, Finset.mul_sum]

/-- Hadamard convolution theorem:
$y_{\mathrm{D}} = \sqrt{N}\,\mathcal{H}_m^{-1}\{\mathcal{H}_m\{u\} \odot \mathcal{H}_m\{v\}\}$,
using $\mathcal{H}_m^{-1} = \mathcal{H}_m$. -/
theorem dyadicConv_eq_sqrt_mul_hadamard (m : ℕ) (u v : Fin (2 ^ m) → ℝ) :
    dyadicConv u v = Real.sqrt ((2 : ℝ) ^ m) •
      (hadamardMatrix m).mulVec
        (fun s ↦ (hadamardMatrix m).mulVec u s * (hadamardMatrix m).mulVec v s) := by
  ext n
  simp only [dyadicConv_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    hadamardMatrix_apply]
  have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ m) := Real.sqrt_pos.mpr (by positivity)
  have hscale : Real.sqrt ((2 : ℝ) ^ m) * ((2 : ℝ) ^ (-(m : ℝ) / 2) *
      ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2))) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    have hexp : (m : ℝ) * (1 / 2) + (-(m : ℝ) / 2 + (-(m : ℝ) / 2 + -(m : ℝ) / 2)) =
        -(m : ℝ) := by ring
    rw [hexp, Real.rpow_neg two_pos.le, Real.rpow_natCast]
  have hcoeff : (2 : ℝ) ^ (-(m : ℝ) / 2) *
      ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2)) =
      (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
    have h1 : Real.sqrt ((2 : ℝ) ^ m) * ((2 : ℝ) ^ (-(m : ℝ) / 2) *
        ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2))) =
        Real.sqrt ((2 : ℝ) ^ m) * ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * ((2 : ℝ) ^ m)⁻¹) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact mul_left_cancel₀ hpos.ne' h1
  have hsum : ∑ s : Fin (2 ^ m),
      (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner n.val s.val m *
        ((∑ k : Fin (2 ^ m), (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner s.val k.val m * u k) *
         (∑ l : Fin (2 ^ m), (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner s.val l.val m * v l)) =
      ∑ k : Fin (2 ^ m), ∑ l : Fin (2 ^ m), u k * v l *
        (Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
        (((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin (2 ^ m),
          (-1 : ℝ) ^ bitInner ((k.val ^^^ l.val) ^^^ n.val) s.val m) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsign : (-1 : ℝ) ^ bitInner n.val s.val m *
        ((-1 : ℝ) ^ bitInner s.val k.val m * (-1 : ℝ) ^ bitInner s.val l.val m) =
        (-1 : ℝ) ^ bitInner ((k.val ^^^ l.val) ^^^ n.val) s.val m := by
      rw [bitInner_comm s.val k.val, bitInner_comm s.val l.val,
        ← neg_one_pow_bitInner_xor, ← neg_one_pow_bitInner_xor]
      ring
    calc
      (2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner n.val s.val m *
          ((2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner s.val k.val m * u k *
            ((2 : ℝ) ^ (-(m : ℝ) / 2) * (-1 : ℝ) ^ bitInner s.val l.val m * v l))
        = u k * v l * ((2 : ℝ) ^ (-(m : ℝ) / 2) *
            ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2))) *
            ((-1 : ℝ) ^ bitInner n.val s.val m *
              ((-1 : ℝ) ^ bitInner s.val k.val m * (-1 : ℝ) ^ bitInner s.val l.val m)) := by
          ring
      _ = u k * v l * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
            (((2 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ bitInner ((k.val ^^^ l.val) ^^^ n.val) s.val m) := by
          rw [hcoeff, hsign]
          ring
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : ∀ l : Fin (2 ^ m), (k.val ^^^ l.val) ^^^ n.val < 2 ^ m :=
    fun l ↦ Nat.xor_lt_two_pow (Nat.xor_lt_two_pow k.isLt l.isLt) n.isLt
  have hinner : ∑ l : Fin (2 ^ m), u k * v l * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
      (((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin (2 ^ m),
        (-1 : ℝ) ^ bitInner ((k.val ^^^ l.val) ^^^ n.val) s.val m) =
      u k * v (finXor n k) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ := by
    rw [Finset.sum_eq_single (finXor n k)]
    · rw [sum_neg_one_pow_bitInner _ m (hlt (finXor n k))]
      have h0 : (k.val ^^^ (finXor n k).val) ^^^ n.val = 0 := by
        rw [val_finXor, Nat.xor_comm n.val k.val, ← Nat.xor_assoc, Nat.xor_self,
          Nat.zero_xor, Nat.xor_self]
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      simp only [h0, ↓reduceIte, inv_mul_cancel₀ h2m_ne, mul_one]
    · intro l _ hl
      rw [sum_neg_one_pow_bitInner _ m (hlt l)]
      have hne : (k.val ^^^ l.val) ^^^ n.val ≠ 0 := by
        intro h0
        apply hl
        ext
        have h1 : ((k.val ^^^ l.val) ^^^ n.val) ^^^ n.val = 0 ^^^ n.val :=
          congrArg (· ^^^ n.val) h0
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
        have h2 : k.val ^^^ (k.val ^^^ l.val) = k.val ^^^ n.val :=
          congrArg (k.val ^^^ ·) h1
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm] at h2
        exact h2
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hinner]
  calc
    u k * v (finXor n k) = u k * v (finXor n k) * (Real.sqrt ((2 : ℝ) ^ m) *
        (Real.sqrt ((2 : ℝ) ^ m))⁻¹) := by
      rw [mul_inv_cancel₀ hpos.ne', mul_one]
    _ = Real.sqrt ((2 : ℝ) ^ m) * (u k * v (finXor n k) * (Real.sqrt ((2 : ℝ) ^ m))⁻¹) := by
      ring

end HadamardAndDyadic

/-! ### Non-Isomorphism of Cyclic and Binary Groups for $m \ge 2$ -/

section GroupNonIsomorphism

/-- For $m \ge 2$, the cyclic group $\mathbb{Z}_{2^m}$ and the elementary abelian $2$-group
$(\mathbb{Z}_2)^m$ are not isomorphic as additive groups, since $\mathbb{Z}_{2^m}$ contains an
element of additive order $2^m \ge 4$ whereas every element of $(\mathbb{Z}_2)^m$ has order at
most $2$. -/
theorem isEmpty_addEquiv_zmod_twoPow_boolVec {m : ℕ} (hm : 2 ≤ m) :
    IsEmpty (ZMod (2 ^ m) ≃+ (Fin m → ZMod 2)) := by
  refine ⟨fun e ↦ ?_⟩
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have hord1 : addOrderOf (1 : ZMod (2 ^ m)) = 2 ^ m := ZMod.addOrderOf_one (2 ^ m)
  have htwo : 2 • e 1 = 0 := by
    ext i
    simp only [Pi.smul_apply, Pi.zero_apply]
    generalize e 1 i = x
    fin_cases x <;> decide
  have hdvd : addOrderOf (e 1) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero htwo
  have hle : addOrderOf (e 1) ≤ 2 := Nat.le_of_dvd Nat.zero_lt_two hdvd
  rw [AddEquiv.addOrderOf_eq, hord1] at hle
  have hpow : 4 ≤ 2 ^ m := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two hm
  omega

end GroupNonIsomorphism

/-! ### Error Signal, Structured Matrices, and Mismatch Permutation -/

section ErrorOperator

variable {m : ℕ}

/-- The circular-dyadic substitution error signal $e[n] = y_{\mathrm{C}}[n] - y_{\mathrm{D}}[n]$. -/
def errorSignal (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) : ℝ :=
  circConv u v n - dyadicConv u v n

/-- Definitional unfolding of `errorSignal`. -/
theorem errorSignal_def (u v : Fin (2 ^ m) → ℝ) :
    errorSignal u v = fun n ↦ circConv u v n - dyadicConv u v n := rfl

/-- Pointwise evaluation of `errorSignal`. -/
@[simp, grind =]
theorem errorSignal_apply (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) :
    errorSignal u v n = circConv u v n - dyadicConv u v n := rfl

/-- The circular-convolution matrix $\mathbf{C}^u$ with entries
$(\mathbf{C}^u)_{n, k} = u[(n - k) \bmod N]$. -/
def circMatrix (u : Fin (2 ^ m) → ℝ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun n k ↦ u (n - k)

/-- Definitional unfolding of `circMatrix`. -/
theorem circMatrix_def (u : Fin (2 ^ m) → ℝ) :
    circMatrix u = Matrix.of fun n k ↦ u (n - k) := rfl

/-- Entrywise evaluation of `circMatrix`. -/
@[simp, grind =]
theorem circMatrix_apply (u : Fin (2 ^ m) → ℝ) (n k : Fin (2 ^ m)) :
    circMatrix u n k = u (n - k) := rfl

/-- The dyadic-convolution matrix $\mathbf{H}^u$ with entries
$(\mathbf{H}^u)_{n, k} = u[n \oplus k]$. -/
def dyadicMatrix (u : Fin (2 ^ m) → ℝ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun n k ↦ u (finXor n k)

/-- Definitional unfolding of `dyadicMatrix`. -/
theorem dyadicMatrix_def (u : Fin (2 ^ m) → ℝ) :
    dyadicMatrix u = Matrix.of fun n k ↦ u (finXor n k) := rfl

/-- Entrywise evaluation of `dyadicMatrix`. -/
@[simp, grind =]
theorem dyadicMatrix_apply (u : Fin (2 ^ m) → ℝ) (n k : Fin (2 ^ m)) :
    dyadicMatrix u n k = u (finXor n k) := rfl

/-- The circular-dyadic substitution error operator $\mathbf{C}^u - \mathbf{H}^u$. -/
def errorMatrix (u : Fin (2 ^ m) → ℝ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  circMatrix u - dyadicMatrix u

/-- Definitional unfolding of `errorMatrix`. -/
theorem errorMatrix_def (u : Fin (2 ^ m) → ℝ) :
    errorMatrix u = circMatrix u - dyadicMatrix u := rfl

/-- Entrywise evaluation of `errorMatrix`. -/
@[simp, grind =]
theorem errorMatrix_apply (u : Fin (2 ^ m) → ℝ) (n k : Fin (2 ^ m)) :
    errorMatrix u n k = u (n - k) - u (finXor n k) := rfl

/-- Linearity of `errorMatrix` in the filter `u`. -/
theorem errorMatrix_add (u₁ u₂ : Fin (2 ^ m) → ℝ) :
    errorMatrix (u₁ + u₂) = errorMatrix u₁ + errorMatrix u₂ := by
  ext n k
  simp [errorMatrix_apply]
  ring

/-- Scalar linearity of `errorMatrix` in the filter `u`. -/
theorem errorMatrix_smul (c : ℝ) (u : Fin (2 ^ m) → ℝ) :
    errorMatrix (c • u) = c • errorMatrix u := by
  ext n k
  simp [errorMatrix_apply]
  ring

/-- Zero filter gives zero error matrix. -/
@[simp]
theorem errorMatrix_zero : errorMatrix (0 : Fin (2 ^ m) → ℝ) = 0 := by
  ext n k
  simp [errorMatrix_apply]

/-- Matrix-vector action of $\mathbf{C}^u$ equals circular convolution $y_{\mathrm{C}}$. -/
theorem circMatrix_mulVec (u v : Fin (2 ^ m) → ℝ) :
    (circMatrix u).mulVec v = circConv u v := by
  ext n
  simp only [Matrix.mulVec, dotProduct, circMatrix_apply, circConv_apply]
  refine Fintype.sum_equiv (Equiv.subLeft n) _ _ fun k ↦ ?_
  simp [mul_comm]

/-- Matrix-vector action of $\mathbf{H}^u$ equals dyadic convolution $y_{\mathrm{D}}$. -/
theorem dyadicMatrix_mulVec (u v : Fin (2 ^ m) → ℝ) :
    (dyadicMatrix u).mulVec v = dyadicConv u v := by
  ext n
  simp only [Matrix.mulVec, dotProduct, dyadicMatrix_apply, dyadicConv_apply]
  refine Fintype.sum_equiv (finXorEquiv n) _ _ fun k ↦ ?_
  simp [mul_comm]

/-- Matrix-vector identity $\mathbf{e} = (\mathbf{C}^u - \mathbf{H}^u) v$. -/
theorem errorMatrix_mulVec (u v : Fin (2 ^ m) → ℝ) :
    (errorMatrix u).mulVec v = errorSignal u v := by
  rw [errorMatrix_def, Matrix.sub_mulVec, circMatrix_mulVec, dyadicMatrix_mulVec]
  rfl

/-- Filter-difference signal $\tilde{u}_n[j] = u[(n - j) \bmod N] - u[n \oplus j]$. -/
def filterDiff (u : Fin (2 ^ m) → ℝ) (n j : Fin (2 ^ m)) : ℝ :=
  u (n - j) - u (finXor n j)

/-- Definitional unfolding of `filterDiff`. -/
theorem filterDiff_def (u : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) :
    filterDiff u n = fun j ↦ u (n - j) - u (finXor n j) := rfl

/-- Pointwise evaluation of `filterDiff`. -/
@[simp, grind =]
theorem filterDiff_apply (u : Fin (2 ^ m) → ℝ) (n j : Fin (2 ^ m)) :
    filterDiff u n j = u (n - j) - u (finXor n j) := rfl

/-- Closed-form inner-product representation $e[n] = \langle \tilde{u}_n, v \rangle$. -/
theorem errorSignal_eq_dotProduct (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)) :
    errorSignal u v n = ∑ j : Fin (2 ^ m), filterDiff u n j * v j := by
  rw [← congrFun (errorMatrix_mulVec u v) n]
  simp [Matrix.mulVec, dotProduct, errorMatrix_apply, filterDiff_apply]

/-- The mismatch permutation $\rho_n(j) = n \oplus ((n - j) \bmod N)$ on `Fin (2 ^ m)`. -/
def rho (n : Fin (2 ^ m)) : Equiv.Perm (Fin (2 ^ m)) :=
  (Equiv.subLeft n).trans (finXorEquiv n)

/-- Definitional unfolding of `rho`. -/
theorem rho_def (n : Fin (2 ^ m)) :
    rho n = (Equiv.subLeft n).trans (finXorEquiv n) := rfl

/-- Pointwise evaluation $\rho_n(j) = n \oplus ((n - j) \bmod N)$. -/
@[simp, grind =]
theorem rho_apply (n j : Fin (2 ^ m)) :
    rho n j = finXor n (n - j) := rfl

/-- Zero is fixed by every mismatch permutation: $\rho_n(0) = 0$. -/
theorem rho_zero (n : Fin (2 ^ m)) : rho n 0 = 0 := by
  simp [rho_apply]

/-- Substitution identity $\rho_n((n - a) \bmod N) = n \oplus a$. -/
theorem rho_sub_self (n a : Fin (2 ^ m)) : rho n (n - a) = finXor n a := by
  simp [rho_apply]

end ErrorOperator

end Papers.arxiv_2607_15293
