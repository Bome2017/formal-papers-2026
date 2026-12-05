module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10589.SinusoidalDiagonal
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.InformationTheory.Coding.CyclicCode

/-!
# Cyclic Shift Matrices and Multi-Controlled-$X$ Shift Circuits (Section 2.2)

This module formalizes Section 2.2 of Zecchi et al., *Block encoding of sparse
matrices with a periodic diagonal structure* (`arXiv:2602.10589v1`), covering:

- Cyclic left-shift $L$ and right-shift $R$ permutation matrices (`eq:222`–`eq:236`), their
  circulant, row-circulant (`Matrix.rowCirculant`), and `TauCeti.cyclicShift` representations,
  unitarity, iterated powers $L^s, R^s$, shifted diagonal product $R C(\omega)$ (`eq:243`–`eq:248`),
  and ripple-carry multi-controlled-$X$ circuit decompositions (`fig:shift_circuit`) bridged to
  `QuantumInformation.multiControlledX` and `QuantumInformation.circuitUnitary`.
- Shared grid-spacing and block-extraction helpers for Sections 3, 4.2 & 4.3 (`domainGridStep`,
  `fin_pow_two_ne_add_one`, `topLeftBlock_mul_kron_right`).

Section 3 (banded periodic-diagonal matrices, 3-ancilla LCU block encoding, and the concrete
two-qubit example) is in `Papers.arxiv_2602_10589.PeriodicBanded`.

## Main declarations

- `Papers.arxiv_2602_10589.leftShiftMat_eq_circulant`,
  `Papers.arxiv_2602_10589.leftShiftMat_eq_rowCirculant`,
  `Papers.arxiv_2602_10589.leftShiftMat_mulVec_eq_cyclicShift`: circulant, row-circulant, and
  cyclic-shift bridges for $L$ and $R$ (`eq:222`–`eq:236`).
- `Papers.arxiv_2602_10589.mcxGate`,
  `Papers.arxiv_2602_10589.leftShiftMatC_eq_prod_mcx`,
  `Papers.arxiv_2602_10589.rightShiftMatC_eq_prod_mcx`,
  `Papers.arxiv_2602_10589.leftShiftGateList`,
  `Papers.arxiv_2602_10589.rightShiftGateList`: ripple-carry multi-controlled-$X$
  implementations of $L$ and $R$ (`fig:shift_circuit`) and `QuantumGateOp` circuit bridges.

## Source correspondence

- `main.tex` (`arXiv:2602.10589v1`):
  - Section 2.2 (`\eqref{eq:222}`–`\eqref{eq:250}`, Figure `\ref{fig:shift_circuit}`)

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker

/-! ### 0. Shared grid, modular-index, and Kronecker block-extraction helpers -/

/-- Uniform grid step size $\Delta x = L / 2^n$ on an interval of length $L$. -/
noncomputable def domainGridStep (n : ℕ) (L : ℝ) : ℝ :=
  L / ((2 ^ n : ℕ) : ℝ)

/-- Definitional expansion of `domainGridStep`. -/
theorem domainGridStep_def (n : ℕ) (L : ℝ) :
    domainGridStep n L = L / ((2 ^ n : ℕ) : ℝ) :=
  rfl

/-- Positivity of `domainGridStep n L` whenever $L > 0$. -/
theorem domainGridStep_pos (n : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < domainGridStep n L := by
  rw [domainGridStep_def]
  positivity

/-- For $n \ge 1$ ($2^n \ge 2$), every index $i \in \mathrm{Fin}(2^n)$ satisfies $i \ne i + 1$. -/
theorem fin_pow_two_ne_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ n)) :
    i ≠ i + 1 := by
  have h2 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  intro h
  have hv := congr_arg Fin.val h
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 ^ n by omega)] at hv
  have hi := i.isLt
  by_cases hwrap : i.val + 1 = 2 ^ n
  · rw [hwrap, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-- Right-multiplying by `I ⊗ V` commutes with `topLeftBlock 1 n`. -/
theorem topLeftBlock_mul_kron_right (n : ℕ)
    (U : Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    topLeftBlock 1 n (U * qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) V) =
      topLeftBlock 1 n U * V := by
  ext i j
  rw [topLeftBlock_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hsum :
      (∑ k : Fin (2 ^ (1 + n)),
        U ((qubitSplitEquiv 1 n).symm (⟨0, Nat.two_pow_pos 1⟩, i)) k *
          qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) V k
            ((qubitSplitEquiv 1 n).symm (⟨0, Nat.two_pow_pos 1⟩, j))) =
      ∑ r : Fin (2 ^ 1) × Fin (2 ^ n),
        U ((qubitSplitEquiv 1 n).symm (⟨0, Nat.two_pow_pos 1⟩, i))
            ((qubitSplitEquiv 1 n).symm r) *
          qubitKron (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) V
            ((qubitSplitEquiv 1 n).symm r)
            ((qubitSplitEquiv 1 n).symm (⟨0, Nat.two_pow_pos 1⟩, j)) :=
    (Equiv.sum_comp (qubitSplitEquiv 1 n).symm _).symm
  rw [hsum, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (⟨0, Nat.two_pow_pos 1⟩ : Fin (2 ^ 1))
    (fun a ha ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [qubitKron_apply_symm]
      simp [Matrix.one_apply_ne ha])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [qubitKron_apply_symm]
  simp [topLeftBlock_apply]

/-! ### 1. Cyclic shift permutation matrices `L` and `R` (Section 2.2) -/


/-- `leftShiftMat n` is the circulant matrix generated by `Pi.single (1 : Fin (2 ^ n)) 1`. -/
theorem leftShiftMat_eq_circulant (n : ℕ) :
    leftShiftMat n = Matrix.circulant (Pi.single (1 : Fin (2 ^ n)) (1 : ℝ)) := by
  ext i j
  simp only [leftShiftMat_apply, Matrix.circulant_apply, Pi.single_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      i = (i - j) + j := (sub_add_cancel i j).symm
      _ = 1 + j := by rw [h]
      _ = j + 1 := add_comm 1 j

/-- `rightShiftMat n` is the circulant matrix generated by `Pi.single (-1 : Fin (2 ^ n)) 1`. -/
theorem rightShiftMat_eq_circulant (n : ℕ) :
    rightShiftMat n = Matrix.circulant (Pi.single (-1 : Fin (2 ^ n)) (1 : ℝ)) := by
  ext i j
  simp only [rightShiftMat_apply, Matrix.circulant_apply, Pi.single_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      j = i - (i - j) := (sub_sub_self i j).symm
      _ = i - (-1) := by rw [h]
      _ = i + 1 := sub_neg_eq_add i 1

/-- `leftShiftMat n` is the row-circulant matrix generated by
`Pi.single (-1 : Fin (2 ^ n)) (1 : ℝ)`. -/
theorem leftShiftMat_eq_rowCirculant (n : ℕ) :
    leftShiftMat n = Matrix.rowCirculant (Pi.single (-1 : Fin (2 ^ n)) (1 : ℝ)) := by
  ext i j
  simp only [leftShiftMat_apply, Matrix.rowCirculant_apply, Pi.single_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      i = j + (i - j) := (add_sub_cancel j i).symm
      _ = j + (-(j - i)) := by rw [neg_sub]
      _ = j + -(-1) := by rw [h]
      _ = j + 1 := by rw [neg_neg]

/-- `rightShiftMat n` is the row-circulant matrix generated by
`Pi.single (1 : Fin (2 ^ n)) (1 : ℝ)`. -/
theorem rightShiftMat_eq_rowCirculant (n : ℕ) :
    rightShiftMat n = Matrix.rowCirculant (Pi.single (1 : Fin (2 ^ n)) (1 : ℝ)) := by
  ext i j
  simp only [rightShiftMat_apply, Matrix.rowCirculant_apply, Pi.single_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    calc
      j = i + (j - i) := (add_sub_cancel i j).symm
      _ = i + 1 := by rw [h]

private theorem cyclicShiftPerm_eq_add_one (n : ℕ) (i : Fin (2 ^ n)) :
    TauCeti.cyclicShiftPerm (2 ^ n) i = i + 1 := by
  have : NeZero (2 ^ n) := ⟨(Nat.two_pow_pos n).ne'⟩
  apply Fin.ext
  rw [TauCeti.cyclicShiftPerm_apply_val, Fin.val_add, Fin.val_one']
  simp only [Nat.add_mod_mod]

private theorem cyclicShiftPerm_symm_eq_sub_one (n : ℕ) (i : Fin (2 ^ n)) :
    (TauCeti.cyclicShiftPerm (2 ^ n)).symm i = i - 1 :=
  (TauCeti.cyclicShiftPerm (2 ^ n)).symm_apply_eq.mpr
    (by rw [cyclicShiftPerm_eq_add_one, sub_add_cancel])

/-- Matrix-vector action of `leftShiftMat n` agrees with `TauCeti.cyclicShift ℝ (2 ^ n)`. -/
theorem leftShiftMat_mulVec_eq_cyclicShift (n : ℕ) (v : Fin (2 ^ n) → ℝ) :
    leftShiftMat n *ᵥ v = TauCeti.cyclicShift ℝ (2 ^ n) v := by
  ext i
  rw [Matrix.mulVec, dotProduct, TauCeti.cyclicShift_apply, cyclicShiftPerm_symm_eq_sub_one]
  rw [Finset.sum_eq_single (i - 1)
    (fun j _ hj ↦ by
      have hne : i ≠ j + 1 := fun h ↦ hj (eq_sub_of_add_eq h.symm)
      simp [leftShiftMat_apply, hne])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [leftShiftMat_apply]

/-- Matrix-vector action of `rightShiftMat n` agrees with
`(TauCeti.cyclicShiftEquiv ℝ (2 ^ n)).symm`. -/
theorem rightShiftMat_mulVec_eq_cyclicShift_symm (n : ℕ) (v : Fin (2 ^ n) → ℝ) :
    rightShiftMat n *ᵥ v = (TauCeti.cyclicShiftEquiv ℝ (2 ^ n)).symm v := by
  ext i
  rw [Matrix.mulVec, dotProduct, TauCeti.cyclicShiftEquiv_symm_apply, cyclicShiftPerm_eq_add_one]
  rw [Finset.sum_eq_single (i + 1)
    (fun j _ hj ↦ by simp [rightShiftMat_apply, hj])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [rightShiftMat_apply]

/-- Complex matrix-vector action of `leftShiftMatC n` agrees with
`TauCeti.cyclicShift ℂ (2 ^ n)`. -/
theorem leftShiftMatC_mulVec_eq_cyclicShift (n : ℕ) (v : Fin (2 ^ n) → ℂ) :
    leftShiftMatC n *ᵥ v = TauCeti.cyclicShift ℂ (2 ^ n) v := by
  ext i
  rw [Matrix.mulVec, dotProduct, TauCeti.cyclicShift_apply, cyclicShiftPerm_symm_eq_sub_one]
  rw [Finset.sum_eq_single (i - 1)
    (fun j _ hj ↦ by
      have hne : i ≠ j + 1 := fun h ↦ hj (eq_sub_of_add_eq h.symm)
      simp [leftShiftMatC_apply, hne])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [leftShiftMatC_apply]

/-- Complex matrix-vector action of `rightShiftMatC n` agrees with
`(TauCeti.cyclicShiftEquiv ℂ (2 ^ n)).symm`. -/
theorem rightShiftMatC_mulVec_eq_cyclicShift_symm (n : ℕ) (v : Fin (2 ^ n) → ℂ) :
    rightShiftMatC n *ᵥ v = (TauCeti.cyclicShiftEquiv ℂ (2 ^ n)).symm v := by
  ext i
  rw [Matrix.mulVec, dotProduct, TauCeti.cyclicShiftEquiv_symm_apply, cyclicShiftPerm_eq_add_one]
  rw [Finset.sum_eq_single (i + 1)
    (fun j _ hj ↦ by simp [rightShiftMatC_apply, hj])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [rightShiftMatC_apply]

/-- Computational basis action $L |k\rangle = |k + 1\rangle$ (`main.tex` line 239). -/
theorem leftShiftMatC_mulVec_single (n : ℕ) (k : Fin (2 ^ n)) :
    leftShiftMatC n *ᵥ Pi.single (M := fun _ ↦ ℂ) k 1 = Pi.single (M := fun _ ↦ ℂ) (k + 1) 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, leftShiftMatC_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k
    (fun j _ hj ↦ by simp [hj])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

/-- Computational basis action $R |k\rangle = |k - 1\rangle$ (`main.tex` line 239). -/
theorem rightShiftMatC_mulVec_single (n : ℕ) (k : Fin (2 ^ n)) :
    rightShiftMatC n *ᵥ Pi.single (M := fun _ ↦ ℂ) k 1 = Pi.single (M := fun _ ↦ ℂ) (k - 1) 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rightShiftMatC_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k
    (fun j _ hj ↦ by simp [hj])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp only [↓reduceIte, mul_one]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    rw [h]
    abel

@[simp]
theorem leftShiftMatC_conjTranspose (n : ℕ) :
    (leftShiftMatC n)ᴴ = rightShiftMatC n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, leftShiftMatC_apply, rightShiftMatC_apply]
  split_ifs <;> simp

@[simp]
theorem rightShiftMatC_conjTranspose (n : ℕ) :
    (rightShiftMatC n)ᴴ = leftShiftMatC n := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rightShiftMatC_apply, leftShiftMatC_apply]
  split_ifs <;> simp

/-- Inverse relation $L R = I$. -/
@[simp]
theorem leftShiftMatC_mul_rightShiftMatC (n : ℕ) :
    leftShiftMatC n * rightShiftMatC n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j - 1)
    (fun k _ hk ↦ by
      have hne : j ≠ k + 1 := fun h ↦ hk (eq_sub_of_add_eq h.symm)
      simp [rightShiftMatC_apply, hne])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [leftShiftMatC_apply, rightShiftMatC_apply]

/-- Inverse relation $R L = I$. -/
@[simp]
theorem rightShiftMatC_mul_leftShiftMatC (n : ℕ) :
    rightShiftMatC n * leftShiftMatC n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + 1)
    (fun k _ hk ↦ by simp [rightShiftMatC_apply, hk])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [rightShiftMatC_apply, leftShiftMatC_apply]

/-- `leftShiftMatC n` is unitary. -/
theorem leftShiftMatC_mem_unitaryGroup (n : ℕ) :
    leftShiftMatC n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, leftShiftMatC_conjTranspose,
    leftShiftMatC_mul_rightShiftMatC]

/-- `rightShiftMatC n` is unitary. -/
theorem rightShiftMatC_mem_unitaryGroup (n : ℕ) :
    rightShiftMatC n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rightShiftMatC_conjTranspose,
    rightShiftMatC_mul_leftShiftMatC]

/-- Iterated left shift $L^s$ (`main.tex` line 241):
$(L^s)_{i, j} = \delta_{i \equiv j + s \pmod{2^n}}$. -/
theorem leftShiftMatC_pow_apply (n s : ℕ) (i j : Fin (2 ^ n)) :
    (leftShiftMatC n ^ s) i j = if i.val = (j.val + s) % 2 ^ n then 1 else 0 := by
  induction s generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single (j + 1)
      (fun k _ hk ↦ by simp [leftShiftMatC_apply, hk])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [leftShiftMatC_apply, ↓reduceIte, mul_one, ih, Fin.val_add, Fin.val_one']
    congr 1
    rw [eq_iff_iff]
    have hmod : ((j.val + 1 % 2 ^ n) % 2 ^ n + s) % 2 ^ n = (j.val + (s + 1)) % 2 ^ n := by
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      ring
    rw [hmod]

/-- Iterated right shift $R^s$ (`main.tex` line 241):
$(R^s)_{i, j} = \delta_{j \equiv i + s \pmod{2^n}}$. -/
theorem rightShiftMatC_pow_apply (n s : ℕ) (i j : Fin (2 ^ n)) :
    (rightShiftMatC n ^ s) i j = if j.val = (i.val + s) % 2 ^ n then 1 else 0 := by
  induction s generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff, eq_comm]
  | succ s ih =>
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_eq_single (i + 1)
      (fun k _ hk ↦ by simp [rightShiftMatC_apply, hk])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [rightShiftMatC_apply, ↓reduceIte, one_mul, ih, Fin.val_add, Fin.val_one']
    congr 1
    rw [eq_iff_iff]
    have hmod : ((i.val + 1 % 2 ^ n) % 2 ^ n + s) % 2 ^ n = (i.val + (s + 1)) % 2 ^ n := by
      simp only [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      ring
    rw [hmod]

/-- Right-shifted cosine matrix $R C(\omega)$ (`eq:243`–`eq:250`):
$(R C(\omega))_{i, j} = \cos(j\omega) \delta_{j, i + 1}$. -/
theorem rightShiftMatC_mul_cosDiagMatC_apply (n : ℕ) (ω : ℝ) (i j : Fin (2 ^ n)) :
    (rightShiftMatC n * cosDiagMatC n ω 0) i j =
      if j = i + 1 then (Real.cos ((j.val : ℝ) * ω) : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j
    (fun k _ hk ↦ by simp [cosDiagMatC_apply, hk])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [rightShiftMatC_apply, cosDiagMatC_apply]

/-- Explicit bottom-left entry of $R C(\omega)$ (`eq:248`):
$(R C(\omega))_{2^n - 1, 0} = \cos(0 \cdot \omega) = 1$ for $n \ge 1$. -/
theorem rightShiftMatC_mul_cosDiagMatC_last_zero (n : ℕ) (hn : 1 ≤ n) (ω : ℝ) :
    (rightShiftMatC n * cosDiagMatC n ω 0)
        ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ 0 = 1 := by
  rw [rightShiftMatC_mul_cosDiagMatC_apply]
  have h2 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have h1lt : 1 < 2 ^ n := by omega
  have hwrap :
      (0 : Fin (2 ^ n)) =
        ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ + 1 := by
    apply Fin.ext
    simp only [Fin.val_zero, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt]
    rw [show 2 ^ n - 1 + 1 = 2 ^ n by omega, Nat.mod_self]
  rw [← hwrap]
  simp

/-! ### 2. Ripple-carry multi-controlled-$X$ decomposition of `L` and `R` (`fig:shift_circuit`) -/

/-- Multi-controlled-$X$ gate on $n$ qubits targeting wire `target` (little-endian) controlled on
all lower-significance wires $0 \le q < \mathrm{target}$ having bit value `ctrlVal`
(`fig:shift_circuit`). -/
def mcxGate (n : ℕ) (target : Fin n) (ctrlVal : Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j : Fin (2 ^ n) ↦
    if i.val = (if ∀ q < target.val, bitVal j.val q = (if ctrlVal then 1 else 0) then
        j.val ^^^ (2 ^ target.val)
      else j.val)
    then 1 else 0

private theorem bitVal_eq_ite_testBit (k q : ℕ) :
    bitVal k q = if k.testBit q then 1 else 0 := by
  simp only [bitVal_def]
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ q) with h | h <;>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h]

/-- Bitwise XOR with $2^t$ flips bit $t$ and preserves all other bits. -/
private theorem bitVal_xor_two_pow (k t q : ℕ) :
    bitVal (k ^^^ 2 ^ t) q = if q = t then 1 - bitVal k q else bitVal k q := by
  simp only [bitVal_eq_ite_testBit, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hqt : q = t
  · subst hqt
    cases k.testBit q <;> simp
  · have htq : t ≠ q := Ne.symm hqt
    cases k.testBit q <;> simp [hqt, htq]

/-- Incrementing `k < 2^n` modulo `2^n` equals the ripple-carry cascade of `mcxGate n q true`
from target `q = n - 1` (applied first, rightmost in the matrix product) down to target `q = 0`
(applied last, leftmost in the matrix product) (`fig:shift_circuit`). -/
theorem leftShiftMatC_eq_prod_mcx : ∀ (n : ℕ),
    leftShiftMatC n =
      (List.ofFn (fun q : Fin n ↦ mcxGate n q true)).prod
  | 0 => by
    ext i j
    fin_cases i
    fin_cases j
    simp [leftShiftMatC_apply]
  | n + 1 => by
    -- Helper: `bitVal x q = 1` for all `q < m` iff `x % 2 ^ m = 2 ^ m - 1`.
    have hones_iff : ∀ (m x : ℕ), (∀ q < m, bitVal x q = 1) ↔ x % 2 ^ m = 2 ^ m - 1 := by
      intro m x
      constructor
      · intro hbits
        have hsum : (∑ q ∈ Finset.range m, bitVal (x % 2 ^ m) q * 2 ^ q) =
            ∑ q ∈ Finset.range m, 2 ^ q := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq' := Finset.mem_range.mp hq
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hq'
          have hpm : 2 ^ m = 2 ^ q * 2 ^ (d + 1) := by rw [hd, add_assoc, pow_add]
          have hbit_mod : bitVal (x % 2 ^ m) q = bitVal x q := by
            simp only [bitVal_def]
            conv_rhs => rw [show x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m by rw [Nat.div_add_mod]]
            rw [hpm, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos q)]
            have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
            rw [hpow, mul_assoc 2, Nat.mul_add_mod]
          rw [hbit_mod, hbits q hq', one_mul]
        rw [sum_bitVal_two_pow m _ (Nat.mod_lt x (Nat.two_pow_pos m))] at hsum
        have hgeom : ∀ M : ℕ, (∑ q ∈ Finset.range M, 2 ^ q) = 2 ^ M - 1 := by
          intro M
          induction M with
          | zero => simp
          | succ m' ihm' =>
            rw [Finset.sum_range_succ, ihm']
            have hpos : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
            rw [pow_succ]; omega
        rw [hgeom m] at hsum
        exact hsum
      · intro hrem q hq
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hq
        have hpm : 2 ^ m = 2 ^ q * 2 ^ (d + 1) := by rw [hd, add_assoc, pow_add]
        have hbit_mod : bitVal x q = bitVal (x % 2 ^ m) q := by
          simp only [bitVal_def]
          conv_lhs => rw [show x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m by rw [Nat.div_add_mod]]
          rw [hpm, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos q)]
          have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          rw [hpow, mul_assoc 2, Nat.mul_add_mod]
        rw [hbit_mod, hrem]
        have hones : ∀ (m' q' : ℕ), q' < m' → bitVal (2 ^ m' - 1) q' = 1 := by
          intro m'
          induction m' with
          | zero => intro q' hq'; omega
          | succ m' ihm' =>
            intro q' hq'
            cases q' with
            | zero =>
              simp only [bitVal_def, pow_zero, Nat.div_one]
              have hpos : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
              rw [pow_succ]; omega
            | succ q' =>
              simp only [bitVal_def, pow_succ', ← Nat.div_div_eq_div_mul]
              have hdiv1 : (2 * 2 ^ m' - 1) / 2 = 2 ^ m' - 1 := by
                have hpos : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
                omega
              rw [hdiv1]
              exact ihm' q' (by omega)
        exact hones m q hq
    -- Verify by action on every computational basis vector `|j⟩` (`j : Fin (2 ^ (n + 1))`)
    ext i j
    let ej : Fin (2 ^ (n + 1)) → ℂ := Pi.single (M := fun _ ↦ ℂ) j 1
    have hvec : (leftShiftMatC (n + 1) *ᵥ ej) i =
        ((List.ofFn (fun q : Fin (n + 1) ↦ mcxGate (n + 1) q true)).prod *ᵥ ej) i := by
      -- Applying `[mcxGate 0, ..., mcxGate (m - 1)].prod` increments the lower `m` bits mod `2^m`
      -- while keeping bits `≥ m` fixed.
      have hcascade : ∀ (m : ℕ) (hm : m ≤ n + 1) (k : Fin (2 ^ (n + 1))),
          ((List.ofFn (fun q : Fin m ↦
              mcxGate (n + 1) ⟨q.val, by omega⟩ true)).prod *ᵥ
            Pi.single (M := fun _ ↦ ℂ) k 1) =
          Pi.single (M := fun _ ↦ ℂ)
            ⟨(k.val / 2 ^ m) * 2 ^ m + (k.val + 1) % 2 ^ m, by
              have hdvd : 2 ^ m ∣ 2 ^ (n + 1) := Nat.pow_dvd_pow 2 hm
              have hq : k.val / 2 ^ m < 2 ^ (n + 1) / 2 ^ m :=
                Nat.div_lt_div_of_lt_of_dvd hdvd k.isLt
              have hmul : 2 ^ (n + 1) / 2 ^ m * 2 ^ m = 2 ^ (n + 1) := Nat.div_mul_cancel hdvd
              have hle := Nat.mul_le_mul_right (2 ^ m) hq
              have hmod : (k.val + 1) % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
              nlinarith⟩ 1 := by
        intro m
        induction m with
        | zero =>
          intro _ k
          simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec, pow_zero, Nat.div_one,
            mul_one, Nat.mod_one, add_zero]
        | succ m ihm =>
          intro hm k
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
            ← Matrix.mulVec_mulVec]
          -- First compute `mcxGate (n + 1) ⟨m, _⟩ true *ᵥ |k⟩ = |k'⟩`
          let k' : Fin (2 ^ (n + 1)) :=
            ⟨if ∀ q < m, bitVal k.val q = 1 then k.val ^^^ 2 ^ m else k.val, by
              split_ifs
              · exact Nat.xor_lt_two_pow k.isLt
                  (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
              · exact k.isLt⟩
          have hgate_m :
              (mcxGate (n + 1) ⟨m, by omega⟩ true *ᵥ Pi.single (M := fun _ ↦ ℂ) k 1) =
                Pi.single (M := fun _ ↦ ℂ) k' 1 := by
            ext r
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single k
              (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, mul_zero])
              (fun hmem ↦ absurd (Finset.mem_univ k) hmem)]
            simp only [mcxGate, Matrix.of_apply, Pi.single_apply, ↓reduceIte, mul_one, k']
            congr 1
            rw [Fin.ext_iff]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [hgate_m, ihm (by omega) k']
          congr 1
          rw [Fin.ext_iff]
          dsimp only [k']
          split_ifs with hcarry
          · set x : ℕ := k.val
            have hrem := (hones_iff m x).mp hcarry
            have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            have hx_decomp : x = (x / 2 ^ m) * 2 ^ m + (2 ^ m - 1) := by
              conv_lhs => rw [← Nat.div_add_mod x (2 ^ m), hrem]
              ring
            have hxor_mod : (x ^^^ 2 ^ m) % 2 ^ m = 2 ^ m - 1 := by
              rw [← hones_iff]
              intro q hq
              simp [bitVal_xor_two_pow, show q ≠ m by omega, hcarry q hq]
            have hxor_div : (x ^^^ 2 ^ m) / 2 ^ m =
                ((x / 2 ^ m) / 2) * 2 + (1 - (x / 2 ^ m) % 2) := by
              have hlt_div : (x ^^^ 2 ^ m) / 2 ^ m < 2 ^ (x + n + 2) := by
                have hk_lt : x < 2 ^ (n + 1) := k.isLt
                have hlt_xor : x ^^^ 2 ^ m < 2 ^ (x + n + m + 2) :=
                  Nat.xor_lt_two_pow
                    (lt_trans hk_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
                      (by rw [show x + n + m + 2 = (x + m + 1) + (n + 1) by omega]
                          exact Nat.lt_add_of_pos_left (Nat.succ_pos _))))
                    (Nat.pow_lt_pow_right (by decide : 1 < 2)
                      (by rw [show x + n + m + 2 = (x + n + 2) + m by omega]
                          exact Nat.lt_add_of_pos_left (Nat.succ_pos _)))
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← pow_add,
                  show x + n + 2 + m = x + n + m + 2 by omega]
                exact hlt_xor
              have hlt_rhs : ((x / 2 ^ m) / 2) * 2 + (1 - (x / 2 ^ m) % 2) <
                  2 ^ (x + n + 2) := by
                have hx_lt : x < 2 ^ x := Nat.lt_two_pow_self
                have h2_lt : 2 ^ x < 2 ^ (x + n + 2) :=
                  Nat.pow_lt_pow_right (by decide : 1 < 2)
                    (by rw [show x + n + 2 = (n + 2) + x by omega]
                        exact Nat.lt_add_of_pos_left (Nat.succ_pos _))
                have hdiv_le : x / 2 ^ m ≤ x := Nat.div_le_self _ _
                have hmod2 : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
                omega
              rw [← sum_bitVal_two_pow (x + n + 2) _ hlt_div,
                ← sum_bitVal_two_pow (x + n + 2) _ hlt_rhs]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              congr 1
              have hbit_shift := bitVal_xor_two_pow x m (q + m)
              have hlhs_eq : bitVal ((x ^^^ 2 ^ m) / 2 ^ m) q = bitVal (x ^^^ 2 ^ m) (q + m) := by
                simp only [bitVal_def, Nat.div_div_eq_div_mul, ← pow_add,
                  show m + q = q + m by omega]
              rw [hlhs_eq, hbit_shift]
              cases q with
              | zero =>
                simp only [bitVal_def, zero_add, ↓reduceIte, pow_zero, Nat.div_one]
                have hmod2 : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
                omega
              | succ q' =>
                simp only [bitVal_def, show q' + 1 + m = m + (q' + 1) by omega,
                  Nat.add_eq_left, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                have hmod2 : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
                have hdiv_step : ((x / 2 ^ m) / 2 * 2 + (1 - (x / 2 ^ m) % 2)) /
                    2 ^ (q' + 1) = (x / 2 ^ m) / 2 ^ (q' + 1) := by
                  have hd2 : x / 2 ^ m =
                      (x / 2 ^ m) / 2 * 2 + (x / 2 ^ m) % 2 := by
                    rw [Nat.mul_comm, Nat.div_add_mod]
                  have hrem_split : (x / 2 ^ m) % 2 ^ (q' + 1) =
                      ((x / 2 ^ m) % 2 ^ (q' + 1)) / 2 * 2 +
                        ((x / 2 ^ m) % 2 ^ (q' + 1)) % 2 := by
                    rw [Nat.mul_comm, Nat.div_add_mod]
                  have hmod_mod : ((x / 2 ^ m) % 2 ^ (q' + 1)) % 2 =
                      (x / 2 ^ m) % 2 := by
                    rw [pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 ^ q'))]
                  have hrem_lt : (x / 2 ^ m) % 2 ^ (q' + 1) < 2 ^ (q' + 1) :=
                    Nat.mod_lt _ (Nat.two_pow_pos _)
                  have hinner_lt :
                      ((x / 2 ^ m) % 2 ^ (q' + 1)) / 2 * 2 + (1 - (x / 2 ^ m) % 2) <
                        2 ^ (q' + 1) := by omega
                  have hrew : (x / 2 ^ m) / 2 * 2 + (1 - (x / 2 ^ m) % 2) =
                      2 ^ (q' + 1) * ((x / 2 ^ m) / 2 ^ (q' + 1)) +
                        (((x / 2 ^ m) % 2 ^ (q' + 1)) / 2 * 2 +
                          (1 - (x / 2 ^ m) % 2)) := by
                    have hqd := Nat.div_add_mod (x / 2 ^ m) (2 ^ (q' + 1))
                    omega
                  rw [hrew, Nat.mul_add_div (Nat.two_pow_pos _),
                    Nat.div_eq_of_lt hinner_lt, add_zero]
                rw [hdiv_step, Nat.div_div_eq_div_mul, ← pow_add,
                  show m + (q' + 1) = q' + 1 + m by omega]
            have hxor_plus1 : ((x ^^^ 2 ^ m) + 1) % 2 ^ m = 0 := by
              have hdm := Nat.div_add_mod (x ^^^ 2 ^ m) (2 ^ m)
              rw [hxor_mod] at hdm
              have hrew : (x ^^^ 2 ^ m) + 1 = 2 ^ m * ((x ^^^ 2 ^ m) / 2 ^ m + 1) := by
                rw [mul_add, mul_one]; omega
              rw [hrew, Nat.mul_mod_right]
            rw [hxor_div, hxor_plus1, add_zero]
            have hx1 : x + 1 = ((x / 2 ^ m) + 1) * 2 ^ m := by
              rw [add_mul, one_mul]; omega
            rw [hx1, pow_succ', Nat.mul_mod_mul_right, ← Nat.div_div_eq_div_mul,
              Nat.div_div_eq_div_mul x 2 (2 ^ m), mul_comm 2 (2 ^ m), ← Nat.div_div_eq_div_mul]
            have hmod2 : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
            rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1
            · have hp1 : (x / 2 ^ m + 1) % 2 = 1 := by omega
              rw [h0, hp1]; ring
            · have hp1 : (x / 2 ^ m + 1) % 2 = 0 := by omega
              rw [h1, hp1]; ring
          · set x : ℕ := k.val
            have hnot_rem : x % 2 ^ m ≠ 2 ^ m - 1 := fun h ↦
              hcarry ((hones_iff m x).mpr h)
            have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            have hlt_x : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
            have hlt_rem : x % 2 ^ m + 1 < 2 ^ m := by
              generalize hp : 2 ^ m = p at hnot_rem hpos hlt_x ⊢
              omega
            have h1mod : 1 % 2 ^ m = 1 :=
              Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by
                intro hm0; subst hm0
                simp only [pow_zero, Nat.sub_self] at hnot_rem
                exact hnot_rem (Nat.mod_one x)))
            have hmod_m : (x + 1) % 2 ^ m = x % 2 ^ m + 1 := by
              rw [Nat.add_mod, h1mod, Nat.mod_eq_of_lt hlt_rem]
            rw [hmod_m]
            have hx1_eq : (x / 2 ^ m) * 2 ^ m + (x % 2 ^ m + 1) = x + 1 := by
              have hdm := Nat.div_add_mod x (2 ^ m)
              rw [mul_comm] at hdm
              omega
            have hdiv_eq : (x + 1) / 2 ^ (m + 1) = x / 2 ^ (m + 1) := by
              rw [← hx1_eq, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              congr 1
              rw [mul_comm _ (2 ^ m), Nat.mul_add_div (Nat.two_pow_pos m),
                Nat.div_eq_of_lt hlt_rem, add_zero]
            rw [hx1_eq, ← hdiv_eq, Nat.mul_comm ((x + 1) / 2 ^ (m + 1)), Nat.div_add_mod]
      have hfull := congr_fun (hcascade (n + 1) (le_refl _) j) i
      rw [hfull, leftShiftMatC_mulVec_single]
      congr 1
      ext
      simp only [Nat.div_eq_of_lt j.isLt, zero_mul, zero_add, Fin.val_add, Fin.val_one',
        Nat.add_mod_mod]
    simpa [ej, Matrix.mulVec, dotProduct, Pi.single_apply] using hvec

private theorem bitComplementMat_conj_leftShiftMatC (n : ℕ) :
    bitComplementMat n * leftShiftMatC n * bitComplementMat n = rightShiftMatC n := by
  ext i j
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin (2 ^ n),
      (bitComplementMat n * leftShiftMatC n) i k =
        if Fin.rev i = k + 1 then 1 else 0 := by
    intro k
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.rev i)
      (fun l _ hl ↦ by
        have hik : i ≠ Fin.rev l := fun h ↦ hl (by rw [h, Fin.rev_rev])
        simp [bitComplementMat_apply, hik])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [bitComplementMat_apply, leftShiftMatC_apply]
  simp_rw [hleft]
  rw [Finset.sum_eq_single (Fin.rev j)
    (fun k _ hk ↦ by simp [bitComplementMat_apply, hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [bitComplementMat_apply, ↓reduceIte, mul_one, rightShiftMatC_apply]
  congr 1
  rw [eq_iff_iff]
  rcases n with _ | n
  · fin_cases i; fin_cases j; simp
  · have h1lt : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    simp only [Fin.ext_iff, Fin.val_rev, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt h1lt]
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    dsimp only
    rw [pow_succ'] at h1lt hiv hjv ⊢
    by_cases hj0 : jv = 0
    · have hrevj : 2 * 2 ^ n - (jv + 1) + 1 = 2 * 2 ^ n := by omega
      rw [hrevj, Nat.mod_self]
      by_cases hi1 : iv + 1 = 2 * 2 ^ n
      · rw [hi1, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hrevj : 2 * 2 ^ n - (jv + 1) + 1 = 2 * 2 ^ n - jv := by omega
      have hlt_rev : 2 * 2 ^ n - jv < 2 * 2 ^ n :=
        Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hj0)
      rw [hrevj, Nat.mod_eq_of_lt hlt_rev]
      by_cases hi1 : iv + 1 = 2 * 2 ^ n
      · rw [hi1, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bitVal_rev (n x q : ℕ) (hx : x < 2 ^ n) (hq : q < n) :
    bitVal (2 ^ n - 1 - x) q = 1 - bitVal x q := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hq
  have hpow : 2 ^ n = 2 ^ q * (2 * 2 ^ d) := by
    rw [hd, add_assoc, pow_add, pow_succ']
  have hrem_x : x % 2 ^ q ≤ 2 ^ q - 1 := by
    have hlt := Nat.mod_lt x (Nat.two_pow_pos q)
    omega
  have hx_dm := Nat.div_add_mod x (2 ^ q)
  have hdiv_le : x / 2 ^ q ≤ 2 * 2 ^ d - 1 := by
    have hmul_lt : 2 ^ q * (x / 2 ^ q) < 2 ^ q * (2 * 2 ^ d) := by
      rw [← hpow]; omega
    have hlt_d := Nat.lt_of_mul_lt_mul_left hmul_lt
    omega
  have hpos_q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hpos_d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hsub : 2 ^ n - 1 - x =
      2 ^ q * (2 * 2 ^ d - 1 - x / 2 ^ q) + (2 ^ q - 1 - x % 2 ^ q) := by
    generalize ha : 2 ^ q = a at hpow hrem_x hx_dm hdiv_le hpos_q ⊢
    generalize hb : 2 ^ d = b at hpow hdiv_le hpos_d ⊢
    have h1 : a * (2 * b - 1 - x / a) + a * (x / a) = a * (2 * b - 1) := by
      rw [← mul_add]; congr 1; omega
    have h2 : a * (2 * b - 1) + a = a * (2 * b) := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hrem_lt : 2 ^ q - 1 - x % 2 ^ q < 2 ^ q := by
    generalize ha : 2 ^ q = a at hrem_x hpos_q ⊢
    omega
  simp only [bitVal_def]
  rw [hsub, Nat.mul_add_div (Nat.two_pow_pos q),
    Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod2 : (x / 2 ^ q) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ q) with h0 | h1
  · have hodd : (2 * 2 ^ d - 1 - x / 2 ^ q) % 2 = 1 := by omega
    rw [h0, hodd]
  · have heven : (2 * 2 ^ d - 1 - x / 2 ^ q) % 2 = 0 := by omega
    rw [h1, heven]

private theorem rev_xor_two_pow (n x t : ℕ) (hx : x < 2 ^ n) (ht : t < n) :
    (2 ^ n - 1 - x) ^^^ 2 ^ t = 2 ^ n - 1 - (x ^^^ 2 ^ t) := by
  have h1 : (2 ^ n - 1 - x) ^^^ 2 ^ t < 2 ^ n :=
    Nat.xor_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by decide : 1 < 2) ht)
  have h2 : 2 ^ n - 1 - (x ^^^ 2 ^ t) < 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [← sum_bitVal_two_pow n _ h1, ← sum_bitVal_two_pow n _ h2]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_range.mp hq
  congr 1
  rw [bitVal_xor_two_pow, bitVal_rev n x q hx hq',
    bitVal_rev n (x ^^^ 2 ^ t) q (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) ht)) hq',
    bitVal_xor_two_pow]
  by_cases hqt : q = t
  · subst hqt
    have hb := bitVal_lt_two x q
    simp only [↓reduceIte]
  · simp [hqt]

private theorem bitComplementMat_conj_mcxGate_true (n : ℕ) (target : Fin n) :
    bitComplementMat n * mcxGate n target true * bitComplementMat n =
      mcxGate n target false := by
  ext i j
  rw [Matrix.mul_apply]
  have hleft : ∀ k : Fin (2 ^ n),
      (bitComplementMat n * mcxGate n target true) i k =
        mcxGate n target true (Fin.rev i) k := by
    intro k
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.rev i)
      (fun l _ hl ↦ by
        have hik : i ≠ Fin.rev l := fun h ↦ hl (by rw [h, Fin.rev_rev])
        simp [bitComplementMat_apply, hik])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [bitComplementMat_apply]
  simp_rw [hleft]
  rw [Finset.sum_eq_single (Fin.rev j)
    (fun k _ hk ↦ by simp [bitComplementMat_apply, hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [bitComplementMat_apply, ↓reduceIte, mul_one, mcxGate, Matrix.of_apply, Fin.val_rev,
    Bool.false_eq_true]
  congr 1
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  dsimp only
  have hrevj : 2 ^ n - (jv + 1) = 2 ^ n - 1 - jv := by omega
  rw [hrevj]
  have hcond :
      (∀ q < target.val, bitVal (2 ^ n - 1 - jv) q = 1) ↔
        (∀ q < target.val, bitVal jv q = 0) := by
    constructor <;> intro h q hq
    · have h1 := h q hq
      rw [bitVal_rev n jv q hjv (lt_trans hq target.isLt)] at h1
      have hb := bitVal_lt_two jv q
      omega
    · rw [bitVal_rev n jv q hjv (lt_trans hq target.isLt), h q hq]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnat_rev_eq : ∀ (p a b : ℕ), a < p → b < p → 1 ≤ p →
      (p - (a + 1) = p - 1 - b) = (a = b) := by
    intro p a b _ _ _; exact propext (by omega)
  by_cases hc : ∀ q < target.val, bitVal jv q = 0
  · have hc' : ∀ q < target.val, bitVal (2 ^ n - 1 - jv) q = 1 := hcond.mpr hc
    have hxor := rev_xor_two_pow n jv target.val hjv target.isLt
    have hlt : jv ^^^ 2 ^ target.val < 2 ^ n :=
      Nat.xor_lt_two_pow hjv (Nat.pow_lt_pow_right (by decide : 1 < 2) target.isLt)
    split_ifs
    rw [hxor]
    exact hnat_rev_eq (2 ^ n) iv (jv ^^^ 2 ^ target.val) hiv hlt h1
  · have hc' : ¬ ∀ q < target.val, bitVal (2 ^ n - 1 - jv) q = 1 := fun h ↦ hc (hcond.mp h)
    split_ifs
    exact hnat_rev_eq (2 ^ n) iv jv hiv hjv h1

private theorem conj_list_prod {n : ℕ}
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : U * U = 1) :
    ∀ (l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
      U * l.prod * U = (l.map fun M ↦ U * M * U).prod
  | [] => by simp [hU]
  | M :: ms => by
    simp only [List.prod_cons, List.map_cons, ← conj_list_prod U hU ms]
    calc
      U * (M * ms.prod) * U
        = U * M * 1 * ms.prod * U := by simp [Matrix.mul_assoc]
      _ = U * M * (U * U) * ms.prod * U := by rw [hU]
      _ = (U * M * U) * (U * ms.prod * U) := by simp only [Matrix.mul_assoc]

/-- Decrementing `k < 2^n` modulo `2^n` equals the `0`-controlled ripple-carry cascade of
`mcxGate n q false` (`fig:shift_circuit`, right-shift circuit). -/
theorem rightShiftMatC_eq_prod_mcx (n : ℕ) :
    rightShiftMatC n =
      (List.ofFn (fun q : Fin n ↦ mcxGate n q false)).prod := by
  rw [← bitComplementMat_conj_leftShiftMatC n, leftShiftMatC_eq_prod_mcx n,
    conj_list_prod (bitComplementMat n) (bitComplementMat_mul_self n), List.map_ofFn]
  exact congrArg (List.prod ∘ List.ofFn)
    (funext fun q ↦ bitComplementMat_conj_mcxGate_true n q)

private theorem bitVal_bitsFinEquiv (n : ℕ) (x : Fin n → Bool) (q : Fin n) :
    bitVal (QuantumInformation.bitsFinEquiv n x).val q.val = if x q then 1 else 0 := by
  rw [bitVal_eq_ite_testBit]
  have htest : (QuantumInformation.bitsFinEquiv n x).val.testBit q.val = x q := by
    have h := congrFun (QuantumInformation.natToBits_bitsToNat x) q
    simpa [QuantumInformation.natToBits_apply, QuantumInformation.bitsFinEquiv_apply] using h
  rw [htest]

private theorem bitsFinEquiv_bitFlip (n : ℕ) (target : Fin n) (x : Fin n → Bool) :
    (QuantumInformation.bitsFinEquiv n (QuantumInformation.bitFlip target x)).val =
      (QuantumInformation.bitsFinEquiv n x).val ^^^ 2 ^ target.val := by
  have h1 : (QuantumInformation.bitsFinEquiv n (QuantumInformation.bitFlip target x)).val < 2 ^ n :=
    (QuantumInformation.bitsFinEquiv n _).isLt
  have h2 : (QuantumInformation.bitsFinEquiv n x).val ^^^ 2 ^ target.val < 2 ^ n :=
    Nat.xor_lt_two_pow (QuantumInformation.bitsFinEquiv n x).isLt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) target.isLt)
  rw [← sum_bitVal_two_pow n _ h1, ← sum_bitVal_two_pow n _ h2]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqn : q < n := Finset.mem_range.mp hq
  congr 1
  rw [bitVal_xor_two_pow, bitVal_bitsFinEquiv n (QuantumInformation.bitFlip target x) ⟨q, hqn⟩,
    bitVal_bitsFinEquiv n x ⟨q, hqn⟩]
  by_cases hqt : q = target.val
  · have hqeq : (⟨q, hqn⟩ : Fin n) = target := Fin.ext hqt
    rw [hqeq, QuantumInformation.bitFlip_same]
    cases x target <;> simp [hqt]
  · have hqne : (⟨q, hqn⟩ : Fin n) ≠ target := fun h ↦ hqt (congrArg Fin.val h)
    rw [QuantumInformation.bitFlip_ne x hqne]
    simp [hqt]

/-- Bridge between `mcxGate n target ctrlVal` and `QuantumInformation.multiControlledX` on
computational basis kets via `QuantumInformation.bitsFinEquiv n` (`fig:shift_circuit`). -/
theorem mcxGate_mulVec_bitsFinEquiv (n : ℕ) (target : Fin n) (ctrlVal : Bool)
    (x y : Fin n → Bool)
    (hp : target ∉ (if ctrlVal then
      Finset.univ.filter (fun q : Fin n ↦ q.val < target.val) else ∅))
    (hn : target ∉ (if ctrlVal then
      ∅ else Finset.univ.filter (fun q : Fin n ↦ q.val < target.val))) :
    (mcxGate n target ctrlVal *ᵥ
        fun k ↦ if k = QuantumInformation.bitsFinEquiv n x then 1 else 0)
      (QuantumInformation.bitsFinEquiv n y) =
    (QuantumInformation.multiControlledX hp hn (QuantumInformation.ket x)).ofLp y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (QuantumInformation.bitsFinEquiv n x)
    (fun k _ hk ↦ by simp [hk])
    (fun hx ↦ absurd (Finset.mem_univ _) hx)]
  simp only [↓reduceIte, mul_one, mcxGate, Matrix.of_apply,
    QuantumInformation.multiControlledX_ket, QuantumInformation.ket_apply,
    QuantumInformation.ctrlFlipEquiv_apply]
  have hctrl :
      (∀ q < target.val,
        bitVal (QuantumInformation.bitsFinEquiv n x).val q = (if ctrlVal then 1 else 0)) ↔
      QuantumInformation.ctrlCond
        (if ctrlVal then Finset.univ.filter (fun q : Fin n ↦ q.val < target.val) else ∅)
        (if ctrlVal then ∅ else Finset.univ.filter (fun q : Fin n ↦ q.val < target.val))
        x = true := by
    rw [QuantumInformation.ctrlCond_eq_true]
    cases ctrlVal <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, true_and, and_true, Finset.mem_filter,
      Finset.mem_univ, true_and]
    · constructor <;> intro h q hq
      · have hbv := h q.val hq
        rw [bitVal_bitsFinEquiv] at hbv
        cases hxq : x q <;> simp [hxq] at hbv ⊢
      · have hxq := h ⟨q, lt_trans hq target.isLt⟩ hq
        rw [show q = (⟨q, lt_trans hq target.isLt⟩ : Fin n).val from rfl, bitVal_bitsFinEquiv]
        simp [hxq]
    · constructor <;> intro h q hq
      · have hbv := h q.val hq
        rw [bitVal_bitsFinEquiv] at hbv
        cases hxq : x q <;> simp [hxq] at hbv ⊢
      · have hxq := h ⟨q, lt_trans hq target.isLt⟩ hq
        rw [show q = (⟨q, lt_trans hq target.isLt⟩ : Fin n).val from rfl, bitVal_bitsFinEquiv]
        simp [hxq]
  congr 1
  by_cases h1 : ∀ q < target.val,
      bitVal (QuantumInformation.bitsFinEquiv n x).val q = (if ctrlVal then 1 else 0)
  · have h2 := hctrl.mp h1
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
      ← bitsFinEquiv_bitFlip n target x, ← Fin.ext_iff,
      (QuantumInformation.bitsFinEquiv n).injective.eq_iff]
  · have h2 := mt hctrl.mpr h1
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
      ← Fin.ext_iff, (QuantumInformation.bitsFinEquiv n).injective.eq_iff]

/-- Single multi-controlled-$X$ gate operation for wire `target` in the ripple-carry shift
cascade (`fig:shift_circuit`). -/
def shiftGateOp (n : ℕ) (ctrlVal : Bool) (target : Fin n) :
    QuantumInformation.QuantumGateOp n :=
  .mcx
    (if ctrlVal then Finset.univ.filter (fun q : Fin n ↦ q.val < target.val) else ∅)
    (if ctrlVal then ∅ else Finset.univ.filter (fun q : Fin n ↦ q.val < target.val))
    target (by cases ctrlVal <;> simp) (by cases ctrlVal <;> simp)

/-- Left-to-right `QuantumGateOp` gate list realizing the $n$-qubit cyclic left shift $L$
(`fig:shift_circuit`). -/
def leftShiftGateList (n : ℕ) : List (QuantumInformation.QuantumGateOp n) :=
  (List.ofFn (fun q : Fin n ↦ shiftGateOp n true q)).reverse

/-- Left-to-right `QuantumGateOp` gate list realizing the $n$-qubit cyclic right shift $R$
(`fig:shift_circuit`). -/
def rightShiftGateList (n : ℕ) : List (QuantumInformation.QuantumGateOp n) :=
  (List.ofFn (fun q : Fin n ↦ shiftGateOp n false q)).reverse

theorem leftShiftGateList_length (n : ℕ) : (leftShiftGateList n).length = n := by
  simp [leftShiftGateList]

theorem rightShiftGateList_length (n : ℕ) : (rightShiftGateList n).length = n := by
  simp [rightShiftGateList]

private theorem countMCX_map_shiftGateOp (n : ℕ) (ctrlVal : Bool) (l : List (Fin n)) :
    QuantumInformation.countMCX (l.map (shiftGateOp n ctrlVal)) = l.length := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, shiftGateOp, QuantumInformation.countMCX_cons_mcx,
      List.length_cons]
    exact congrArg (· + 1) ih

theorem leftShiftGateList_countMCX (n : ℕ) :
    QuantumInformation.countMCX (leftShiftGateList n) = n := by
  have h : leftShiftGateList n = (List.finRange n).reverse.map (shiftGateOp n true) := by
    simp [leftShiftGateList, List.ofFn_eq_map, List.map_reverse]
  rw [h, countMCX_map_shiftGateOp, List.length_reverse, List.length_finRange]

theorem rightShiftGateList_countMCX (n : ℕ) :
    QuantumInformation.countMCX (rightShiftGateList n) = n := by
  have h : rightShiftGateList n = (List.finRange n).reverse.map (shiftGateOp n false) := by
    simp [rightShiftGateList, List.ofFn_eq_map, List.map_reverse]
  rw [h, countMCX_map_shiftGateOp, List.length_reverse, List.length_finRange]

private theorem circuitUnitary_reverse_map_shiftGateOp (n : ℕ) (ctrlVal : Bool)
    (l : List (Fin n)) (x y : Fin n → Bool) :
    (QuantumInformation.circuitUnitary (l.reverse.map (shiftGateOp n ctrlVal))
        (QuantumInformation.ket x)).ofLp y =
      ((l.map (fun q ↦ mcxGate n q ctrlVal)).prod *ᵥ
          Pi.single (M := fun _ ↦ ℂ) (QuantumInformation.bitsFinEquiv n x) 1)
        (QuantumInformation.bitsFinEquiv n y) := by
  induction l generalizing x y with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, QuantumInformation.circuitUnitary_nil,
      LinearIsometryEquiv.coe_refl, id_eq, QuantumInformation.ket_apply, List.prod_nil,
      Matrix.one_mulVec, Pi.single_apply, (QuantumInformation.bitsFinEquiv n).injective.eq_iff]
  | cons q qs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_cons,
      ← Matrix.mulVec_mulVec]
    rw [QuantumInformation.circuitUnitary_append, LinearIsometryEquiv.trans_apply,
      QuantumInformation.circuitUnitary_ket]
    set x' := QuantumInformation.circuitEquiv (qs.reverse.map (shiftGateOp n ctrlVal)) x
    have hvec :
        ((qs.map (fun r ↦ mcxGate n r ctrlVal)).prod *ᵥ
            Pi.single (M := fun _ ↦ ℂ) (QuantumInformation.bitsFinEquiv n x) 1) =
          fun k ↦ if k = QuantumInformation.bitsFinEquiv n x' then 1 else 0 := by
      ext k
      obtain ⟨z, rfl⟩ := (QuantumInformation.bitsFinEquiv n).surjective k
      rw [← ih x z, QuantumInformation.circuitUnitary_ket, QuantumInformation.ket_apply]
      simp only [(QuantumInformation.bitsFinEquiv n).injective.eq_iff]
      rfl
    rw [hvec]
    simp only [QuantumInformation.circuitUnitary_cons, LinearIsometryEquiv.trans_apply,
      QuantumInformation.circuitUnitary_nil, LinearIsometryEquiv.coe_refl, id_eq,
      QuantumInformation.gateOpUnitary_mcx, shiftGateOp]
    exact (mcxGate_mulVec_bitsFinEquiv n q ctrlVal x' y _ _).symm

/-- `circuitUnitary (leftShiftGateList n)` agrees entrywise via `bitsFinEquiv n` with
`leftShiftMatC n` (`fig:shift_circuit`). -/
theorem circuitUnitary_leftShiftGateList_apply (n : ℕ) (x y : Fin n → Bool) :
    (QuantumInformation.circuitUnitary (leftShiftGateList n)
        (QuantumInformation.ket x)).ofLp y =
      (leftShiftMatC n *ᵥ
          Pi.single (M := fun _ ↦ ℂ) (QuantumInformation.bitsFinEquiv n x) 1)
        (QuantumInformation.bitsFinEquiv n y) := by
  have h1 : leftShiftGateList n = (List.finRange n).reverse.map (shiftGateOp n true) := by
    simp [leftShiftGateList, List.ofFn_eq_map, List.map_reverse]
  have h2 : leftShiftMatC n =
      ((List.finRange n).map (fun q ↦ mcxGate n q true)).prod := by
    rw [leftShiftMatC_eq_prod_mcx, List.ofFn_eq_map]
  rw [h1, h2]
  exact circuitUnitary_reverse_map_shiftGateOp n true (List.finRange n) x y

/-- `circuitUnitary (rightShiftGateList n)` agrees entrywise via `bitsFinEquiv n` with
`rightShiftMatC n` (`fig:shift_circuit`). -/
theorem circuitUnitary_rightShiftGateList_apply (n : ℕ) (x y : Fin n → Bool) :
    (QuantumInformation.circuitUnitary (rightShiftGateList n)
        (QuantumInformation.ket x)).ofLp y =
      (rightShiftMatC n *ᵥ
          Pi.single (M := fun _ ↦ ℂ) (QuantumInformation.bitsFinEquiv n x) 1)
        (QuantumInformation.bitsFinEquiv n y) := by
  have h1 : rightShiftGateList n = (List.finRange n).reverse.map (shiftGateOp n false) := by
    simp [rightShiftGateList, List.ofFn_eq_map, List.map_reverse]
  have h2 : rightShiftMatC n =
      ((List.finRange n).map (fun q ↦ mcxGate n q false)).prod := by
    rw [rightShiftMatC_eq_prod_mcx, List.ofFn_eq_map]
  rw [h1, h2]
  exact circuitUnitary_reverse_map_shiftGateOp n false (List.finRange n) x y

end Papers.arxiv_2602_10589
