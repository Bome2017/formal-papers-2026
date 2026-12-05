module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Denisov, "Convergence of sparse
   square-summable NLFT", arXiv:2606.06661 (2026-06-08), https://arxiv.org/abs/2606.06661.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Algebraic Setup for $\mathrm{SU}(1,1)$ and $\mathrm{SU}(2)$ NLFT

Formalization of the definitions, transfer-matrix recursions, algebraic identities, and lacunary
sequence setup from Sections 1–2 of Sergey A. Denisov,
*Convergence of sparse square-summable NLFT* (`arXiv:2606.06661`,
`NLFT-sparse-corrected.tex`).

## Main declarations

* **Truncation, involution, and transfer products**: `truncSeq`,
  `starInvolution`, `transferProd` with evaluation, recursion,
  identity, splitting, determinant, and transpose APIs.
* **$\mathrm{SU}(1,1)$ NLFT**: `su11Step`, `su11Transfer`,
  `su11A`, `su11B`, `su11Nlft`, entry
  symmetries, unit-determinant and circle norm identities, one-sided reduction, and bilateral
  factorization.
* **Unnormalized recursion and $\mathrm{SU}(2)$ NLFT**: `unnormStep`,
  `unnormTransfer`, `unnormA`, `unnormB`,
  `unnormAStar`, `su2Step`, `su2Transfer`,
  `su2A`, `su2B`, `su2Nlft`, circle norm
  identity, and normalized-to-unnormalized product identities.
* **Lacunary and sparse sequences**: `IsLacunarySeq`,
  `sparseSeq`, growth, strict monotonicity, injectivity, and evaluation APIs.

## Source correspondence

* `NLFT-sparse-corrected.tex`:
  - Truncation `F^{\langle N \rangle}`, recursion `\label{rec5}`, involution `\label{oper1}`,
    circle identity `\label{susu}`, and $\mathrm{SU}(1,1)$ NLFT (`lines 143–190`):
    `truncSeq`, `starInvolution`, `su11Step`,
    `su11Transfer`, `su11A`, `su11B`,
    `su11Nlft`, `norm_sq_su11A_eq`.
  - Lacunary condition `\label{spar}` and sparse sequence (`lines 193–197`):
    `IsLacunarySeq`, `sparseSeq`.
  - Unnormalized recursion `\label{rec8}` and product relation (`lines 219–235`):
    `unnormStep`, `unnormTransfer`, `unnormA`,
    `unnormB`, `unnormAStar`,
    `su11Transfer_eq_prod_smul_unnormTransfer`.
  - $\mathrm{SU}(2)$ recursion `\label{rec6}` and $\mathrm{SU}(2)$ NLFT (`lines 318–346`):
    `su2Step`, `su2Transfer`, `su2A`,
    `su2B`, `su2Nlft`,
    `norm_sq_su2A_add_norm_sq_su2B`,
    `su2Transfer_eq_prod_smul_unnormTransfer`.
-/

@[expose] public section

namespace Papers.arxiv_2606_06661

/-! ### Section 1: Truncation, Star Involution, and Generic Matrix Recursion -/

section TruncAndStar

/-- Compactly supported truncation `F^{\langle N \rangle}` of a two-sided complex sequence `F`,
retaining terms with `|n| ≤ N` and setting all other terms to `0`. -/
def truncSeq (F : ℤ → ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if n.natAbs ≤ N then F n else 0

/-- Definitional equation for `truncSeq`. -/
theorem truncSeq_def (F : ℤ → ℂ) (N : ℕ) (n : ℤ) :
    truncSeq F N n = if n.natAbs ≤ N then F n else 0 := rfl

@[simp]
theorem truncSeq_of_le {F : ℤ → ℂ} {N : ℕ} {n : ℤ} (hn : n.natAbs ≤ N) :
    truncSeq F N n = F n := by
  simp [truncSeq, hn]

@[simp]
theorem truncSeq_of_gt {F : ℤ → ℂ} {N : ℕ} {n : ℤ} (hn : N < n.natAbs) :
    truncSeq F N n = 0 := by
  simp [truncSeq, not_le_of_gt hn]

theorem norm_truncSeq_le (F : ℤ → ℂ) (N : ℕ) (n : ℤ) :
    ‖truncSeq F N n‖ ≤ ‖F n‖ := by
  by_cases hn : n.natAbs ≤ N
  · simp [hn]
  · simp [Nat.lt_of_not_ge hn]

theorem norm_truncSeq_lt_one {F : ℤ → ℂ} (hF : ∀ k, ‖F k‖ < 1) (N : ℕ) (n : ℤ) :
    ‖truncSeq F N n‖ < 1 :=
  (norm_truncSeq_le F N n).trans_lt (hF n)

/-- The star involution `f^{(*)}(z) = \overline{f(\bar{z}^{-1})}` on complex functions. -/
noncomputable def starInvolution (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (f (starRingEnd ℂ z)⁻¹)

/-- Definitional equation for `starInvolution`. -/
theorem starInvolution_def (f : ℂ → ℂ) (z : ℂ) :
    starInvolution f z = starRingEnd ℂ (f (starRingEnd ℂ z)⁻¹) := rfl

@[simp]
theorem starInvolution_circle (f : ℂ → ℂ) (z : Circle) :
    starInvolution f (z : ℂ) = starRingEnd ℂ (f (z : ℂ)) := by
  have hz : (starRingEnd ℂ (z : ℂ))⁻¹ = (z : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
  rw [starInvolution_def, hz]

/-- Involution property of `starInvolution` away from `0`. -/
theorem starInvolution_starInvolution (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    starInvolution (starInvolution f) z = f z := by
  have hz' : ((starRingEnd ℂ ((starRingEnd ℂ z)⁻¹))⁻¹) = z := by
    rw [map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc
      z⁻¹⁻¹ = (z * z⁻¹) * z⁻¹⁻¹ := by rw [mul_inv_cancel₀ hz, one_mul]
      _ = z := by rw [mul_assoc, mul_inv_cancel₀ (inv_ne_zero hz), mul_one]
  simp only [starInvolution_def, RingHomCompTriple.comp_apply, RingHom.id_apply, hz']

@[simp]
theorem starInvolution_const (c : ℂ) (z : ℂ) :
    starInvolution (fun _ ↦ c) z = starRingEnd ℂ c := rfl

@[simp]
theorem starInvolution_add (f g : ℂ → ℂ) (z : ℂ) :
    starInvolution (fun w ↦ f w + g w) z = starInvolution f z + starInvolution g z := by
  simp [starInvolution_def]

@[simp]
theorem starInvolution_neg (f : ℂ → ℂ) (z : ℂ) :
    starInvolution (fun w ↦ -f w) z = -starInvolution f z := by
  simp [starInvolution_def]

@[simp]
theorem starInvolution_sub (f g : ℂ → ℂ) (z : ℂ) :
    starInvolution (fun w ↦ f w - g w) z = starInvolution f z - starInvolution g z := by
  simp [starInvolution_def]

@[simp]
theorem starInvolution_mul (f g : ℂ → ℂ) (z : ℂ) :
    starInvolution (fun w ↦ f w * g w) z = starInvolution f z * starInvolution g z := by
  simp [starInvolution_def]

@[simp]
theorem starInvolution_zpow (n : ℤ) (z : ℂ) :
    starInvolution (fun w ↦ w ^ n) z = z ^ (-n) := by
  simp [starInvolution_def, map_zpow₀, map_inv₀, zpow_neg]

end TruncAndStar

section TransferProd

open scoped Matrix

/-- Ordered left-multiplication transfer product `M n * M (n - 1) * ... * M a`, returning `1`
when `n < a`. -/
def transferProd (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Nat.rec 1 (fun k acc ↦ M (a + k) * acc) (n + 1 - a).toNat

@[simp]
theorem transferProd_lt (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) {a n : ℤ} (hn : n < a) :
    transferProd M a n = 1 := by
  have h0 : (n + 1 - a).toNat = 0 := Int.toNat_of_nonpos (by linarith)
  simp [transferProd, h0]

/-- Recursive step for `transferProd`: for `a ≤ n`,
`transferProd M a n = M n * transferProd M a (n - 1)`. -/
theorem transferProd_rec (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) {a n : ℤ} (hn : a ≤ n) :
    transferProd M a n = M n * transferProd M a (n - 1) := by
  have h1 : (n + 1 - a).toNat = (n - a).toNat + 1 := by
    have : n + 1 - a = (n - a) + 1 := by ring
    rw [this, Int.toNat_add (sub_nonneg.mpr hn) zero_le_one]
    rfl
  have h2 : (n - 1 + 1 - a).toNat = (n - a).toNat := by ring_nf
  have h3 : a + ((n - a).toNat : ℤ) = n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn)]
    ring
  rw [transferProd, h1]
  change M (a + ((n - a).toNat : ℤ)) *
      Nat.rec 1 (fun k acc ↦ M (a + k) * acc) (n - a).toNat =
    M n * Nat.rec 1 (fun k acc ↦ M (a + k) * acc) (n - 1 + 1 - a).toNat
  rw [h3, ← h2]

theorem transferProd_self (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℤ) :
    transferProd M a a = M a := by
  rw [transferProd_rec M le_rfl, transferProd_lt M (by linarith), Matrix.mul_one]

private theorem transferProd_congr_aux {M₁ M₂ : ℤ → Matrix (Fin 2) (Fin 2) ℂ} (a : ℤ) :
    ∀ d : ℕ, ∀ n : ℤ, (n + 1 - a).toNat = d →
      (∀ k, a ≤ k → k ≤ n → M₁ k = M₂ k) →
      transferProd M₁ a n = transferProd M₂ a n
  | 0, n, hd, _ => by
    have hn : n < a := by
      have : n + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd
      linarith
    rw [transferProd_lt M₁ hn, transferProd_lt M₂ hn]
  | d + 1, n, hd, h => by
    have hn : a ≤ n := by omega
    have hsub : (n - 1 + 1 - a).toNat = d := by omega
    rw [transferProd_rec M₁ hn, transferProd_rec M₂ hn, h n hn le_rfl,
      transferProd_congr_aux a d (n - 1) hsub fun m hm1 hm2 ↦ h m hm1 (hm2.trans (by linarith))]

theorem transferProd_congr {M₁ M₂ : ℤ → Matrix (Fin 2) (Fin 2) ℂ} {a n : ℤ}
    (h : ∀ k, a ≤ k → k ≤ n → M₁ k = M₂ k) :
    transferProd M₁ a n = transferProd M₂ a n :=
  transferProd_congr_aux a (n + 1 - a).toNat n rfl h

private theorem transferProd_one_aux (a : ℤ) :
    ∀ d : ℕ, ∀ n : ℤ, (n + 1 - a).toNat = d →
      transferProd (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) a n = 1
  | 0, n, hd => by
    have hn : n < a := by
      have : n + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd
      linarith
    exact transferProd_lt _ hn
  | d + 1, n, hd => by
    have hn : a ≤ n := by omega
    rw [transferProd_rec _ hn, Matrix.one_mul]
    exact transferProd_one_aux a d (n - 1) (by omega)

/-- If `M k = 1` for all `k` with `a ≤ k ≤ n`, then `transferProd M a n = 1`. -/
theorem transferProd_of_eq_one {M : ℤ → Matrix (Fin 2) (Fin 2) ℂ} {a n : ℤ}
    (h : ∀ k, a ≤ k → k ≤ n → M k = 1) :
    transferProd M a n = 1 := by
  rw [transferProd_congr (M₂ := fun _ ↦ 1) h]
  exact transferProd_one_aux a (n + 1 - a).toNat n rfl

private theorem transferProd_split_aux (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℤ)
    (hab : a - 1 ≤ b) :
    ∀ d : ℕ, ∀ n : ℤ, (n - b).toNat = d → b ≤ n →
      transferProd M a n = transferProd M (b + 1) n * transferProd M a b
  | 0, n, hd, hbn => by
    have hnb : n ≤ b := by omega
    have heq : n = b := le_antisymm hnb hbn
    subst heq
    rw [transferProd_lt M (a := n + 1) (n := n) (by linarith), Matrix.one_mul]
  | d + 1, n, hd, _ => by
    have hbn' : b ≤ n - 1 := by omega
    have han : a ≤ n := by linarith
    have hbn1 : b + 1 ≤ n := by linarith
    rw [transferProd_rec M han, transferProd_rec M hbn1,
      transferProd_split_aux M a b hab d (n - 1) (by omega) hbn', Matrix.mul_assoc]

/-- Splitting `transferProd` at an intermediate index `b` with `a - 1 ≤ b ≤ n`:
`transferProd M a n = transferProd M (b + 1) n * transferProd M a b`. -/
theorem transferProd_split (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) {a b n : ℤ}
    (hab : a - 1 ≤ b) (hbn : b ≤ n) :
    transferProd M a n = transferProd M (b + 1) n * transferProd M a b :=
  transferProd_split_aux M a b hab (n - b).toNat n rfl hbn

private theorem transferProd_rec_left (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) {a n : ℤ}
    (hn : a ≤ n) :
    transferProd M a n = transferProd M (a + 1) n * M a := by
  rw [transferProd_split M (b := a) (by linarith) hn, transferProd_self]

private theorem transferProd_transpose_aux (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ d : ℕ, ∀ a n : ℤ, (n + 1 - a).toNat = d →
      (transferProd M a n)ᵀ = transferProd (fun k ↦ (M (-k))ᵀ) (-n) (-a)
  | 0, a, n, hd => by
    have hn : n < a := by
      have : n + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd
      linarith
    rw [transferProd_lt M hn, Matrix.transpose_one, transferProd_lt _ (by linarith)]
  | d + 1, a, n, hd => by
    have hn : a ≤ n := by omega
    rw [transferProd_rec M hn, Matrix.transpose_mul,
      transferProd_transpose_aux M d a (n - 1) (by omega)]
    have hstep : (-n : ℤ) ≤ -a := by linarith
    rw [transferProd_rec_left (fun k ↦ (M (-k))ᵀ) hstep, neg_neg]
    have hidx : (-n + 1 : ℤ) = -(n - 1) := by ring
    rw [hidx]

/-- Transposing `transferProd` reverses the factor order and negates indices:
`(transferProd M a n)ᵀ = transferProd (fun k ↦ (M (-k))ᵀ) (-n) (-a)`. -/
theorem transferProd_transpose (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a n : ℤ) :
    (transferProd M a n)ᵀ = transferProd (fun k ↦ (M (-k))ᵀ) (-n) (-a) :=
  transferProd_transpose_aux M (n + 1 - a).toNat a n rfl

private theorem transferProd_smul_aux (r : ℤ → ℂ) (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℤ) :
    ∀ d : ℕ, ∀ n : ℤ, (n + 1 - a).toNat = d →
      transferProd (fun k ↦ r k • M k) a n = (∏ k ∈ Finset.Icc a n, r k) • transferProd M a n
  | 0, n, hd => by
    have hn : n < a := by
      have : n + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd
      linarith
    have hemp : Finset.Icc a n = ∅ := Finset.Icc_eq_empty (not_le.mpr hn)
    rw [transferProd_lt _ hn, transferProd_lt M hn, hemp, Finset.prod_empty, one_smul]
  | d + 1, n, hd => by
    have hn : a ≤ n := by omega
    rw [transferProd_rec _ hn, transferProd_rec M hn,
      transferProd_smul_aux r M a d (n - 1) (by omega), Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hIcc : Finset.Icc a n = insert n (Finset.Icc a (n - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n ∉ Finset.Icc a (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot]

theorem transferProd_smul (r : ℤ → ℂ) (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a n : ℤ) :
    transferProd (fun k ↦ r k • M k) a n = (∏ k ∈ Finset.Icc a n, r k) • transferProd M a n :=
  transferProd_smul_aux r M a (n + 1 - a).toNat n rfl

private theorem det_transferProd_aux (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℤ) :
    ∀ d : ℕ, ∀ n : ℤ, (n + 1 - a).toNat = d →
      (transferProd M a n).det = ∏ k ∈ Finset.Icc a n, (M k).det
  | 0, n, hd => by
    have hn : n < a := by
      have : n + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd
      linarith
    have hemp : Finset.Icc a n = ∅ := Finset.Icc_eq_empty (not_le.mpr hn)
    rw [transferProd_lt M hn, Matrix.det_one, hemp, Finset.prod_empty]
  | d + 1, n, hd => by
    have hn : a ≤ n := by omega
    rw [transferProd_rec M hn, Matrix.det_mul, det_transferProd_aux M a d (n - 1) (by omega)]
    have hIcc : Finset.Icc a n = insert n (Finset.Icc a (n - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n ∉ Finset.Icc a (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot]

theorem det_transferProd (M : ℤ → Matrix (Fin 2) (Fin 2) ℂ) (a n : ℤ) :
    (transferProd M a n).det = ∏ k ∈ Finset.Icc a n, (M k).det :=
  det_transferProd_aux M a (n + 1 - a).toNat n rfl

end TransferProd

/-! ### Section 2: The $\mathrm{SU}(1,1)$ Nonlinear Fourier Transform -/

section SU11

open scoped Matrix

/-- Single-step $\mathrm{SU}(1,1)$ transfer matrix at index `n` with coefficient `c` and spectral
parameter `z`:
`(1 - ‖c‖ ^ 2)⁻¹/² * [[1, starRingEnd ℂ c * z ^ (-n)], [c * z ^ n, 1]]`. -/
noncomputable def su11Step (c : ℂ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) •
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => starRingEnd ℂ c * z ^ (-n)
      | 1, 0 => c * z ^ n
      | 1, 1 => 1

/-- Definitional equation for `su11Step`. -/
theorem su11Step_def (c : ℂ) (n : ℤ) (z : ℂ) :
    su11Step c n z =
      ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 1
          | 0, 1 => starRingEnd ℂ c * z ^ (-n)
          | 1, 0 => c * z ^ n
          | 1, 1 => 1 := rfl

@[simp]
theorem su11Step_zero (n : ℤ) (z : ℂ) : su11Step 0 n z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su11Step_def]

@[simp]
theorem su11Step_apply_00 (c : ℂ) (n : ℤ) (z : ℂ) :
    su11Step c n z 0 0 = ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) := by
  simp [su11Step_def]

@[simp]
theorem su11Step_apply_01 (c : ℂ) (n : ℤ) (z : ℂ) :
    su11Step c n z 0 1 = ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) * (starRingEnd ℂ c * z ^ (-n)) := by
  simp [su11Step_def]

@[simp]
theorem su11Step_apply_10 (c : ℂ) (n : ℤ) (z : ℂ) :
    su11Step c n z 1 0 = ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) * (c * z ^ n) := by
  simp [su11Step_def]

@[simp]
theorem su11Step_apply_11 (c : ℂ) (n : ℤ) (z : ℂ) :
    su11Step c n z 1 1 = ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) := by
  simp [su11Step_def]

@[simp]
theorem det_su11Step {c : ℂ} (hc : ‖c‖ < 1) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (su11Step c n z).det = 1 := by
  have h1c : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hsq : Real.sqrt (1 - ‖c‖ ^ 2) ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h1c.le
  rw [Matrix.det_fin_two]
  simp only [su11Step_apply_00, su11Step_apply_01, su11Step_apply_10, su11Step_apply_11]
  have hzp : z ^ (-n) * z ^ n = 1 := by
    rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
  have hcc : starRingEnd ℂ c * c = (‖c‖ ^ 2 : ℂ) := by
    simp [RCLike.conj_mul]
  have hnorm_sq : ((Real.sqrt (1 - ‖c‖ ^ 2) : ℂ)) ^ 2 = 1 - (‖c‖ ^ 2 : ℂ) := by
    exact_mod_cast hsq
  calc
    ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) -
        ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) * (starRingEnd ℂ c * z ^ (-n)) *
          (((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ) * (c * z ^ n))
      = (((Real.sqrt (1 - ‖c‖ ^ 2) : ℂ) ^ 2)⁻¹) *
          (1 - (starRingEnd ℂ c * c) * (z ^ (-n) * z ^ n)) := by
        ring
    _ = (1 - (‖c‖ ^ 2 : ℂ))⁻¹ * (1 - (‖c‖ ^ 2 : ℂ)) := by
        rw [hnorm_sq, hcc, hzp, mul_one]
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast h1c.ne')

theorem su11Step_starInvolution_entries (c : ℂ) (n : ℤ) (z : ℂ) :
    starInvolution (fun w ↦ su11Step c n w 0 0) z = su11Step c n z 1 1 ∧
      starInvolution (fun w ↦ su11Step c n w 1 0) z = su11Step c n z 0 1 ∧
      starInvolution (fun w ↦ su11Step c n w 0 1) z = su11Step c n z 1 0 ∧
      starInvolution (fun w ↦ su11Step c n w 1 1) z = su11Step c n z 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [starInvolution_def, Complex.conj_ofReal]
  · simp [su11Step_apply_10, su11Step_apply_01, starInvolution_def, zpow_neg]
  · simp [su11Step_apply_01, su11Step_apply_10, starInvolution_def, zpow_neg]
  · simp [starInvolution_def, Complex.conj_ofReal]

/-- Transfer matrix `\widetilde X_n(z, F^{\langle N \rangle})` for the truncated
$\mathrm{SU}(1,1)$ recursion (`\ref{rec5}`). -/
noncomputable def su11Transfer (F : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  transferProd (fun k ↦ su11Step (truncSeq F N k) k z) (-(N : ℤ)) n

/-- Upper-left entry `\frak{a}_n(z, F^{\langle N \rangle})` of `su11Transfer`. -/
noncomputable def su11A (F : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  su11Transfer F N n z 0 0

/-- Lower-left entry `\frak{b}_n(z, F^{\langle N \rangle})` of `su11Transfer`. -/
noncomputable def su11B (F : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  su11Transfer F N n z 1 0

/-- The truncated $\mathrm{SU}(1,1)$ nonlinear Fourier transform `(a(z), b(z))` at `n = N`. -/
noncomputable def su11Nlft (F : ℤ → ℂ) (N : ℕ) (z : ℂ) : ℂ × ℂ :=
  (su11A F N N z, su11B F N N z)

/-- Definitional equation for `su11Transfer`. -/
theorem su11Transfer_def (F : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    su11Transfer F N n z =
      transferProd (fun k ↦ su11Step (truncSeq F N k) k z) (-(N : ℤ)) n := rfl

/-- Definitional equation for `su11A`. -/
theorem su11A_def (F : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    su11A F N n z = su11Transfer F N n z 0 0 := rfl

/-- Definitional equation for `su11B`. -/
theorem su11B_def (F : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    su11B F N n z = su11Transfer F N n z 1 0 := rfl

/-- Definitional equation for `su11Nlft`. -/
theorem su11Nlft_def (F : ℤ → ℂ) (N : ℕ) (z : ℂ) :
    su11Nlft F N z = (su11A F N N z, su11B F N N z) := rfl

theorem su11Transfer_lt_neg (F : ℤ → ℂ) (N : ℕ) {n : ℤ} (hn : n < -(N : ℤ)) (z : ℂ) :
    su11Transfer F N n z = 1 :=
  transferProd_lt _ hn

theorem su11Transfer_rec (F : ℤ → ℂ) (N : ℕ) {n : ℤ} (hn : -(N : ℤ) ≤ n) (z : ℂ) :
    su11Transfer F N n z = su11Step (truncSeq F N n) n z * su11Transfer F N (n - 1) z :=
  transferProd_rec _ hn

theorem su11Transfer_stabilize (F : ℤ → ℂ) (N : ℕ) {n : ℤ} (hn : (N : ℤ) ≤ n) (z : ℂ) :
    su11Transfer F N n z = su11Transfer F N N z := by
  have hsplit := transferProd_split (fun k ↦ su11Step (truncSeq F N k) k z)
    (a := -(N : ℤ)) (b := (N : ℤ)) (n := n) (by omega) hn
  have htail : transferProd (fun k ↦ su11Step (truncSeq F N k) k z) ((N : ℤ) + 1) n = 1 := by
    refine transferProd_of_eq_one fun k hk1 _ ↦ ?_
    have hgt : N < k.natAbs := by omega
    rw [truncSeq_of_gt hgt, su11Step_zero]
  rw [su11Transfer, hsplit, htail, Matrix.one_mul, su11Transfer]

private theorem transferProd_symm_aux (M : ℤ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (a : ℤ)
    (ε : ℂ) (hε : ε ^ 2 = 1)
    (hstep : ∀ k (z : ℂ), z ≠ 0 →
      starInvolution (fun w ↦ M k w 0 0) z = M k z 1 1 ∧
      ε * starInvolution (fun w ↦ M k w 1 0) z = M k z 0 1 ∧
      ε * starInvolution (fun w ↦ M k w 0 1) z = M k z 1 0 ∧
      starInvolution (fun w ↦ M k w 1 1) z = M k z 0 0) :
    ∀ d : ℕ, ∀ n : ℤ, (n + 1 - a).toNat = d → ∀ z : ℂ, z ≠ 0 →
      transferProd (fun k ↦ M k z) a n 0 1 =
        ε * starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a n 1 0) z ∧
      transferProd (fun k ↦ M k z) a n 1 1 =
        starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a n 0 0) z
  | 0, n, hd, z, _ => by
    have hn : n < a := by
      have : n + 1 - a ≤ 0 := Int.toNat_eq_zero.mp hd
      linarith
    have hlt : ∀ w, transferProd (fun k ↦ M k w) a n = 1 := fun w ↦ transferProd_lt _ hn
    simp [hlt, starInvolution_def]
  | d + 1, n, hd, z, hz => by
    have hn : a ≤ n := by omega
    have hrec : ∀ w, transferProd (fun k ↦ M k w) a n =
        M n w * transferProd (fun k ↦ M k w) a (n - 1) :=
      fun w ↦ transferProd_rec _ hn
    have ihz := transferProd_symm_aux M a ε hε hstep d (n - 1) (by omega) z hz
    have hs := hstep n z hz
    have hεc : ε * ε = 1 := by simpa [sq] using hε
    constructor
    · rw [hrec z, (Matrix.two_mul_expl _ _).2.1]
      simp_rw [hrec, (Matrix.two_mul_expl _ _).2.2.1]
      rw [starInvolution_add, starInvolution_mul, starInvolution_mul, ← hs.2.2.2, ← hs.2.1,
        ihz.1, ihz.2]
      ring
    · rw [hrec z, (Matrix.two_mul_expl _ _).2.2.2]
      simp_rw [hrec, (Matrix.two_mul_expl _ _).1]
      rw [starInvolution_add, starInvolution_mul, starInvolution_mul, ← hs.1, ← hs.2.2.1,
        ihz.1, ihz.2]
      calc
        ε * starInvolution (fun w ↦ M n w 0 1) z *
            (ε * starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 1 0) z) +
          starInvolution (fun w ↦ M n w 0 0) z *
            starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 0 0) z
          = (ε * ε) * (starInvolution (fun w ↦ M n w 0 1) z *
              starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 1 0) z) +
            starInvolution (fun w ↦ M n w 0 0) z *
              starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 0 0) z := by
          ring
        _ = starInvolution (fun w ↦ M n w 0 1) z *
              starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 1 0) z +
            starInvolution (fun w ↦ M n w 0 0) z *
              starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 0 0) z := by
          rw [hεc, one_mul]
        _ = starInvolution (fun w ↦ M n w 0 0) z *
              starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 0 0) z +
            starInvolution (fun w ↦ M n w 0 1) z *
              starInvolution (fun w ↦ transferProd (fun k ↦ M k w) a (n - 1) 1 0) z := by
          ring

theorem su11Transfer_entry_01 (F : ℤ → ℂ) (N : ℕ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    su11Transfer F N n z 0 1 = starInvolution (fun w ↦ su11B F N n w) z := by
  have h := (transferProd_symm_aux (fun k w ↦ su11Step (truncSeq F N k) k w) (-(N : ℤ)) 1
    (by norm_num) (fun k z _ ↦ by
      simpa [one_mul] using su11Step_starInvolution_entries (truncSeq F N k) k z)
    (n + 1 - (-(N : ℤ))).toNat n rfl z hz).1
  rw [one_mul] at h
  exact h

theorem su11Transfer_entry_11 (F : ℤ → ℂ) (N : ℕ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    su11Transfer F N n z 1 1 = starInvolution (fun w ↦ su11A F N n w) z :=
  (transferProd_symm_aux (fun k w ↦ su11Step (truncSeq F N k) k w) (-(N : ℤ)) 1
    (by norm_num) (fun k z _ ↦ by
      simpa [one_mul] using su11Step_starInvolution_entries (truncSeq F N k) k z)
    (n + 1 - (-(N : ℤ))).toNat n rfl z hz).2

theorem det_su11Transfer {F : ℤ → ℂ} (hF : ∀ k, ‖F k‖ < 1) (N : ℕ) (n : ℤ) {z : ℂ}
    (hz : z ≠ 0) :
    (su11Transfer F N n z).det = 1 := by
  rw [su11Transfer, det_transferProd]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  exact det_su11Step (norm_truncSeq_lt_one hF N k) k hz

/-- Unit-circle identity `‖su11A F N n z‖ ^ 2 = ‖su11B F N n z‖ ^ 2 + 1` (`\ref{susu}`). -/
theorem norm_sq_su11A_eq {F : ℤ → ℂ} (hF : ∀ k, ‖F k‖ < 1) (N : ℕ) (n : ℤ) (z : Circle) :
    ‖su11A F N n (z : ℂ)‖ ^ 2 = ‖su11B F N n (z : ℂ)‖ ^ 2 + 1 := by
  have hdet := det_su11Transfer hF N n z.coe_ne_zero
  rw [Matrix.det_fin_two] at hdet
  have h01 := su11Transfer_entry_01 F N n z.coe_ne_zero
  have h11 := su11Transfer_entry_11 F N n z.coe_ne_zero
  rw [starInvolution_circle] at h01 h11
  rw [h01, h11] at hdet
  change su11A F N n (z : ℂ) * starRingEnd ℂ (su11A F N n (z : ℂ)) -
      starRingEnd ℂ (su11B F N n (z : ℂ)) * su11B F N n (z : ℂ) = 1 at hdet
  rw [RCLike.mul_conj, RCLike.conj_mul] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.one_re] at hre
  have hre' : ‖su11A F N n (z : ℂ)‖ ^ 2 - ‖su11B F N n (z : ℂ)‖ ^ 2 = 1 := by
    simpa [← Complex.ofReal_pow] using hre
  linarith

theorem su11Transfer_one_sided_eq {F : ℤ → ℂ} (hF : ∀ k ≤ 0, F k = 0) (N : ℕ) (n : ℤ) (z : ℂ) :
    su11Transfer F N n z = transferProd (fun k ↦ su11Step (truncSeq F N k) k z) 1 n := by
  by_cases hn : n ≤ 0
  · have hleft : su11Transfer F N n z = 1 := by
      refine transferProd_of_eq_one fun k _ hkn ↦ ?_
      have hk0 : k ≤ 0 := hkn.trans hn
      by_cases hle : k.natAbs ≤ N
      · rw [truncSeq_of_le hle, hF k hk0, su11Step_zero]
      · rw [truncSeq_of_gt (Nat.lt_of_not_ge hle), su11Step_zero]
    have hright : transferProd (fun k ↦ su11Step (truncSeq F N k) k z) 1 n = 1 :=
      transferProd_lt _ (by linarith)
    rw [hleft, hright]
  · push Not at hn
    have hsplit := transferProd_split (fun k ↦ su11Step (truncSeq F N k) k z)
      (a := -(N : ℤ)) (b := 0) (n := n) (by omega) (by omega)
    have hzero : transferProd (fun k ↦ su11Step (truncSeq F N k) k z) (-(N : ℤ)) 0 = 1 := by
      refine transferProd_of_eq_one fun k _ hk0 ↦ ?_
      by_cases hle : k.natAbs ≤ N
      · rw [truncSeq_of_le hle, hF k hk0, su11Step_zero]
      · rw [truncSeq_of_gt (Nat.lt_of_not_ge hle), su11Step_zero]
    rw [su11Transfer, hsplit, hzero, Matrix.mul_one]
    rfl

end SU11

/-! ### Section 3: Unnormalized Recursion, $\mathrm{SU}(2)$ NLFT, and Bilateral Splitting -/

section UnnormAndSU2

open scoped Matrix

/-- Unnormalized step matrix with sign parameter `ε : ℂ` (typically `1` for $\mathrm{SU}(1,1)$
or `-1` for $\mathrm{SU}(2)$):
`[[1, ε * starRingEnd ℂ c * z ^ (-n)], [c * z ^ n, 1]]`. -/
noncomputable def unnormStep (ε : ℂ) (c : ℂ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => ε * starRingEnd ℂ c * z ^ (-n)
    | 1, 0 => c * z ^ n
    | 1, 1 => 1

/-- Definitional equation for `unnormStep`. -/
theorem unnormStep_def (ε c : ℂ) (n : ℤ) (z : ℂ) :
    unnormStep ε c n z =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => ε * starRingEnd ℂ c * z ^ (-n)
        | 1, 0 => c * z ^ n
        | 1, 1 => 1 := rfl

@[simp]
theorem unnormStep_zero (ε : ℂ) (n : ℤ) (z : ℂ) : unnormStep ε 0 n z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unnormStep_def]

@[simp]
theorem unnormStep_apply_00 (ε c : ℂ) (n : ℤ) (z : ℂ) : unnormStep ε c n z 0 0 = 1 := by
  simp [unnormStep_def]

@[simp]
theorem unnormStep_apply_01 (ε c : ℂ) (n : ℤ) (z : ℂ) :
    unnormStep ε c n z 0 1 = ε * starRingEnd ℂ c * z ^ (-n) := by
  simp [unnormStep_def]

@[simp]
theorem unnormStep_apply_10 (ε c : ℂ) (n : ℤ) (z : ℂ) :
    unnormStep ε c n z 1 0 = c * z ^ n := by
  simp [unnormStep_def]

@[simp]
theorem unnormStep_apply_11 (ε c : ℂ) (n : ℤ) (z : ℂ) : unnormStep ε c n z 1 1 = 1 := by
  simp [unnormStep_def]

/-- Unnormalized transfer matrix `Y_n(z, F)` solving the recursion (`\ref{rec8}`) from `Y_0 = I`. -/
noncomputable def unnormTransfer (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  transferProd (fun k ↦ unnormStep ε (F k) k z) 1 n

/-- Upper-left entry `\widetilde{\frak{a}}_n(z, F)` of `unnormTransfer`. -/
noncomputable def unnormA (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  unnormTransfer ε F n z 0 0

/-- Lower-left entry `\widetilde{\frak{b}}_n(z, F)` of `unnormTransfer`. -/
noncomputable def unnormB (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  unnormTransfer ε F n z 1 0

/-- Star-involution `\widetilde{\frak{a}}_n^{(*)}(z, F)` of `unnormA`. -/
noncomputable def unnormAStar (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  starInvolution (unnormA ε F n) z

/-- Definitional equation for `unnormTransfer`. -/
theorem unnormTransfer_def (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    unnormTransfer ε F n z = transferProd (fun k ↦ unnormStep ε (F k) k z) 1 n := rfl

/-- Definitional equation for `unnormA`. -/
theorem unnormA_def (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    unnormA ε F n z = unnormTransfer ε F n z 0 0 := rfl

/-- Definitional equation for `unnormB`. -/
theorem unnormB_def (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    unnormB ε F n z = unnormTransfer ε F n z 1 0 := rfl

/-- Definitional equation for `unnormAStar`. -/
theorem unnormAStar_def (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : ℂ) :
    unnormAStar ε F n z = starInvolution (unnormA ε F n) z := rfl

@[simp]
theorem unnormTransfer_le_zero (ε : ℂ) (F : ℤ → ℂ) {n : ℤ} (hn : n ≤ 0) (z : ℂ) :
    unnormTransfer ε F n z = 1 :=
  transferProd_lt _ (by omega)

theorem unnormTransfer_rec (ε : ℂ) (F : ℤ → ℂ) {n : ℤ} (hn : 1 ≤ n) (z : ℂ) :
    unnormTransfer ε F n z = unnormStep ε (F n) n z * unnormTransfer ε F (n - 1) z :=
  transferProd_rec _ hn

theorem unnormTransfer_eq_prev_of_eq_zero (ε : ℂ) {F : ℤ → ℂ} {n : ℤ} (hn : 1 ≤ n)
    (hFn : F n = 0) (z : ℂ) :
    unnormTransfer ε F n z = unnormTransfer ε F (n - 1) z := by
  rw [unnormTransfer_rec ε F hn z, hFn, unnormStep_zero, Matrix.one_mul]

theorem unnormStep_starInvolution_entries {ε : ℝ} (hε : ε ^ 2 = 1) (c : ℂ) (n : ℤ) (z : ℂ) :
    starInvolution (fun w ↦ unnormStep (ε : ℂ) c n w 0 0) z = unnormStep (ε : ℂ) c n z 1 1 ∧
      (ε : ℂ) * starInvolution (fun w ↦ unnormStep (ε : ℂ) c n w 1 0) z =
        unnormStep (ε : ℂ) c n z 0 1 ∧
      (ε : ℂ) * starInvolution (fun w ↦ unnormStep (ε : ℂ) c n w 0 1) z =
        unnormStep (ε : ℂ) c n z 1 0 ∧
      starInvolution (fun w ↦ unnormStep (ε : ℂ) c n w 1 1) z =
        unnormStep (ε : ℂ) c n z 0 0 := by
  have hεc : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [starInvolution_def]
  · simp [unnormStep_apply_10, unnormStep_apply_01, starInvolution_def, zpow_neg, mul_assoc]
  · simp only [unnormStep_apply_01, unnormStep_apply_10, starInvolution_def, map_mul,
      Complex.conj_ofReal, map_zpow₀, map_inv₀, zpow_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    calc
      (ε : ℂ) * ((ε : ℂ) * c * (z⁻¹ ^ n)⁻¹) = ((ε : ℂ) * (ε : ℂ)) * (c * z ^ n) := by
        rw [inv_zpow, inv_inv]
        ring
      _ = c * z ^ n := by rw [hεc, one_mul]
  · simp [starInvolution_def]

theorem unnormTransfer_entry_01 {ε : ℝ} (hε : ε ^ 2 = 1) (F : ℤ → ℂ) (n : ℤ) {z : ℂ}
    (hz : z ≠ 0) :
    unnormTransfer (ε : ℂ) F n z 0 1 =
      (ε : ℂ) * starInvolution (fun w ↦ unnormB (ε : ℂ) F n w) z :=
  (transferProd_symm_aux (fun k w ↦ unnormStep (ε : ℂ) (F k) k w) 1 (ε : ℂ)
    (by exact_mod_cast hε) (fun k z _ ↦ unnormStep_starInvolution_entries hε (F k) k z)
    (n + 1 - 1).toNat n rfl z hz).1

theorem unnormTransfer_entry_11 {ε : ℝ} (hε : ε ^ 2 = 1) (F : ℤ → ℂ) (n : ℤ) {z : ℂ}
    (hz : z ≠ 0) :
    unnormTransfer (ε : ℂ) F n z 1 1 = unnormAStar (ε : ℂ) F n z :=
  (transferProd_symm_aux (fun k w ↦ unnormStep (ε : ℂ) (F k) k w) 1 (ε : ℂ)
    (by exact_mod_cast hε) (fun k z _ ↦ unnormStep_starInvolution_entries hε (F k) k z)
    (n + 1 - 1).toNat n rfl z hz).2

theorem unnormAStar_circle (ε : ℂ) (F : ℤ → ℂ) (n : ℤ) (z : Circle) :
    unnormAStar ε F n (z : ℂ) = starRingEnd ℂ (unnormA ε F n (z : ℂ)) :=
  starInvolution_circle (unnormA ε F n) z

theorem unnormAStar_rec {ε : ℝ} (hε : ε ^ 2 = 1) (F : ℤ → ℂ) {n : ℤ} (hn : 1 ≤ n)
    (z : Circle) :
    unnormAStar (ε : ℂ) F n (z : ℂ) =
      unnormAStar (ε : ℂ) F (n - 1) (z : ℂ) +
        (ε : ℂ) * F n * (z : ℂ) ^ n * starRingEnd ℂ (unnormB (ε : ℂ) F (n - 1) (z : ℂ)) := by
  rw [← unnormTransfer_entry_11 hε F n z.coe_ne_zero]
  rw [unnormTransfer_rec (ε : ℂ) F hn (z : ℂ), (Matrix.two_mul_expl _ _).2.2.2]
  rw [unnormStep_apply_10, unnormStep_apply_11, one_mul,
    unnormTransfer_entry_01 hε F (n - 1) z.coe_ne_zero,
    unnormTransfer_entry_11 hε F (n - 1) z.coe_ne_zero]
  rw [unnormAStar_circle (ε : ℂ) F (n - 1) z, starInvolution_circle]
  ring

theorem unnormB_rec (ε : ℂ) (F : ℤ → ℂ) {n : ℤ} (hn : 1 ≤ n) (z : Circle) :
    unnormB ε F n (z : ℂ) =
      unnormB ε F (n - 1) (z : ℂ) +
        F n * (z : ℂ) ^ n * starRingEnd ℂ (unnormAStar ε F (n - 1) (z : ℂ)) := by
  rw [unnormB, unnormTransfer_rec ε F hn (z : ℂ), (Matrix.two_mul_expl _ _).2.2.1]
  rw [unnormStep_apply_10, unnormStep_apply_11, one_mul, unnormAStar_circle ε F (n - 1) z,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  change F n * (z : ℂ) ^ n * unnormA ε F (n - 1) (z : ℂ) +
      unnormB ε F (n - 1) (z : ℂ) = _
  ring

/-- Product relation `\widetilde X_n = \prod_{j=0}^n (1 - |F_j|^2)^{-1/2} Y_n` (`lines 227–228`)
when `F` vanishes on nonpositive indices and `0 ≤ n ≤ N`. -/
theorem su11Transfer_eq_prod_smul_unnormTransfer {F : ℤ → ℂ} (hF : ∀ k ≤ 0, F k = 0)
    {N : ℕ} {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) (z : ℂ) :
    su11Transfer F N n z =
      ((∏ k ∈ Finset.Icc (0 : ℤ) n, ((Real.sqrt (1 - ‖F k‖ ^ 2))⁻¹ : ℂ))) •
        unnormTransfer 1 F n z := by
  rw [su11Transfer_one_sided_eq hF N n z]
  have hcongr :
      transferProd (fun k ↦ su11Step (truncSeq F N k) k z) 1 n =
        transferProd (fun k ↦ ((Real.sqrt (1 - ‖F k‖ ^ 2))⁻¹ : ℂ) • unnormStep 1 (F k) k z)
          1 n := by
    refine transferProd_congr fun k hk1 hkn ↦ ?_
    have hle : k.natAbs ≤ N := by omega
    rw [truncSeq_of_le hle]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unnormStep_def]
  rw [hcongr, transferProd_smul, unnormTransfer]
  have hIcc : Finset.Icc (0 : ℤ) n = insert (0 : ℤ) (Finset.Icc (1 : ℤ) n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) n := by
    simp only [Finset.mem_Icc]
    omega
  have h0 : ((Real.sqrt (1 - ‖F 0‖ ^ 2))⁻¹ : ℂ) = 1 := by
    rw [hF 0 le_rfl]
    simp
  rw [hIcc, Finset.prod_insert hnot, h0, one_mul]

/-- Single-step $\mathrm{SU}(2)$ transfer matrix (`\ref{rec6}`) at index `n` with coefficient `c`
and spectral parameter `z`. -/
noncomputable def su2Step (c : ℂ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) •
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => -(starRingEnd ℂ c * z ^ (-n))
      | 1, 0 => c * z ^ n
      | 1, 1 => 1

/-- Definitional equation for `su2Step`. -/
theorem su2Step_def (c : ℂ) (n : ℤ) (z : ℂ) :
    su2Step c n z =
      ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) •
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 1
          | 0, 1 => -(starRingEnd ℂ c * z ^ (-n))
          | 1, 0 => c * z ^ n
          | 1, 1 => 1 := rfl

@[simp]
theorem su2Step_zero (n : ℤ) (z : ℂ) : su2Step 0 n z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Step_def]

@[simp]
theorem su2Step_apply_00 (c : ℂ) (n : ℤ) (z : ℂ) :
    su2Step c n z 0 0 = ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) := by
  simp [su2Step_def]

@[simp]
theorem su2Step_apply_01 (c : ℂ) (n : ℤ) (z : ℂ) :
    su2Step c n z 0 1 = -(((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) * (starRingEnd ℂ c * z ^ (-n))) := by
  simp [su2Step_def]

@[simp]
theorem su2Step_apply_10 (c : ℂ) (n : ℤ) (z : ℂ) :
    su2Step c n z 1 0 = ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) * (c * z ^ n) := by
  simp [su2Step_def]

@[simp]
theorem su2Step_apply_11 (c : ℂ) (n : ℤ) (z : ℂ) :
    su2Step c n z 1 1 = ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) := by
  simp [su2Step_def]

@[simp]
theorem det_su2Step (c : ℂ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (su2Step c n z).det = 1 := by
  have h1c : 0 < 1 + ‖c‖ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + ‖c‖ ^ 2) ^ 2 = 1 + ‖c‖ ^ 2 := Real.sq_sqrt h1c.le
  rw [Matrix.det_fin_two]
  simp only [su2Step_apply_00, su2Step_apply_01, su2Step_apply_10, su2Step_apply_11]
  have hzp : z ^ (-n) * z ^ n = 1 := by
    rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
  have hcc : starRingEnd ℂ c * c = (‖c‖ ^ 2 : ℂ) := by
    simp [RCLike.conj_mul]
  have hnorm_sq : ((Real.sqrt (1 + ‖c‖ ^ 2) : ℂ)) ^ 2 = 1 + (‖c‖ ^ 2 : ℂ) := by
    exact_mod_cast hsq
  calc
    ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) -
        (-(((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) * (starRingEnd ℂ c * z ^ (-n)))) *
          (((Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ : ℂ) * (c * z ^ n))
      = (((Real.sqrt (1 + ‖c‖ ^ 2) : ℂ) ^ 2)⁻¹) *
          (1 + (starRingEnd ℂ c * c) * (z ^ (-n) * z ^ n)) := by
        ring
    _ = (1 + (‖c‖ ^ 2 : ℂ))⁻¹ * (1 + (‖c‖ ^ 2 : ℂ)) := by
        rw [hnorm_sq, hcc, hzp, mul_one]
    _ = 1 := inv_mul_cancel₀ (by exact_mod_cast h1c.ne')

theorem su2Step_starInvolution_entries (c : ℂ) (n : ℤ) (z : ℂ) :
    starInvolution (fun w ↦ su2Step c n w 0 0) z = su2Step c n z 1 1 ∧
      (-1 : ℂ) * starInvolution (fun w ↦ su2Step c n w 1 0) z = su2Step c n z 0 1 ∧
      (-1 : ℂ) * starInvolution (fun w ↦ su2Step c n w 0 1) z = su2Step c n z 1 0 ∧
      starInvolution (fun w ↦ su2Step c n w 1 1) z = su2Step c n z 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [starInvolution_def, Complex.conj_ofReal]
  · simp [su2Step_apply_10, su2Step_apply_01, starInvolution_def, zpow_neg]
  · simp [su2Step_apply_01, su2Step_apply_10, starInvolution_def, zpow_neg]
  · simp [starInvolution_def, Complex.conj_ofReal]

/-- Transfer matrix `Z_n(z, G^{\langle N \rangle})` for the truncated $\mathrm{SU}(2)$
recursion (`\ref{rec6}`). -/
noncomputable def su2Transfer (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  transferProd (fun k ↦ su2Step (truncSeq G N k) k z) (-(N : ℤ)) n

/-- Upper-left entry `\frak{a}_n(z, G^{\langle N \rangle})` of `su2Transfer`. -/
noncomputable def su2A (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  su2Transfer G N n z 0 0

/-- Lower-left entry `\frak{b}_n(z, G^{\langle N \rangle})` of `su2Transfer`. -/
noncomputable def su2B (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  su2Transfer G N n z 1 0

/-- The truncated $\mathrm{SU}(2)$ nonlinear Fourier transform `(a(z), b(z))` at `n = N`. -/
noncomputable def su2Nlft (G : ℤ → ℂ) (N : ℕ) (z : ℂ) : ℂ × ℂ :=
  (su2A G N N z, su2B G N N z)

/-- Definitional equation for `su2Transfer`. -/
theorem su2Transfer_def (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    su2Transfer G N n z =
      transferProd (fun k ↦ su2Step (truncSeq G N k) k z) (-(N : ℤ)) n := rfl

/-- Definitional equation for `su2A`. -/
theorem su2A_def (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    su2A G N n z = su2Transfer G N n z 0 0 := rfl

/-- Definitional equation for `su2B`. -/
theorem su2B_def (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : ℂ) :
    su2B G N n z = su2Transfer G N n z 1 0 := rfl

/-- Definitional equation for `su2Nlft`. -/
theorem su2Nlft_def (G : ℤ → ℂ) (N : ℕ) (z : ℂ) :
    su2Nlft G N z = (su2A G N N z, su2B G N N z) := rfl

theorem su2Transfer_stabilize (G : ℤ → ℂ) (N : ℕ) {n : ℤ} (hn : (N : ℤ) ≤ n) (z : ℂ) :
    su2Transfer G N n z = su2Transfer G N N z := by
  have hsplit := transferProd_split (fun k ↦ su2Step (truncSeq G N k) k z)
    (a := -(N : ℤ)) (b := (N : ℤ)) (n := n) (by omega) hn
  have htail : transferProd (fun k ↦ su2Step (truncSeq G N k) k z) ((N : ℤ) + 1) n = 1 := by
    refine transferProd_of_eq_one fun k hk1 _ ↦ ?_
    have hgt : N < k.natAbs := by omega
    rw [truncSeq_of_gt hgt, su2Step_zero]
  rw [su2Transfer, hsplit, htail, Matrix.one_mul, su2Transfer]

theorem su2Transfer_entry_01 (G : ℤ → ℂ) (N : ℕ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    su2Transfer G N n z 0 1 = -starInvolution (fun w ↦ su2B G N n w) z := by
  have h := (transferProd_symm_aux (fun k w ↦ su2Step (truncSeq G N k) k w) (-(N : ℤ)) (-1)
    (by norm_num) (fun k z _ ↦ su2Step_starInvolution_entries (truncSeq G N k) k z)
    (n + 1 - (-(N : ℤ))).toNat n rfl z hz).1
  rw [neg_one_mul] at h
  exact h

theorem su2Transfer_entry_11 (G : ℤ → ℂ) (N : ℕ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    su2Transfer G N n z 1 1 = starInvolution (fun w ↦ su2A G N n w) z :=
  (transferProd_symm_aux (fun k w ↦ su2Step (truncSeq G N k) k w) (-(N : ℤ)) (-1)
    (by norm_num) (fun k z _ ↦ su2Step_starInvolution_entries (truncSeq G N k) k z)
    (n + 1 - (-(N : ℤ))).toNat n rfl z hz).2

theorem det_su2Transfer (G : ℤ → ℂ) (N : ℕ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (su2Transfer G N n z).det = 1 := by
  rw [su2Transfer, det_transferProd]
  exact Finset.prod_eq_one fun k _ ↦ det_su2Step (truncSeq G N k) k hz

/-- Unit-circle identity `‖su2A G N n z‖ ^ 2 + ‖su2B G N n z‖ ^ 2 = 1`. -/
theorem norm_sq_su2A_add_norm_sq_su2B (G : ℤ → ℂ) (N : ℕ) (n : ℤ) (z : Circle) :
    ‖su2A G N n (z : ℂ)‖ ^ 2 + ‖su2B G N n (z : ℂ)‖ ^ 2 = 1 := by
  have hdet := det_su2Transfer G N n z.coe_ne_zero
  rw [Matrix.det_fin_two] at hdet
  have h01 := su2Transfer_entry_01 G N n z.coe_ne_zero
  have h11 := su2Transfer_entry_11 G N n z.coe_ne_zero
  rw [starInvolution_circle] at h01 h11
  rw [h01, h11] at hdet
  change su2A G N n (z : ℂ) * starRingEnd ℂ (su2A G N n (z : ℂ)) -
      (-starRingEnd ℂ (su2B G N n (z : ℂ))) * su2B G N n (z : ℂ) = 1 at hdet
  rw [neg_mul, sub_neg_eq_add, RCLike.mul_conj, RCLike.conj_mul] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.add_re, Complex.one_re] at hre
  have hre' : ‖su2A G N n (z : ℂ)‖ ^ 2 + ‖su2B G N n (z : ℂ)‖ ^ 2 = 1 := by
    simpa [← Complex.ofReal_pow] using hre
  exact hre'

theorem su2Transfer_one_sided_eq {G : ℤ → ℂ} (hG : ∀ k ≤ 0, G k = 0) (N : ℕ) (n : ℤ) (z : ℂ) :
    su2Transfer G N n z = transferProd (fun k ↦ su2Step (truncSeq G N k) k z) 1 n := by
  by_cases hn : n ≤ 0
  · have hleft : su2Transfer G N n z = 1 := by
      refine transferProd_of_eq_one fun k _ hkn ↦ ?_
      have hk0 : k ≤ 0 := hkn.trans hn
      by_cases hle : k.natAbs ≤ N
      · rw [truncSeq_of_le hle, hG k hk0, su2Step_zero]
      · rw [truncSeq_of_gt (Nat.lt_of_not_ge hle), su2Step_zero]
    have hright : transferProd (fun k ↦ su2Step (truncSeq G N k) k z) 1 n = 1 :=
      transferProd_lt _ (by linarith)
    rw [hleft, hright]
  · push Not at hn
    have hsplit := transferProd_split (fun k ↦ su2Step (truncSeq G N k) k z)
      (a := -(N : ℤ)) (b := 0) (n := n) (by omega) (by omega)
    have hzero : transferProd (fun k ↦ su2Step (truncSeq G N k) k z) (-(N : ℤ)) 0 = 1 := by
      refine transferProd_of_eq_one fun k _ hk0 ↦ ?_
      by_cases hle : k.natAbs ≤ N
      · rw [truncSeq_of_le hle, hG k hk0, su2Step_zero]
      · rw [truncSeq_of_gt (Nat.lt_of_not_ge hle), su2Step_zero]
    rw [su2Transfer, hsplit, hzero, Matrix.mul_one]
    rfl

/-- Product relation between the truncated $\mathrm{SU}(2)$ transfer matrix and the
unnormalized transfer matrix `unnormTransfer (-1)` when `G` vanishes on nonpositive indices
and `0 ≤ n ≤ N`. -/
theorem su2Transfer_eq_prod_smul_unnormTransfer {G : ℤ → ℂ} (hG : ∀ k ≤ 0, G k = 0)
    {N : ℕ} {n : ℤ} (hn0 : 0 ≤ n) (hnN : n ≤ N) (z : ℂ) :
    su2Transfer G N n z =
      ((∏ k ∈ Finset.Icc (0 : ℤ) n, ((Real.sqrt (1 + ‖G k‖ ^ 2))⁻¹ : ℂ))) •
        unnormTransfer (-1) G n z := by
  rw [su2Transfer_one_sided_eq hG N n z]
  have hcongr :
      transferProd (fun k ↦ su2Step (truncSeq G N k) k z) 1 n =
        transferProd (fun k ↦ ((Real.sqrt (1 + ‖G k‖ ^ 2))⁻¹ : ℂ) • unnormStep (-1) (G k) k z)
          1 n := by
    refine transferProd_congr fun k hk1 hkn ↦ ?_
    have hle : k.natAbs ≤ N := by omega
    rw [truncSeq_of_le hle]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unnormStep_def]
  rw [hcongr, transferProd_smul, unnormTransfer]
  have hIcc : Finset.Icc (0 : ℤ) n = insert (0 : ℤ) (Finset.Icc (1 : ℤ) n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) n := by
    simp only [Finset.mem_Icc]
    omega
  have h0 : ((Real.sqrt (1 + ‖G 0‖ ^ 2))⁻¹ : ℂ) = 1 := by
    rw [hG 0 le_rfl]
    simp
  rw [hIcc, Finset.prod_insert hnot, h0, one_mul]

private theorem su11Step_neg_transpose_eq (c : ℂ) (k : ℤ) (z : Circle) :
    (su11Step c (-k) (z : ℂ))ᵀ = su11Step (starRingEnd ℂ c) k (z : ℂ) := by
  have hz_conj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hz_inv : (z : ℂ) ^ (-(-k)) = (z : ℂ) ^ k := by rw [neg_neg]
  have hz_neg : (z : ℂ) ^ (-k) = ((z : ℂ) ^ k)⁻¹ := by rw [zpow_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su11Step_def, hz_neg]

/-- Bilateral factorization of the $\mathrm{SU}(1,1)$ transfer matrix at `n = N` on `Circle`
into its positive-index factor, index-`0` factor, and transposed conjugated negative-index
factor (`lines 213–215`). -/
theorem su11Transfer_bilateral_split (F : ℤ → ℂ) (N : ℕ) (z : Circle) :
    su11Transfer F N N (z : ℂ) =
      su11Transfer (fun k ↦ if 0 < k then F k else 0) N N (z : ℂ) *
        su11Step (F 0) 0 (z : ℂ) *
          (su11Transfer (fun k ↦ if 0 < k then starRingEnd ℂ (F (-k)) else 0) N N (z : ℂ))ᵀ := by
  have hsplit1 := transferProd_split (fun k ↦ su11Step (truncSeq F N k) k (z : ℂ))
    (a := -(N : ℤ)) (b := 0) (n := (N : ℤ)) (by omega) (by omega)
  have hsplit2 := transferProd_split (fun k ↦ su11Step (truncSeq F N k) k (z : ℂ))
    (a := -(N : ℤ)) (b := (-1 : ℤ)) (n := 0) (by omega) (by omega)
  have hpos :
      su11Transfer (fun k ↦ if 0 < k then F k else 0) N N (z : ℂ) =
        transferProd (fun k ↦ su11Step (truncSeq F N k) k (z : ℂ)) 1 N := by
    rw [su11Transfer_one_sided_eq (fun k hk ↦ by simp [not_lt.mpr hk])]
    refine transferProd_congr fun k hk1 _ ↦ ?_
    have hk0 : 0 < k := by omega
    by_cases hle : k.natAbs ≤ N
    · simp [hle, hk0]
    · simp [Nat.lt_of_not_ge hle]
  have hneg :
      (su11Transfer (fun k ↦ if 0 < k then starRingEnd ℂ (F (-k)) else 0) N N (z : ℂ))ᵀ =
        transferProd (fun k ↦ su11Step (truncSeq F N k) k (z : ℂ)) (-(N : ℤ)) (-1) := by
    rw [su11Transfer_one_sided_eq (fun k hk ↦ by simp [not_lt.mpr hk]), transferProd_transpose]
    refine transferProd_congr fun k hk1 hk2 ↦ ?_
    have h0_lt_neg : 0 < -k := by omega
    have hle : (-k).natAbs ≤ N := by
      rw [Int.natAbs_neg]
      omega
    have hle' : k.natAbs ≤ N := by omega
    rw [truncSeq_of_le hle, ite_eq_left h0_lt_neg, truncSeq_of_le hle', su11Step_neg_transpose_eq]
    simp [neg_neg]
  have hmid :
      transferProd (fun k ↦ su11Step (truncSeq F N k) k (z : ℂ)) (-1 + 1) 0 =
        su11Step (F 0) 0 (z : ℂ) := by
    have h01 : (-1 + 1 : ℤ) = 0 := by ring
    rw [h01, transferProd_self, truncSeq_of_le (Nat.zero_le N)]
  have h1 : (0 + 1 : ℤ) = 1 := by ring
  rw [h1] at hsplit1
  rw [su11Transfer, hsplit1, hsplit2, hmid, ← hpos, ← hneg, Matrix.mul_assoc]

end UnnormAndSU2

/-! ### Section 4: Lacunary Sequences and Sparse Data -/

section Lacunary

/-- Lacunary frequency sequence condition (`\ref{spar}`): `2 ≤ q`, `n 0 = 1`, and
`q ≤ (n (j + 1) : ℝ) / (n j : ℝ)` for all `j : ℕ`. -/
def IsLacunarySeq (n : ℕ → ℕ) (q : ℝ) : Prop :=
  2 ≤ q ∧ n 0 = 1 ∧ ∀ j : ℕ, q ≤ (n (j + 1) : ℝ) / (n j : ℝ)

/-- Definitional equation for `IsLacunarySeq`. -/
theorem isLacunarySeq_def (n : ℕ → ℕ) (q : ℝ) :
    IsLacunarySeq n q = (2 ≤ q ∧ n 0 = 1 ∧ ∀ j : ℕ, q ≤ (n (j + 1) : ℝ) / (n j : ℝ)) := rfl

theorem IsLacunarySeq.pos {n : ℕ → ℕ} {q : ℝ} (hn : IsLacunarySeq n q) (j : ℕ) : 0 < n j := by
  induction j with
  | zero =>
    rw [hn.2.1]
    exact zero_lt_one
  | succ j ih =>
    have hratio := hn.2.2 j
    have hq : (2 : ℝ) ≤ q := hn.1
    by_contra h0
    have hzero : n (j + 1) = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, Nat.cast_zero, zero_div] at hratio
    linarith

theorem IsLacunarySeq.two_mul_le_succ {n : ℕ → ℕ} {q : ℝ} (hn : IsLacunarySeq n q) (j : ℕ) :
    2 * n j ≤ n (j + 1) := by
  have hpos : (0 : ℝ) < n j := Nat.cast_pos.mpr (hn.pos j)
  have hratio : 2 ≤ (n (j + 1) : ℝ) / (n j : ℝ) := hn.1.trans (hn.2.2 j)
  have hreal : (2 : ℝ) * n j ≤ n (j + 1) := (le_div_iff₀ hpos).mp hratio
  exact_mod_cast hreal

theorem IsLacunarySeq.strictMono {n : ℕ → ℕ} {q : ℝ} (hn : IsLacunarySeq n q) :
    StrictMono n := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have h2 := hn.two_mul_le_succ j
  have hp := hn.pos j
  omega

theorem IsLacunarySeq.two_pow_le {n : ℕ → ℕ} {q : ℝ} (hn : IsLacunarySeq n q) (j : ℕ) :
    2 ^ j ≤ n j := by
  induction j with
  | zero =>
    rw [pow_zero, hn.2.1]
  | succ j ih =>
    have h2 := hn.two_mul_le_succ j
    calc
      2 ^ (j + 1) = 2 * 2 ^ j := by ring
      _ ≤ 2 * n j := Nat.mul_le_mul_left 2 ih
      _ ≤ n (j + 1) := h2

theorem IsLacunarySeq.injective {n : ℕ → ℕ} {q : ℝ} (hn : IsLacunarySeq n q) :
    Function.Injective n :=
  hn.strictMono.injective

/-- Sparse complex sequence supported on `{ (n j : ℤ) | j : ℕ }` with `F (n j) = δ j`
and `0` elsewhere (`lines 197`). -/
noncomputable def sparseSeq (n : ℕ → ℕ) (δ : ℕ → ℂ) (k : ℤ) : ℂ :=
  @dite ℂ (∃ j : ℕ, (n j : ℤ) = k) (Classical.propDecidable _)
    (fun h ↦ δ (Classical.choose h)) (fun _ ↦ 0)

theorem sparseSeq_apply {n : ℕ → ℕ} (hinj : Function.Injective n) (δ : ℕ → ℂ) (j : ℕ) :
    sparseSeq n δ (n j) = δ j := by
  have h : ∃ m : ℕ, (n m : ℤ) = (n j : ℤ) := ⟨j, rfl⟩
  rw [sparseSeq, dite_eq_left h]
  have hm : Classical.choose h = j := hinj (by exact_mod_cast Classical.choose_spec h)
  rw [hm]

theorem sparseSeq_nonpos (n : ℕ → ℕ) (hn : ∀ j, 0 < n j) (δ : ℕ → ℂ) {k : ℤ}
    (hk : k ≤ 0) :
    sparseSeq n δ k = 0 := by
  have hnot : ¬∃ j : ℕ, (n j : ℤ) = k := by
    rintro ⟨j, hj⟩
    have hjpos := hn j
    omega
  rw [sparseSeq, dite_eq_right hnot]

theorem sparseSeq_other (n : ℕ → ℕ) (δ : ℕ → ℂ) {k : ℤ}
    (hk : ∀ j : ℕ, (n j : ℤ) ≠ k) :
    sparseSeq n δ k = 0 := by
  have hnot : ¬∃ j : ℕ, (n j : ℤ) = k := by
    rintro ⟨j, hj⟩
    exact hk j hj
  rw [sparseSeq, dite_eq_right hnot]

end Lacunary

end Papers.arxiv_2606_06661
