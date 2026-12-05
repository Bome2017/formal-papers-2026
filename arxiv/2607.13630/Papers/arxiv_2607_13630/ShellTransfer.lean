module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2607_13630.SingleBlockAmplitudes
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Fintype.BigOperators

/-!
# Hamming-Shell Transfer Coefficients, Generating Function, and Exact Multilayer Recursion

Formalizes Section 3.1 (`subsec:shell-transfer-product-space`) of Onah, Hadfield, and Michielsen,
*Separating Geometry From Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`),
on canonical `TauCeti.hammingSphere` shells under standard Lean axioms:
1. Hamming-sphere partition (`sum_hammingSphere_eq_sum`, `card_hammingSphere_fin`), two-class
   symbol and product kernels (`twoClassSymbolKernel`, `twoClassProductKernel`), shell sums
   (`twoClassShellTransfer`), and explicit binomial coefficients (`shellTransferCoeff`).
2. One-layer XY shell transfer (`oneLayerShellTransfer`, `shellTransfer`), well-definedness
   (`shell_transfer_well_defined`), generating functions (`shell_transfer_generating_poly`,
   `shell_transfer_generating_eval`, `oneLayerShellTransfer_generating_eval`), explicit binomial
   sum (`shell_transfer_explicit`), column sum (`sum_shellTransfer_eq`), and detailed balance.
3. Multilayer path weights (`pathTransferWeight`, `mixerPathWeight`), finite fiber Fubini
   (`sum_f_comp_eq_sum_fiber`), lumped recursion (`shellWeightVec`, `shellWeightVecGeneral`,
   `shellWeightVector`), exact multilayer recursion and path-sum identities
   (`exact_shell_transfer_recursion`, `shellWeightVecGeneral_eq_sum_paths`,
   `shellWeightVector_eq_sum_paths`, `shellWeightVector_zero_eq_sum_paths`,
   `shellWeightVector_zero_eq_prod`), and witness `witness_shellTransfer_two_four`.

## Main declarations

- `Papers.«arxiv-2607.13630».sum_hammingSphere_eq_sum`,
  `Papers.«arxiv-2607.13630».card_hammingSphere_fin`,
  `Papers.«arxiv-2607.13630».twoClassSymbolKernel`,
  `Papers.«arxiv-2607.13630».twoClassProductKernel`,
  `Papers.«arxiv-2607.13630».twoClassShellTransfer`,
  `Papers.«arxiv-2607.13630».shellTransferCoeff`.
- `Papers.«arxiv-2607.13630».oneLayerShellTransfer`, `Papers.«arxiv-2607.13630».shellTransfer`,
  `Papers.«arxiv-2607.13630».shell_transfer_well_defined`,
  `Papers.«arxiv-2607.13630».shell_transfer_generating_poly`,
  `Papers.«arxiv-2607.13630».shell_transfer_generating_eval`,
  `Papers.«arxiv-2607.13630».oneLayerShellTransfer_generating_eval`,
  `Papers.«arxiv-2607.13630».shell_transfer_explicit`,
  `Papers.«arxiv-2607.13630».sum_shellTransfer_eq`,
  `Papers.«arxiv-2607.13630».card_hammingSphere_mul_shellTransfer`.
- `Papers.«arxiv-2607.13630».pathTransferWeight`,
  `Papers.«arxiv-2607.13630».sum_f_comp_eq_sum_fiber`,
  `Papers.«arxiv-2607.13630».shellWeightVec`, `Papers.«arxiv-2607.13630».initialShellCount`,
  `Papers.«arxiv-2607.13630».shellWeightVecGeneral`,
  `Papers.«arxiv-2607.13630».shellWeightVector`, `Papers.«arxiv-2607.13630».mixerPathWeight`,
  `Papers.«arxiv-2607.13630».exact_shell_transfer_recursion`,
  `Papers.«arxiv-2607.13630».shellWeightVecGeneral_eq_sum_paths`,
  `Papers.«arxiv-2607.13630».shellWeightVector_eq_sum_paths`,
  `Papers.«arxiv-2607.13630».shellWeightVector_zero_eq_sum_paths`,
  `Papers.«arxiv-2607.13630».shellWeightVector_zero_eq_prod`,
  `Papers.«arxiv-2607.13630».witness_shellTransfer_two_four`.

## Source correspondence

Formalizes `eq:shells`, `eq:Trt-def-general`, `lem:shell-transfer-well-defined`,
`prop:shell-transfer-generating`, `eq:shell-transfer-gf-general`,
`eq:shell-transfer-explicit-general`, `eq:v0-def-general`, `eq:vp-recursion-general`,
`thm:exact-shell-transfer-recursion`, `eq:exact-shell-transfer-recursion`, `eq:vr-path-meaning`,
and `eq:v0-closed-form` from `main.tex` (`arXiv:2607.13630v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### 1. Hamming-Sphere Partition and Two-Class Product-Kernel Shell Transfer -/

section TwoClassTransfer

/-- Partitioning a finite sum over `Fin m → Fin n` into concentric Hamming spheres. -/
theorem sum_hammingSphere_eq_sum {M : Type*} [AddCommMonoid M] {m n : ℕ}
    (y : Fin m → Fin n) (f : (Fin m → Fin n) → M) :
    ∑ r ∈ Finset.range (m + 1), ∑ x ∈ TauCeti.hammingSphere y r, f x =
      ∑ x : Fin m → Fin n, f x := by
  rw [← Finset.sum_biUnion (TauCeti.pairwiseDisjoint_hammingSphere y (Finset.range (m + 1))),
    ← TauCeti.hammingBall_eq_biUnion_hammingSphere,
    TauCeti.hammingBall_eq_univ_of_le y (Fintype.card_fin m).le]

/-- Cardinality $|S_r(y)| = \binom{m}{r}(n - 1)^r$ of `TauCeti.hammingSphere y r` on $[n]^m$. -/
theorem card_hammingSphere_fin (m n : ℕ) (y : Fin m → Fin n) (r : ℕ) :
    (TauCeti.hammingSphere y r).card = Nat.choose m r * (n - 1) ^ r := by
  rw [TauCeti.card_hammingSphere, Fintype.card_fin, Fintype.card_fin,
    TauCeti.hammingSphereVolume_def]

/-- Two-class symbol kernel on `Fin n` taking value `d₀` on `(a, a)` and `d₁` for `a ≠ b`. -/
def twoClassSymbolKernel {n : ℕ} (d₀ d₁ : ℝ) (a b : Fin n) : ℝ := if a = b then d₀ else d₁
theorem twoClassSymbolKernel_def {n : ℕ} (d₀ d₁ : ℝ) (a b : Fin n) :
    twoClassSymbolKernel d₀ d₁ a b = if a = b then d₀ else d₁ := by rfl
@[simp, grind =] theorem twoClassSymbolKernel_self {n : ℕ} (d₀ d₁ : ℝ) (a : Fin n) :
    twoClassSymbolKernel d₀ d₁ a a = d₀ := by simp [twoClassSymbolKernel_def]
@[simp] theorem twoClassSymbolKernel_of_ne {n : ℕ} (d₀ d₁ : ℝ) {a b : Fin n} (h : a ≠ b) :
    twoClassSymbolKernel d₀ d₁ a b = d₁ := by simp [twoClassSymbolKernel_def, h]
/-- Symmetry of `twoClassSymbolKernel` in its symbol arguments. -/
theorem twoClassSymbolKernel_symm {n : ℕ} (d₀ d₁ : ℝ) (a b : Fin n) :
    twoClassSymbolKernel d₀ d₁ a b = twoClassSymbolKernel d₀ d₁ b a := by
  simp only [twoClassSymbolKernel_def, eq_comm]
/-- Nonnegativity of `twoClassSymbolKernel` for nonnegative weights `d₀` and `d₁`. -/
theorem twoClassSymbolKernel_nonneg {n : ℕ} {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (a b : Fin n) : 0 ≤ twoClassSymbolKernel d₀ d₁ a b := by
  rw [twoClassSymbolKernel_def]; split_ifs <;> assumption

/-- Coordinatewise product kernel on `Fin m → Fin n` induced by `twoClassSymbolKernel d₀ d₁`. -/
def twoClassProductKernel {m n : ℕ} (d₀ d₁ : ℝ) (z x : Fin m → Fin n) : ℝ :=
  ∏ b : Fin m, twoClassSymbolKernel d₀ d₁ (z b) (x b)
theorem twoClassProductKernel_def {m n : ℕ} (d₀ d₁ : ℝ) (z x : Fin m → Fin n) :
    twoClassProductKernel d₀ d₁ z x = ∏ b : Fin m, twoClassSymbolKernel d₀ d₁ (z b) (x b) := by rfl
/-- Symmetry of `twoClassProductKernel` in its word arguments. -/
theorem twoClassProductKernel_symm {m n : ℕ} (d₀ d₁ : ℝ) (z x : Fin m → Fin n) :
    twoClassProductKernel d₀ d₁ z x = twoClassProductKernel d₀ d₁ x z := by
  simp only [twoClassProductKernel_def, twoClassSymbolKernel_symm]
/-- Nonnegativity of `twoClassProductKernel` for nonnegative weights `d₀` and `d₁`. -/
theorem twoClassProductKernel_nonneg {m n : ℕ} {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (z x : Fin m → Fin n) : 0 ≤ twoClassProductKernel d₀ d₁ z x :=
  Finset.prod_nonneg fun b _ ↦ twoClassSymbolKernel_nonneg hd₀ hd₁ (z b) (x b)
private lemma card_filter_eq_sub_hammingDist {m n : ℕ} (x y : Fin m → Fin n) :
    (Finset.univ.filter fun b : Fin m ↦ x b = y b).card = m - hammingDist x y := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun b ↦ x b = y b)
  rw [Finset.card_univ, Fintype.card_fin] at h
  change _ + hammingDist x y = m at h; omega

/-- Factorization of `twoClassProductKernel` in terms of `hammingDist x z`. -/
theorem twoClassProductKernel_eq_pow {m n : ℕ} (d₀ d₁ : ℝ) (z x : Fin m → Fin n) :
    twoClassProductKernel d₀ d₁ z x = d₀ ^ (m - hammingDist x z) * d₁ ^ hammingDist x z := by
  rw [twoClassProductKernel_def]; simp_rw [twoClassSymbolKernel_def]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_filter_eq_sub_hammingDist z x,
    hammingDist_comm z x]
  change d₀ ^ (m - hammingDist x z) * d₁ ^ hammingDist z x = _; rw [hammingDist_comm z x]

/-- Total two-class product-kernel weight from `x` summed over `TauCeti.hammingSphere y r`. -/
noncomputable def twoClassShellTransfer (m n : ℕ) (d₀ d₁ : ℝ) (y x : Fin m → Fin n) (r : ℕ) : ℝ :=
  ∑ z ∈ TauCeti.hammingSphere y r, twoClassProductKernel d₀ d₁ z x
theorem twoClassShellTransfer_def (m n : ℕ) (d₀ d₁ : ℝ) (y x : Fin m → Fin n) (r : ℕ) :
    twoClassShellTransfer m n d₀ d₁ y x r =
      ∑ z ∈ TauCeti.hammingSphere y r, twoClassProductKernel d₀ d₁ z x := by rfl
/-- Nonnegativity of `twoClassShellTransfer` for nonnegative weights `d₀` and `d₁`. -/
theorem twoClassShellTransfer_nonneg {m n : ℕ} {d₀ d₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (y x : Fin m → Fin n) (r : ℕ) : 0 ≤ twoClassShellTransfer m n d₀ d₁ y x r :=
  Finset.sum_nonneg fun z _ ↦ twoClassProductKernel_nonneg hd₀ hd₁ z x

/-- Explicit binomial formula for the Hamming-shell transfer coefficient on `Fin m → Fin n`. -/
def shellTransferCoeff (m n r t : ℕ) (d₀ d₁ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (min t r + 1),
    (Nat.choose t j : ℝ) * (Nat.choose (m - t) (r - j) : ℝ) * d₁ ^ (t - j) *
      (d₀ + ((n : ℝ) - 2) * d₁) ^ j * d₀ ^ ((m - t) - (r - j)) * (((n : ℝ) - 1) * d₁) ^ (r - j)
theorem shellTransferCoeff_def (m n r t : ℕ) (d₀ d₁ : ℝ) :
    shellTransferCoeff m n r t d₀ d₁ = ∑ j ∈ Finset.range (min t r + 1),
      (Nat.choose t j : ℝ) * (Nat.choose (m - t) (r - j) : ℝ) * d₁ ^ (t - j) *
        (d₀ + ((n : ℝ) - 2) * d₁) ^ j * d₀ ^ ((m - t) - (r - j)) *
          (((n : ℝ) - 1) * d₁) ^ (r - j) := by rfl
/-- For `t ≤ m < r`, `shellTransferCoeff m n r t d₀ d₁` vanishes identically. -/
theorem shellTransferCoeff_eq_zero_of_lt {m n r t : ℕ} (hr : m < r) (ht : t ≤ m)
    (d₀ d₁ : ℝ) : shellTransferCoeff m n r t d₀ d₁ = 0 := by
  rw [shellTransferCoeff_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; simp [Nat.choose_eq_zero_of_lt (show m - t < r - j by omega)]

private lemma sum_coord_symbolKernel_mul_X_ite {n : ℕ} (hn : 1 ≤ n)
    (d₀ d₁ : ℝ) (xb yb : Fin n) :
    ∑ a : Fin n, Polynomial.C (twoClassSymbolKernel d₀ d₁ a xb) *
        (if a = yb then (1 : Polynomial ℝ) else Polynomial.X) =
      if xb = yb then Polynomial.C d₀ + Polynomial.C (((n : ℝ) - 1) * d₁) * Polynomial.X
      else Polynomial.C d₁ + Polynomial.C (d₀ + ((n : ℝ) - 2) * d₁) * Polynomial.X := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ yb)]
  by_cases hxy : xb = yb
  · subst hxy
    have hrest : ∑ a ∈ Finset.univ.erase xb, Polynomial.C (twoClassSymbolKernel d₀ d₁ a xb) *
          (if a = xb then (1 : Polynomial ℝ) else Polynomial.X) =
        ∑ _a ∈ Finset.univ.erase xb, Polynomial.C d₁ * Polynomial.X :=
      Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]
    simp only [↓reduceIte, twoClassSymbolKernel_self, mul_one]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ xb),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Polynomial.C_eq_natCast, Nat.cast_sub hn]
    simp only [map_sub, map_mul, map_one, map_natCast]; ring
  · have hmem : xb ∈ Finset.univ.erase yb := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ xb⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase yb) _ hmem]
    have hrest : ∑ a ∈ (Finset.univ.erase yb).erase xb,
        Polynomial.C (twoClassSymbolKernel d₀ d₁ a xb) *
          (if a = yb then (1 : Polynomial ℝ) else Polynomial.X) =
        ∑ _a ∈ (Finset.univ.erase yb).erase xb, Polynomial.C d₁ * Polynomial.X :=
      Finset.sum_congr rfl fun a ha ↦ by
        simp [(Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1]
    have h2 : 2 ≤ n := by
      have hlt : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨xb, yb, hxy⟩
      rwa [Fintype.card_fin] at hlt
    have hcard : ((Finset.univ.erase yb).erase xb).card = n - 2 := by
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ yb),
        Finset.card_univ, Fintype.card_fin]; omega
    simp only [hxy, ↓reduceIte, twoClassSymbolKernel_of_ne d₀ d₁ (Ne.symm hxy),
      twoClassSymbolKernel_self, mul_one]
    rw [hrest, Finset.sum_const, hcard, nsmul_eq_mul, ← Polynomial.C_eq_natCast, Nat.cast_sub h2]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_natCast]; ring

/-- Polynomial generating function of `twoClassShellTransfer` over radii `r = 0, ..., m`. -/
theorem sum_twoClassShellTransfer_mul_X_pow (m n : ℕ) (hn : 1 ≤ n)
    (d₀ d₁ : ℝ) (y x : Fin m → Fin n) :
    ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (twoClassShellTransfer m n d₀ d₁ y x r) * Polynomial.X ^ r =
      (Polynomial.C d₁ + Polynomial.C (d₀ + ((n : ℝ) - 2) * d₁) * Polynomial.X) ^
          hammingDist x y *
        (Polynomial.C d₀ + Polynomial.C (((n : ℝ) - 1) * d₁) * Polynomial.X) ^
          (m - hammingDist x y) := by
  have hinner : ∀ r : ℕ, Polynomial.C (twoClassShellTransfer m n d₀ d₁ y x r) * Polynomial.X ^ r =
      ∑ z ∈ TauCeti.hammingSphere y r,
        Polynomial.C (twoClassProductKernel d₀ d₁ z x) * Polynomial.X ^ hammingDist z y :=
    fun r ↦ by
      rw [twoClassShellTransfer_def, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz ↦ by
        rw [hammingDist_comm z y, TauCeti.mem_hammingSphere.mp hz]
  simp_rw [hinner, sum_hammingSphere_eq_sum]
  have hX : ∀ z : Fin m → Fin n, (Polynomial.X : Polynomial ℝ) ^ hammingDist z y =
      ∏ b : Fin m, if z b = y b then (1 : Polynomial ℝ) else Polynomial.X := fun z ↦ by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul]; rfl
  have hprod : ∀ z : Fin m → Fin n,
      Polynomial.C (twoClassProductKernel d₀ d₁ z x) * Polynomial.X ^ hammingDist z y =
        ∏ b : Fin m, Polynomial.C (twoClassSymbolKernel d₀ d₁ (z b) (x b)) *
          (if z b = y b then (1 : Polynomial ℝ) else Polynomial.X) := fun z ↦ by
    rw [twoClassProductKernel_def, map_prod, hX z, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun b a ↦ Polynomial.C (twoClassSymbolKernel d₀ d₁ a (x b)) *
    (if a = y b then (1 : Polynomial ℝ) else Polynomial.X))]
  simp_rw [sum_coord_symbolKernel_mul_X_ite hn d₀ d₁]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_filter_eq_sub_hammingDist x y,
    mul_comm]; rfl

private lemma coeff_C_add_C_mul_X_pow (a b : ℝ) (n k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).coeff k =
      (n.choose k : ℝ) * a ^ (n - k) * b ^ k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    cases k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C, ih k]
    cases k with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero, add_zero]
      simp [pow_succ]
    | succ k =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih k,
        Nat.choose_succ_succ n k, Nat.cast_add]
      have h1 : (n.choose (k + 1) : ℝ) * a ^ (n - (k + 1)) * b ^ (k + 1) * a =
          (n.choose (k + 1) : ℝ) * a ^ (n + 1 - (k + 1)) * b ^ (k + 1) := by
        by_cases hk : k + 1 ≤ n
        · rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      have h2 : (n.choose k : ℝ) * a ^ (n - k) * b ^ k * b =
          (n.choose k : ℝ) * a ^ (n + 1 - (k + 1)) * b ^ (k + 1) := by
        rw [show n + 1 - (k + 1) = n - k by omega, pow_succ]; ring
      rw [h1, h2]; ring

private lemma coeff_shellTransferPoly (m n r t : ℕ) (d₀ d₁ : ℝ) :
    ((Polynomial.C d₁ + Polynomial.C (d₀ + ((n : ℝ) - 2) * d₁) * Polynomial.X) ^ t *
      (Polynomial.C d₀ + Polynomial.C (((n : ℝ) - 1) * d₁) * Polynomial.X) ^ (m - t)).coeff r =
      shellTransferCoeff m n r t d₀ d₁ := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_C_add_C_mul_X_pow]; rw [shellTransferCoeff_def]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right t r)))
    fun j hj hjn ↦ ?_).symm.trans (Finset.sum_congr rfl fun j _ ↦ by ring)
  simp only [Finset.mem_range, not_lt] at hj hjn
  simp [Nat.choose_eq_zero_of_lt (show t < j by omega)]

/-- Exact binomial evaluation of `twoClassShellTransfer` via `shellTransferCoeff`. -/
theorem twoClassShellTransfer_eq_shellTransferCoeff (m n : ℕ) (hn : 1 ≤ n)
    (d₀ d₁ : ℝ) (y x : Fin m → Fin n) (r : ℕ) :
    twoClassShellTransfer m n d₀ d₁ y x r =
      shellTransferCoeff m n r (hammingDist x y) d₀ d₁ := by
  have hdist : hammingDist x y ≤ m := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  by_cases hr : r ≤ m
  · have hpoly := congrArg (fun p : Polynomial ℝ ↦ p.coeff r)
      (sum_twoClassShellTransfer_mul_X_pow m n hn d₀ d₁ y x)
    rw [coeff_shellTransferPoly] at hpoly; simpa [hr] using hpoly
  · have hlt : m < r := Nat.lt_of_not_le hr
    rw [twoClassShellTransfer_def,
      TauCeti.hammingSphere_eq_empty_of_lt y ((Fintype.card_fin m).trans_lt hlt),
      Finset.sum_empty, shellTransferCoeff_eq_zero_of_lt hlt hdist]

/-- Radial invariance: `twoClassShellTransfer` depends on `(x, y)` only via `hammingDist x y`. -/
theorem twoClassShellTransfer_eq_of_hammingDist_eq (m n : ℕ) (hn : 1 ≤ n)
    (d₀ d₁ : ℝ) {x₁ y₁ x₂ y₂ : Fin m → Fin n} (r : ℕ)
    (h : hammingDist x₁ y₁ = hammingDist x₂ y₂) :
    twoClassShellTransfer m n d₀ d₁ y₁ x₁ r = twoClassShellTransfer m n d₀ d₁ y₂ x₂ r := by
  rw [twoClassShellTransfer_eq_shellTransferCoeff m n hn,
    twoClassShellTransfer_eq_shellTransferCoeff m n hn, h]

/-- Polynomial generating function for `shellTransferCoeff m n r t d₀ d₁` over `r = 0, ..., m`. -/
theorem sum_shellTransferCoeff_mul_X_pow (m n t : ℕ) (d₀ d₁ : ℝ) (ht : t ≤ m) :
    ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (shellTransferCoeff m n r t d₀ d₁) * Polynomial.X ^ r =
      (Polynomial.C d₁ + Polynomial.C (d₀ + ((n : ℝ) - 2) * d₁) * Polynomial.X) ^ t *
        (Polynomial.C d₀ + Polynomial.C (((n : ℝ) - 1) * d₁) * Polynomial.X) ^ (m - t) := by
  let P₁ : Polynomial ℝ := Polynomial.C d₁ + Polynomial.C (d₀ + ((n : ℝ) - 2) * d₁) * Polynomial.X
  let P₀ : Polynomial ℝ := Polynomial.C d₀ + Polynomial.C (((n : ℝ) - 1) * d₁) * Polynomial.X
  have hCX : ∀ a b : ℝ, (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := fun a b ↦
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hdeg : (P₁ ^ t * P₀ ^ (m - t)).natDegree < m + 1 := by
    have h1 := Polynomial.natDegree_mul_le (p := P₁ ^ t) (q := P₀ ^ (m - t))
    have h2 := (Polynomial.natDegree_pow_le (p := P₁) (n := t)).trans
      (Nat.mul_le_mul_left t (hCX _ _))
    have h3 := (Polynomial.natDegree_pow_le (p := P₀) (n := m - t)).trans
      (Nat.mul_le_mul_left (m - t) (hCX _ _))
    omega
  have hasum := (Polynomial.as_sum_range_C_mul_X_pow' (P₁ ^ t * P₀ ^ (m - t)) hdeg).symm
  dsimp only [P₁, P₀] at hasum ⊢
  simp_rw [coeff_shellTransferPoly] at hasum; exact hasum

/-- Real generating-function evaluation for `shellTransferCoeff m n r t d₀ d₁` at `ζ : ℝ`. -/
theorem sum_shellTransferCoeff_mul_pow (m n t : ℕ) (d₀ d₁ ζ : ℝ) (ht : t ≤ m) :
    ∑ r ∈ Finset.range (m + 1), shellTransferCoeff m n r t d₀ d₁ * ζ ^ r =
      (d₁ + (d₀ + ((n : ℝ) - 2) * d₁) * ζ) ^ t *
        (d₀ + ((n : ℝ) - 1) * d₁ * ζ) ^ (m - t) := by
  have h := congrArg (Polynomial.eval ζ) (sum_shellTransferCoeff_mul_X_pow m n t d₀ d₁ ht)
  simpa [Polynomial.eval_finsetSum] using h

/-- Column-sum identity for `shellTransferCoeff` summed over target radii `r ≤ m`. -/
theorem sum_shellTransferCoeff_eq (m n t : ℕ) (d₀ d₁ : ℝ) (ht : t ≤ m) :
    ∑ r ∈ Finset.range (m + 1), shellTransferCoeff m n r t d₀ d₁ =
      (d₀ + ((n : ℝ) - 1) * d₁) ^ m := by
  have h := sum_shellTransferCoeff_mul_pow m n t d₀ d₁ 1 ht
  simp only [mul_one, one_pow] at h
  rwa [show d₁ + (d₀ + ((n : ℝ) - 2) * d₁) = d₀ + ((n : ℝ) - 1) * d₁ by ring,
    ← pow_add, Nat.add_sub_of_le ht] at h

private lemma nat_choose_symm_triple {m r t j : ℕ} (hjr : j ≤ r) (hjt : j ≤ t) :
    Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (r - j) =
      Nat.choose m r * Nat.choose r j * Nat.choose (m - r) (t - j) := by
  have h1 := Nat.choose_mul (n := m) hjt
  have h2 := Nat.choose_mul (n := m) hjr
  have ha := Nat.choose_mul (n := m - j) (Nat.le_add_right (t - j) (r - j))
  have hb := Nat.choose_mul (n := m - j) (Nat.le_add_right (r - j) (t - j))
  rw [show (m - j) - (t - j) = m - t by omega, Nat.add_sub_cancel_left] at ha
  rw [show (m - j) - (r - j) = m - r by omega, Nat.add_sub_cancel_left] at hb
  have hcomm : t - j + (r - j) = r - j + (t - j) := Nat.add_comm _ _
  have hsymm : Nat.choose (t - j + (r - j)) (t - j) = Nat.choose (r - j + (t - j)) (r - j) := by
    rw [← Nat.choose_symm (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hcomm]
  rw [h1, mul_assoc, show Nat.choose (m - j) (t - j) * Nat.choose (m - t) (r - j) =
      Nat.choose (m - j) (r - j) * Nat.choose (m - r) (t - j) by rw [← ha, ← hb, hsymm, hcomm],
    ← mul_assoc, ← h2]

/-- Detailed balance between Hamming-sphere cardinalities and `shellTransferCoeff`. -/
theorem card_hammingSphere_mul_shellTransferCoeff (m n r t : ℕ)
    (hr : r ≤ m) (ht : t ≤ m) (d₀ d₁ : ℝ) :
    (Nat.choose m t * (n - 1) ^ t : ℝ) * shellTransferCoeff m n r t d₀ d₁ =
      (Nat.choose m r * (n - 1) ^ r : ℝ) * shellTransferCoeff m n t r d₀ d₁ := by
  rw [shellTransferCoeff_def, shellTransferCoeff_def, Finset.mul_sum, Finset.mul_sum,
    Nat.min_comm r t]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjt : j ≤ t := le_trans (Nat.lt_succ_iff.mp hj) (min_le_left t r)
  have hjr : j ≤ r := le_trans (Nat.lt_succ_iff.mp hj) (min_le_right t r)
  by_cases hsum : t + r - j ≤ m
  · have hbin : (Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (r - j) : ℝ) =
        (Nat.choose m r * Nat.choose r j * Nat.choose (m - r) (t - j) : ℝ) := by
      exact_mod_cast nat_choose_symm_triple hjr hjt
    have hq : ((n : ℝ) - 1) ^ t * ((n : ℝ) - 1) ^ (r - j) =
        ((n : ℝ) - 1) ^ r * ((n : ℝ) - 1) ^ (t - j) := by
      rw [← pow_add, ← pow_add, show t + (r - j) = r + (t - j) by omega]
    have hd1 : d₁ ^ (t - j) * d₁ ^ (r - j) = d₁ ^ (r - j) * d₁ ^ (t - j) := by
      rw [← pow_add, ← pow_add, Nat.add_comm (t - j)]
    have hd0 : d₀ ^ ((m - t) - (r - j)) = d₀ ^ ((m - r) - (t - j)) := by congr 1; omega
    calc
      _ = (Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (r - j) : ℝ) *
            (((n : ℝ) - 1) ^ t * ((n : ℝ) - 1) ^ (r - j)) * (d₁ ^ (t - j) * d₁ ^ (r - j)) *
            (d₀ + ((n : ℝ) - 2) * d₁) ^ j * d₀ ^ ((m - t) - (r - j)) := by rw [mul_pow]; ring
      _ = _ := by rw [hbin, hq, hd1, hd0, mul_pow]; ring
  · simp [Nat.choose_eq_zero_of_lt (show m - t < r - j by omega),
      Nat.choose_eq_zero_of_lt (show m - r < t - j by omega)]

/-- Uniform shell-cardinality eigenvector identity for `shellTransferCoeff`. -/
theorem sum_shellTransferCoeff_mul_card_hammingSphere (m n r : ℕ)
    (hr : r ≤ m) (d₀ d₁ : ℝ) :
    ∑ t ∈ Finset.range (m + 1),
        shellTransferCoeff m n r t d₀ d₁ * (Nat.choose m t * (n - 1) ^ t : ℝ) =
      (Nat.choose m r * (n - 1) ^ r : ℝ) * (d₀ + ((n : ℝ) - 1) * d₁) ^ m := by
  have hcongr :
      ∑ t ∈ Finset.range (m + 1),
          shellTransferCoeff m n r t d₀ d₁ * (Nat.choose m t * (n - 1) ^ t : ℝ) =
        ∑ t ∈ Finset.range (m + 1),
          (Nat.choose m r * (n - 1) ^ r : ℝ) * shellTransferCoeff m n t r d₀ d₁ :=
    Finset.sum_congr rfl fun t ht ↦ (mul_comm _ _).trans
      (card_hammingSphere_mul_shellTransferCoeff m n r t hr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) d₀ d₁)
  rw [hcongr, ← Finset.mul_sum, sum_shellTransferCoeff_eq m n r d₀ d₁ hr]

end TwoClassTransfer

/-! ### 2. One-Layer XY Shell Transfer and Generating Function -/

section OneLayerShellTransfer

/-- One-layer shell-transfer quantity $T_{r, t}^{(y)}(x; \beta)$ summed over
`TauCeti.hammingSphere y r`. -/
noncomputable def oneLayerShellTransfer (m n : ℕ) (y x : Fin m → Fin n) (r : ℕ) (β : ℝ) : ℝ :=
  ∑ z ∈ TauCeti.hammingSphere y r,
    ‖⟪productOneHotKet z, completeXYProductMixer m n β (productOneHotKet x)⟫_ℂ‖
lemma oneLayerShellTransfer_def (m n : ℕ) (y x : Fin m → Fin n) (r : ℕ) (β : ℝ) :
    oneLayerShellTransfer m n y x r β = ∑ z ∈ TauCeti.hammingSphere y r,
      ‖⟪productOneHotKet z, completeXYProductMixer m n β (productOneHotKet x)⟫_ℂ‖ := by rfl
/-- Nonnegativity of `oneLayerShellTransfer`. -/
lemma oneLayerShellTransfer_nonneg (m n : ℕ) (y x : Fin m → Fin n) (r : ℕ) (β : ℝ) :
    0 ≤ oneLayerShellTransfer m n y x r β :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Explicit distance-only shell-transfer coefficient $T_{r, t}(\beta)$ on $[n]^m$ for the
complete-graph block-XY mixer. -/
noncomputable def shellTransfer (m n r t : ℕ) (β : ℝ) : ℝ :=
  shellTransferCoeff m n r t ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖
lemma shellTransfer_def (m n r t : ℕ) (β : ℝ) :
    shellTransfer m n r t β =
      shellTransferCoeff m n r t ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖ := by rfl

/-- Identification of `oneLayerShellTransfer` with `twoClassShellTransfer` for $n \ge 2$. -/
theorem oneLayerShellTransfer_eq_twoClassShellTransfer {m n : ℕ} (hn : 2 ≤ n)
    (y x : Fin m → Fin n) (r : ℕ) (β : ℝ) :
    oneLayerShellTransfer m n y x r β =
      twoClassShellTransfer m n ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖ y x r := by
  rw [oneLayerShellTransfer_def, twoClassShellTransfer_def]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [norm_product_mixer_amplitude hn β z x, twoClassProductKernel_eq_pow]
/-- Evaluation of `oneLayerShellTransfer` in terms of `shellTransfer` and `hammingDist x y`. -/
theorem oneLayerShellTransfer_eq_shellTransfer {m n : ℕ} (hn : 2 ≤ n)
    (y x : Fin m → Fin n) (r : ℕ) (β : ℝ) :
    oneLayerShellTransfer m n y x r β = shellTransfer m n r (hammingDist x y) β := by
  rw [oneLayerShellTransfer_eq_twoClassShellTransfer hn y x r β,
    twoClassShellTransfer_eq_shellTransferCoeff m n (by omega), shellTransfer_def]
/-- Nonnegativity of `shellTransfer m n r t β` for $n \ge 2$ and $t \le m$. -/
theorem shellTransfer_nonneg {m n r t : ℕ} (hn : 2 ≤ n) (ht : t ≤ m) (β : ℝ) :
    0 ≤ shellTransfer m n r t β := by
  let y : Fin m → Fin n := fun _ ↦ ⟨0, by omega⟩
  have hpos : 0 < (TauCeti.hammingSphere y t).card := by
    rw [card_hammingSphere_fin]; exact Nat.mul_pos (Nat.choose_pos ht) (pow_pos (by omega) t)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [← (hammingDist_comm x y).trans (TauCeti.mem_hammingSphere.mp hx),
    ← oneLayerShellTransfer_eq_shellTransfer hn y x r β]
  exact oneLayerShellTransfer_nonneg m n y x r β
/-- Well-definedness of shell transfer: for $n \ge 2$, `oneLayerShellTransfer m n y x r β` depends
only on $r, t, \beta$ and not on $y$ or $x \in S_t(y)$. -/
theorem shell_transfer_well_defined {m n r t : ℕ} (hn : 2 ≤ n)
    {y₁ x₁ y₂ x₂ : Fin m → Fin n} (hx₁ : x₁ ∈ TauCeti.hammingSphere y₁ t)
    (hx₂ : x₂ ∈ TauCeti.hammingSphere y₂ t) (β : ℝ) :
    oneLayerShellTransfer m n y₁ x₁ r β = oneLayerShellTransfer m n y₂ x₂ r β := by
  rw [oneLayerShellTransfer_eq_shellTransfer hn y₁ x₁ r β,
    oneLayerShellTransfer_eq_shellTransfer hn y₂ x₂ r β,
    hammingDist_comm x₁ y₁, TauCeti.mem_hammingSphere.mp hx₁,
    hammingDist_comm x₂ y₂, TauCeti.mem_hammingSphere.mp hx₂]
/-- Vanishing of `shellTransfer m n r t β` when $m < r$ and $t \le m$. -/
lemma shellTransfer_eq_zero_of_lt {m n r t : ℕ} (hr : m < r) (ht : t ≤ m) (β : ℝ) :
    shellTransfer m n r t β = 0 :=
  shellTransferCoeff_eq_zero_of_lt hr ht _ _

/-- Polynomial generating function of the shell-transfer coefficients $T_{r, t}(\beta)$ for
$t \le m$. -/
theorem shell_transfer_generating_poly (m n t : ℕ) (ht : t ≤ m) (β : ℝ) :
    ∑ r ∈ Finset.range (m + 1), Polynomial.C (shellTransfer m n r t β) * Polynomial.X ^ r =
      (Polynomial.C ‖completeXYOffDiagAmp n β‖ +
          Polynomial.C (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) *
            Polynomial.X) ^ t *
        (Polynomial.C ‖completeXYDiagAmp n β‖ +
          Polynomial.C (((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖) * Polynomial.X) ^ (m - t) :=
  sum_shellTransferCoeff_mul_X_pow m n t ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖ ht
/-- Pointwise evaluation of the shell-transfer generating function at $\zeta \in \mathbb{R}$ for
$t \le m$. -/
theorem shell_transfer_generating_eval (m n t : ℕ) (ht : t ≤ m) (β ζ : ℝ) :
    ∑ r ∈ Finset.range (m + 1), shellTransfer m n r t β * ζ ^ r =
      (‖completeXYOffDiagAmp n β‖ +
          (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) * ζ) ^ t *
        (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ * ζ) ^ (m - t) :=
  sum_shellTransferCoeff_mul_pow m n t ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖ ζ ht
/-- Direct generating-function evaluation for `oneLayerShellTransfer` when $n \ge 2$ and
$x \in S_t(y)$. -/
theorem oneLayerShellTransfer_generating_eval {m n t : ℕ} (hn : 2 ≤ n)
    {y x : Fin m → Fin n} (hx : x ∈ TauCeti.hammingSphere y t) (β ζ : ℝ) :
    ∑ r ∈ Finset.range (m + 1), oneLayerShellTransfer m n y x r β * ζ ^ r =
      (‖completeXYOffDiagAmp n β‖ +
          (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) * ζ) ^ t *
        (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖ * ζ) ^ (m - t) := by
  have hdist : hammingDist x y = t :=
    (hammingDist_comm x y).trans (TauCeti.mem_hammingSphere.mp hx)
  have ht : t ≤ m := hdist ▸ (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m))
  simp_rw [oneLayerShellTransfer_eq_shellTransfer hn y x _ β, hdist]
  exact shell_transfer_generating_eval m n t ht β ζ
/-- Explicit binomial sum formula for the shell-transfer coefficient $T_{r, t}(\beta)$. -/
theorem shell_transfer_explicit (m n r t : ℕ) (β : ℝ) :
    shellTransfer m n r t β =
      ∑ j ∈ Finset.range (min t r + 1),
        (Nat.choose t j : ℝ) * (Nat.choose (m - t) (r - j) : ℝ) *
          ‖completeXYOffDiagAmp n β‖ ^ (t - j) *
          (‖completeXYDiagAmp n β‖ + ((n : ℝ) - 2) * ‖completeXYOffDiagAmp n β‖) ^ j *
          ‖completeXYDiagAmp n β‖ ^ (m - t - (r - j)) *
          (((n : ℝ) - 1) * ‖completeXYOffDiagAmp n β‖) ^ (r - j) :=
  shellTransferCoeff_def m n r t ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖
/-- Column sum of the shell-transfer matrix: for $t \le m$,
$\sum_{r=0}^m T_{r, t}(\beta) = q_n(\beta)^m$. -/
theorem sum_shellTransfer_eq (m n t : ℕ) (ht : t ≤ m) (β : ℝ) :
    ∑ r ∈ Finset.range (m + 1), shellTransfer m n r t β = oneLayerTransferWeight n β ^ m := by
  rw [oneLayerTransferWeight_def]
  exact sum_shellTransferCoeff_eq m n t ‖completeXYDiagAmp n β‖ ‖completeXYOffDiagAmp n β‖ ht
/-- Detailed balance $|S_t| T_{r, t}(\beta) = |S_r| T_{t, r}(\beta)$ of `shellTransfer`. -/
theorem card_hammingSphere_mul_shellTransfer {m n r t : ℕ} (hr : r ≤ m) (ht : t ≤ m) (β : ℝ) :
    (Nat.choose m t * (n - 1) ^ t : ℝ) * shellTransfer m n r t β =
      (Nat.choose m r * (n - 1) ^ r : ℝ) * shellTransfer m n t r β :=
  card_hammingSphere_mul_shellTransferCoeff m n r t hr ht _ _
/-- Uniform shell-cardinality eigenvector identity for `shellTransfer`. -/
theorem sum_shellTransfer_mul_card_hammingSphere {m n r : ℕ} (hr : r ≤ m) (β : ℝ) :
    ∑ t ∈ Finset.range (m + 1),
        shellTransfer m n r t β * (Nat.choose m t * (n - 1) ^ t : ℝ) =
      (Nat.choose m r * (n - 1) ^ r : ℝ) * oneLayerTransferWeight n β ^ m := by
  rw [oneLayerTransferWeight_def]
  exact sum_shellTransferCoeff_mul_card_hammingSphere m n r hr _ _

end OneLayerShellTransfer

/-! ### 3. Multilayer Path-Sum Reduction and Exact Shell-Transfer Recursion -/

section MultilayerTransport

/-- Multiplicative weight of a depth-`p` path under a step-indexed kernel `K : ℕ → α → α → ℝ`. -/
def pathTransferWeight {α : Type*} (K : ℕ → α → α → ℝ) (p : ℕ) (path : Fin (p + 1) → α) : ℝ :=
  ∏ j : Fin p, K j.1 (path j.castSucc) (path j.succ)
theorem pathTransferWeight_def {α : Type*} (K : ℕ → α → α → ℝ) (p : ℕ) (path : Fin (p + 1) → α) :
    pathTransferWeight K p path = ∏ j : Fin p, K j.1 (path j.castSucc) (path j.succ) := by rfl
@[simp, grind =] theorem pathTransferWeight_zero {α : Type*} (K : ℕ → α → α → ℝ)
    (path : Fin 1 → α) : pathTransferWeight K 0 path = 1 := by simp [pathTransferWeight_def]
@[simp, grind =] theorem pathTransferWeight_succ {α : Type*} (K : ℕ → α → α → ℝ) (p : ℕ)
    (path : Fin (p + 2) → α) :
    pathTransferWeight K (p + 1) path =
      pathTransferWeight K p (fun i ↦ path i.castSucc) *
        K p (path (Fin.last p).castSucc) (path (Fin.last (p + 1))) := by
  simp [pathTransferWeight_def, Fin.prod_univ_castSucc]
/-- Finite fiber-partition (Fubini) identity decomposing `∑ a, f (R a) * w a` over `R a = r`. -/
theorem sum_f_comp_eq_sum_fiber {α : Type*} [Fintype α] {m : ℕ} (R : α → ℕ)
    (hR : ∀ a, R a ≤ m) (f : ℕ → ℝ) (w : α → ℝ) :
    ∑ a : α, f (R a) * w a =
      ∑ r ∈ Finset.range (m + 1), f r * ∑ a ∈ Finset.univ.filter (fun a ↦ R a = r), w a := by
  have hmaps : ∀ a ∈ (Finset.univ : Finset α), R a ∈ Finset.range (m + 1) := fun a _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hR a))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

/-- Recursive lumped shell-weight vector at depth `ℓ` and radius `r` (`0` for `m < r`). -/
def shellWeightVec (m : ℕ) (v₀ : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => if r ≤ m then v₀ r else 0
  | ℓ + 1, r =>
    if r ≤ m then ∑ t ∈ Finset.range (m + 1), T ℓ r t * shellWeightVec m v₀ T ℓ t else 0
@[simp, grind =] theorem shellWeightVec_zero (m : ℕ) (v₀ : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ) (r : ℕ) :
    shellWeightVec m v₀ T 0 r = if r ≤ m then v₀ r else 0 := by rfl
@[simp, grind =] theorem shellWeightVec_succ (m : ℕ) (v₀ : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ) (ℓ r : ℕ) :
    shellWeightVec m v₀ T (ℓ + 1) r =
      if r ≤ m then ∑ t ∈ Finset.range (m + 1), T ℓ r t * shellWeightVec m v₀ T ℓ t else 0 := by rfl
/-- `shellWeightVec` vanishes for radii strictly greater than `m`. -/
theorem shellWeightVec_of_lt {m : ℕ} (v₀ : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ) (ℓ : ℕ)
    {r : ℕ} (hr : m < r) : shellWeightVec m v₀ T ℓ r = 0 := by
  cases ℓ <;> simp [Nat.not_le_of_gt hr]

private def pathZeroEquiv (α : Type*) : (Fin 1 → α) ≃ α :=
  ⟨fun p ↦ p 0, fun x _ ↦ x, fun p ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
private def pathSnocEquiv (α : Type*) (ℓ : ℕ) : (Fin (ℓ + 1) → α) × α ≃ (Fin (ℓ + 2) → α) where
  toFun x := Fin.snoc (α := fun _ ↦ α) x.1 x.2
  invFun path := (fun i ↦ path i.castSucc, path (Fin.last (ℓ + 1)))
  left_inv x := by ext i <;> simp
  right_inv path := funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- General lumped path-sum theorem: when `w₀` and `K` lump consistently along `R : α → ℕ` into
`v₀` and `T`, `shellWeightVec` equals the weighted sum over depth-`ℓ` paths ending in `R = r`. -/
theorem shellWeightVec_eq_sum_paths {α : Type*} [Fintype α] (m : ℕ)
    (R : α → ℕ) (hR : ∀ a, R a ≤ m) (v₀ : ℕ → ℝ) (w₀ : α → ℝ)
    (K : ℕ → α → α → ℝ) (T : ℕ → ℕ → ℕ → ℝ)
    (hw₀ : ∀ t ≤ m, ∑ x ∈ Finset.univ.filter (fun x ↦ R x = t), w₀ x = v₀ t)
    (hK : ∀ ℓ t r, t ≤ m → r ≤ m → ∀ x, R x = t →
      ∑ z ∈ Finset.univ.filter (fun z ↦ R z = r), K ℓ x z = T ℓ r t)
    (ℓ r : ℕ) (hr : r ≤ m) :
    shellWeightVec m v₀ T ℓ r =
      ∑ path ∈ Finset.univ.filter (fun p : Fin (ℓ + 1) → α ↦ R (p (Fin.last ℓ)) = r),
        w₀ (path 0) * pathTransferWeight K ℓ path := by
  induction ℓ generalizing r with
  | zero =>
    simp only [shellWeightVec_zero, hr, ↓reduceIte, Finset.sum_filter, ← hw₀ r hr]
    refine (Fintype.sum_equiv (pathZeroEquiv α)
      (fun p : Fin 1 → α ↦ if R (p (Fin.last 0)) = r then
        w₀ (p 0) * pathTransferWeight K 0 p else 0)
      (fun x : α ↦ if R x = r then w₀ x else 0) fun p ↦ ?_).symm
    simp [pathZeroEquiv]; rfl
  | succ ℓ ih =>
    simp only [shellWeightVec_succ, hr, ↓reduceIte, Finset.sum_filter]
    have hreidx :
        (∑ path : Fin (ℓ + 2) → α, if R (path (Fin.last (ℓ + 1))) = r then
            w₀ (path 0) * pathTransferWeight K (ℓ + 1) path else 0) =
          ∑ p : Fin (ℓ + 1) → α, ∑ z : α, if R z = r then
            w₀ (p 0) * (pathTransferWeight K ℓ p * K ℓ (p (Fin.last ℓ)) z) else 0 := by
      refine (Fintype.sum_equiv (pathSnocEquiv α ℓ)
        (fun x : (Fin (ℓ + 1) → α) × α ↦ if R x.2 = r then
          w₀ (x.1 0) * (pathTransferWeight K ℓ x.1 * K ℓ (x.1 (Fin.last ℓ)) x.2) else 0)
        (fun path : Fin (ℓ + 2) → α ↦ if R (path (Fin.last (ℓ + 1))) = r then
          w₀ (path 0) * pathTransferWeight K (ℓ + 1) path else 0) ?_).symm.trans
        (Fintype.sum_prod_type _)
      rintro ⟨p, z⟩
      have h0 : (Fin.snoc (α := fun _ ↦ α) p z : Fin (ℓ + 2) → α) 0 = p 0 := by
        change (Fin.snoc (α := fun _ ↦ α) p z : Fin (ℓ + 2) → α) (0 : Fin (ℓ + 1)).castSucc = p 0
        simp
      simp [pathSnocEquiv, h0]
    have hstep :
        (∑ p : Fin (ℓ + 1) → α, ∑ z : α, if R z = r then
            w₀ (p 0) * (pathTransferWeight K ℓ p * K ℓ (p (Fin.last ℓ)) z) else 0) =
          ∑ p : Fin (ℓ + 1) → α,
            T ℓ r (R (p (Fin.last ℓ))) * (w₀ (p 0) * pathTransferWeight K ℓ p) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [show (∑ z : α, if R z = r then
            w₀ (p 0) * (pathTransferWeight K ℓ p * K ℓ (p (Fin.last ℓ)) z) else 0) =
            (w₀ (p 0) * pathTransferWeight K ℓ p) *
              ∑ z ∈ Finset.univ.filter (fun z ↦ R z = r), K ℓ (p (Fin.last ℓ)) z by
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring,
          hK ℓ (R (p (Fin.last ℓ))) r (hR _) hr (p (Fin.last ℓ)) rfl, mul_comm]
    rw [hreidx, hstep, sum_f_comp_eq_sum_fiber (fun p : Fin (ℓ + 1) → α ↦ R (p (Fin.last ℓ)))
      (fun p ↦ hR (p (Fin.last ℓ))) (T ℓ r) (fun p ↦ w₀ (p 0) * pathTransferWeight K ℓ p)]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [← ih t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
/-- Closed-form product evaluation of `shellWeightVec` for uniform shell-cardinality weights. -/
theorem productShellWeightVec_eq_prod_mul_card (m n : ℕ)
    (d₀ d₁ : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    shellWeightVec m (fun t ↦ (Nat.choose m t * (n - 1) ^ t : ℝ))
      (fun ℓ' r' t' ↦ shellTransferCoeff m n r' t' (d₀ ℓ') (d₁ ℓ')) ℓ r =
      (Nat.choose m r * (n - 1) ^ r : ℝ) *
        ∏ j ∈ Finset.range ℓ, (d₀ j + ((n : ℝ) - 1) * d₁ j) ^ m := by
  induction ℓ generalizing r with
  | zero => simp [hr]
  | succ ℓ ih =>
    simp only [shellWeightVec_succ, hr, ↓reduceIte]
    have hcongr :
        ∑ t ∈ Finset.range (m + 1), shellTransferCoeff m n r t (d₀ ℓ) (d₁ ℓ) *
            shellWeightVec m (fun t ↦ (Nat.choose m t * (n - 1) ^ t : ℝ))
              (fun ℓ' r' t' ↦ shellTransferCoeff m n r' t' (d₀ ℓ') (d₁ ℓ')) ℓ t =
          ∑ t ∈ Finset.range (m + 1),
            (shellTransferCoeff m n r t (d₀ ℓ) (d₁ ℓ) * (Nat.choose m t * (n - 1) ^ t : ℝ)) *
              ∏ j ∈ Finset.range ℓ, (d₀ j + ((n : ℝ) - 1) * d₁ j) ^ m :=
      Finset.sum_congr rfl fun t ht ↦ by
        rw [ih t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]; ring
    rw [hcongr, ← Finset.sum_mul,
      sum_shellTransferCoeff_mul_card_hammingSphere m n r hr (d₀ ℓ) (d₁ ℓ),
      Finset.prod_range_succ]; ring
/-- At radius `r = 0`, `productShellWeightVec` reduces to the product of layer eigenvalues. -/
theorem productShellWeightVec_zero_eq_prod (m n : ℕ) (d₀ d₁ : ℕ → ℝ) (ℓ : ℕ) :
    shellWeightVec m (fun t ↦ (Nat.choose m t * (n - 1) ^ t : ℝ))
      (fun ℓ' r' t' ↦ shellTransferCoeff m n r' t' (d₀ ℓ') (d₁ ℓ')) ℓ 0 =
      ∏ j ∈ Finset.range ℓ, (d₀ j + ((n : ℝ) - 1) * d₁ j) ^ m := by
  simpa using productShellWeightVec_eq_prod_mul_card m n d₀ d₁ ℓ 0 (Nat.zero_le m)

/-- Initial uniform shell-count vector $v_t^{(0)} = |S_t(y)| = \binom{m}{t}(n - 1)^t$. -/
def initialShellCount (m n t : ℕ) : ℝ := (Nat.choose m t * (n - 1) ^ t : ℝ)
lemma initialShellCount_def (m n t : ℕ) :
    initialShellCount m n t = (Nat.choose m t * (n - 1) ^ t : ℝ) := by rfl
/-- For $n \ge 1$, `initialShellCount m n t` equals the cardinality of `TauCeti.hammingSphere y t`.
-/
lemma initialShellCount_eq_card_hammingSphere {m n : ℕ} (hn : 1 ≤ n)
    (y : Fin m → Fin n) (t : ℕ) :
    initialShellCount m n t = ((TauCeti.hammingSphere y t).card : ℝ) := by
  rw [initialShellCount_def, card_hammingSphere_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hn, Nat.cast_one]
/-- General multilayer shell-weight vector $v_r^{(\ell)}$ updated by $T_{r, t}(\beta_\ell)$. -/
noncomputable def shellWeightVecGeneral (m n : ℕ) (v₀ : ℕ → ℝ) (β : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  shellWeightVec m v₀ (fun j r t ↦ shellTransfer m n r t (β j))
lemma shellWeightVecGeneral_def (m n : ℕ) (v₀ : ℕ → ℝ) (β : ℕ → ℝ) :
    shellWeightVecGeneral m n v₀ β =
      shellWeightVec m v₀ (fun j r t ↦ shellTransfer m n r t (β j)) := by rfl
@[simp] lemma shellWeightVecGeneral_zero (m n : ℕ) (v₀ : ℕ → ℝ) (β : ℕ → ℝ) (r : ℕ) :
    shellWeightVecGeneral m n v₀ β 0 r = if r ≤ m then v₀ r else 0 :=
  shellWeightVec_zero m v₀ _ r
/-- Recursive step of `shellWeightVecGeneral` for $r \le m$. -/
theorem exact_shell_transfer_recursion_general (m n : ℕ) (v₀ : ℕ → ℝ) (β : ℕ → ℝ) (ℓ r : ℕ)
    (hr : r ≤ m) :
    shellWeightVecGeneral m n v₀ β (ℓ + 1) r =
      ∑ t ∈ Finset.range (m + 1),
        shellTransfer m n r t (β ℓ) * shellWeightVecGeneral m n v₀ β ℓ t := by
  rw [shellWeightVecGeneral_def, shellWeightVec_succ]; simp only [hr, ↓reduceIte]
/-- Uniform-initial-weight shell-transfer vector $v_r^{(\ell)}$ starting from `initialShellCount`.
-/
noncomputable def shellWeightVector (m n : ℕ) (β : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  shellWeightVecGeneral m n (initialShellCount m n) β
lemma shellWeightVector_def (m n : ℕ) (β : ℕ → ℝ) :
    shellWeightVector m n β = shellWeightVecGeneral m n (initialShellCount m n) β := by rfl
@[simp] lemma shellWeightVector_zero_depth (m n : ℕ) (β : ℕ → ℝ) (r : ℕ) :
    shellWeightVector m n β 0 r = if r ≤ m then initialShellCount m n r else 0 :=
  shellWeightVecGeneral_zero m n (initialShellCount m n) β r
/-- Exact shell-transfer recurrence $v_r^{(\ell + 1)} = \sum_{t=0}^m T_{r, t}(\beta_\ell) v_t$. -/
theorem exact_shell_transfer_recursion (m n : ℕ) (β : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    shellWeightVector m n β (ℓ + 1) r =
      ∑ t ∈ Finset.range (m + 1),
        shellTransfer m n r t (β ℓ) * shellWeightVector m n β ℓ t :=
  exact_shell_transfer_recursion_general m n (initialShellCount m n) β ℓ r hr

/-- Transfer weight $\prod_{j=1}^{\ell} |\langle x_j \mid U_M(\beta_j) \mid x_{j-1} \rangle|$ of a
length-$\ell$ product-space path. -/
noncomputable def mixerPathWeight (m n : ℕ) (β : ℕ → ℝ) (ℓ : ℕ)
    (path : Fin (ℓ + 1) → Fin m → Fin n) : ℝ :=
  pathTransferWeight
    (fun j x z ↦ ‖⟪productOneHotKet z, completeXYProductMixer m n (β j) (productOneHotKet x)⟫_ℂ‖)
    ℓ path
lemma mixerPathWeight_def (m n : ℕ) (β : ℕ → ℝ) (ℓ : ℕ) (path : Fin (ℓ + 1) → Fin m → Fin n) :
    mixerPathWeight m n β ℓ path = ∏ j : Fin ℓ,
      ‖⟪productOneHotKet (path j.succ),
        completeXYProductMixer m n (β j.1) (productOneHotKet (path j.castSucc))⟫_ℂ‖ :=
  pathTransferWeight_def _ ℓ path
/-- Nonnegativity of `mixerPathWeight`. -/
lemma mixerPathWeight_nonneg (m n : ℕ) (β : ℕ → ℝ) (ℓ : ℕ) (path : Fin (ℓ + 1) → Fin m → Fin n) :
    0 ≤ mixerPathWeight m n β ℓ path := by
  rw [mixerPathWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
/-- Exact shell-transfer path-sum theorem for general shell-compatible initial weights $w_0$. -/
theorem shellWeightVecGeneral_eq_sum_paths {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (v₀ : ℕ → ℝ) (w₀ : (Fin m → Fin n) → ℝ)
    (hw₀ : ∀ t ≤ m, ∑ x ∈ TauCeti.hammingSphere y t, w₀ x = v₀ t)
    (β : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    shellWeightVecGeneral m n v₀ β ℓ r =
      ∑ path ∈ Finset.univ.filter (fun p : Fin (ℓ + 1) → Fin m → Fin n ↦
          p (Fin.last ℓ) ∈ TauCeti.hammingSphere y r),
        w₀ (path 0) * mixerPathWeight m n β ℓ path := by
  have hmain := shellWeightVec_eq_sum_paths m
    (fun x : Fin m → Fin n ↦ hammingDist y x)
    (fun x ↦ hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m)) v₀ w₀
    (fun j x z ↦ ‖⟪productOneHotKet z, completeXYProductMixer m n (β j) (productOneHotKet x)⟫_ℂ‖)
    (fun j r' t' ↦ shellTransfer m n r' t' (β j))
    (fun t ht ↦ by simpa [← TauCeti.hammingSphere_def] using hw₀ t ht)
    (fun j t' r' _ _ x hx ↦ by
      have h1 := oneLayerShellTransfer_eq_shellTransfer hn y x r' (β j)
      rw [hammingDist_comm x y, hx] at h1
      simpa [oneLayerShellTransfer_def, ← TauCeti.hammingSphere_def] using h1)
    ℓ r hr
  rw [shellWeightVecGeneral_def]; simpa [mixerPathWeight, TauCeti.mem_hammingSphere] using hmain
/-- Exact shell-transfer path-sum identity for uniform initial weights $v_t^{(0)} = |S_t(y)|$. -/
theorem shellWeightVector_eq_sum_paths {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (β : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    shellWeightVector m n β ℓ r =
      ∑ path ∈ Finset.univ.filter (fun p : Fin (ℓ + 1) → Fin m → Fin n ↦
          p (Fin.last ℓ) ∈ TauCeti.hammingSphere y r),
        mixerPathWeight m n β ℓ path := by
  have h := shellWeightVecGeneral_eq_sum_paths hn y (initialShellCount m n) (fun _ ↦ (1 : ℝ))
    (fun t _ ↦ by simp [initialShellCount_eq_card_hammingSphere (by omega) y t]) β ℓ r hr
  simpa [shellWeightVector_def] using h
/-- Target-shell specialization: $v_0^{(p)}$ equals the total transfer weight of depth-$p$ paths
ending at $y$. -/
theorem shellWeightVector_zero_eq_sum_paths {m n : ℕ} (hn : 2 ≤ n) (y : Fin m → Fin n)
    (β : ℕ → ℝ) (p : ℕ) :
    shellWeightVector m n β p 0 =
      ∑ path ∈ Finset.univ.filter (fun q : Fin (p + 1) → Fin m → Fin n ↦ q (Fin.last p) = y),
        mixerPathWeight m n β p path := by
  simpa [TauCeti.hammingSphere_zero] using shellWeightVector_eq_sum_paths hn y β p 0 (Nat.zero_le m)
/-- Closed product formula $v_r^{(\ell)} = |S_r| \prod_{j=0}^{\ell - 1} q_n(\beta_j)^m$ for
$r \le m$. -/
theorem shellWeightVector_eq_card_mul_prod (m n : ℕ) (β : ℕ → ℝ) (ℓ r : ℕ) (hr : r ≤ m) :
    shellWeightVector m n β ℓ r =
      initialShellCount m n r * ∏ j ∈ Finset.range ℓ, oneLayerTransferWeight n (β j) ^ m := by
  have h := productShellWeightVec_eq_prod_mul_card m n
    (fun j ↦ ‖completeXYDiagAmp n (β j)‖) (fun j ↦ ‖completeXYOffDiagAmp n (β j)‖) ℓ r hr
  have hv : initialShellCount m n = fun t ↦ (Nat.choose m t * (n - 1) ^ t : ℝ) :=
    funext (initialShellCount_def m n)
  simpa [shellWeightVector_def, shellWeightVecGeneral_def, hv, shellTransfer_def,
    oneLayerTransferWeight_def] using h
/-- Closed product formula $v_0^{(p)} = \prod_{j=0}^{p - 1} q_n(\beta_j)^m$ for target-shell mass.
-/
theorem shellWeightVector_zero_eq_prod (m n : ℕ) (β : ℕ → ℝ) (p : ℕ) :
    shellWeightVector m n β p 0 =
      ∏ j ∈ Finset.range p, oneLayerTransferWeight n (β j) ^ m := by
  simpa [initialShellCount_def] using shellWeightVector_eq_card_mul_prod m n β p 0 (Nat.zero_le m)
/-- Concrete benchmark witness at $(m, n, p) = (2, 4, 1)$ and $\beta = \beta_\star(4)$. -/
theorem witness_shellTransfer_two_four :
    let y : Fin 2 → Fin 4 := fun _ ↦ 0
    let β : ℕ → ℝ := fun _ ↦ constructiveXYAngle 4
    (TauCeti.hammingSphere y 1).card = 6 ∧
      (∑ r ∈ Finset.range 3, shellTransfer 2 4 r 1 (constructiveXYAngle 4)) = 4 ∧
      shellWeightVector 2 4 β 1 0 = 4 ∧
      (∑ path ∈ Finset.univ.filter (fun q : Fin 2 → Fin 2 → Fin 4 ↦ q (Fin.last 1) = y),
        mixerPathWeight 2 4 β 1 path) = 4 := by
  intro y β
  have hq : oneLayerTransferWeight 4 (constructiveXYAngle 4) = 2 := by
    rw [oneLayerTransferWeight_constructiveXYAngle (by decide)]; norm_num
  have hv0 : shellWeightVector 2 4 β 1 0 = 4 := by
    rw [shellWeightVector_zero_eq_prod, Finset.prod_range_one]; dsimp only [β]; rw [hq]; norm_num
  exact ⟨by rw [card_hammingSphere_fin]; decide,
    by rw [sum_shellTransfer_eq 2 4 1 (by decide), hq]; norm_num, hv0,
    by rw [← shellWeightVector_zero_eq_sum_paths (by decide) y β 1, hv0]⟩

end MultilayerTransport

end Papers.arxiv_2607_13630
