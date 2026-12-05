module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wyatt Benno, Alberto Centelles, Antoine
   Douchet, Khalil Gibran, "Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero
   Knowledge", arXiv:2602.17452, https://arxiv.org/abs/2602.17452. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2602_17452.ProofDAG

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Prefix–Suffix Lookup Table Decomposition and Neural Teleportation

This module formalizes Section 4 (`sec:lookups`, `main.tex:590-648`) of `arXiv:2602.17452`:

* general prefix–suffix multilinear extension factorization across `C` chunks of width `b`
  (Eq. (18), `main.tex:603-621`),
* the two-chunk ReLU prefix–suffix lookup decomposition for `2h`-bit signed two's complement
  integers and its exact multilinear extension identity (`main.tex:622-636`),
* lossless two-sided per-neuron neural teleportation (general and ReLU specializations,
  `main.tex:641`) and global one-sided range compression (`x ↦ x / τ`), saturation exactness,
  and quantitative `tanh` linear-region and saturation-region error bounds (`main.tex:643-648`).

## Main definitions

* `Papers.arxiv_2602_17452.signedVal2h`: signed two's complement decoding of a `2h`-bit input
  split into high and low `h`-bit chunks.
* `Papers.arxiv_2602_17452.reluTable`, `pRelu`, `sOne`, `pNotMSB`, `sRelu`: the ReLU lookup
  table and its four prefix–suffix subtables (`main.tex:629-635`).
* `Papers.arxiv_2602_17452.twoLayerBlock`: two-layer affine–activation–affine neural block for
  two-sided teleportation (`main.tex:641`).

## Main results

* `prefixSuffix_multilinearExtension` and `eval_prefixSuffix_multilinearExtension`: polynomial
  and evaluation forms of the general prefix–suffix MLE factorization (Eq. (18),
  `main.tex:614-616`).
* `reluTable_eq_prefixSuffix` and `relu_prefixSuffix_mle`: Boolean and multilinear extension
  prefix–suffix decomposition of signed `2h`-bit ReLU (`main.tex:629-635`), together with
  closed forms for `sOne`, `pNotMSB`, and `sRelu`.
* `twoSidedTeleportation_lossless` and `twoSidedTeleportation_relu_lossless`: exact function
  preservation of two-sided per-neuron teleportation (`main.tex:641`).
* `oneSidedTeleportation_range`, `oneSidedTeleportation_exact_of_saturated_pos`,
  `oneSidedTeleportation_exact_of_saturated_neg`, `oneSidedTeleportation_tanh_linear_bound`, and
  `oneSidedTeleportation_tanh_saturation_bound`: range shrinkage, saturation exactness, and
  quantitative `tanh` error bounds for global one-sided teleportation (`main.tex:643-648`).
* `nonvacuity_lookupTables`: concrete 4-bit ReLU and `τ = 4` teleportation witness.
-/

public section

namespace Papers.arxiv_2602_17452

open Cslib.BitString MvPolynomial

/-! ### General Prefix–Suffix Decomposition of Large Lookup Tables (Eq. (18)) -/

/-- Multilinear extension of a product of disjoint chunk functions factors as the product of the
renamed chunk multilinear extensions over any commutative ring `R`. -/
theorem multilinearExtension_chunkProd {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ι → (κ → Bool) → R) :
    multilinearExtension (fun x : ι × κ → Bool ↦ ∏ j : ι, f j (fun bit ↦ x (j, bit))) =
      ∏ j : ι, rename (fun bit : κ ↦ (j, bit)) (multilinearExtension (f j)) := by
  have hterm : ∀ j : ι,
      rename (fun bit : κ ↦ (j, bit)) (multilinearExtension (f j)) =
        ∑ a : κ → Bool,
          C (f j a) * ∏ bit : κ, if a bit then X (j, bit) else 1 - X (j, bit) := by
    intro j
    simp only [multilinearExtension, indicatorPoly, map_sum, map_mul, rename_C, map_prod,
      apply_ite (rename (fun bit : κ ↦ (j, bit))), rename_X, map_sub, map_one]
  simp_rw [hterm, Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (Equiv.curry ι κ Bool).symm _ _ fun g ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  congr 1
  simp only [indicatorPoly, Fintype.prod_prod_type]
  rfl

/-- Multilinear extension is additive in the Boolean table function. -/
theorem multilinearExtension_sum {R ι α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (I : Finset α) (f : α → (ι → Bool) → R) :
    multilinearExtension (fun x : ι → Bool ↦ ∑ i ∈ I, f i x) =
      ∑ i ∈ I, multilinearExtension (f i) := by
  simp only [multilinearExtension, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **General Prefix–Suffix MLE Factorization (Polynomial Form)** (Eq. (18), `main.tex:613-618`):
if a `C`-chunk, width-`b` lookup table `T` decomposes on Boolean inputs as
`T(x) = ∑_{i ∈ I} ∏_{j=1}^C s_{i,j}(x^{(j)})`, then its multilinear extension factors identically
as the sum of products of renamed subtable multilinear extensions. -/
theorem prefixSuffix_multilinearExtension {R α : Type*} [CommRing R] {C b : ℕ}
    (I : Finset α) (T : (Fin C × Fin b → Bool) → R)
    (s : α → Fin C → (Fin b → Bool) → R)
    (h : ∀ x : Fin C × Fin b → Bool, T x = ∑ i ∈ I, ∏ j : Fin C, s i j (fun bit ↦ x (j, bit))) :
    multilinearExtension T =
      ∑ i ∈ I, ∏ j : Fin C, rename (fun bit : Fin b ↦ (j, bit)) (multilinearExtension (s i j)) := by
  have hT : T = fun x ↦ ∑ i ∈ I, ∏ j : Fin C, s i j (fun bit ↦ x (j, bit)) := funext h
  rw [hT, multilinearExtension_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact multilinearExtension_chunkProd (s i)

/-- **General Prefix–Suffix MLE Factorization (Evaluation Form)** (Eq. (18), `main.tex:614-616`):
at every evaluation point `r = (r^{(1)}, …, r^{(C)})`,
`T̃(r) = ∑_{i ∈ I} ∏_{j=1}^C s̃_{i,j}(r^{(j)})`. -/
theorem eval_prefixSuffix_multilinearExtension {R α : Type*} [CommRing R] {C b : ℕ}
    (I : Finset α) (T : (Fin C × Fin b → Bool) → R)
    (s : α → Fin C → (Fin b → Bool) → R)
    (h : ∀ x : Fin C × Fin b → Bool, T x = ∑ i ∈ I, ∏ j : Fin C, s i j (fun bit ↦ x (j, bit)))
    (r : Fin C × Fin b → R) :
    eval r (multilinearExtension T) =
      ∑ i ∈ I, ∏ j : Fin C, eval (fun bit : Fin b ↦ r (j, bit)) (multilinearExtension (s i j)) := by
  rw [prefixSuffix_multilinearExtension I T s h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_rename]
  rfl

/-- **Table size compression (strict)** (`main.tex:618`): partitioning `C * b` bits into `C` chunks
of width `b` strictly reduces table size (`C * 2 ^ b < 2 ^ (C * b)`) whenever `2 ≤ C` and `2 ≤ b`
(or `3 ≤ C` and `1 ≤ b`); for `C = 2, b = 1` both equal `4`. -/
theorem prefixSuffix_table_size_lt {C b : ℕ} (h : (2 ≤ C ∧ 2 ≤ b) ∨ (3 ≤ C ∧ 1 ≤ b)) :
    C * 2 ^ b < 2 ^ (C * b) := by
  have hC1 : 1 ≤ C := by omega
  have hpow : C < 2 ^ ((C - 1) * b) := by
    rcases h with ⟨hC2, hb2⟩ | ⟨hC3, hb1⟩
    · by_cases hCeq : C = 2
      · subst hCeq
        simp only [Nat.reduceSub, one_mul]
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
      · have hC3 : 3 ≤ C := by omega
        have hlt : C < 2 ^ (C - 1) := by
          induction C, hC3 using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [hsub, pow_succ]
            omega
        exact lt_of_lt_of_le hlt
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
    · have hlt : C < 2 ^ (C - 1) := by
        induction C, hC3 using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
      exact lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hb1))
  have hmul : C * 2 ^ b < 2 ^ ((C - 1) * b) * 2 ^ b :=
    Nat.mul_lt_mul_of_pos_right hpow (by positivity)
  have hexp : (C - 1) * b + b = C * b := by
    have : C = (C - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.add_mul, one_mul]
  rw [← pow_add, hexp] at hmul
  exact hmul

/-! ### Example: Signed `2h`-Bit ReLU Prefix–Suffix Decomposition (`main.tex:622-636`) -/

/-- Two's complement signed integer value of a `2h`-bit word (`h ≥ 1`) split into high bits `x_hi`
(whose MSB `x_hi ⟨h - 1, _⟩` is the sign bit `b₀`) and low bits `x_lo` (`main.tex:622-626`). -/
def signedVal2h {h : ℕ} (hh : 1 ≤ h) (x_hi x_lo : Fin h → Bool) : ℤ :=
  ((bitsToNat x_hi * 2 ^ h + bitsToNat x_lo : ℕ) : ℤ) -
    if x_hi ⟨h - 1, by omega⟩ then (2 ^ (2 * h) : ℤ) else 0

/-- The ReLU lookup table `ReLU(x_hi, x_lo) = max(0, signedVal2h(x_hi, x_lo))` embedded in a ring
`R` (`main.tex:622-634`). -/
def reluTable {R : Type*} [CommRing R] {h : ℕ} (hh : 1 ≤ h) (x : Fin 2 × Fin h → Bool) : R :=
  ((max 0 (signedVal2h hh (fun bit ↦ x (0, bit)) (fun bit ↦ x (1, bit))) : ℤ) : R)

/-- High-chunk ReLU prefix subtable `p_Relu(x_hi) = (1 - b₀) · val(x_hi) · 2^h`
(`main.tex:631`). -/
def pRelu {R : Type*} [CommRing R] {h : ℕ} (hh : 1 ≤ h) (x_hi : Fin h → Bool) : R :=
  (1 - bitVal R (x_hi ⟨h - 1, by omega⟩)) * (bitsToNat x_hi : R) * (2 ^ h : R)

/-- Constant-one suffix subtable `s_One(x_lo) = 1` (`main.tex:631`). -/
def sOne {R : Type*} [CommRing R] {h : ℕ} (_ : Fin h → Bool) : R :=
  1

/-- Sign-gate prefix subtable `p_NotMSB(x_hi) = 1 - b₀` (`main.tex:633`). -/
def pNotMSB {R : Type*} [CommRing R] {h : ℕ} (hh : 1 ≤ h) (x_hi : Fin h → Bool) : R :=
  1 - bitVal R (x_hi ⟨h - 1, by omega⟩)

/-- Low-chunk identity suffix subtable `s_Relu(x_lo) = val(x_lo)` (`main.tex:633`). -/
def sRelu {R : Type*} [CommRing R] {h : ℕ} (x_lo : Fin h → Bool) : R :=
  (bitsToNat x_lo : R)

/-- **ReLU Boolean Prefix–Suffix Identity** (`main.tex:624, 629-633`):
for every `2h`-bit input `(x_hi, x_lo)`,
`ReLU(x_hi, x_lo) = p_Relu(x_hi) · s_One(x_lo) + p_NotMSB(x_hi) · s_Relu(x_lo)`. -/
theorem reluTable_eq_prefixSuffix {R : Type*} [CommRing R] {h : ℕ} (hh : 1 ≤ h)
    (x : Fin 2 × Fin h → Bool) :
    reluTable (R := R) hh x =
      pRelu (R := R) hh (fun bit ↦ x (0, bit)) * sOne (fun bit ↦ x (1, bit)) +
        pNotMSB (R := R) hh (fun bit ↦ x (0, bit)) * sRelu (fun bit ↦ x (1, bit)) := by
  let x_hi : Fin h → Bool := fun bit ↦ x (0, bit)
  let x_lo : Fin h → Bool := fun bit ↦ x (1, bit)
  change ((max 0 (signedVal2h hh x_hi x_lo) : ℤ) : R) =
    pRelu (R := R) hh x_hi * sOne (R := R) x_lo +
      pNotMSB (R := R) hh x_hi * sRelu (R := R) x_lo
  have hhi_lt : bitsToNat x_hi < 2 ^ h := bitsToNat_lt x_hi
  have hlo_lt : bitsToNat x_lo < 2 ^ h := bitsToNat_lt x_lo
  have htot_lt : bitsToNat x_hi * 2 ^ h + bitsToNat x_lo < 2 ^ (2 * h) := by
    have h2 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
    rw [h2]
    have h1 : bitsToNat x_hi + 1 ≤ 2 ^ h := hhi_lt
    calc bitsToNat x_hi * 2 ^ h + bitsToNat x_lo
        < bitsToNat x_hi * 2 ^ h + 2 ^ h := Nat.add_lt_add_left hlo_lt _
      _ = (bitsToNat x_hi + 1) * 2 ^ h := by ring
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_right _ h1
  cases hmsb : x_hi ⟨h - 1, by omega⟩
  · have hnonneg : (0 : ℤ) ≤ signedVal2h hh x_hi x_lo := by
      simp only [signedVal2h, hmsb, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact Nat.cast_nonneg _
    rw [max_eq_right hnonneg]
    simp only [signedVal2h, hmsb, Bool.false_eq_true, ↓reduceIte, sub_zero, pRelu, sOne, pNotMSB,
      sRelu, bitVal, sub_zero, one_mul, mul_one]
    push_cast
    rfl
  · have hneg : signedVal2h hh x_hi x_lo ≤ 0 := by
      simp only [signedVal2h, hmsb, ↓reduceIte]
      have hcast : ((bitsToNat x_hi * 2 ^ h + bitsToNat x_lo : ℕ) : ℤ) < (2 ^ (2 * h) : ℤ) := by
        exact_mod_cast htot_lt
      linarith
    rw [max_eq_left hneg]
    simp [pRelu, sOne, pNotMSB, sRelu, bitVal, hmsb]

/-- **ReLU Prefix–Suffix Multilinear Extension Decomposition** (`main.tex:635`):
at every evaluation point `(r_hi, r_lo) ∈ R^h × R^h`,
`ReLŨ(r_hi, r_lo) = p̃_Relu(r_hi) · s̃_One(r_lo) + p̃_NotMSB(r_hi) · s̃_Relu(r_lo)`. -/
theorem relu_prefixSuffix_mle {R : Type*} [CommRing R] {h : ℕ} (hh : 1 ≤ h)
    (r_hi r_lo : Fin h → R) :
    eval (fun p : Fin 2 × Fin h ↦ if p.1 = 0 then r_hi p.2 else r_lo p.2)
        (multilinearExtension (reluTable hh)) =
      eval r_hi (multilinearExtension (pRelu hh)) * eval r_lo (multilinearExtension sOne) +
        eval r_hi (multilinearExtension (pNotMSB hh)) * eval r_lo (multilinearExtension sRelu) := by
  let s : Fin 2 → Fin 2 → (Fin h → Bool) → R := fun i j ↦
    match i.val, j.val with
    | 0, 0 => pRelu hh
    | 0, _ => sOne
    | _, 0 => pNotMSB hh
    | _, _ => sRelu
  have hdecomp : ∀ x : Fin 2 × Fin h → Bool,
      reluTable hh x =
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), ∏ j : Fin 2, s i j (fun bit ↦ x (j, bit)) := by
    intro x
    rw [reluTable_eq_prefixSuffix hh x, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    rfl
  have heval := eval_prefixSuffix_multilinearExtension (Finset.univ : Finset (Fin 2))
    (reluTable hh) s hdecomp (fun p ↦ if p.1 = 0 then r_hi p.2 else r_lo p.2)
  rw [heval, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  rfl

/-- Closed-form MLE of `sOne`: `s̃_One(r_lo) = 1` for all `r_lo`. -/
theorem eval_multilinearExtension_sOne {R : Type*} [CommRing R] {h : ℕ} (r_lo : Fin h → R) :
    eval r_lo (multilinearExtension sOne) = 1 := by
  rw [← sum_eqMLE_mul]
  simpa [sOne] using sum_eqMLE_eq_one r_lo

/-- Closed-form MLE of a single Boolean coordinate `b ↦ bitVal R (b j)`. -/
theorem eval_multilinearExtension_coord {R : Type*} [CommRing R] {h : ℕ}
    (j : Fin h) (r : Fin h → R) :
    eval r (multilinearExtension fun b : Fin h → Bool ↦ bitVal R (b j)) = r j := by
  have hprod : ∏ i : Fin h, (if i = j then r j else 1) = r j := by
    rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [← hprod]
  have hrewrite :
      eval r (multilinearExtension fun b : Fin h → Bool ↦ bitVal R (b j)) =
        ∏ i : Fin h,
          ∑ c : Bool, if c then r i else (if i = j then 0 else 1 - r i) := by
    rw [Fintype.prod_sum, eval_multilinearExtension_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [eval_indicatorPoly_apply]
    cases hbj : b j
    · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, zero_mul]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hbj])
    · simp only [bitVal, ↓reduceIte, one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hbj]
      · simp [hij]
  rw [hrewrite]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Closed-form MLE of `pNotMSB`: `p̃_NotMSB(r_hi) = 1 - r_hi ⟨h - 1, _⟩` (`main.tex:633`). -/
theorem eval_multilinearExtension_pNotMSB {R : Type*} [CommRing R] {h : ℕ} (hh : 1 ≤ h)
    (r_hi : Fin h → R) :
    eval r_hi (multilinearExtension (pNotMSB hh)) = 1 - r_hi ⟨h - 1, by omega⟩ := by
  have hsub : pNotMSB hh = fun b ↦ (1 : R) - bitVal R (b ⟨h - 1, by omega⟩) := rfl
  rw [hsub, ← sum_eqMLE_mul]
  have hsplit : ∑ b : Fin h → Bool,
        eqMLE r_hi (bitPoint b) * (1 - bitVal R (b ⟨h - 1, by omega⟩)) =
      (∑ b : Fin h → Bool, eqMLE r_hi (bitPoint b)) -
        ∑ b : Fin h → Bool, eqMLE r_hi (bitPoint b) * bitVal R (b ⟨h - 1, by omega⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsplit, sum_eqMLE_eq_one, sum_eqMLE_mul, eval_multilinearExtension_coord]

/-- Closed-form MLE of `sRelu`: `s̃_Relu(r_lo) = ∑ j, 2^j · r_lo j` (`main.tex:633`). -/
theorem eval_multilinearExtension_sRelu {R : Type*} [CommRing R] {h : ℕ} (r_lo : Fin h → R) :
    eval r_lo (multilinearExtension sRelu) = ∑ j : Fin h, (2 ^ j.val : R) * r_lo j := by
  have hs : sRelu = fun b : Fin h → Bool ↦ ∑ j : Fin h, (2 ^ j.val : R) * bitVal R (b j) :=
    funext fun b ↦ natCast_bitsToNat b
  rw [hs, multilinearExtension_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_eqMLE_mul]
  have hpull : ∑ b : Fin h → Bool, eqMLE r_lo (bitPoint b) * ((2 ^ j.val : R) * bitVal R (b j)) =
      (2 ^ j.val : R) * ∑ b : Fin h → Bool, eqMLE r_lo (bitPoint b) * bitVal R (b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpull, sum_eqMLE_mul, eval_multilinearExtension_coord]

/-! ### Section 4.2: Neural Teleportation for Lookup Table Compression (`main.tex:637-648`) -/

/-- A two-layer affine–activation–affine neural block
`y_k(x) = ∑_i W₂ k i · σ_i (∑_j W₁ i j · x_j + b₁ i) + b₂ k` (`main.tex:641`). -/
def twoLayerBlock {R : Type*} [CommSemiring R] {dIn dHid dOut : ℕ}
    (W₁ : Fin dHid → Fin dIn → R) (b₁ : Fin dHid → R)
    (σ : Fin dHid → R → R)
    (W₂ : Fin dOut → Fin dHid → R) (b₂ : Fin dOut → R)
    (x : Fin dIn → R) : Fin dOut → R :=
  fun k ↦ (∑ i : Fin dHid, W₂ k i * σ i ((∑ j : Fin dIn, W₁ i j * x j) + b₁ i)) + b₂ k

/-- **Two-sided per-neuron teleportation is lossless** (`main.tex:641`):
dividing pre-activation weights and bias of neuron `i` by `λ i ≠ 0`, applying the rescaled
activation `u ↦ c i * σ i (λ i * u)` with compensating factor `c i ≠ 0`, and dividing downstream
weights by `c i` computes the exact same function for every input `x`. -/
theorem twoSidedTeleportation_lossless {F : Type*} [Field F] {dIn dHid dOut : ℕ}
    (W₁ : Fin dHid → Fin dIn → F) (b₁ : Fin dHid → F)
    (σ : Fin dHid → F → F)
    (W₂ : Fin dOut → Fin dHid → F) (b₂ : Fin dOut → F)
    (lam comp : Fin dHid → F) (hlam : ∀ i, lam i ≠ 0) (hcomp : ∀ i, comp i ≠ 0) :
    twoLayerBlock
        (fun i j ↦ W₁ i j / lam i)
        (fun i ↦ b₁ i / lam i)
        (fun i u ↦ comp i * σ i (lam i * u))
        (fun k i ↦ W₂ k i / comp i)
        b₂ =
      twoLayerBlock W₁ b₁ σ W₂ b₂ := by
  funext x k
  simp only [twoLayerBlock]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpre : lam i * ((∑ j : Fin dIn, W₁ i j / lam i * x j) + b₁ i / lam i) =
      (∑ j : Fin dIn, W₁ i j * x j) + b₁ i := by
    rw [mul_add, Finset.mul_sum, mul_div_cancel₀ _ (hlam i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi := hlam i
    field_simp [hi]
  rw [hpre]
  have hc := hcomp i
  field_simp [hc]

/-- **Two-sided per-neuron teleportation for ReLU is lossless without modifying the activation**
(`main.tex:641`): dividing pre-activation weights and biases of neuron `i` by `λ i > 0` and
multiplying downstream weights by `λ i` preserves `twoLayerBlock` identically. -/
theorem twoSidedTeleportation_relu_lossless {dIn dHid dOut : ℕ}
    (W₁ : Fin dHid → Fin dIn → ℝ) (b₁ : Fin dHid → ℝ)
    (W₂ : Fin dOut → Fin dHid → ℝ) (b₂ : Fin dOut → ℝ)
    (lam : Fin dHid → ℝ) (hlam : ∀ i, 0 < lam i) :
    twoLayerBlock
        (fun i j ↦ W₁ i j / lam i)
        (fun i ↦ b₁ i / lam i)
        (fun _ u ↦ max 0 u)
        (fun k i ↦ W₂ k i * lam i)
        b₂ =
      twoLayerBlock W₁ b₁ (fun _ u ↦ max 0 u) W₂ b₂ := by
  funext x k
  simp only [twoLayerBlock]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_pos : 0 < lam i := hlam i
  have hi_ne : lam i ≠ 0 := ne_of_gt hi_pos
  have hsum : (∑ j : Fin dIn, W₁ i j / lam i * x j) + b₁ i / lam i =
      ((∑ j : Fin dIn, W₁ i j * x j) + b₁ i) / lam i := by
    symm
    rw [add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, mul_assoc]
  congr 1
  calc lam i * max 0 (((∑ j : Fin dIn, W₁ i j * x j) + b₁ i) / lam i)
      = max (lam i * 0) (lam i * (((∑ j : Fin dIn, W₁ i j * x j) + b₁ i) / lam i)) :=
        mul_max_of_nonneg _ _ (le_of_lt hi_pos)
    _ = max 0 ((∑ j : Fin dIn, W₁ i j * x j) + b₁ i) := by
        rw [mul_zero, mul_div_cancel₀ _ hi_ne]

/-- **Global one-sided teleportation range compression** (`main.tex:643-647`):
dividing by `τ > 0` maps `[-R, R]` into `[-(R / τ), R / τ]` (e.g., for `τ = 4`, from `[-R, R]`
to `[-R/4, R/4]`). -/
theorem oneSidedTeleportation_range {R τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ Set.Icc (-R) R) :
    x / τ ∈ Set.Icc (-(R / τ)) (R / τ) := by
  rcases hx with ⟨hlo, hhi⟩
  constructor
  · rw [← neg_div]
    exact div_le_div_of_nonneg_right hlo (le_of_lt hτ)
  · exact div_le_div_of_nonneg_right hhi (le_of_lt hτ)

/-- **Exactness in positive saturation region** (`main.tex:645`): if `σ` is constant on `[M, ∞)`
(`M ≥ 0`) and `τ ≥ 1`, then `σ (x / τ) = σ x` for every `x ≥ τ * M`. -/
theorem oneSidedTeleportation_exact_of_saturated_pos {α : Type*} {σ : ℝ → α} {c : α}
    {M τ x : ℝ} (hM : 0 ≤ M) (hτ : 1 ≤ τ) (hsat : ∀ u, M ≤ u → σ u = c) (hx : τ * M ≤ x) :
    σ (x / τ) = σ x := by
  have hτ_pos : 0 < τ := by linarith
  have hdiv : M ≤ x / τ := (le_div_iff₀ hτ_pos).mpr (by linarith)
  have hxM : M ≤ x := by nlinarith
  rw [hsat (x / τ) hdiv, hsat x hxM]

/-- **Exactness in negative saturation region** (`main.tex:645`): if `σ` is constant on `(-∞, -M]`
(`M ≥ 0`) and `τ ≥ 1`, then `σ (x / τ) = σ x` for every `x ≤ -(τ * M)`. -/
theorem oneSidedTeleportation_exact_of_saturated_neg {α : Type*} {σ : ℝ → α} {c : α}
    {M τ x : ℝ} (hM : 0 ≤ M) (hτ : 1 ≤ τ) (hsat : ∀ u, u ≤ -M → σ u = c) (hx : x ≤ -(τ * M)) :
    σ (x / τ) = σ x := by
  have hτ_pos : 0 < τ := by linarith
  have hdiv : x / τ ≤ -M := (div_le_iff₀ hτ_pos).mpr (by linarith)
  have hxM : x ≤ -M := by nlinarith
  rw [hsat (x / τ) hdiv, hsat x hxM]

/-- For `0 ≤ y ≤ x`, `0 ≤ tanh x - tanh y ≤ x - y` (1-Lipschitzness of `Real.tanh` on `[0, ∞)`). -/
private theorem tanh_sub_le_sub_of_nonneg {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    Real.tanh x - Real.tanh y ≤ x - y := by
  have hd : 0 ≤ x - y := sub_nonneg.mpr hyx
  have hty : 0 ≤ Real.tanh y := Real.tanh_nonneg hy
  have htd : 0 ≤ Real.tanh (x - y) := Real.tanh_nonneg hd
  have hden_ge : 1 ≤ 1 + Real.tanh y * Real.tanh (x - y) := by nlinarith
  have hden_pos : 0 < 1 + Real.tanh y * Real.tanh (x - y) := by linarith
  have hadd : Real.tanh x =
      (Real.tanh y + Real.tanh (x - y)) / (1 + Real.tanh y * Real.tanh (x - y)) := by
    have h := Real.tanh_add y (x - y)
    rwa [add_sub_cancel] at h
  have hdiff : Real.tanh x - Real.tanh y =
      Real.tanh (x - y) * (1 - Real.tanh y ^ 2) / (1 + Real.tanh y * Real.tanh (x - y)) := by
    rw [hadd]
    field_simp [ne_of_gt hden_pos]
    ring
  rw [hdiff]
  have hnum : Real.tanh (x - y) * (1 - Real.tanh y ^ 2) ≤ Real.tanh (x - y) := by
    have hsq : 0 ≤ Real.tanh y ^ 2 := sq_nonneg _
    nlinarith
  calc Real.tanh (x - y) * (1 - Real.tanh y ^ 2) / (1 + Real.tanh y * Real.tanh (x - y))
      ≤ Real.tanh (x - y) / 1 := by
        rw [div_one]
        exact (div_le_iff₀ hden_pos).mpr (by nlinarith)
    _ = Real.tanh (x - y) := div_one _
    _ ≤ x - y := Real.tanh_le_self hd

/-- **Linear-region distortion bound for `Real.tanh` under one-sided teleportation**
(`main.tex:645`): for all `x : ℝ` and `τ ≥ 1`, `|tanh(x / τ) - tanh(x)| ≤ (1 - 1 / τ) * |x|`. -/
theorem oneSidedTeleportation_tanh_linear_bound {x τ : ℝ} (hτ : 1 ≤ τ) :
    |Real.tanh (x / τ) - Real.tanh x| ≤ (1 - 1 / τ) * |x| := by
  have hτ_pos : 0 < τ := by linarith
  have hnonneg : ∀ u : ℝ, 0 ≤ u → |Real.tanh (u / τ) - Real.tanh u| ≤ (1 - 1 / τ) * u := by
    intro u hu
    have hdiv_nonneg : 0 ≤ u / τ := div_nonneg hu (le_of_lt hτ_pos)
    have hdiv_le : u / τ ≤ u := div_le_self hu hτ
    have hmono : Real.tanh (u / τ) ≤ Real.tanh u := Real.tanh_strictMono.monotone hdiv_le
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
    calc Real.tanh u - Real.tanh (u / τ)
        ≤ u - u / τ := tanh_sub_le_sub_of_nonneg hdiv_nonneg hdiv_le
      _ = (1 - 1 / τ) * u := by ring
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hnonneg x hx
  · rw [abs_of_nonpos hx]
    have hneg : |Real.tanh (x / τ) - Real.tanh x| = |Real.tanh ((-x) / τ) - Real.tanh (-x)| := by
      rw [neg_div, Real.tanh_neg, Real.tanh_neg]
      rw [show -Real.tanh (x / τ) - -Real.tanh x = -(Real.tanh (x / τ) - Real.tanh x) by ring,
        abs_neg]
    rw [hneg]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

/-- **Exponential saturation-region distortion bound for `Real.tanh` under one-sided teleportation**
(`main.tex:645`): for all `x : ℝ` and `τ ≥ 1`,
`|tanh(x / τ) - tanh(x)| ≤ 2 * exp(-2 * |x| / τ)`. -/
theorem oneSidedTeleportation_tanh_saturation_bound {x τ : ℝ} (hτ : 1 ≤ τ) :
    |Real.tanh (x / τ) - Real.tanh x| ≤ 2 * Real.exp (-2 * |x| / τ) := by
  have hτ_pos : 0 < τ := by linarith
  have htail : ∀ u : ℝ, 0 ≤ u → 1 - Real.tanh u ≤ 2 * Real.exp (-2 * u) := by
    intro u _
    rw [Real.tanh_eq]
    have hpos : 0 < Real.exp u + Real.exp (-u) := by positivity
    have hsub : 1 - (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) =
        2 * Real.exp (-u) / (Real.exp u + Real.exp (-u)) := by
      field_simp [ne_of_gt hpos]
      ring
    rw [hsub]
    have hexp_le : Real.exp u ≤ Real.exp u + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    have h1 : 2 * Real.exp (-u) / (Real.exp u + Real.exp (-u)) ≤ 2 * Real.exp (-u) / Real.exp u :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos u) hexp_le
    refine h1.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      |Real.tanh (u / τ) - Real.tanh u| ≤ 2 * Real.exp (-2 * u / τ) := by
    intro u hu
    have hdiv_nonneg : 0 ≤ u / τ := div_nonneg hu (le_of_lt hτ_pos)
    have hdiv_le : u / τ ≤ u := div_le_self hu hτ
    have hmono : Real.tanh (u / τ) ≤ Real.tanh u := Real.tanh_strictMono.monotone hdiv_le
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
    have hlt1 : Real.tanh u < 1 := Real.tanh_lt_one u
    calc Real.tanh u - Real.tanh (u / τ)
        ≤ 1 - Real.tanh (u / τ) := by linarith
      _ ≤ 2 * Real.exp (-2 * (u / τ)) := htail (u / τ) hdiv_nonneg
      _ = 2 * Real.exp (-2 * u / τ) := by rw [mul_div_assoc]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hnonneg x hx
  · rw [abs_of_nonpos hx]
    have hneg : |Real.tanh (x / τ) - Real.tanh x| = |Real.tanh ((-x) / τ) - Real.tanh (-x)| := by
      rw [neg_div, Real.tanh_neg, Real.tanh_neg]
      rw [show -Real.tanh (x / τ) - -Real.tanh x = -(Real.tanh (x / τ) - Real.tanh x) by ring,
        abs_neg]
    rw [hneg]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate intended-domain witness: 4-bit signed ReLU (`h = 2`, 16 entries, negative input
`-7` mapping to `0` and positive input `+5` mapping to `5`) verifying the prefix–suffix MLE
decomposition together with `τ = 4` range compression and `tanh` distortion bounds. -/
theorem nonvacuity_lookupTables :
    ∃ (r_hi r_lo : Fin 2 → ℚ),
      signedVal2h (h := 2) (by decide) ![false, true] ![true, false] = -7 ∧
      signedVal2h (h := 2) (by decide) ![true, false] ![true, false] = 5 ∧
      eval (fun p : Fin 2 × Fin 2 ↦ if p.1 = 0 then r_hi p.2 else r_lo p.2)
          (multilinearExtension (reluTable (R := ℚ) (h := 2) (by decide))) =
        eval r_hi (multilinearExtension (pRelu (R := ℚ) (h := 2) (by decide))) * 1 +
          (1 - r_hi ⟨1, by decide⟩) *
            (∑ j : Fin 2, (2 ^ j.val : ℚ) * r_lo j) ∧
      ((3 : ℝ) / 4 ∈ Set.Icc (-(4 / 4 : ℝ)) (4 / 4)) ∧
      |Real.tanh ((3 : ℝ) / 4) - Real.tanh 3| ≤ 2 * Real.exp (-2 * |(3 : ℝ)| / 4) := by
  let r_hi : Fin 2 → ℚ := ![2, 3]
  let r_lo : Fin 2 → ℚ := ![5, 7]
  refine ⟨r_hi, r_lo, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [signedVal2h, bitsToNat_eq_sum]
    decide
  · simp only [signedVal2h, bitsToNat_eq_sum]
    decide
  · have h := relu_prefixSuffix_mle (R := ℚ) (h := 2) (by decide) r_hi r_lo
    rw [eval_multilinearExtension_sOne, eval_multilinearExtension_pNotMSB,
      eval_multilinearExtension_sRelu] at h
    exact h
  · exact oneSidedTeleportation_range (R := 4) (τ := 4) (x := 3) (by norm_num)
      ⟨by norm_num, by norm_num⟩
  · exact oneSidedTeleportation_tanh_saturation_bound (x := 3) (τ := 4) (by norm_num)

end Papers.arxiv_2602_17452
