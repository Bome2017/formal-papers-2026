module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_21.Defs
public import Papers.lipics_ccc_2026_21.WalkBias
public import PaperLib.InformationTheory.Coding.ExpanderSmallBias
public import CslibFrontier.Probability.SmallBias.Powering
public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Expander and Small-Bias Gadgets for Theorem 1

This module assembles the four explicit building blocks required for the wide replacement product
construction in Theorem 1 of Cohen and Cohen (LIPIcs CCC 2026), *Wide Replacement Products Meet
Gray Codes: Toward Optimal Small-Bias Sets*:

1. **ABNNR92 binary linear codes as small-bias sample spaces** (`zmod2AddEquivBool`,
   `linearCodeSample`, `isSmallBias_linearCodeSample`, `abnnrOuterExists`): converts the explicit
   linear-length small-bias code `PaperLib.InformationTheory.Coding.abnnrGenMap` into an explicit
   small-bias sample space on `Cslib.BitString n` of size linear in `n` and polynomial in `1 / η`.
2. **Square-grid padding onto `ZMod m × ZMod m`** (`padToSquareMap`, `padToSquare_isSmallBias`,
   `exists_padToSquare_smallBias`, `exists_abnnr_square_smallBias`): tiles an `(η / 2)`-biased
   sample space onto `ZMod m × ZMod m` while preserving `η`-bias and keeping `m² ≤ 2 · N₁`.
3. **Explicit locally invertible outer expander** (`labelEquiv`, `outerExpander`,
   `isLocallyInvertible_outerExpander`, `spectralExpansion_outerExpander_le`): reindexes the
   `r`-th power of the lazy shear-translation expander on `ZMod m × ZMod m` to label group
   `Cslib.BitString (4 * r)` with spectral expansion at most `(1 - 1 / 8192) ^ r`.
4. **Explicit inner Cayley expander** (`bitStringMulAddEquiv`, `spectralExpansion_eq_of_equiv`,
   `spectralExpansion_cayleyRotationMap_le`, `exists_innerCayley_expander`): transports the
   AGHP powering small-bias space (`Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`) into
   a symmetric Cayley multigraph on `Fin s → Cslib.BitString (4 * r)` of degree `2 ^ (2 * b)` and
   spectral expansion at most `(s * (4 * r) - 1) / 2 ^ b`.

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.lipics_ccc_2026_21.zmod2ToBool`, `boolToZMod2`, `zmod2AddEquivBool`: explicit additive
  isomorphism `ZMod 2 ≃+ Bool`.
* `Papers.lipics_ccc_2026_21.linearCodeSample`: transpose sample space of a binary linear map.
* `Papers.lipics_ccc_2026_21.abnnrPolyExp`: universal polynomial exponent for ABNNR92 length.
* `Papers.lipics_ccc_2026_21.padToSquareMap`: tiling map from `ZMod m × ZMod m` to `BitString n`.
* `Papers.lipics_ccc_2026_21.labelEquiv`, `outerExpander`: locally invertible outer expander on
  `ZMod m × ZMod m` with label group `Cslib.BitString (4 * r)`.
* `Papers.lipics_ccc_2026_21.bitStringMulAddEquiv`: additive equivalence
  `Cslib.BitString (s * k) ≃+ (Fin s → Cslib.BitString k)`.

## Main results

* `Papers.lipics_ccc_2026_21.isSmallBias_linearCodeSample`
* `Papers.lipics_ccc_2026_21.abnnrOuterExists`
* `Papers.lipics_ccc_2026_21.padToSquare_isSmallBias`
* `Papers.lipics_ccc_2026_21.exists_padToSquare_smallBias`
* `Papers.lipics_ccc_2026_21.exists_abnnr_square_smallBias`
* `Papers.lipics_ccc_2026_21.isLocallyInvertible_outerExpander`
* `Papers.lipics_ccc_2026_21.spectralExpansion_outerExpander_le`
* `Papers.lipics_ccc_2026_21.spectralExpansion_eq_of_equiv`
* `Papers.lipics_ccc_2026_21.exists_innerCayley_expander`
-/

public section

namespace Papers.lipics_ccc_2026_21

open Finset
open scoped BigOperators

/-! ### Part 1: `ZMod 2` / `BitString` Conversion and Explicit ABNNR92 Outer Sample Space -/

section ZMod2BitString

/-- Map `ZMod 2` to `Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

/-- Map `Bool` to `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

@[simp]
theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by
  decide

@[simp]
theorem zmod2ToBool_one : zmod2ToBool 1 = true := by
  decide

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := by
  rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := by
  rfl

@[simp]
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  revert x
  decide

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

theorem zmod2ToBool_add (x y : ZMod 2) :
    zmod2ToBool (x + y) = zmod2ToBool x + zmod2ToBool y := by
  revert x y
  decide

/-- Explicit additive equivalence `ZMod 2 ≃+ Bool` (where `Bool` has XOR addition). -/
def zmod2AddEquivBool : ZMod 2 ≃+ Bool where
  toFun := zmod2ToBool
  invFun := boolToZMod2
  left_inv := boolToZMod2_zmod2ToBool
  right_inv := zmod2ToBool_boolToZMod2
  map_add' := zmod2ToBool_add

@[simp]
theorem zmod2AddEquivBool_apply (x : ZMod 2) : zmod2AddEquivBool x = zmod2ToBool x := by
  rfl

@[simp]
theorem zmod2AddEquivBool_symm_apply (b : Bool) : zmod2AddEquivBool.symm b = boolToZMod2 b := by
  rfl

/-- Transpose sample space associated to a binary linear encoding map
`L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)`: seed `i : Fin N` produces the `n`-bit string
whose `j`-th bit is the `i`-th coordinate of `L e_j`. -/
def linearCodeSample {n N : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (i : Fin N) : Cslib.BitString n :=
  fun j ↦ zmod2ToBool (L (fun j' ↦ if j' = j then 1 else 0) i)

theorem linearCodeSample_apply {n N : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (i : Fin N) (j : Fin n) :
    linearCodeSample L i j = zmod2ToBool (L (fun j' ↦ if j' = j then 1 else 0) i) := by
  rfl

private theorem sum_linearCodeSample_eq {n N : ℕ}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (T : Finset (Fin n)) (i : Fin N) :
    (∑ j ∈ T, linearCodeSample L i j) =
      zmod2ToBool (L (fun j ↦ if j ∈ T then (1 : ZMod 2) else 0) i) := by
  have hmsg : (fun j' : Fin n ↦ if j' ∈ T then (1 : ZMod 2) else 0) =
      ∑ j ∈ T, (fun j' : Fin n ↦ if j' = j then (1 : ZMod 2) else 0) := by
    funext j'
    rw [Finset.sum_apply]
    simp only [Finset.sum_ite_eq]
  rw [hmsg, map_sum, Finset.sum_apply, ← zmod2AddEquivBool_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

private theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem chi_eq_canonicalAddChar_sum {n : ℕ} (T : Finset (Fin n)) (x : Cslib.BitString n) :
    ((Cslib.BitString.chi ℝ T x : ℝ) : ℂ) =
      PaperLib.InformationTheory.Coding.canonicalAddChar (ZMod 2)
        (boolToZMod2 (∑ j ∈ T, x j)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp [Bool.zero_eq_false]
  | insert a s ha ih =>
    rw [Cslib.BitString.chi, Finset.prod_insert ha, ← Cslib.BitString.chi, Complex.ofReal_mul, ih,
      Finset.sum_insert ha, boolToZMod2_add,
      PaperLib.InformationTheory.Coding.canonicalAddChar_add]
    congr 1
    cases x a <;>
      simp [PaperLib.InformationTheory.Coding.canonicalAddChar_zmod_two]

private theorem chi_linearCodeSample_eq_canonicalAddChar {n N : ℕ}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (T : Finset (Fin n)) (i : Fin N) :
    ((Cslib.BitString.chi ℝ T (linearCodeSample L i) : ℝ) : ℂ) =
      PaperLib.InformationTheory.Coding.canonicalAddChar (ZMod 2)
        (1 * L (fun j ↦ if j ∈ T then (1 : ZMod 2) else 0) i) := by
  rw [chi_eq_canonicalAddChar_sum, sum_linearCodeSample_eq, boolToZMod2_zmod2ToBool, one_mul]

/-- If every nonzero codeword of a binary linear map `L : (Fin n → ZMod 2) →ₗ (Fin N → ZMod 2)` is
`η`-biased (`IsVectorBiased`), then the uniform distribution over the transpose sample space
`linearCodeSample L` is `η`-biased (`Cslib.BitString.IsSmallBias`). -/
theorem isSmallBias_linearCodeSample {n N : ℕ} [NeZero N]
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) {η : ℝ}
    (hL : ∀ msg : Fin n → ZMod 2, msg ≠ 0 →
      PaperLib.InformationTheory.Coding.IsVectorBiased η (L msg)) :
    Cslib.BitString.IsSmallBias η
      ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).map (linearCodeSample L)) := by
  intro T hT
  let msg : Fin n → ZMod 2 := fun j ↦ if j ∈ T then 1 else 0
  have hmsg : msg ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hT
    intro h0
    have hval := congrFun h0 j₀
    simp [msg, hj₀] at hval
  have hvb := (PaperLib.InformationTheory.Coding.isVectorBiased_iff.mp (hL msg hmsg))
    (1 : ZMod 2) (by decide)
  rw [Fintype.card_fin] at hvb
  have hsumC :
      (((∑ i : Fin N, Cslib.BitString.chi ℝ T (linearCodeSample L i) : ℝ)) : ℂ) =
        ∑ i : Fin N, PaperLib.InformationTheory.Coding.canonicalAddChar (ZMod 2) (1 * L msg i) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ chi_linearCodeSample_eq_canonicalAddChar L T i
  have hsum_abs : |∑ i : Fin N, Cslib.BitString.chi ℝ T (linearCodeSample L i)| ≤ (N : ℝ) * η := by
    have hnorm : |∑ i : Fin N, Cslib.BitString.chi ℝ T (linearCodeSample L i)| =
        ‖(((∑ i : Fin N, Cslib.BitString.chi ℝ T (linearCodeSample L i) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hsumC]
    exact hvb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [Cslib.BitString.bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, abs_div, abs_of_pos hNpos]
  exact (div_le_iff₀ hNpos).mpr (by linarith)

/-- Universal polynomial exponent `C` in the ABNNR92 sample-space size bound
`N ≤ n · 2^22 · D^{2P} · (1 / η)^C`. -/
noncomputable def abnnrPolyExp : ℕ :=
  Nat.ceil
    (Real.log ((PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
        (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow)) /
      Real.log (256 / 255 : ℝ))

theorem abnnrPolyExp_pos : 0 < abnnrPolyExp := by
  unfold abnnrPolyExp
  rw [Nat.ceil_pos]
  have hdeg : (2 : ℝ) ≤ (PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) := by
    rw [PaperLib.InformationTheory.Coding.abnnrBaseDegree_eq]
    have h1 : 2 ≤ 2 * 257 ^ 12 := Nat.le_mul_of_pos_right 2 (by positivity)
    exact_mod_cast h1
  have hpow_pos : 0 < 2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow := by
    have := PaperLib.InformationTheory.Coding.abnnrExpanderPow_pos
    omega
  have hB : (1 : ℝ) < (PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
      (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow) :=
    one_lt_pow₀ (by linarith) hpow_pos.ne'
  exact div_pos (Real.log_pos hB) (Real.log_pos (by norm_num))

/-- Explicit ABNNR92 small-bias sample space over `Cslib.BitString n` of size linear in `n` and
polynomial in `1 / η`. -/
theorem abnnrOuterExists (n : ℕ) (hn : 0 < n) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ) (_ : NeZero N) (S : Fin N → Cslib.BitString n),
      Cslib.BitString.IsSmallBias η
        ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).map S) ∧
      (N : ℝ) ≤ (n : ℝ) * (2 ^ 22 : ℝ) *
        ((PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
          (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow)) *
        (1 / η) ^ abnnrPolyExp := by
  set t : ℕ := Nat.ceil (Real.log (1 / η) / Real.log (256 / 255 : ℝ))
  have hlog256_pos : 0 < Real.log (256 / 255 : ℝ) := Real.log_pos (by norm_num)
  have hinv_ge1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr hη1
  have hlog_inv_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg hinv_ge1
  have hpow_le_η : (255 / 256 : ℝ) ^ t ≤ η := by
    have ht_ge : Real.log (1 / η) / Real.log (256 / 255 : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have hmul : Real.log (1 / η) ≤ (t : ℝ) * Real.log (256 / 255 : ℝ) :=
      (div_le_iff₀ hlog256_pos).mp ht_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    have hinv : (255 / 256 : ℝ) ^ t = ((256 / 255 : ℝ) ^ t)⁻¹ := by
      rw [← inv_pow]
      norm_num
    rw [hinv]
    rw [one_div] at hexp
    exact (inv_le_comm₀ (by positivity) hη0).mpr hexp
  have hNpos : 0 < PaperLib.InformationTheory.Coding.abnnrLen n t :=
    PaperLib.InformationTheory.Coding.abnnrLen_pos n t
  have : NeZero (PaperLib.InformationTheory.Coding.abnnrLen n t) := ⟨hNpos.ne'⟩
  refine ⟨PaperLib.InformationTheory.Coding.abnnrLen n t, inferInstance,
    linearCodeSample (PaperLib.InformationTheory.Coding.abnnrGenMap n t), ?_, ?_⟩
  · refine isSmallBias_linearCodeSample (PaperLib.InformationTheory.Coding.abnnrGenMap n t)
      fun msg hmsg ↦ ?_
    rw [PaperLib.InformationTheory.Coding.isVectorBiased_iff]
    intro a ha
    have hb := (PaperLib.InformationTheory.Coding.isVectorBiased_iff.mp
      (PaperLib.InformationTheory.Coding.isVectorBiased_abnnrGenMap n t hmsg)) a ha
    exact hb.trans (mul_le_mul_of_nonneg_left hpow_le_η (Nat.cast_nonneg _))
  · set B : ℝ := (PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
      (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow)
    have hdeg : (2 : ℝ) ≤ (PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) := by
      rw [PaperLib.InformationTheory.Coding.abnnrBaseDegree_eq]
      have h1 : 2 ≤ 2 * 257 ^ 12 := Nat.le_mul_of_pos_right 2 (by positivity)
      exact_mod_cast h1
    have hpow_pos : 0 < 2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow := by
      have := PaperLib.InformationTheory.Coding.abnnrExpanderPow_pos
      omega
    have hB_gt1 : (1 : ℝ) < B := one_lt_pow₀ (by linarith) hpow_pos.ne'
    have hB_pos : 0 < B := by linarith
    have hlen_nat := PaperLib.InformationTheory.Coding.abnnrLen_le n t
    have hmax : max 1 n = n := Nat.max_eq_right hn
    rw [hmax] at hlen_nat
    have hlen_R : (PaperLib.InformationTheory.Coding.abnnrLen n t : ℝ) ≤
        (n : ℝ) * (2 ^ 22 : ℝ) * B ^ t := by
      have hcast : (PaperLib.InformationTheory.Coding.abnnrLen n t : ℝ) ≤
          (2 ^ 22 : ℝ) * (n : ℝ) *
            ((PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
              (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow * t)) := by
        exact_mod_cast hlen_nat
      rw [pow_mul] at hcast
      linarith
    have ht_lt : (t : ℝ) ≤ Real.log (1 / η) / Real.log (256 / 255 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog_inv_nn hlog256_pos.le)).le
    have hBt_le : B ^ t ≤ B * (1 / η) ^ abnnrPolyExp := by
      have h1 : B ^ t = B ^ (t : ℝ) := (Real.rpow_natCast B t).symm
      have h2 : B ^ (t : ℝ) ≤ B ^ (Real.log (1 / η) / Real.log (256 / 255 : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le hB_gt1.le ht_lt
      have h3 : B ^ (Real.log (1 / η) / Real.log (256 / 255 : ℝ) + 1) =
          B * B ^ (Real.log (1 / η) / Real.log (256 / 255 : ℝ)) := by
        rw [Real.rpow_add hB_pos, Real.rpow_one, mul_comm]
      have h4 : B ^ (Real.log (1 / η) / Real.log (256 / 255 : ℝ)) =
          (1 / η) ^ (Real.log B / Real.log (256 / 255 : ℝ)) := by
        rw [Real.rpow_def_of_pos hB_pos, Real.rpow_def_of_pos (by positivity)]
        congr 1
        ring
      have h5 : (1 / η) ^ (Real.log B / Real.log (256 / 255 : ℝ)) ≤
          (1 / η) ^ (abnnrPolyExp : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hinv_ge1 (Nat.le_ceil _)
      rw [Real.rpow_natCast] at h5
      calc B ^ t = B ^ (t : ℝ) := h1
        _ ≤ B * B ^ (Real.log (1 / η) / Real.log (256 / 255 : ℝ)) := h3 ▸ h2
        _ = B * (1 / η) ^ (Real.log B / Real.log (256 / 255 : ℝ)) := by rw [h4]
        _ ≤ B * (1 / η) ^ abnnrPolyExp := mul_le_mul_of_nonneg_left h5 hB_pos.le
    calc (PaperLib.InformationTheory.Coding.abnnrLen n t : ℝ)
        ≤ (n : ℝ) * (2 ^ 22 : ℝ) * B ^ t := hlen_R
      _ ≤ (n : ℝ) * (2 ^ 22 : ℝ) * (B * (1 / η) ^ abnnrPolyExp) :=
          mul_le_mul_of_nonneg_left hBt_le (by positivity)
      _ = (n : ℝ) * (2 ^ 22 : ℝ) * B * (1 / η) ^ abnnrPolyExp := by ring

end ZMod2BitString

/-! ### Part 2: Padding a Sample Space onto `ZMod m × ZMod m` -/

section SquarePadding

/-- Map `ZMod m × ZMod m` to `Cslib.BitString n` by wrapping `(x, y) ↦ (x.val * m + y.val) % N`
into a base sample space `S : Fin N → Cslib.BitString n`. -/
def padToSquareMap {N n : ℕ} (hN : 0 < N) (m : ℕ) (S : Fin N → Cslib.BitString n)
    (p : ZMod m × ZMod m) : Cslib.BitString n :=
  S ⟨(p.1.val * m + p.2.val) % N, Nat.mod_lt _ hN⟩

theorem padToSquareMap_apply {N n : ℕ} (hN : 0 < N) (m : ℕ) (S : Fin N → Cslib.BitString n)
    (x y : ZMod m) :
    padToSquareMap hN m S (x, y) = S ⟨(x.val * m + y.val) % N, Nat.mod_lt _ hN⟩ := by
  rfl

private def zmodProdEquivFinSq (m : ℕ) [NeZero m] : ZMod m × ZMod m ≃ Fin (m ^ 2) where
  toFun p :=
    ⟨p.1.val * m + p.2.val, by
      have h1 : p.1.val < m := p.1.val_lt
      have h2 : p.2.val < m := p.2.val_lt
      rw [sq]
      nlinarith⟩
  invFun k := ((k.val / m : ℕ), (k.val % m : ℕ))
  left_inv p := by
    have hm : 0 < m := NeZero.pos m
    have h2 : p.2.val < m := p.2.val_lt
    ext1
    · have hdiv : (p.1.val * m + p.2.val) / m = p.1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt h2, zero_add]
      dsimp only
      rw [hdiv, ZMod.natCast_zmod_val]
    · have hmod : (p.1.val * m + p.2.val) % m = p.2.val := by
        rw [Nat.mul_add_mod_of_lt h2]
      dsimp only
      rw [hmod, ZMod.natCast_zmod_val]
  right_inv k := by
    have hm : 0 < m := NeZero.pos m
    have hk : k.val < m * m := by simpa [sq] using k.isLt
    have hdiv_lt : k.val / m < m := Nat.div_lt_of_lt_mul hk
    have hmod_lt : k.val % m < m := Nat.mod_lt _ hm
    apply Fin.ext
    dsimp only
    rw [ZMod.val_natCast_of_lt hdiv_lt, ZMod.val_natCast_of_lt hmod_lt]
    rw [mul_comm, Nat.div_add_mod]

private theorem abs_chi_le_one {n : ℕ} (T : Finset (Fin n)) (x : Cslib.BitString n) :
    |Cslib.BitString.chi ℝ T x| ≤ 1 := by
  have hsq : Cslib.BitString.chi ℝ T x ^ 2 = 1 := by
    rw [sq]
    exact Cslib.BitString.chi_mul_self T x
  have h1 : |Cslib.BitString.chi ℝ T x| ^ 2 = 1 := by
    rw [sq_abs, hsq]
  nlinarith [abs_nonneg (Cslib.BitString.chi ℝ T x)]

/-- Tiling an `(η / 2)`-biased sample space `S : Fin N → Cslib.BitString n` `q` times onto
`ZMod m × ZMod m` with `m = Nat.sqrt (q * N) + 1`, whenever `q * N ≥ 16 / η ^ 2`, yields
`m ^ 2 ≤ 2 * (q * N)` and an `η`-biased sample space on `ZMod m × ZMod m`. -/
theorem padToSquare_isSmallBias {N n : ℕ} [NeZero N] (S : Fin N → Cslib.BitString n)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : Cslib.BitString.IsSmallBias (η / 2)
      ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).map S))
    (q : ℕ) (hq : 16 / η ^ 2 ≤ ((q * N : ℕ) : ℝ)) :
    let m := Nat.sqrt (q * N) + 1
    have : NeZero m := ⟨Nat.succ_ne_zero _⟩
    m ^ 2 ≤ 2 * (q * N) ∧
      Cslib.BitString.IsSmallBias η
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod m × ZMod m)).map
          (padToSquareMap (NeZero.pos N) m S)) := by
  intro m
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  set N₁ : ℕ := q * N
  set s : ℕ := Nat.sqrt N₁
  have hN₁_ge16_R : (16 : ℝ) ≤ (N₁ : ℝ) := by
    have hηsq : η ^ 2 ≤ 1 := by nlinarith
    have h16 : (16 : ℝ) ≤ 16 / η ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hη0)]
      nlinarith
    exact h16.trans hq
  have hN₁_ge16 : 16 ≤ N₁ := by exact_mod_cast hN₁_ge16_R
  have hs_ge4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq_le : s ^ 2 ≤ N₁ := by
    simpa [sq] using Nat.sqrt_le N₁
  have hN₁_lt_msq : N₁ < m ^ 2 := by
    simpa [m, s, sq] using Nat.lt_succ_sqrt N₁
  have hmsq_le : m ^ 2 ≤ 2 * N₁ := by
    have h1 : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
    exact h1.trans (by omega)
  refine ⟨hmsq_le, fun T hT ↦ ?_⟩
  rw [Cslib.BitString.bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card]
  have hcard : Fintype.card (ZMod m × ZMod m) = m ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [hcard]
  have hsum_eq :
      ∑ p : ZMod m × ZMod m, Cslib.BitString.chi ℝ T (padToSquareMap (NeZero.pos N) m S p) =
        ∑ k : Fin (m ^ 2), Cslib.BitString.chi ℝ T (S ⟨k.val % N, Nat.mod_lt _ (NeZero.pos N)⟩) :=
    Fintype.sum_equiv (zmodProdEquivFinSq m) _ _ fun _ ↦ rfl
  rw [hsum_eq]
  let f : Fin (m ^ 2) → ℝ :=
    fun k ↦ Cslib.BitString.chi ℝ T (S ⟨k.val % N, Nat.mod_lt _ (NeZero.pos N)⟩)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m ^ 2)))
    (fun k : Fin (m ^ 2) ↦ k.val < N₁) f).symm
  change |(∑ k : Fin (m ^ 2), f k) / ((m ^ 2 : ℕ) : ℝ)| ≤ η
  rw [hsplit]
  have hhead :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁), f k =
        (q : ℝ) * ∑ i : Fin N, Cslib.BitString.chi ℝ T (S i) := by
    have hbij :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁), f k =
          ∑ p : Fin q × Fin N, Cslib.BitString.chi ℝ T (S p.2) := by
      refine (Finset.sum_nbij'
        (fun p : Fin q × Fin N ↦
          (⟨p.1.val * N + p.2.val, by
            have h1 : p.1.val < q := p.1.isLt
            have h2 : p.2.val < N := p.2.isLt
            have hlt : p.1.val * N + p.2.val < N₁ := by
              have hstep : p.1.val * N + p.2.val < (p.1.val + 1) * N := by
                rw [add_mul, one_mul]
                omega
              exact hstep.trans_le (Nat.mul_le_mul_right N h1)
            exact hlt.trans hN₁_lt_msq⟩ : Fin (m ^ 2)))
        (fun k : Fin (m ^ 2) ↦
          if h : k.val < N₁ then
            (⟨k.val / N, Nat.div_lt_of_lt_mul (by simpa [N₁, mul_comm] using h)⟩,
              ⟨k.val % N, Nat.mod_lt _ (NeZero.pos N)⟩)
          else
            (⟨0, Nat.pos_of_ne_zero fun hq0 ↦ by
                have h0 : N₁ = 0 := by simp only [N₁, hq0, zero_mul]
                omega⟩,
              ⟨0, NeZero.pos N⟩))
        (fun p _ ↦ ?_) (fun k _ ↦ Finset.mem_univ _) (fun p _ ↦ ?_) (fun k hk ↦ ?_)
        (fun p _ ↦ ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : p.1.val < q := p.1.isLt
        have h2 : p.2.val < N := p.2.isLt
        have hstep : p.1.val * N + p.2.val < (p.1.val + 1) * N := by
          rw [add_mul, one_mul]
          omega
        exact hstep.trans_le (Nat.mul_le_mul_right N h1)
      · have h1 : p.1.val < q := p.1.isLt
        have h2 : p.2.val < N := p.2.isLt
        have hlt : p.1.val * N + p.2.val < N₁ := by
          have hstep : p.1.val * N + p.2.val < (p.1.val + 1) * N := by
            rw [add_mul, one_mul]
            omega
          exact hstep.trans_le (Nat.mul_le_mul_right N h1)
        simp only [hlt, dite_true]
        ext1
        · apply Fin.ext
          dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos N), Nat.div_eq_of_lt h2, zero_add]
        · apply Fin.ext
          dsimp only
          exact Nat.mul_add_mod_of_lt h2
      · have hk' : k.val < N₁ := (Finset.mem_filter.mp hk).2
        simp only [hk', dite_true]
        apply Fin.ext
        dsimp only
        rw [mul_comm, Nat.div_add_mod]
      · dsimp only [f]
        congr 2
        apply Fin.ext
        exact (Nat.mul_add_mod_of_lt p.2.isLt).symm
    rw [hbij, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhead_abs :
      |∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁), f k| ≤
        (N₁ : ℝ) * (η / 2) := by
    rw [hhead, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    have hSb := hS T hT
    rw [Cslib.BitString.bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
      Fintype.card_fin, abs_div,
      abs_of_pos (a := (N : ℝ)) (Nat.cast_pos.mpr (NeZero.pos N))] at hSb
    have hSsum : |∑ i : Fin N, Cslib.BitString.chi ℝ T (S i)| ≤ (N : ℝ) * (η / 2) := by
      have := (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))).mp hSb
      linarith
    calc (q : ℝ) * |∑ i : Fin N, Cslib.BitString.chi ℝ T (S i)|
        ≤ (q : ℝ) * ((N : ℝ) * (η / 2)) :=
          mul_le_mul_of_nonneg_left hSsum (Nat.cast_nonneg q)
      _ = (N₁ : ℝ) * (η / 2) := by
          simp only [N₁, Nat.cast_mul]
          ring
  have htail_card :
      (Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁)).card = m ^ 2 - N₁ := by
    have hhead_card : (Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁)).card = N₁ := by
      calc (Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁)).card
          = (Finset.univ : Finset (Fin N₁)).card := by
            refine Finset.card_nbij'
              (fun k : Fin (m ^ 2) ↦ if h : k.val < N₁ then ⟨k.val, h⟩ else ⟨0, by omega⟩)
              (fun i : Fin N₁ ↦ ⟨i.val, i.isLt.trans hN₁_lt_msq⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
              (fun k hk ↦ by
                have hk' : k.val < N₁ := (Finset.mem_filter.mp hk).2
                apply Fin.ext
                simp [hk'])
              (fun i _ ↦ by
                apply Fin.ext
                simp [i.isLt])
        _ = N₁ := by simp
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (m ^ 2))))
      (p := fun k : Fin (m ^ 2) ↦ k.val < N₁)
    rw [Finset.card_univ, Fintype.card_fin, hhead_card] at htot
    omega
  have htail_abs :
      |∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), f k| ≤
        2 * (m : ℝ) := by
    have h1 : |∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), f k| ≤
        ((Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁)).card : ℝ) := by
      calc |∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), f k|
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), |f k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ abs_chi_le_one T _
        _ = ((Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁)).card : ℝ) := by
            simp
    have hdiff_nat : m ^ 2 - N₁ ≤ 2 * m := by
      have hmsq : m ^ 2 = s ^ 2 + 2 * s + 1 := by
        dsimp only [m, s]
        ring
      have hm_eq : m = s + 1 := rfl
      omega
    have hdiff_R : ((m ^ 2 - N₁ : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hdiff_nat
    rw [htail_card] at h1
    exact h1.trans hdiff_R
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hmsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hm_ge : 4 / η ≤ (m : ℝ) := by
    have hsq : (4 / η) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hN₁_le_msq : (N₁ : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hN₁_lt_msq.le
      calc (4 / η) ^ 2 = 16 / η ^ 2 := by ring
        _ ≤ (N₁ : ℝ) := hq
        _ ≤ (m : ℝ) ^ 2 := hN₁_le_msq
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hη0]
  have h2divm : 2 / (m : ℝ) ≤ η / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : 4 ≤ (m : ℝ) * η := (div_le_iff₀ hη0).mp hm_ge
    linarith
  have hN₁_div_le1 : (N₁ : ℝ) / (m : ℝ) ^ 2 ≤ 1 :=
    (div_le_one hmsq_pos).mpr (by exact_mod_cast hN₁_lt_msq.le)
  rw [Nat.cast_pow, abs_div, abs_of_pos hmsq_pos]
  calc |∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁), f k +
          ∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), f k| / (m : ℝ) ^ 2
      ≤ (|∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ k.val < N₁), f k| +
          |∑ k ∈ Finset.univ.filter (fun k : Fin (m ^ 2) ↦ ¬k.val < N₁), f k|) / (m : ℝ) ^ 2 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ ((N₁ : ℝ) * (η / 2) + 2 * (m : ℝ)) / (m : ℝ) ^ 2 := by
        gcongr
    _ = ((N₁ : ℝ) / (m : ℝ) ^ 2) * (η / 2) + 2 / (m : ℝ) := by
        field_simp [hm_pos.ne']
    _ ≤ 1 * (η / 2) + η / 2 := by
        have h1 : ((N₁ : ℝ) / (m : ℝ) ^ 2) * (η / 2) ≤ 1 * (η / 2) :=
          mul_le_mul_of_nonneg_right hN₁_div_le1 (by positivity)
        linarith
    _ = η := by ring

/-- Existential wrapper around `padToSquare_isSmallBias`: any `(η / 2)`-biased sample space of
size `N` can be padded onto `ZMod m × ZMod m` with `m ^ 2 ≤ 2 * N + 32 / η ^ 2` while retaining
`η`-bias. -/
theorem exists_padToSquare_smallBias {N n : ℕ} [NeZero N] (S : Fin N → Cslib.BitString n)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hS : Cslib.BitString.IsSmallBias (η / 2)
      ((Cslib.Probability.PMF.uniformOfFintype (Fin N)).map S)) :
    ∃ (m : ℕ) (_ : NeZero m) (outer : ZMod m × ZMod m → Cslib.BitString n),
      (m : ℝ) ^ 2 ≤ 2 * (N : ℝ) + 32 / η ^ 2 ∧
      Cslib.BitString.IsSmallBias η
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod m × ZMod m)).map outer) := by
  set M : ℕ := Nat.ceil (16 / η ^ 2)
  set q : ℕ := (M + N - 1) / N
  have hNpos : 0 < N := NeZero.pos N
  have hM_le_qN : M ≤ q * N := by
    have hdiv := Nat.div_add_mod (M + N - 1) N
    have hmod : (M + N - 1) % N < N := Nat.mod_lt _ hNpos
    have hmul : N * ((M + N - 1) / N) = q * N := mul_comm N q
    omega
  have hqN_le : q * N ≤ M + N - 1 := by
    have := Nat.div_mul_le_self (M + N - 1) N
    exact this
  have h16_le_qN : 16 / η ^ 2 ≤ ((q * N : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hM_le_qN)
  obtain ⟨hmsq_le, hbias⟩ := padToSquare_isSmallBias S hη0 hη1 hS q h16_le_qN
  set m := Nat.sqrt (q * N) + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  refine ⟨m, inferInstance, padToSquareMap hNpos m S, ?_, hbias⟩
  have hM_lt : (M : ℝ) < 16 / η ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hqN_R : ((q * N : ℕ) : ℝ) ≤ (M : ℝ) + (N : ℝ) - 1 := by
    have h1 : q * N + 1 ≤ M + N := by omega
    have h2 : ((q * N : ℕ) : ℝ) + 1 ≤ (M : ℝ) + (N : ℝ) := by exact_mod_cast h1
    linarith
  have hmsq_R : (m : ℝ) ^ 2 ≤ 2 * ((q * N : ℕ) : ℝ) := by exact_mod_cast hmsq_le
  have h32 : 2 * (16 / η ^ 2) = 32 / η ^ 2 := by ring
  linarith

/-- Combined explicit `η`-biased sample space on a square torus `ZMod m × ZMod m` obtained by
padding the ABNNR92 construction. -/
theorem exists_abnnr_square_smallBias (n : ℕ) (hn : 0 < n) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ (m : ℕ) (_ : NeZero m) (outer : ZMod m × ZMod m → Cslib.BitString n),
      (m : ℝ) ^ 2 ≤ 2 * ((n : ℝ) * (2 ^ 22 : ℝ) *
        ((PaperLib.InformationTheory.Coding.abnnrBaseDegree : ℝ) ^
          (2 * PaperLib.InformationTheory.Coding.abnnrExpanderPow)) *
        (2 / η) ^ abnnrPolyExp) + 32 / η ^ 2 ∧
      Cslib.BitString.IsSmallBias η
        ((Cslib.Probability.PMF.uniformOfFintype (ZMod m × ZMod m)).map outer) := by
  have hη2_pos : 0 < η / 2 := by linarith
  have hη2_le1 : η / 2 ≤ 1 := by linarith
  obtain ⟨N, _, S, hS, hN_le⟩ := abnnrOuterExists n hn hη2_pos hη2_le1
  obtain ⟨m, _, outer, hm_le, hbias⟩ := exists_padToSquare_smallBias S hη0 hη1 hS
  refine ⟨m, inferInstance, outer, ?_, hbias⟩
  have hdiv : 1 / (η / 2) = 2 / η := by ring
  rw [hdiv] at hN_le
  linarith

end SquarePadding

/-! ### Part 3: Explicit Locally Invertible Outer Expander on `ZMod m × ZMod m` -/

section OuterExpander

private def singleStepToFin16 : ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)) ≃ Fin 16 where
  toFun
    | Sum.inl (k, b) =>
        ⟨2 * k.val + b.toNat, by have := k.isLt; cases b <;> simp [Bool.toNat] <;> omega⟩
    | Sum.inr (k, b) =>
        ⟨8 + 2 * k.val + b.toNat, by have := k.isLt; cases b <;> simp [Bool.toNat] <;> omega⟩
  invFun i :=
    if h : i.val < 8 then
      Sum.inl (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
    else
      Sum.inr (⟨(i.val - 8) / 2, by omega⟩, decide ((i.val - 8) % 2 = 1))
  left_inv x := by
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> fin_cases k <;> cases b <;> decide
  right_inv i := by
    fin_cases i <;> decide

private def singleStepLabelEquiv : ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)) ≃ Cslib.BitString 4 :=
  singleStepToFin16.trans (Cslib.BitString.equivFin 4).symm

/-- Explicit bijection between `r`-step edge labels of `(shearTranslation m).lazy` and
`Cslib.BitString (4 * r)`. -/
def labelEquiv (r : ℕ) :
    (Fin r → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) ≃ Cslib.BitString (4 * r) :=
  ((Equiv.arrowCongr (Equiv.refl (Fin r)) singleStepLabelEquiv).trans
    (Equiv.curry (Fin r) (Fin 4) Bool).symm).trans
    (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (mul_comm r 4))) (Equiv.refl Bool))

/-- Explicit locally invertible outer expander `G` on `ZMod m × ZMod m` with label group
`Cslib.BitString (4 * r)`, formed as the `r`-th power of the lazy shear-translation graph
reindexed by `labelEquiv r`. -/
def outerExpander (m r : ℕ) : Cslib.RotationMap (ZMod m × ZMod m) (Cslib.BitString (4 * r)) :=
  reindexLabel (((Cslib.RotationMap.shearTranslation m).lazy).pow r) (labelEquiv r)

/-- `outerExpander m r` is locally invertible for every `m, r`. -/
theorem isLocallyInvertible_outerExpander (m r : ℕ) :
    IsLocallyInvertible (outerExpander m r) :=
  isLocallyInvertible_reindexLabel (isLocallyInvertible_shearTranslation_lazy_pow m r)
    (labelEquiv r)

/-- Spectral expansion of `outerExpander m r` is at most `(1 - 1 / 8192) ^ r` uniformly in `m`. -/
theorem spectralExpansion_outerExpander_le (m r : ℕ) [NeZero m] :
    (outerExpander m r).spectralExpansion ≤ (1 - 1 / 8192 : ℝ) ^ r := by
  rw [outerExpander, spectralExpansion_reindexLabel]
  have hpow := ((Cslib.RotationMap.shearTranslation m).lazy).spectralExpansion_pow_le r
  have hbase := Cslib.RotationMap.spectralExpansion_lazy_shearTranslation_le m
  have hnn := ((Cslib.RotationMap.shearTranslation m).lazy).spectralExpansion_nonneg
  exact hpow.trans (pow_le_pow_left₀ hnn hbase r)

end OuterExpander

/-! ### Part 4: Explicit Inner Cayley Expander on `Fin s → Cslib.BitString (4 * r)` -/

section InnerExpander

/-- Explicit additive equivalence `Cslib.BitString (s * k) ≃+ (Fin s → Cslib.BitString k)`
splitting an `(s * k)`-bit string into `s` blocks of `k` bits. -/
def bitStringMulAddEquiv (s k : ℕ) :
    Cslib.BitString (s * k) ≃+ (Fin s → Cslib.BitString k) where
  toEquiv :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin s) (Fin k) Bool)
  map_add' _ _ := rfl

@[simp]
theorem bitStringMulAddEquiv_apply (s k : ℕ) (x : Cslib.BitString (s * k)) (i : Fin s)
    (j : Fin k) :
    bitStringMulAddEquiv s k x i j = x (finProdFinEquiv (i, j)) := by
  rfl

/-- Every tuple of bit strings `x : Fin s → Cslib.BitString k` is its own additive inverse. -/
theorem pi_bitString_neg_eq_self {s k : ℕ} (x : Fin s → Cslib.BitString k) :
    -x = x := by
  funext i
  exact (neg_eq_iff_add_eq_zero.mpr (Cslib.BitString.add_self (x i)))

private theorem spectralExpansion_le_of_equiv {V₁ D₁ V₂ D₂ : Type*}
    [Fintype V₁] [Fintype D₁] [Fintype V₂] [Fintype D₂]
    (G₁ : Cslib.RotationMap V₁ D₁) (G₂ : Cslib.RotationMap V₂ D₂)
    (eV : V₁ ≃ V₂) (eD : D₁ ≃ D₂)
    (h : ∀ v d, G₂.neighbor (eV v) (eD d) = eV (G₁.neighbor v d)) :
    G₂.spectralExpansion ≤ G₁.spectralExpansion := by
  refine Cslib.RotationMap.spectralExpansion_le G₁.spectralExpansion_nonneg fun f hf ↦ ?_
  let g : V₁ → ℝ := f ∘ eV
  have hg : 𝔼 v : V₁, g v = 0 := by
    dsimp only [g, Function.comp_apply]
    rw [Fintype.expect_equiv eV (fun v ↦ f (eV v)) f fun _ ↦ rfl]
    exact hf
  have hwalk : ∀ v : V₁, G₂.walk f (eV v) = G₁.walk g v := fun v ↦ by
    rw [G₂.walk_apply, G₁.walk_apply]
    exact (Fintype.expect_equiv eD
      (fun d ↦ g (G₁.neighbor v d))
      (fun d₂ ↦ f (G₂.neighbor (eV v) d₂))
      fun d ↦ by simp only [g, Function.comp_apply, h v d]).symm
  have hL : (𝔼 v₂ : V₂, G₂.walk f v₂ ^ 2) = 𝔼 v₁ : V₁, G₁.walk g v₁ ^ 2 :=
    (Fintype.expect_equiv eV (fun v₁ ↦ G₁.walk g v₁ ^ 2) (fun v₂ ↦ G₂.walk f v₂ ^ 2)
      fun v₁ ↦ by rw [hwalk v₁]).symm
  have hR : (𝔼 v₂ : V₂, f v₂ ^ 2) = 𝔼 v₁ : V₁, g v₁ ^ 2 :=
    (Fintype.expect_equiv eV (fun v₁ ↦ g v₁ ^ 2) (fun v₂ ↦ f v₂ ^ 2) fun _ ↦ rfl).symm
  rw [hL, hR]
  exact G₁.expect_walk_sq_le_spectralExpansion_sq_mul hg

/-- Two rotation maps intertwined by vertex and edge-label equivalences have identical spectral
expansion. -/
theorem spectralExpansion_eq_of_equiv {V₁ D₁ V₂ D₂ : Type*}
    [Fintype V₁] [Fintype D₁] [Fintype V₂] [Fintype D₂]
    (G₁ : Cslib.RotationMap V₁ D₁) (G₂ : Cslib.RotationMap V₂ D₂)
    (eV : V₁ ≃ V₂) (eD : D₁ ≃ D₂)
    (h : ∀ v d, G₂.neighbor (eV v) (eD d) = eV (G₁.neighbor v d)) :
    G₁.spectralExpansion = G₂.spectralExpansion := by
  refine le_antisymm ?_ (spectralExpansion_le_of_equiv G₁ G₂ eV eD h)
  refine spectralExpansion_le_of_equiv G₂ G₁ eV.symm eD.symm fun v₂ d₂ ↦ ?_
  have h' := h (eV.symm v₂) (eD.symm d₂)
  simp only [Equiv.apply_symm_apply] at h'
  exact (eV.symm_apply_eq.mpr h').symm

/-- The identity function is involutive. -/
theorem involutive_id {α : Type*} : Function.Involutive (id : α → α) :=
  fun _ ↦ rfl

/-- Spectral expansion transfer from an `ε`-biased generator map
`g : Cslib.BitString (2 * b) → Cslib.BitString (s * k)` to the corresponding symmetric Cayley
rotation map on `Fin s → Cslib.BitString k`. -/
theorem spectralExpansion_cayleyRotationMap_le {s k b : ℕ}
    (g : Cslib.BitString (2 * b) → Cslib.BitString (s * k))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hg : Cslib.BitString.IsSmallBias ε
      ((Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString (2 * b))).map g))
    (hneg : ∀ u, bitStringMulAddEquiv s k (g (id u)) = -(bitStringMulAddEquiv s k (g u))) :
    (cayleyRotationMap (fun u ↦ bitStringMulAddEquiv s k (g u)) id involutive_id
      hneg).spectralExpansion ≤ ε := by
  have : NeZero (2 ^ (2 * b)) := ⟨by positivity⟩
  let eD : Fin (2 ^ (2 * b)) ≃ Cslib.BitString (2 * b) := (Cslib.BitString.equivFin (2 * b)).symm
  let sGen : Fin (2 ^ (2 * b)) → Cslib.BitString (s * k) := g ∘ eD
  have hsGen : Cslib.BitString.IsSmallBias ε
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (2 * b)))).map sGen) := by
    intro T hT
    have hbias :
        Cslib.BitString.bias
            ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (2 * b)))).map sGen) T =
          Cslib.BitString.bias
            ((Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString (2 * b))).map g) T := by
      rw [Cslib.BitString.bias_uniformOfFintype_map, Cslib.BitString.bias_uniformOfFintype_map]
      exact Fintype.expect_equiv eD _ _ fun _ ↦ rfl
    rw [hbias]
    exact hg T hT
  have hcube : (Cslib.RotationMap.cubeCayley sGen).spectralExpansion ≤ ε :=
    Cslib.RotationMap.spectralExpansion_cubeCayley_le sGen hε hsGen
  have heq := spectralExpansion_eq_of_equiv
    (Cslib.RotationMap.cubeCayley sGen)
    (cayleyRotationMap (fun u ↦ bitStringMulAddEquiv s k (g u)) id involutive_id hneg)
    (bitStringMulAddEquiv s k).toEquiv
    eD
    (fun v d ↦ by
      rw [cayleyRotationMap_neighbor, Cslib.RotationMap.cubeCayley_neighbor]
      exact (map_add (bitStringMulAddEquiv s k) v (g (eD d))).symm)
  rw [← heq]
  exact hcube

/-- Explicit inner Cayley expander `H` on `Fin s → Cslib.BitString (4 * r)` of degree
`2 ^ (2 * b)` and spectral expansion at most `(s * (4 * r) - 1) / 2 ^ b`, obtained from the AGHP
powering small-bias space. -/
theorem exists_innerCayley_expander (s r b : ℕ) (hb : b ≠ 0) :
    ∃ (gen : Cslib.BitString (2 * b) → (Fin s → Cslib.BitString (4 * r)))
      (hneg : ∀ u, gen (id u) = -gen u),
      (cayleyRotationMap gen id involutive_id hneg).spectralExpansion ≤
        ((s * (4 * r) - 1 : ℕ) / (2 : ℝ) ^ b) := by
  obtain ⟨g, hg⟩ := Cslib.BitString.exists_isSmallBias_uniformOfFintype_map (s * (4 * r)) hb
  let gen : Cslib.BitString (2 * b) → (Fin s → Cslib.BitString (4 * r)) :=
    fun u ↦ bitStringMulAddEquiv s (4 * r) (g u)
  have hneg : ∀ u, gen (id u) = -gen u := fun u ↦ (pi_bitString_neg_eq_self (gen u)).symm
  refine ⟨gen, hneg, ?_⟩
  exact spectralExpansion_cayleyRotationMap_le g (by positivity) hg hneg

end InnerExpander

end Papers.lipics_ccc_2026_21
