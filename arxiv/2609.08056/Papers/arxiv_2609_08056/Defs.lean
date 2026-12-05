module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Jihun Hwang, Hemanta K.
   Maji, Ilya D. Shkredov, Xiuyu Ye, "Energy Estimation of the Hamming Slice and its
   Applications", arXiv:2609.08056 (v1), https://arxiv.org/abs/2609.08056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Core Definitions, Hamming Slices, Fourier Preliminaries, and Carry Automata

Foundational carriers, Section 1--2 Fourier-analytic identities, and Section 5--6 carry-automaton
generating matrices for `arXiv:2609.08056v1` over `ResidueRing n = ZMod (2 ^ n - 1)`.

## Main declarations

* `modulus`, `ResidueRing`, `residueUniv`, `nonzeroResidues`, `weightRange`, `hammingWeight`,
  `hammingSlice`, `twoUnit`, `card_hammingSlice`, `mul_two_mem_hammingSlice_iff`, `unitDilate`,
  `repCount`, `repSupport`, `card_pow_four_div_modulus_le_addEnergy`.
* `addCharN`, `fourierTransform`, `setFourier`, `sliceFourier`, `discreteConv`,
  `fourier_inversion`, `parseval_identity`, `repCount_eq_fourier_sum`,
  `addEnergy_eq_baseline_add_nonzero_fourth_moment`, `sliceFourier_mul_two`.
* `IsCarryStep`, `adderGenMatrix`, `collisionGenMatrix`, `collisionMatrixFin4`, `baselineEval`,
  `baselinePoly`, `energyDiffPoly`, `torusPoint`, `energyDiffTorus`.

## Source correspondence

* `intro.tex` (`\label{eq:energy-identity}`) — `modulus`,
  `ResidueRing`, `weightRange`, `hammingWeight`, `hammingSlice`, `card_hammingSlice`,
  `mul_two_mem_hammingSlice_iff`, `card_pow_four_div_modulus_le_addEnergy`, `unitDilate`,
  `repCount`, `repSupport`, `sliceFourier_mul_two`.
* `prelims.tex` (`\label{eq:fourier-inversion}`,
  `\label{eq:parseval}`, `\label{eq:representation-fourier}`, `\label{eq:energy-fourier}`,
  `\label{eq:dilation-fourier}`) — `addCharN`, `fourierTransform`, `setFourier`, `sliceFourier`,
  `setDensity`, `sliceDensity`, `discreteConv`, `setFourier_zero`, `fourier_inversion`,
  `parseval_identity`, `fourierTransform_discreteConv`, `repCount_eq_fourier_sum`,
  `addEnergy_eq_fourier_fourth_moment`, `addEnergy_eq_baseline_add_nonzero_fourth_moment`,
  `setFourier_unitDilate`, `sum_nonzeroResidues_unitMul`.
* `gen.tex` (`\label{fig:adder-automaton}`,
  `\label{fig:collision-automaton}`, `\label{eq:baseline}`) and `energy.tex` — `IsCarryStep`,
  `adderGenMatrix`, `collisionGenMatrix`, `fin2ProdEquivFin4`, `collisionMatrixFin4`,
  `trace_collisionMatrixFin4_pow`, `baselineEval`, `baselinePoly`, `energyDiffPoly`,
  `torusPoint`, `energyDiffTorus`, `aeval_torusPoint_energyDiffPoly`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08056

open scoped Pointwise

/-! ### 1. Modulus, residue ring, and weight range -/

/-- The Mersenne-type modulus `N = 2 ^ n - 1`. -/
def modulus (n : ℕ) : ℕ := 2 ^ n - 1
theorem modulus_def (n : ℕ) : modulus n = 2 ^ n - 1 := by rfl
/-- For `1 ≤ n`, the modulus `2 ^ n - 1` is strictly positive. -/
theorem modulus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < modulus n := by
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hn; rw [modulus_def]; omega
/-- For `1 ≤ n`, the modulus `2 ^ n - 1` is nonzero. -/
theorem modulus_ne_zero {n : ℕ} (hn : 1 ≤ n) : modulus n ≠ 0 := (modulus_pos hn).ne'
/-- For `3 ≤ n`, the modulus `2 ^ n - 1` is at least `7`. -/
theorem seven_le_modulus {n : ℕ} (hn : 3 ≤ n) : 7 ≤ modulus n := by
  have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn; rw [modulus_def]; omega
/-- The modulus `2 ^ n - 1` is strictly less than `2 ^ n` for every natural number `n`. -/
theorem modulus_lt_two_pow (n : ℕ) : modulus n < 2 ^ n := by
  have := Nat.one_le_pow n 2 (by omega); rw [modulus_def]; omega
/-- Real-cast form `(modulus n : ℝ) = 2 ^ n - 1`. -/
theorem modulus_cast_eq (n : ℕ) : (modulus n : ℝ) = (2 : ℝ) ^ n - 1 := by
  rw [modulus_def, Nat.cast_sub (Nat.one_le_pow n 2 (by omega))]; simp
/-- For `1 ≤ n`, `(modulus n : ℝ)` is strictly positive. -/
theorem modulus_cast_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (modulus n : ℝ) :=
  Nat.cast_pos.mpr (modulus_pos hn)
/-- Real-cast strict upper bound `(modulus n : ℝ) < 2 ^ n`. -/
theorem modulus_cast_lt_two_pow (n : ℕ) : (modulus n : ℝ) < (2 : ℝ) ^ n := by
  exact_mod_cast modulus_lt_two_pow n
/-- For `3 ≤ n`, `2 ^ n ≤ (8 / 7) * (2 ^ n - 1)`. -/
theorem two_pow_le_eight_div_seven_mul_modulus {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) ^ n ≤ (8 / 7 : ℝ) * (modulus n : ℝ) := by
  have h7 : (7 : ℝ) ≤ (modulus n : ℝ) := by exact_mod_cast seven_le_modulus hn
  rw [modulus_cast_eq] at h7 ⊢; linarith
/-- For `3 ≤ n`, `8 ^ n ≤ (8 / 7) ^ 3 * (modulus n) ^ 3`. -/
theorem eight_pow_le_eight_div_seven_cubed_mul_modulus_cubed {n : ℕ} (hn : 3 ≤ n) :
    (8 : ℝ) ^ n ≤ (8 / 7 : ℝ) ^ 3 * (modulus n : ℝ) ^ 3 := by
  have h8 : (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := by rw [← pow_mul, mul_comm]; norm_num [pow_mul]
  rw [h8, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (two_pow_le_eight_div_seven_mul_modulus hn) 3

/-- The cyclic residue ring `R = ℤ / (2 ^ n - 1)ℤ`. -/
abbrev ResidueRing (n : ℕ) : Type := ZMod (modulus n)

/-- Explicit finite set of all residues in `ResidueRing n` without typeclass assumptions. -/
def residueUniv (n : ℕ) : Finset (ResidueRing n) := (Finset.range (modulus n)).image Nat.cast
theorem residueUniv_def (n : ℕ) :
    residueUniv n = (Finset.range (modulus n)).image Nat.cast := by rfl
private lemma residueUniv_eq_univ {n : ℕ} [NeZero (modulus n)] :
    residueUniv n = (Finset.univ : Finset (ResidueRing n)) := by
  ext x; simp only [residueUniv, Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
  exact ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
/-- Every element of `ResidueRing n` belongs to `residueUniv n` when `1 ≤ n`. -/
theorem mem_residueUniv {n : ℕ} (hn : 1 ≤ n) (x : ResidueRing n) : x ∈ residueUniv n := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  rw [residueUniv_eq_univ]; exact Finset.mem_univ x
/-- For `1 ≤ n`, `residueUniv n` has cardinality `modulus n = 2 ^ n - 1`. -/
theorem card_residueUniv {n : ℕ} (hn : 1 ≤ n) : (residueUniv n).card = modulus n := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  rw [residueUniv_eq_univ, Finset.card_univ, ZMod.card]

/-- The finite set `R \ {0}` of nonzero frequencies in `ResidueRing n`. -/
def nonzeroResidues (n : ℕ) : Finset (ResidueRing n) := (residueUniv n).erase 0
theorem nonzeroResidues_def (n : ℕ) : nonzeroResidues n = (residueUniv n).erase 0 := by rfl
@[simp] theorem mem_nonzeroResidues_iff {n : ℕ} (hn : 1 ≤ n) {t : ResidueRing n} :
    t ∈ nonzeroResidues n ↔ t ≠ 0 := by simp [nonzeroResidues, mem_residueUniv hn]
/-- For `1 ≤ n`, `nonzeroResidues n` has cardinality `modulus n - 1 = 2 ^ n - 2`. -/
theorem card_nonzeroResidues {n : ℕ} (hn : 1 ≤ n) :
    (nonzeroResidues n).card = modulus n - 1 := by
  rw [nonzeroResidues, Finset.card_erase_of_mem (mem_residueUniv hn 0), card_residueUniv hn]
/-- Splitting a sum over `residueUniv n` into `0` and `nonzeroResidues n`. -/
theorem sum_residueUniv_eq_add_sum_nonzeroResidues {n : ℕ} {M : Type*} [AddCommMonoid M]
    (hn : 1 ≤ n) (f : ResidueRing n → M) :
    ∑ t ∈ residueUniv n, f t = f 0 + ∑ t ∈ nonzeroResidues n, f t := by
  rw [nonzeroResidues, Finset.add_sum_erase _ _ (mem_residueUniv hn 0)]

/-- The permissible Hamming weight range `W = {0, 1, ..., n - 1}`. -/
def weightRange (n : ℕ) : Finset ℕ := Finset.range n
theorem weightRange_def (n : ℕ) : weightRange n = Finset.range n := by rfl
@[simp] theorem mem_weightRange {n w : ℕ} : w ∈ weightRange n ↔ w < n := by exact Finset.mem_range

/-! ### 2. Hamming weight, Hamming slices, and cyclic bit rotation -/

/-- Binary Hamming weight `wt(x)` of the canonical representative `x.val` in `{0, ..., N - 1}`. -/
def hammingWeight {n : ℕ} (x : ResidueRing n) : ℕ := x.val.popcount
theorem hammingWeight_def {n : ℕ} (x : ResidueRing n) : hammingWeight x = x.val.popcount := by rfl
@[simp] theorem hammingWeight_zero (n : ℕ) : hammingWeight (0 : ResidueRing n) = 0 := by
  simp [hammingWeight]
private lemma equivBitIndices_subset_range_of_lt_two_pow {m n : ℕ} (hm : m < 2 ^ n) :
    Finset.equivBitIndices m ⊆ Finset.range n := fun i hi ↦ by
  rw [Finset.mem_range]; by_contra! hni
  have := Nat.pow_le_pow_right (by omega : 0 < 2) hni
  have := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi); omega
/-- Every residue in `ResidueRing n` (`1 ≤ n`) has Hamming weight strictly less than `n`. -/
theorem hammingWeight_lt {n : ℕ} (hn : 1 ≤ n) (x : ResidueRing n) : hammingWeight x < n := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hval_lt : x.val < modulus n := ZMod.val_lt x
  have hsub :=
    equivBitIndices_subset_range_of_lt_two_pow (lt_trans hval_lt (modulus_lt_two_pow n))
  have hne : Finset.equivBitIndices x.val ≠ Finset.range n := fun heq ↦ by
    rw [← Finset.equivBitIndices_two_pow_sub_one n,
      Finset.equivBitIndices.injective.eq_iff] at heq
    have hm := modulus_def n; omega
  simpa [hammingWeight_def, Nat.popcount_def] using
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)

/-- The Hamming slice `S_w = {x ∈ R : wt(x) = w}` of residues of binary weight `w`. -/
def hammingSlice (n w : ℕ) : Finset (ResidueRing n) :=
  (residueUniv n).filter (fun x ↦ hammingWeight x = w)
theorem hammingSlice_def (n w : ℕ) :
    hammingSlice n w = (residueUniv n).filter (fun x ↦ hammingWeight x = w) := by rfl
@[simp] theorem mem_hammingSlice_iff {n w : ℕ} (hn : 1 ≤ n) {x : ResidueRing n} :
    x ∈ hammingSlice n w ↔ hammingWeight x = w := by simp [hammingSlice, mem_residueUniv hn]

/-- For `w ∈ W = {0, ..., n - 1}`, the Hamming slice `S_w` has cardinality `n.choose w`. -/
theorem card_hammingSlice {n w : ℕ} (hw : w ∈ weightRange n) :
    (hammingSlice n w).card = n.choose w := by
  have hwn : w < n := mem_weightRange.mp hw
  have hn : 1 ≤ n := by omega
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hsum_lt : ∀ S ∈ (Finset.range n).powersetCard w,
      Finset.equivBitIndices.symm S < modulus n := fun S hS ↦ by
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨i, hi_mem, hi_nmem⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hS.1, fun heq ↦ by have hc := congrArg Finset.card heq; simp [hS.2] at hc; omega⟩)
    have hlt := Finset.sum_lt_sum_of_subset hS.1 hi_mem hi_nmem (Nat.two_pow_pos i)
      (fun _ _ _ ↦ Nat.zero_le _)
    have hfull : ∑ j ∈ Finset.range n, 2 ^ j = modulus n := by
      rw [← Finset.equivBitIndices_two_pow_sub_one n]
      exact Finset.equivBitIndices.symm_apply_apply (2 ^ n - 1)
    simpa [hfull] using hlt
  have hbij : ((Finset.range n).powersetCard w).card = (hammingSlice n w).card :=
    Finset.card_bij (fun S _ ↦ ((Finset.equivBitIndices.symm S : ℕ) : ResidueRing n))
      (fun S hS ↦ by
        rw [mem_hammingSlice_iff hn, hammingWeight_def, ZMod.val_natCast_of_lt (hsum_lt S hS),
          Nat.popcount_def, Finset.equivBitIndices.apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hS).2)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hsum_lt S₁ hS₁),
          ZMod.val_natCast_of_lt (hsum_lt S₂ hS₂)] at hv
        exact Finset.equivBitIndices.symm.injective hv)
      (fun x hx ↦ ⟨Finset.equivBitIndices x.val, Finset.mem_powersetCard.mpr
        ⟨equivBitIndices_subset_range_of_lt_two_pow (lt_trans (ZMod.val_lt x)
          (modulus_lt_two_pow n)), by
          simpa [Nat.popcount_def, hammingWeight_def] using (mem_hammingSlice_iff hn).mp hx⟩,
        by rw [Finset.equivBitIndices.symm_apply_apply, ZMod.natCast_zmod_val]⟩)
  simpa using hbij.symm

/-- Every Hamming slice `S_w` with `w ∈ W` is nonempty. -/
theorem hammingSlice_nonempty {n w : ℕ} (hw : w ∈ weightRange n) :
    (hammingSlice n w).Nonempty := by
  rw [← Finset.card_pos, card_hammingSlice hw]; exact Nat.choose_pos (mem_weightRange.mp hw).le

private lemma two_mul_two_pow_pred_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (2 : ResidueRing n) * (2 : ResidueRing n) ^ (n - 1) = 1 := by
  have hmod : 2 ^ n = modulus n + 1 := by
    have := Nat.one_le_pow n 2 (by omega); rw [modulus_def]; omega
  rw [← pow_succ', Nat.sub_add_cancel hn]
  calc (2 : ResidueRing n) ^ n = ((2 ^ n : ℕ) : ResidueRing n) := by norm_cast
    _ = (modulus n : ResidueRing n) + 1 := by rw [hmod]; push_cast; rfl
    _ = 1 := by simp [ResidueRing]

/-- The residue `2` as a unit in `ResidueRing n` (`1 ≤ n`), with inverse `2 ^ (n - 1)`. -/
def twoUnit {n : ℕ} (hn : 1 ≤ n) : (ResidueRing n)ˣ where
  val := 2
  inv := (2 : ResidueRing n) ^ (n - 1)
  val_inv := two_mul_two_pow_pred_eq_one hn
  inv_val := by rw [mul_comm]; exact two_mul_two_pow_pred_eq_one hn
@[simp] theorem coe_twoUnit {n : ℕ} (hn : 1 ≤ n) :
    ((twoUnit hn : (ResidueRing n)ˣ) : ResidueRing n) = 2 := by rfl

/-- Multiplication by `2` in `ResidueRing n` (`1 ≤ n`) preserves `hammingWeight`. -/
theorem hammingWeight_two_mul {n : ℕ} (hn : 1 ≤ n) (x : ResidueRing n) :
    hammingWeight (2 * x) = hammingWeight x := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  set k := n - 1
  have hmod : modulus n = 2 * 2 ^ k - 1 := by
    rw [modulus_def, (Nat.sub_add_cancel hn).symm, pow_succ']
  have hm : x.val < 2 * 2 ^ k - 1 := by simpa [hmod] using ZMod.val_lt x
  have hx : (x.val : ResidueRing n) = x := ZMod.natCast_zmod_val x
  by_cases hlow : x.val < 2 ^ k
  · have h2x : 2 * x = ((2 * x.val : ℕ) : ResidueRing n) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hx]
    rw [hammingWeight_def, hammingWeight_def, h2x, ZMod.val_natCast_of_lt (by omega),
      Nat.popcount_two_mul]
  · push Not at hlow
    set r := x.val - 2 ^ k
    have hxr : x.val = 2 ^ k + r := (Nat.add_sub_of_le hlow).symm
    have h2x : 2 * x = ((2 * r + 1 : ℕ) : ResidueRing n) := by
      calc 2 * x = ((2 * x.val : ℕ) : ResidueRing n) := by rw [Nat.cast_mul, Nat.cast_ofNat, hx]
        _ = (modulus n : ResidueRing n) + ((2 * r + 1 : ℕ) : ResidueRing n) := by
            rw [show 2 * x.val = modulus n + (2 * r + 1) by omega]; push_cast; rfl
        _ = ((2 * r + 1 : ℕ) : ResidueRing n) := by simp [ResidueRing]
    have hp1 := Nat.popcount_two_pow_sub_one_sub (show r < 2 ^ k by omega)
    have h2pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hp2 := Nat.popcount_two_pow_sub_one_sub (show 2 ^ k + r < 2 ^ (k + 1) by omega)
    rw [show 2 ^ (k + 1) - 1 - (2 ^ k + r) = 2 ^ k - 1 - r by omega] at hp2
    rw [hammingWeight_def, hammingWeight_def, h2x, ZMod.val_natCast_of_lt (by omega),
      Nat.popcount_two_mul_add_one, hxr]; omega

/-- Cyclic digit-rotation invariance of `hammingSlice`: `2 * x ∈ S_w ↔ x ∈ S_w` for `w ∈ W`. -/
theorem mul_two_mem_hammingSlice_iff {n w : ℕ} (hw : w ∈ weightRange n) (x : ResidueRing n) :
    2 * x ∈ hammingSlice n w ↔ x ∈ hammingSlice n w := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  simp [mem_hammingSlice_iff hn, hammingWeight_two_mul hn]

/-! ### 3. Additive energy baseline, unit dilates, and representation counts -/

/-- Cauchy--Schwarz baseline lower bound `|A| ^ 4 / N ≤ E(A)` on additive energy in `R`. -/
theorem card_pow_four_div_modulus_le_addEnergy {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (ResidueRing n)) :
    (A.card : ℝ) ^ 4 / (modulus n : ℝ) ≤ (Finset.addEnergy A A : ℝ) := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hcs : A.card ^ 4 ≤ (A + A).card * Finset.addEnergy A A := by
    calc A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
      _ ≤ (A + A).card * Finset.addEnergy A A := Finset.le_card_add_mul_addEnergy A A
  have hcard : (A + A).card ≤ modulus n := by simpa [ZMod.card] using (A + A).card_le_univ
  have hreal : (A.card : ℝ) ^ 4 ≤ (modulus n : ℝ) * (Finset.addEnergy A A : ℝ) := by
    exact_mod_cast hcs.trans (Nat.mul_le_mul_right _ hcard)
  rw [div_le_iff₀ (modulus_cast_pos hn), mul_comm]; exact hreal

/-- Unit dilate `aA = {a * x : x ∈ A}` of a subset `A ⊆ R` by a unit `a ∈ Rˣ`. -/
def unitDilate {n : ℕ} (a : (ResidueRing n)ˣ) (A : Finset (ResidueRing n)) :
    Finset (ResidueRing n) :=
  A.map ⟨fun x ↦ (a : ResidueRing n) * x, fun _ _ h ↦ (Units.mul_right_inj a).mp h⟩
theorem unitDilate_def {n : ℕ} (a : (ResidueRing n)ˣ) (A : Finset (ResidueRing n)) :
    unitDilate a A =
      A.map ⟨fun x ↦ (a : ResidueRing n) * x, fun _ _ h ↦ (Units.mul_right_inj a).mp h⟩ := by rfl
@[simp] theorem mem_unitDilate_iff {n : ℕ} {a : (ResidueRing n)ˣ} {A : Finset (ResidueRing n)}
    {y : ResidueRing n} : y ∈ unitDilate a A ↔ ∃ x ∈ A, (a : ResidueRing n) * x = y := by
  rw [unitDilate, Finset.mem_map]; rfl
@[simp] theorem card_unitDilate {n : ℕ} (a : (ResidueRing n)ˣ) (A : Finset (ResidueRing n)) :
    (unitDilate a A).card = A.card := by simp [unitDilate]
/-- Set-level digit-rotation invariance `2 S_w = S_w` for `w ∈ W`. -/
theorem unitDilate_two_hammingSlice {n w : ℕ} (hw : w ∈ weightRange n) :
    unitDilate (twoUnit (Nat.one_le_of_lt (mem_weightRange.mp hw))) (hammingSlice n w) =
      hammingSlice n w := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp)
  rcases mem_unitDilate_iff.mp hy with ⟨x, hx, rfl⟩
  exact (mul_two_mem_hammingSlice_iff hw x).mpr hx

/-- The `k`-fold representation count `r_{A_0 + ... + A_{k-1}}(x)`. -/
def repCount {n k : ℕ} (A : Fin k → Finset (ResidueRing n)) (x : ResidueRing n) : ℕ :=
  ((Fintype.piFinset A).filter (fun a ↦ ∑ i, a i = x)).card
theorem repCount_def {n k : ℕ} (A : Fin k → Finset (ResidueRing n)) :
    repCount A = fun x ↦ ((Fintype.piFinset A).filter (fun a ↦ ∑ i, a i = x)).card := by rfl
@[simp] theorem repCount_apply {n k : ℕ} (A : Fin k → Finset (ResidueRing n))
    (x : ResidueRing n) :
    repCount A x = ((Fintype.piFinset A).filter (fun a ↦ ∑ i, a i = x)).card := by rfl

/-- The support `supp(A_0 + ... + A_{k-1}) = {x ∈ R : r_{A_0 + ... + A_{k-1}}(x) > 0}`. -/
def repSupport {n k : ℕ} (A : Fin k → Finset (ResidueRing n)) : Finset (ResidueRing n) :=
  (residueUniv n).filter (fun x ↦ 0 < repCount A x)
theorem repSupport_def {n k : ℕ} (A : Fin k → Finset (ResidueRing n)) :
    repSupport A = (residueUniv n).filter (fun x ↦ 0 < repCount A x) := by rfl
@[simp] theorem mem_repSupport_iff {n k : ℕ} (hn : 1 ≤ n) {A : Fin k → Finset (ResidueRing n)}
    {x : ResidueRing n} :
    x ∈ repSupport A ↔ 0 < repCount A x := by simp [repSupport, mem_residueUniv hn]
/-- Membership in `repSupport ![A₁, A₂]` coincides with membership in `A₁ + A₂`. -/
theorem mem_repSupport_two_iff {n : ℕ} (hn : 1 ≤ n) (A₁ A₂ : Finset (ResidueRing n))
    (x : ResidueRing n) : x ∈ repSupport ![A₁, A₂] ↔ x ∈ A₁ + A₂ := by
  rw [mem_repSupport_iff hn, repCount_apply, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_add]
  refine ⟨fun ⟨a, ha, hsum⟩ ↦ ?_, fun ⟨a₁, ha₁, a₂, ha₂, hsum⟩ ↦ ?_⟩
  · rw [Fintype.mem_piFinset] at ha
    exact ⟨a 0, ha 0, a 1, ha 1, (Fin.sum_univ_two a).symm.trans hsum⟩
  · refine ⟨![a₁, a₂], Fintype.mem_piFinset.mpr fun i ↦ ?_, (Fin.sum_univ_two _).trans hsum⟩
    fin_cases i <;> assumption
/-- For two summands (`1 ≤ n`), `repSupport ![A₁, A₂]` equals the pointwise sumset `A₁ + A₂`. -/
theorem repSupport_two_eq_add {n : ℕ} (hn : 1 ≤ n) (A₁ A₂ : Finset (ResidueRing n)) :
    repSupport ![A₁, A₂] = A₁ + A₂ := Finset.ext (mem_repSupport_two_iff hn A₁ A₂)
/-- Summing `repCount A x` over `x ∈ R` yields the product `∏ i, |A_i|`. -/
theorem sum_repCount {n k : ℕ} (hn : 1 ≤ n) (A : Fin k → Finset (ResidueRing n)) :
    ∑ x ∈ residueUniv n, repCount A x = ∏ i, (A i).card := by
  simp only [repCount_apply]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun a _ ↦ mem_residueUniv hn _), Fintype.card_piFinset]

/-! ### 4. Normalized Fourier analysis on `ResidueRing n` -/

/-- Canonical additive character `e_N(x) = exp(2π i x / N)` on `ResidueRing n`. -/
noncomputable def addCharN {n : ℕ} (x : ResidueRing n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (modulus n : ℂ))
theorem addCharN_def {n : ℕ} (x : ResidueRing n) :
    addCharN x = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (modulus n : ℂ)) := by rfl
private lemma addCharN_eq_stdAddChar {n : ℕ} [NeZero (modulus n)] (x : ResidueRing n) :
    addCharN x = ZMod.stdAddChar x := by rw [addCharN, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
@[simp] theorem addCharN_zero (n : ℕ) : addCharN (0 : ResidueRing n) = 1 := by simp [addCharN]
@[simp] theorem norm_addCharN {n : ℕ} (hn : 1 ≤ n) (x : ResidueRing n) : ‖addCharN x‖ = 1 := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  rw [addCharN_eq_stdAddChar, ZMod.stdAddChar_apply]; exact Circle.norm_coe _
/-- Multiplicativity `e_N(x + y) = e_N(x) * e_N(y)` of the additive character for `1 ≤ n`. -/
theorem addCharN_add {n : ℕ} (hn : 1 ≤ n) (x y : ResidueRing n) :
    addCharN (x + y) = addCharN x * addCharN y := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  simp only [addCharN_eq_stdAddChar]; exact ZMod.stdAddChar.map_add_eq_mul x y
/-- Conjugation symmetry `e_N(-x) = star (e_N(x))` for `1 ≤ n`. -/
theorem addCharN_neg {n : ℕ} (hn : 1 ≤ n) (x : ResidueRing n) :
    addCharN (-x) = star (addCharN x) := by
  have h1 : addCharN (-x) * addCharN x = 1 := by
    rw [← addCharN_add hn, neg_add_cancel, addCharN_zero]
  have h2 : star (addCharN x) * addCharN x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_addCharN hn]; norm_num
  have hne : addCharN x ≠ 0 := fun h0 ↦ by simpa [h0] using norm_addCharN hn x
  exact mul_right_cancel₀ hne (h1.trans h2.symm)
private lemma prod_addCharN {n : ℕ} {ι : Type*} (hn : 1 ≤ n) (s : Finset ι)
    (g : ι → ResidueRing n) : ∏ i ∈ s, addCharN (g i) = addCharN (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, addCharN_add hn, ih]
/-- Character orthogonality `∑ x ∈ R, e_N(x * b) = N` if `b = 0` and `0` otherwise. -/
theorem sum_addCharN_mul {n : ℕ} (hn : 1 ≤ n) (b : ResidueRing n) :
    ∑ x ∈ residueUniv n, addCharN (x * b) = if b = 0 then (modulus n : ℂ) else 0 := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  rw [residueUniv_eq_univ]; simp_rw [addCharN_eq_stdAddChar]
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar (modulus n)), ZMod.card]
  split_ifs <;> simp

/-- Normalized discrete Fourier transform `f̂(t) = N⁻¹ * ∑ x ∈ R, f(x) * e_N(-x * t)`. -/
noncomputable def fourierTransform {n : ℕ} (f : ResidueRing n → ℂ) (t : ResidueRing n) : ℂ :=
  (modulus n : ℂ)⁻¹ * ∑ x ∈ residueUniv n, f x * addCharN (-(x * t))
theorem fourierTransform_def {n : ℕ} (f : ResidueRing n → ℂ) : fourierTransform f =
    fun t ↦ (modulus n : ℂ)⁻¹ * ∑ x ∈ residueUniv n, f x * addCharN (-(x * t)) := by rfl
@[simp] theorem fourierTransform_apply {n : ℕ} (f : ResidueRing n → ℂ) (t : ResidueRing n) :
    fourierTransform f t =
      (modulus n : ℂ)⁻¹ * ∑ x ∈ residueUniv n, f x * addCharN (-(x * t)) := by rfl

/-- Normalized Fourier transform `Â = \widehat{1_A}` of the indicator function of `A ⊆ R`. -/
noncomputable def setFourier {n : ℕ} (A : Finset (ResidueRing n)) (t : ResidueRing n) : ℂ :=
  fourierTransform (fun x ↦ if x ∈ A then 1 else 0) t
theorem setFourier_def {n : ℕ} (A : Finset (ResidueRing n)) (t : ResidueRing n) :
    setFourier A t = fourierTransform (fun x ↦ if x ∈ A then 1 else 0) t := by rfl
/-- Explicit exponential-sum formula `Â(t) = N⁻¹ * ∑ x ∈ A, e_N(-x * t)` for `1 ≤ n`. -/
theorem setFourier_eq_sum {n : ℕ} (hn : 1 ≤ n) (A : Finset (ResidueRing n))
    (t : ResidueRing n) :
    setFourier A t = (modulus n : ℂ)⁻¹ * ∑ x ∈ A, addCharN (-(x * t)) := by
  have hsub : A ⊆ residueUniv n := fun x _ ↦ mem_residueUniv hn x
  rw [setFourier_def, fourierTransform_apply]; congr 1
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]

/-- Normalized Fourier transform `\widehat{S_w}` of the Hamming slice `S_w`. -/
noncomputable def sliceFourier (n w : ℕ) (t : ResidueRing n) : ℂ :=
  setFourier (hammingSlice n w) t
theorem sliceFourier_def (n w : ℕ) : sliceFourier n w = setFourier (hammingSlice n w) := by rfl
@[simp] theorem sliceFourier_apply (n w : ℕ) (t : ResidueRing n) :
    sliceFourier n w t = setFourier (hammingSlice n w) t := by rfl

/-- Density `δ(A) = |A| / N` of a subset `A ⊆ R`. -/
noncomputable def setDensity {n : ℕ} (A : Finset (ResidueRing n)) : ℝ :=
  (A.card : ℝ) / (modulus n : ℝ)
theorem setDensity_def {n : ℕ} (A : Finset (ResidueRing n)) :
    setDensity A = (A.card : ℝ) / (modulus n : ℝ) := by rfl
/-- Density `δ_w = |S_w| / N` of the Hamming slice `S_w`. -/
noncomputable def sliceDensity (n w : ℕ) : ℝ := setDensity (hammingSlice n w)
theorem sliceDensity_def (n w : ℕ) : sliceDensity n w = setDensity (hammingSlice n w) := by rfl

/-- Unnormalized discrete convolution `(f * g)(x) = ∑ y ∈ R, f(y) * g(x - y)`. -/
noncomputable def discreteConv {n : ℕ} (f g : ResidueRing n → ℂ) (x : ResidueRing n) : ℂ :=
  ∑ y ∈ residueUniv n, f y * g (x - y)
theorem discreteConv_def {n : ℕ} (f g : ResidueRing n → ℂ) :
    discreteConv f g = fun x ↦ ∑ y ∈ residueUniv n, f y * g (x - y) := by rfl
@[simp] theorem discreteConv_apply {n : ℕ} (f g : ResidueRing n → ℂ) (x : ResidueRing n) :
    discreteConv f g x = ∑ y ∈ residueUniv n, f y * g (x - y) := by rfl

/-- Zero-frequency evaluation `Â(0) = δ(A)` for `1 ≤ n`. -/
theorem setFourier_zero {n : ℕ} (hn : 1 ≤ n) (A : Finset (ResidueRing n)) :
    setFourier A 0 = (setDensity A : ℂ) := by
  rw [setFourier_eq_sum hn, setDensity_def]; simp [div_eq_inv_mul]
/-- Zero-frequency evaluation `\widehat{S_w}(0) = δ_w` for `1 ≤ n`. -/
theorem sliceFourier_zero {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    sliceFourier n w 0 = (sliceDensity n w : ℂ) := setFourier_zero hn (hammingSlice n w)

/-- Fourier inversion formula `∑ t ∈ R, f̂(t) * e_N(x * t) = f(x)` for `1 ≤ n`. -/
theorem fourier_inversion {n : ℕ} (hn : 1 ≤ n) (f : ResidueRing n → ℂ) (x : ResidueRing n) :
    ∑ t ∈ residueUniv n, fourierTransform f t * addCharN (x * t) = f x := by
  have hN : (modulus n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_ne_zero hn)
  have hite : ∀ y : ResidueRing n, f y * (if x - y = 0 then (modulus n : ℂ) else 0) =
      if y = x then f y * (modulus n : ℂ) else 0 := fun y ↦ by
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx, sub_ne_zero.mpr (Ne.symm hyx)]
  calc ∑ t ∈ residueUniv n, fourierTransform f t * addCharN (x * t)
      = (modulus n : ℂ)⁻¹ * ∑ y ∈ residueUniv n,
          f y * ∑ t ∈ residueUniv n, addCharN (t * (x - y)) := by
        simp only [fourierTransform_apply, mul_assoc, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; simp_rw [← addCharN_add hn,
          show ∀ y t : ResidueRing n, -(y * t) + x * t = t * (x - y) from fun _ _ ↦ by ring]
    _ = (modulus n : ℂ)⁻¹ * (f x * (modulus n : ℂ)) := by
        simp_rw [sum_addCharN_mul hn, hite]; simp [mem_residueUniv hn x]
    _ = f x := by field_simp [hN]

/-- Parseval's identity `∑ t ∈ R, f̂(t) * conj(ĝ(t)) = N⁻¹ * ∑ x ∈ R, f(x) * conj(g(x))`. -/
theorem parseval_identity {n : ℕ} (hn : 1 ≤ n) (f g : ResidueRing n → ℂ) :
    ∑ t ∈ residueUniv n, fourierTransform f t * star (fourierTransform g t) =
      (modulus n : ℂ)⁻¹ * ∑ x ∈ residueUniv n, f x * star (g x) := by
  have hpull : ∀ t : ResidueRing n, fourierTransform f t * star (fourierTransform g t) =
      (modulus n : ℂ)⁻¹ *
        ∑ y ∈ residueUniv n, star (g y) * (fourierTransform f t * addCharN (y * t)) := fun t ↦ by
    rw [fourierTransform_apply g t, star_mul', star_inv₀, star_natCast, star_sum, ← mul_assoc,
      mul_comm (fourierTransform f t) (modulus n : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul', ← addCharN_neg hn, neg_neg]; ring
  simp_rw [hpull, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fourier_inversion hn f, mul_comm (star (g _))]

/-- Plancherel / diagonal Parseval identity `∑ t ∈ R, ‖f̂(t)‖^2 = N⁻¹ * ∑ x ∈ R, ‖f(x)‖^2`. -/
theorem sum_norm_fourierTransform_sq {n : ℕ} (hn : 1 ≤ n) (f : ResidueRing n → ℂ) :
    ∑ t ∈ residueUniv n, ‖fourierTransform f t‖ ^ 2 =
      (modulus n : ℝ)⁻¹ * ∑ x ∈ residueUniv n, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hmul : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    hmul]
  exact parseval_identity hn f f

/-- Parseval identity for set indicators: `∑ t ∈ R, ‖Â(t)‖^2 = δ(A)` for `1 ≤ n`. -/
theorem sum_norm_setFourier_sq {n : ℕ} (hn : 1 ≤ n) (A : Finset (ResidueRing n)) :
    ∑ t ∈ residueUniv n, ‖setFourier A t‖ ^ 2 = setDensity A := by
  have hsub : A ⊆ residueUniv n := fun x _ ↦ mem_residueUniv hn x
  simp only [setFourier_def]
  rw [sum_norm_fourierTransform_sq hn, setDensity_def, div_eq_inv_mul]; congr 1
  simp_rw [show ∀ x : ResidueRing n, ‖(if x ∈ A then (1 : ℂ) else 0)‖ ^ 2 =
    if x ∈ A then (1 : ℝ) else 0 from fun x ↦ by split_ifs <;> simp]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Convolution theorem `\widehat{f * g}(t) = N * f̂(t) * ĝ(t)` for `1 ≤ n`. -/
theorem fourierTransform_discreteConv {n : ℕ} (hn : 1 ≤ n) (f g : ResidueRing n → ℂ)
    (t : ResidueRing n) : fourierTransform (discreteConv f g) t =
      (modulus n : ℂ) * fourierTransform f t * fourierTransform g t := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hN : (modulus n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_ne_zero hn)
  simp only [fourierTransform_apply, discreteConv_apply, residueUniv_eq_univ]
  have hconv : ∑ x : ResidueRing n, (∑ y : ResidueRing n, f y * g (x - y)) * addCharN (-(x * t)) =
      (∑ y : ResidueRing n, f y * addCharN (-(y * t))) *
        (∑ z : ResidueRing n, g z * addCharN (-(z * t))) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← (Fintype.sum_equiv (Equiv.addLeft y) (fun z ↦ f y * g z * addCharN (-((y + z) * t)))
      (fun x ↦ f y * g (x - y) * addCharN (-(x * t))) (fun z ↦ by simp)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show -((y + z) * t) = -(y * t) + -(z * t) by ring, addCharN_add hn]; ring
  rw [hconv]; field_simp [hN]

/-- Fourier expansion of `k`-fold representation counts (`1 ≤ n`, `1 ≤ k`). -/
theorem repCount_eq_fourier_sum {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (A : Fin k → Finset (ResidueRing n)) (x : ResidueRing n) :
    (repCount A x : ℂ) = (modulus n : ℂ) ^ (k - 1) *
      ∑ t ∈ residueUniv n, (∏ i, setFourier (A i) t) * addCharN (x * t) := by
  have hN : (modulus n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_ne_zero hn)
  have hprod : ∀ t : ResidueRing n, (∏ i, setFourier (A i) t) * addCharN (x * t) =
      ((modulus n : ℂ)⁻¹) ^ k *
        ∑ a ∈ Fintype.piFinset A, addCharN (t * (x - ∑ i, a i)) := fun t ↦ by
    simp_rw [setFourier_eq_sum hn]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_univ_sum, mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [prod_addCharN hn, ← addCharN_add hn]; congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  simp_rw [hprod, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [sum_addCharN_mul hn]
  have hcount : ∑ a ∈ Fintype.piFinset A, (if x - ∑ i, a i = 0 then (modulus n : ℂ) else 0) =
      (repCount A x : ℂ) * (modulus n : ℂ) := by
    simp_rw [show ∀ a : Fin k → ResidueRing n, (x - ∑ i, a i = 0) ↔ ∑ i, a i = x from
      fun a ↦ by rw [sub_eq_zero, eq_comm]]
    rw [← Finset.sum_filter, Finset.sum_const, repCount_apply, nsmul_eq_mul]
  rw [hcount, inv_pow, show (modulus n : ℂ) ^ k = (modulus n : ℂ) ^ (k - 1) * (modulus n : ℂ) by
    rw [← pow_succ, Nat.sub_add_cancel hk]]; field_simp [hN]

private lemma discreteConv_indicator_eq_card {n : ℕ} [NeZero (modulus n)]
    (A : Finset (ResidueRing n)) (x : ResidueRing n) :
    discreteConv (fun y ↦ if y ∈ A then (1 : ℂ) else 0)
      (fun y ↦ if y ∈ A then (1 : ℂ) else 0) x =
        (((A ×ˢ A).filter (fun ab ↦ ab.1 + ab.2 = x)).card : ℂ) := by
  rw [discreteConv_apply, residueUniv_eq_univ]
  have hbij : ((A ×ˢ A).filter (fun ab ↦ ab.1 + ab.2 = x)).card =
      (Finset.univ.filter (fun y : ResidueRing n ↦ y ∈ A ∧ x - y ∈ A)).card :=
    Finset.card_bij (fun ab _ ↦ ab.1)
      (fun ab hab ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab ⊢
        exact ⟨hab.1.1, by simpa [← hab.2] using hab.1.2⟩)
      (fun _ hab₁ _ hab₂ h1 ↦ by
        simp only [Finset.mem_filter] at hab₁ hab₂
        exact Prod.ext h1 (add_left_cancel (h1 ▸ hab₁.2.trans hab₂.2.symm)))
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(y, x - y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hy, add_sub_cancel y x⟩,
          rfl⟩)
  rw [hbij, ← Finset.sum_boole]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ A <;> simp [hy, hxy]

/-- Full fourth-moment Fourier formula `E(A) = N ^ 3 * ∑ t ∈ R, ‖Â(t)‖ ^ 4` for `1 ≤ n`. -/
theorem addEnergy_eq_fourier_fourth_moment {n : ℕ} (hn : 1 ≤ n) (A : Finset (ResidueRing n)) :
    (Finset.addEnergy A A : ℝ) =
      (modulus n : ℝ) ^ 3 * ∑ t ∈ residueUniv n, ‖setFourier A t‖ ^ 4 := by
  have : NeZero (modulus n) := ⟨modulus_ne_zero hn⟩
  have hN : (modulus n : ℝ) ≠ 0 := (modulus_cast_pos hn).ne'
  let ind : ResidueRing n → ℂ := fun y ↦ if y ∈ A then 1 else 0
  have hpl := sum_norm_fourierTransform_sq hn (discreteConv ind ind)
  have hft : ∀ t : ResidueRing n, ‖fourierTransform (discreteConv ind ind) t‖ ^ 2 =
      (modulus n : ℝ) ^ 2 * ‖setFourier A t‖ ^ 4 := fun t ↦ by
    rw [fourierTransform_discreteConv hn ind ind t]
    simp only [setFourier_def, ind, norm_mul, Complex.norm_natCast]; ring
  have hrhs : ∑ x ∈ residueUniv n, ‖discreteConv ind ind x‖ ^ 2 = (Finset.addEnergy A A : ℝ) := by
    rw [residueUniv_eq_univ, Finset.addEnergy_eq_sum_sq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteConv_indicator_eq_card A x, Complex.norm_natCast, Nat.cast_pow]
  simp_rw [hft, ← Finset.mul_sum] at hpl; rw [hrhs] at hpl
  calc (Finset.addEnergy A A : ℝ)
      = (modulus n : ℝ) * ((modulus n : ℝ)⁻¹ * (Finset.addEnergy A A : ℝ)) := by field_simp [hN]
    _ = (modulus n : ℝ) ^ 3 * ∑ t ∈ residueUniv n, ‖setFourier A t‖ ^ 4 := by rw [← hpl]; ring

/-- Baseline-plus-excess Fourier identity `E(A) = |A|^4 / N + N^3 * ∑_{t ≠ 0} ‖Â(t)‖^4`. -/
theorem addEnergy_eq_baseline_add_nonzero_fourth_moment {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (ResidueRing n)) :
    (Finset.addEnergy A A : ℝ) = (A.card : ℝ) ^ 4 / (modulus n : ℝ) +
      (modulus n : ℝ) ^ 3 * ∑ t ∈ nonzeroResidues n, ‖setFourier A t‖ ^ 4 := by
  have hN : (modulus n : ℝ) ≠ 0 := (modulus_cast_pos hn).ne'
  have hdens : 0 ≤ setDensity A := by rw [setDensity_def]; positivity
  rw [addEnergy_eq_fourier_fourth_moment hn A,
    sum_residueUniv_eq_add_sum_nonzeroResidues hn, mul_add]; congr 1
  rw [setFourier_zero hn A, Complex.norm_of_nonneg hdens, setDensity_def]; field_simp [hN]

/-- Dilation identity `\widehat{aA}(t) = Â(a * t)` for a unit `a ∈ Rˣ` (`1 ≤ n`). -/
theorem setFourier_unitDilate {n : ℕ} (hn : 1 ≤ n) (a : (ResidueRing n)ˣ)
    (A : Finset (ResidueRing n)) (t : ResidueRing n) :
    setFourier (unitDilate a A) t = setFourier A ((a : ResidueRing n) * t) := by
  rw [setFourier_eq_sum hn, setFourier_eq_sum hn, unitDilate_def, Finset.sum_map]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  change addCharN (-((a : ResidueRing n) * x * t)) = _; congr 1; ring

/-- Multiplication by a unit `a ∈ Rˣ` permutes `nonzeroResidues n` (`1 ≤ n`). -/
theorem sum_nonzeroResidues_unitMul {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M]
    (a : (ResidueRing n)ˣ) (g : ResidueRing n → M) :
    ∑ t ∈ nonzeroResidues n, g ((a : ResidueRing n) * t) = ∑ t ∈ nonzeroResidues n, g t :=
  Finset.sum_bij (fun t _ ↦ (a : ResidueRing n) * t)
    (fun _ ht ↦ (mem_nonzeroResidues_iff hn).mpr
      ((Units.mul_right_eq_zero a).not.mpr ((mem_nonzeroResidues_iff hn).mp ht)))
    (fun _ _ _ _ h ↦ (Units.mul_right_inj a).mp h)
    (fun y hy ↦ ⟨((a⁻¹ : (ResidueRing n)ˣ) : ResidueRing n) * y,
      (mem_nonzeroResidues_iff hn).mpr
        ((Units.mul_right_eq_zero a⁻¹).not.mpr ((mem_nonzeroResidues_iff hn).mp hy)),
      Units.mul_inv_cancel_left a y⟩)
    (fun _ _ ↦ rfl)

/-- Multiplicative symmetry `\widehat{S_w}(2 * t) = \widehat{S_w}(t)` for `w ∈ W`. -/
theorem sliceFourier_mul_two {n w : ℕ} (hw : w ∈ weightRange n) (t : ResidueRing n) :
    sliceFourier n w (2 * t) = sliceFourier n w t := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (mem_weightRange.mp hw)
  rw [sliceFourier_apply, sliceFourier_apply, ← coe_twoUnit hn,
    ← setFourier_unitDilate hn (twoUnit hn), unitDilate_two_hammingSlice hw]

/-! ### 5. Carry-automaton and baseline generating definitions -/

/-- Single-bit binary addition transition `a + b + c = o + 2 * c'` over `ℕ` in `Fin 2`. -/
def IsCarryStep (a b c o c' : Fin 2) : Prop := a.val + b.val + c.val = o.val + 2 * c'.val
@[simp] theorem isCarryStep_iff (a b c o c' : Fin 2) :
    IsCarryStep a b c o c' ↔ a.val + b.val + c.val = o.val + 2 * c'.val := by rfl
/-- Decidability of the single-step carry relation `IsCarryStep`. -/
instance instDecidableIsCarryStep (a b c o c' : Fin 2) : Decidable (IsCarryStep a b c o c') :=
  inferInstanceAs (Decidable (a.val + b.val + c.val = o.val + 2 * c'.val))

/-- The `2 × 2` carry-addition generating matrix `M^{(o)}(u₁, u₂)` on `Fin 2`. -/
def adderGenMatrix {R : Type*} [CommSemiring R] (o : Fin 2) (u₁ u₂ : R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun c c' ↦ ∑ ab : Fin 2 × Fin 2,
    if IsCarryStep ab.1 ab.2 c o c' then u₁ ^ ab.1.val * u₂ ^ ab.2.val else 0
theorem adderGenMatrix_def {R : Type*} [CommSemiring R] (o : Fin 2) (u₁ u₂ : R) :
    adderGenMatrix o u₁ u₂ = Matrix.of fun c c' ↦ ∑ ab : Fin 2 × Fin 2,
      if IsCarryStep ab.1 ab.2 c o c' then u₁ ^ ab.1.val * u₂ ^ ab.2.val else 0 := by rfl
@[simp] theorem adderGenMatrix_apply {R : Type*} [CommSemiring R] (o : Fin 2) (u₁ u₂ : R)
    (c c' : Fin 2) : adderGenMatrix o u₁ u₂ c c' = ∑ ab : Fin 2 × Fin 2,
      if IsCarryStep ab.1 ab.2 c o c' then u₁ ^ ab.1.val * u₂ ^ ab.2.val else 0 := by rfl

/-- The `(Fin 2 × Fin 2)`-indexed collision-in-addition generating matrix `B(u)`. -/
def collisionGenMatrix {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun cd c'd' ↦ ∑ t : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
    if IsCarryStep t.1 t.2.1 cd.1 t.2.2.2.2 c'd'.1 ∧
        IsCarryStep t.2.2.1 t.2.2.2.1 cd.2 t.2.2.2.2 c'd'.2 then
      u 0 ^ t.1.val * u 1 ^ t.2.1.val * u 2 ^ t.2.2.1.val * u 3 ^ t.2.2.2.1.val else 0
theorem collisionGenMatrix_def {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    collisionGenMatrix u = Matrix.of fun cd c'd' ↦ ∑ t : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
      if IsCarryStep t.1 t.2.1 cd.1 t.2.2.2.2 c'd'.1 ∧
          IsCarryStep t.2.2.1 t.2.2.2.1 cd.2 t.2.2.2.2 c'd'.2 then
        u 0 ^ t.1.val * u 1 ^ t.2.1.val * u 2 ^ t.2.2.1.val * u 3 ^ t.2.2.2.1.val else 0 := by rfl
@[simp] theorem collisionGenMatrix_apply {R : Type*} [CommSemiring R] (u : Fin 4 → R)
    (cd c'd' : Fin 2 × Fin 2) :
    collisionGenMatrix u cd c'd' = ∑ t : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
      if IsCarryStep t.1 t.2.1 cd.1 t.2.2.2.2 c'd'.1 ∧
          IsCarryStep t.2.2.1 t.2.2.2.1 cd.2 t.2.2.2.2 c'd'.2 then
        u 0 ^ t.1.val * u 1 ^ t.2.1.val * u 2 ^ t.2.2.1.val * u 3 ^ t.2.2.2.1.val else 0 := by rfl

/-- Lexicographic equivalence `Fin 2 × Fin 2 ≃ Fin 4` sending `(c, d)` to `2 * c + d`. -/
def fin2ProdEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun cd := ⟨cd.1.val * 2 + cd.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun ⟨_, _⟩ ↦ by ext; dsimp; omega
@[simp] theorem fin2ProdEquivFin4_val (cd : Fin 2 × Fin 2) :
    (fin2ProdEquivFin4 cd).val = cd.1.val * 2 + cd.2.val := by rfl
@[simp] theorem fin2ProdEquivFin4_symm_apply (k : Fin 4) :
    fin2ProdEquivFin4.symm k = (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩) := by rfl

/-- The `4 × 4` collision generating matrix `B(u)` on `Fin 4` obtained via `fin2ProdEquivFin4`. -/
def collisionMatrixFin4 {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4 (collisionGenMatrix u)
theorem collisionMatrixFin4_def {R : Type*} [CommSemiring R] (u : Fin 4 → R) :
    collisionMatrixFin4 u =
      Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4 (collisionGenMatrix u) := by rfl
@[simp] theorem collisionMatrixFin4_apply {R : Type*} [CommSemiring R] (u : Fin 4 → R)
    (i j : Fin 4) : collisionMatrixFin4 u i j =
      collisionGenMatrix u (fin2ProdEquivFin4.symm i) (fin2ProdEquivFin4.symm j) := by rfl
/-- Reindexing from `Fin 2 × Fin 2` to `Fin 4` preserves `trace (B(u) ^ n)` for every `n : ℕ`. -/
theorem trace_collisionMatrixFin4_pow {R : Type*} [CommSemiring R] (u : Fin 4 → R) (n : ℕ) :
    (collisionMatrixFin4 u ^ n).trace = (collisionGenMatrix u ^ n).trace := by
  have hpow : collisionMatrixFin4 u ^ n =
      Matrix.reindex fin2ProdEquivFin4 fin2ProdEquivFin4 (collisionGenMatrix u ^ n) := by
    simpa [collisionMatrixFin4] using
      (map_pow (Matrix.reindexAlgEquiv R R fin2ProdEquivFin4) (collisionGenMatrix u) n).symm
  rw [hpow]
  exact Equiv.sum_comp fin2ProdEquivFin4.symm (fun cd ↦ (collisionGenMatrix u ^ n) cd cd)

/-- Ideal baseline polynomial evaluation `Λ₀(u) = 2⁻¹ * ∏ j : Fin 4, (1 + u_j)`. -/
noncomputable def baselineEval {K : Type*} [Field K] (u : Fin 4 → K) : K :=
  (2 : K)⁻¹ * ∏ j : Fin 4, (1 + u j)
theorem baselineEval_def {K : Type*} [Field K] :
    baselineEval (K := K) = fun u ↦ (2 : K)⁻¹ * ∏ j : Fin 4, (1 + u j) := by rfl
@[simp] theorem baselineEval_apply {K : Type*} [Field K] (u : Fin 4 → K) :
    baselineEval u = (2 : K)⁻¹ * ∏ j : Fin 4, (1 + u j) := by rfl
/-- Ideal baseline multivariate polynomial `Λ₀(X) = (1/2) * ∏ j : Fin 4, (1 + X_j)` over `ℝ`. -/
noncomputable def baselinePoly : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C (2 : ℝ)⁻¹ * ∏ j : Fin 4, (1 + MvPolynomial.X j)
theorem baselinePoly_def :
    baselinePoly = MvPolynomial.C (2 : ℝ)⁻¹ * ∏ j : Fin 4, (1 + MvPolynomial.X j) := by rfl
/-- Multivariate generating-function difference `G(X) = trace(B(X) ^ n) - Λ₀(X) ^ n` over `ℝ`. -/
noncomputable def energyDiffPoly (n : ℕ) : MvPolynomial (Fin 4) ℝ :=
  ((collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^ n).trace -
    baselinePoly ^ n
theorem energyDiffPoly_def (n : ℕ) : energyDiffPoly n =
    ((collisionGenMatrix
      (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))) ^ n).trace -
      baselinePoly ^ n := by rfl
/-- Point `(exp(i θ₀), exp(i θ₁), exp(i θ₂), exp(i θ₃))` on the unit four-torus `(S¹)⁴ ⊂ ℂ⁴`. -/
noncomputable def torusPoint (θ : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))
theorem torusPoint_def (θ : Fin 4 → ℝ) :
    torusPoint θ = fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)) := by rfl
@[simp] theorem torusPoint_apply (θ : Fin 4 → ℝ) (j : Fin 4) :
    torusPoint θ j = Complex.exp (Complex.I * (θ j : ℂ)) := by rfl
/-- Four-torus specialization `G(θ) = trace(B(e^{iθ}) ^ n) - Λ₀(e^{iθ}) ^ n` in `ℂ`. -/
noncomputable def energyDiffTorus (n : ℕ) (θ : Fin 4 → ℝ) : ℂ :=
  ((collisionMatrixFin4 (torusPoint θ)) ^ n).trace - baselineEval (torusPoint θ) ^ n
theorem energyDiffTorus_def (n : ℕ) (θ : Fin 4 → ℝ) : energyDiffTorus n θ =
    ((collisionMatrixFin4 (torusPoint θ)) ^ n).trace - baselineEval (torusPoint θ) ^ n := by rfl

/-- Bridge from polynomial coefficient extraction to four-torus integration: evaluating
`energyDiffPoly n` at `torusPoint θ` equals `energyDiffTorus n θ`. -/
theorem aeval_torusPoint_energyDiffPoly (n : ℕ) (θ : Fin 4 → ℝ) :
    MvPolynomial.aeval (torusPoint θ) (energyDiffPoly n) = energyDiffTorus n θ := by
  let φ : MvPolynomial (Fin 4) ℝ →+* ℂ := (MvPolynomial.aeval (torusPoint θ)).toRingHom
  let BX := collisionGenMatrix (fun j : Fin 4 ↦ (MvPolynomial.X j : MvPolynomial (Fin 4) ℝ))
  have hmat : φ.mapMatrix BX = collisionGenMatrix (torusPoint θ) := by
    ext cd c'd'
    simp only [BX, RingHom.mapMatrix_apply, Matrix.map_apply, collisionGenMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp [φ, AlgHom.toRingHom_eq_coe]
  have hmap : (BX ^ n).map φ = (collisionGenMatrix (torusPoint θ)) ^ n := by
    simpa [RingHom.mapMatrix_apply, hmat] using map_pow φ.mapMatrix BX n
  have hbase : MvPolynomial.aeval (torusPoint θ) baselinePoly = baselineEval (torusPoint θ) := by
    simp [baselinePoly_def, baselineEval_apply, map_inv₀, map_ofNat]
  rw [energyDiffPoly_def, energyDiffTorus_def, map_sub, map_pow, hbase]; congr 1
  calc MvPolynomial.aeval (torusPoint θ) ((BX ^ n).trace) = φ ((BX ^ n).trace) := rfl
    _ = ((BX ^ n).map φ).trace := AddMonoidHom.map_trace φ.toAddMonoidHom _
    _ = ((collisionMatrixFin4 (torusPoint θ)) ^ n).trace := by
        rw [hmap, ← trace_collisionMatrixFin4_pow]

end Papers.arxiv_2609_08056
