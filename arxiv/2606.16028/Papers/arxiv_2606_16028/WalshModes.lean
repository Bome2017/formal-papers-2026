module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_16028.Basis

import Mathlib.Basic.Real.Star
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Positivity

/-!
# Walsh–Sawtooth Modes and Orthogonality

Establishes the dyadic permutation representation of truncated Rademacher–Haar wavelet series,
the nullity of the upper tail boundary, the simplified Walsh and multiplicative sawtooth–Walsh
representations in `L^∞([0, 1])`, and `L^2([0, 1])` orthonormality of the composed
sawtooth–Walsh modes from `arXiv:2606.16028v1`.

## Main declarations

* `Papers.arxiv_2606_16028.permDyadic`, `Papers.arxiv_2606_16028.waveletPartial_on_dyadicU`,
  `Papers.arxiv_2606_16028.waveletPartial_mem_dyadicV`,
  `Papers.arxiv_2606_16028.walshStretched_waveletPartial_on_dyadicU`: dyadic permutation of
  intervals under `g_{L-1}` and evaluation of stretched Walsh functions on `g_{L-1}`.
* `Papers.arxiv_2606_16028.subsingleton_waveletSeries_upper_boundary`,
  `Papers.arxiv_2606_16028.ae_waveletSeries_mem_dyadicV`: subsingleton upper tail boundary and
  almost-everywhere containment of `g(x; b)` in the permuted dyadic interval.
* `Papers.arxiv_2606_16028.walshCompLp`, `Papers.arxiv_2606_16028.walshPartialCompLp`,
  `Papers.arxiv_2606_16028.walsh_comp_ae_eq`,
  `Papers.arxiv_2606_16028.norm_walsh_comp_sub_eq_zero`: `L^∞([0, 1])` equivalence of
  `ω_i^{(L)} ∘ g` and `ω_i^{(L)} ∘ g_{L-1}`.
* `Papers.arxiv_2606_16028.sawtoothWalshCompLp`, `Papers.arxiv_2606_16028.sawtoothWalshMulLp`,
  `Papers.arxiv_2606_16028.sawtoothWalsh_comp_ae_eq`,
  `Papers.arxiv_2606_16028.norm_sawtoothWalsh_comp_sub_eq_zero`: multiplicative representation
  of `f_i ∘ g` in `L^∞([0, 1])`.
* `Papers.arxiv_2606_16028.sawtoothWalshL2`,
  `Papers.arxiv_2606_16028.integral_sawtoothWalsh_comp_mul`,
  `Papers.arxiv_2606_16028.inner_sawtoothWalsh_comp_lp2`: `L^2([0, 1])` orthonormality of the
  composed sawtooth–Walsh modes under a Hadamard matrix.

## References

* `main.tex` (Section 3.1, `thm:walsh_modes`, lines 856–960):
  dyadic permutation, a.e. interval containment, Walsh composition simplification, multiplicative
  sawtooth–Walsh identity, and `L^2([0, 1])` orthonormality.
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-! ### 0. Real Hadamard Entry and Column Identities -/

/-- Every entry of a real Hadamard matrix equals `1` or `-1`. -/
lemma hadamard_entry_eq_one_or_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.IsHadamard) (i j : n) : W i j = 1 ∨ W i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hW.apply_mem i j)

/-- Every entry of a real Hadamard matrix has square `1`. -/
lemma hadamard_entry_sq {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.IsHadamard) (i j : n) : W i j ^ 2 = 1 := by
  rcases hadamard_entry_eq_one_or_neg_one hW i j with h | h <;> simp [h]

/-- Distinct columns of a real Hadamard matrix are orthogonal. -/
lemma hadamard_dotProduct_col_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.IsHadamard) {j₁ j₂ : n} (hj : j₁ ≠ j₂) :
    (fun i ↦ W i j₁) ⬝ᵥ (fun i ↦ W i j₂) = 0 := by
  have h := congr_fun (congr_fun hW.conjTranspose_mul j₁) j₂
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.one_apply, hj] using h

/-! ### 1. Dyadic Partitions and the Truncation Permutation -/

private lemma two_zpow_neg_succ_eq (L : ℕ) :
    (2 : ℝ) ^ (-((L : ℤ) + 1)) * 2 = (2 : ℝ) ^ (-(L : ℤ)) := by
  rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one]
  ring

private lemma dyadicU_eq_succ_union (L q : ℕ) :
    dyadicU L q = dyadicU (L + 1) (2 * q) ∪ dyadicU (L + 1) (2 * q + 1) := by
  ext x
  rw [Set.mem_union, mem_dyadicU, mem_dyadicU, mem_dyadicU]
  push_cast
  have h1 : (q : ℝ) * (2 : ℝ) ^ (-(L : ℤ)) =
      2 * (q : ℝ) * (2 : ℝ) ^ (-((L : ℤ) + 1)) := by
    rw [← two_zpow_neg_succ_eq L]
    ring
  have h2 : ((q : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) =
      (2 * (q : ℝ) + 2) * (2 : ℝ) ^ (-((L : ℤ) + 1)) := by
    rw [← two_zpow_neg_succ_eq L]
    ring
  rw [h1, h2]
  constructor
  · intro ⟨hlo, hhi⟩
    rcases lt_or_ge x ((2 * (q : ℝ) + 1) * (2 : ℝ) ^ (-((L : ℤ) + 1))) with hlt | hge
    · exact Or.inl ⟨hlo, hlt⟩
    · exact Or.inr ⟨hge, by linarith⟩
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) <;> constructor <;> linarith

private lemma dyadicU_succ_left (L q : ℕ) :
    dyadicU (L + 1) (2 * q) ⊆ dyadicU L q := by
  rw [dyadicU_eq_succ_union L q]
  exact Set.subset_union_left

private lemma dyadicU_succ_right (L q : ℕ) :
    dyadicU (L + 1) (2 * q + 1) ⊆ dyadicU L q := by
  rw [dyadicU_eq_succ_union L q]
  exact Set.subset_union_right

private lemma iUnion_dyadicU_eq_Ico (L : ℕ) :
    (⋃ i : Fin (2 ^ L), dyadicU L i.val) = Set.Ico (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    exact dyadicU_subset_Ico i.isLt hx
  · intro hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hmul0 : 0 ≤ (2 : ℝ) ^ L * x := mul_nonneg hpos.le hx.1
    have hmul1 : (2 : ℝ) ^ L * x < (2 : ℝ) ^ L := by
      simpa using mul_lt_mul_of_pos_left hx.2 hpos
    have hfl0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ L * x⌋ := Int.floor_nonneg.mpr hmul0
    have hlt : ⌊(2 : ℝ) ^ L * x⌋.toNat < 2 ^ L := by
      have hfl : (⌊(2 : ℝ) ^ L * x⌋ : ℝ) < (2 : ℝ) ^ L := (Int.floor_le _).trans_lt hmul1
      have hfl2 : (⌊(2 : ℝ) ^ L * x⌋.toNat : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
        exact hfl
      exact_mod_cast hfl2
    refine Set.mem_iUnion.mpr ⟨⟨⌊(2 : ℝ) ^ L * x⌋.toNat, hlt⟩, ?_⟩
    rw [mem_dyadicU, zpow_neg, zpow_natCast]
    have hcast : ((⌊(2 : ℝ) ^ L * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ L * x⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
    rw [hcast]
    constructor
    · rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]
      exact Int.floor_le _
    · rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]
      exact Int.lt_floor_add_one _

private lemma dyadicU_subset_of_div {L N m j : ℕ} (hlo : m * 2 ^ N ≤ j)
    (hhi : j < (m + 1) * 2 ^ N) :
    dyadicU (L + N) j ⊆ dyadicU L m := by
  intro x hx
  rw [mem_dyadicU] at hx ⊢
  have hpow : (2 : ℝ) ^ (-(L : ℤ)) = (2 : ℝ) ^ N * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) := by positivity
  have hloR : (m : ℝ) * (2 : ℝ) ^ N ≤ (j : ℝ) := by exact_mod_cast hlo
  have hhiR : (j : ℝ) + 1 ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ N := by exact_mod_cast hhi
  rw [hpow]
  constructor
  · calc (m : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)))
        = ((m : ℝ) * (2 : ℝ) ^ N) * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) := by ring
      _ ≤ (j : ℝ) * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hloR hpos.le
      _ ≤ x := hx.1
  · calc x < ((j : ℝ) + 1) * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) := hx.2
      _ ≤ (((m : ℝ) + 1) * (2 : ℝ) ^ N) * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hhiR hpos.le
      _ = ((m : ℝ) + 1) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ))) := by ring

private lemma dyadicU_eq_biUnion_Ico (L N m : ℕ) :
    dyadicU L m =
      ⋃ j ∈ Finset.Ico (m * 2 ^ N) ((m + 1) * 2 ^ N), dyadicU (L + N) j := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop]
  constructor
  · intro hx
    rw [mem_dyadicU] at hx
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (L + N) := by positivity
    have hpow : (2 : ℝ) ^ (-(L : ℤ)) = (2 : ℝ) ^ N * ((2 : ℝ) ^ (L + N))⁻¹ := by
      rw [zpow_neg, zpow_natCast, pow_add]
      field_simp
    have hpow2 : (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) = ((2 : ℝ) ^ (L + N))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hpow] at hx
    have hlo : ((m * 2 ^ N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L + N) * x := by
      push_cast
      calc (m : ℝ) * (2 : ℝ) ^ N
          = (m : ℝ) * ((2 : ℝ) ^ N * ((2 : ℝ) ^ (L + N))⁻¹) * (2 : ℝ) ^ (L + N) := by
            field_simp
        _ ≤ x * (2 : ℝ) ^ (L + N) := mul_le_mul_of_nonneg_right hx.1 hpos.le
        _ = (2 : ℝ) ^ (L + N) * x := mul_comm _ _
    have hhi : (2 : ℝ) ^ (L + N) * x < (((m + 1) * 2 ^ N : ℕ) : ℝ) := by
      push_cast
      calc (2 : ℝ) ^ (L + N) * x = x * (2 : ℝ) ^ (L + N) := mul_comm _ _
        _ < ((m : ℝ) + 1) * ((2 : ℝ) ^ N * ((2 : ℝ) ^ (L + N))⁻¹) * (2 : ℝ) ^ (L + N) :=
            mul_lt_mul_of_pos_right hx.2 hpos
        _ = ((m : ℝ) + 1) * (2 : ℝ) ^ N := by field_simp
    have hfl0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ (L + N) * x⌋ := by
      have hm0 : (0 : ℝ) ≤ ((m * 2 ^ N : ℕ) : ℝ) := by positivity
      exact Int.floor_nonneg.mpr (hm0.trans hlo)
    have hcast : ((⌊(2 : ℝ) ^ (L + N) * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ (L + N) * x⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]
    refine ⟨⌊(2 : ℝ) ^ (L + N) * x⌋.toNat, ⟨?_, ?_⟩, ?_⟩
    · have hfl_lo : ((m * 2 ^ N : ℕ) : ℤ) ≤ ⌊(2 : ℝ) ^ (L + N) * x⌋ := by
        rw [Int.le_floor]
        exact_mod_cast hlo
      exact (Int.le_toNat hfl0).mpr hfl_lo
    · have hfl_hi : (⌊(2 : ℝ) ^ (L + N) * x⌋.toNat : ℝ) < (((m + 1) * 2 ^ N : ℕ) : ℝ) := by
        rw [hcast]
        exact (Int.floor_le _).trans_lt hhi
      exact_mod_cast hfl_hi
    · rw [mem_dyadicU, hpow2, hcast]
      constructor
      · rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]
        exact Int.floor_le _
      · rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]
        exact Int.lt_floor_add_one _
  · rintro ⟨j, ⟨hlo, hhi⟩, hxj⟩
    exact dyadicU_subset_of_div hlo hhi hxj

private lemma waveletLevel_on_dyadicU {k : ℕ} (b : SignSeq) {m : Fin (2 ^ k)} {x : ℝ}
    (hx : x ∈ dyadicU k m.val) :
    waveletLevel k b x = signVal (b k m) * haarChild k m.val x := by
  have huniq : ∀ m' : Fin (2 ^ k), m' ≠ m → haarChild k m'.val x = 0 := fun m' hm' ↦
    haarChild_eq_zero_of_notMem fun hxm' ↦
      Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hm')) hxm' hx
  rw [waveletLevel_def, Finset.sum_eq_single m
    (fun m' _ hm' ↦ by rw [huniq m' hm', mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]

private def permDyadicFun : (L : ℕ) → SignSeq → Fin (2 ^ L) → Fin (2 ^ L)
  | 0, _, i => i
  | L + 1, b, i =>
    let q : Fin (2 ^ L) := ⟨i.val / 2, by
      have hi : i.val < 2 * 2 ^ L := by
        rw [← pow_succ']
        exact i.isLt
      exact Nat.div_lt_of_lt_mul hi⟩
    let p := permDyadicFun L b q
    let bit : ℕ := if b L q == (i.val % 2 == 0) then 1 else 0
    ⟨2 * p.val + bit, by
      have hp := p.isLt
      have hbit : bit < 2 := by dsimp [bit]; split_ifs <;> omega
      rw [pow_succ']
      omega⟩

private def permDyadicInv : (L : ℕ) → SignSeq → Fin (2 ^ L) → Fin (2 ^ L)
  | 0, _, j => j
  | L + 1, b, j =>
    let p : Fin (2 ^ L) := ⟨j.val / 2, by
      have hj : j.val < 2 * 2 ^ L := by
        rw [← pow_succ']
        exact j.isLt
      exact Nat.div_lt_of_lt_mul hj⟩
    let q := permDyadicInv L b p
    let r : ℕ := if b L q == (j.val % 2 == 1) then 0 else 1
    ⟨2 * q.val + r, by
      have hq := q.isLt
      have hr : r < 2 := by dsimp [r]; split_ifs <;> omega
      rw [pow_succ']
      omega⟩

private lemma bool_flip_left (c d : Bool) :
    (c == ((if c == d then (1 : ℕ) else 0) == 1)) = d := by
  cases c <;> cases d <;> rfl

private lemma bool_flip_right (c d : Bool) :
    (c == ((if c == d then (0 : ℕ) else 1) == 0)) = d := by
  cases c <;> cases d <;> rfl

private lemma permDyadicFun_left_inv (L : ℕ) (b : SignSeq) (i : Fin (2 ^ L)) :
    permDyadicInv L b (permDyadicFun L b i) = i := by
  induction L with
  | zero => rfl
  | succ L ih =>
    dsimp only [permDyadicFun, permDyadicInv]
    set q : Fin (2 ^ L) := ⟨i.val / 2, by
      have hi : i.val < 2 * 2 ^ L := by
        rw [← pow_succ']
        exact i.isLt
      exact Nat.div_lt_of_lt_mul hi⟩
    set p := permDyadicFun L b q
    set bit : ℕ := if b L q == (i.val % 2 == 0) then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split_ifs <;> omega
    have hdiv : (⟨(2 * p.val + bit) / 2, by
        have hp := p.isLt
        omega⟩ : Fin (2 ^ L)) = p :=
      Fin.ext (show (2 * p.val + bit) / 2 = p.val by omega)
    have hmod : (2 * p.val + bit) % 2 = bit := by omega
    rw [Fin.ext_iff]
    dsimp only [Fin.val_mk]
    rw [hdiv, ih q, hmod]
    dsimp [bit]
    rw [bool_flip_left]
    rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm <;>
      simp [hm] <;> dsimp [q] <;> omega

private lemma permDyadicFun_right_inv (L : ℕ) (b : SignSeq) (j : Fin (2 ^ L)) :
    permDyadicFun L b (permDyadicInv L b j) = j := by
  induction L with
  | zero => rfl
  | succ L ih =>
    dsimp only [permDyadicFun, permDyadicInv]
    set p : Fin (2 ^ L) := ⟨j.val / 2, by
      have hj : j.val < 2 * 2 ^ L := by
        rw [← pow_succ']
        exact j.isLt
      exact Nat.div_lt_of_lt_mul hj⟩
    set q := permDyadicInv L b p
    set r : ℕ := if b L q == (j.val % 2 == 1) then 0 else 1
    have hr : r < 2 := by dsimp [r]; split_ifs <;> omega
    have hdiv : (⟨(2 * q.val + r) / 2, by
        have hq := q.isLt
        omega⟩ : Fin (2 ^ L)) = q :=
      Fin.ext (show (2 * q.val + r) / 2 = q.val by omega)
    have hmod : (2 * q.val + r) % 2 = r := by omega
    rw [Fin.ext_iff]
    dsimp only [Fin.val_mk]
    rw [hdiv, ih p, hmod]
    dsimp [r]
    rw [bool_flip_right]
    rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm <;>
      simp [hm] <;> dsimp [p] <;> omega

/-- Dyadic permutation on `Fin (2 ^ L)` induced by the first `L` levels of a sign sequence. -/
def permDyadic (L : ℕ) (b : SignSeq) : Equiv.Perm (Fin (2 ^ L)) where
  toFun := permDyadicFun L b
  invFun := permDyadicInv L b
  left_inv := permDyadicFun_left_inv L b
  right_inv := permDyadicFun_right_inv L b

lemma permDyadic_apply_zero (b : SignSeq) (i : Fin (2 ^ 0)) : permDyadic 0 b i = i := by
  rfl

/-- Explicit dyadic value of `waveletPartial L b` on `dyadicU L i.val`. -/
theorem waveletPartial_on_dyadicU (L : ℕ) (b : SignSeq) (i : Fin (2 ^ L)) {x : ℝ}
    (hx : x ∈ dyadicU L i.val) :
    waveletPartial L b x =
      -1 + (2 * ((permDyadic L b i).val : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) := by
  induction L with
  | zero =>
    have hi : i.val = 0 := by omega
    rw [waveletPartial_zero, permDyadic_apply_zero, hi]
    norm_num
  | succ L ih =>
    let q : Fin (2 ^ L) := ⟨i.val / 2, by
      have hi : i.val < 2 * 2 ^ L := by
        rw [← pow_succ']
        exact i.isLt
      exact Nat.div_lt_of_lt_mul hi⟩
    have hperm : (permDyadic (L + 1) b i).val =
        2 * (permDyadic L b q).val + (if b L q == (i.val % 2 == 0) then 1 else 0) := by
      rfl
    have h2 : (2 : ℝ) ^ (-(L : ℤ)) = 2 * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) := by
      rw [← two_zpow_neg_succ_eq L]
      push_cast
      ring
    have h2' : (2 : ℝ) ^ (-((L : ℤ) + 1)) = (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) := by
      push_cast
      rfl
    have hbit0 : (if b L q == (0 % 2 == 0) then (1 : ℕ) else 0) = if b L q then 1 else 0 := by
      cases b L q <;> rfl
    have hbit1 : (if b L q == (1 % 2 == 0) then (1 : ℕ) else 0) = if b L q then 0 else 1 := by
      cases b L q <;> rfl
    rw [waveletPartial_succ, hperm]
    rcases Nat.mod_two_eq_zero_or_one i.val with hmod | hmod
    · have hiq : i.val = 2 * q.val := by dsimp [q]; omega
      have hxq : x ∈ dyadicU L q.val := dyadicU_succ_left L q.val (hiq ▸ hx)
      have hleft : haarChild L q.val x = (2 : ℝ) ^ (-((L : ℤ) + 1)) :=
        haarChild_on_left (hiq ▸ hx)
      rw [ih q hxq, waveletLevel_on_dyadicU b hxq, hleft, hmod, hbit0, h2, h2']
      cases b L q <;> simp only [ite_true, signVal_true, signVal_false,
        one_mul, neg_one_mul] <;> push_cast <;> ring
    · have hiq : i.val = 2 * q.val + 1 := by dsimp [q]; omega
      have hxq : x ∈ dyadicU L q.val := dyadicU_succ_right L q.val (hiq ▸ hx)
      have hright : haarChild L q.val x = -((2 : ℝ) ^ (-((L : ℤ) + 1))) :=
        haarChild_on_right (hiq ▸ hx)
      rw [ih q hxq, waveletLevel_on_dyadicU b hxq, hright, hmod, hbit1, h2, h2']
      cases b L q <;> simp only [ite_true, signVal_true, signVal_false,
        one_mul, neg_one_mul] <;> push_cast <;> ring

/-- The truncated series `waveletPartial L b` maps `dyadicU L i.val` into the permuted
dyadic interval `dyadicV L (permDyadic L b i).val`. -/
theorem waveletPartial_mem_dyadicV (L : ℕ) (b : SignSeq) (i : Fin (2 ^ L)) {x : ℝ}
    (hx : x ∈ dyadicU L i.val) :
    waveletPartial L b x ∈ dyadicV L (permDyadic L b i).val := by
  rw [waveletPartial_on_dyadicU L b i hx, mem_dyadicV, mem_dyadicU]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(L : ℤ)) := by positivity
  have hmid :
      (-1 + (2 * ((permDyadic L b i).val : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)) + 1) / 2 =
        (((permDyadic L b i).val : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(L : ℤ)) := by
    ring
  rw [hmid]
  constructor <;> nlinarith

/-- Evaluating a stretched Walsh function on `waveletPartial L b` over `dyadicU L i.val`
returns the Hadamard entry `W (permDyadic L b i) k`. -/
theorem walshStretched_waveletPartial_on_dyadicU (L : ℕ)
    (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) (b : SignSeq) (k i : Fin (2 ^ L)) {x : ℝ}
    (hx : x ∈ dyadicU L i.val) :
    walshStretched L W k (waveletPartial L b x) = W (permDyadic L b i) k :=
  walshStretched_on_dyadicV W k (permDyadic L b i) (waveletPartial_mem_dyadicV L b i hx)

lemma waveletPartial_const_on_dyadicU {L M : ℕ} (hLM : L ≤ M) (b : SignSeq) {j : ℕ}
    (hj : j < 2 ^ M) {x y : ℝ} (hx : x ∈ dyadicU M j) (hy : y ∈ dyadicU M j) :
    waveletPartial L b x = waveletPartial L b y := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hLM
  have hm_lt : j / 2 ^ N < 2 ^ L := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) N), ← pow_add]
    exact hj
  have hlo : j / 2 ^ N * 2 ^ N ≤ j := Nat.div_mul_le_self j (2 ^ N)
  have hhi : j < (j / 2 ^ N + 1) * 2 ^ N := by
    have hdiv := Nat.div_add_mod j (2 ^ N)
    have hrem : j % 2 ^ N < 2 ^ N := Nat.mod_lt j (pow_pos (by norm_num) N)
    rw [add_mul, one_mul]
    nlinarith
  let m : Fin (2 ^ L) := ⟨j / 2 ^ N, hm_lt⟩
  have hxm : x ∈ dyadicU L m.val := dyadicU_subset_of_div hlo hhi hx
  have hym : y ∈ dyadicU L m.val := dyadicU_subset_of_div hlo hhi hy
  rw [waveletPartial_on_dyadicU L b m hxm, waveletPartial_on_dyadicU L b m hym]

/-! ### 2. Upper Tail Boundary Nullity and Almost-Everywhere Containment -/

private lemma waveletLevel_eq_upper_of_diff_eq {L : ℕ} {b : SignSeq} {x : ℝ}
    (hdiff : waveletSeries b x - waveletPartial L b x = (2 : ℝ) ^ (-(L : ℤ))) (r : ℕ) :
    waveletLevel (L + r) b x = (2 : ℝ) ^ (-(((L + r : ℕ) : ℤ) + 1)) := by
  let a : ℕ → ℝ := fun n ↦ waveletLevel (L + n) b x
  let c : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(((L + n : ℕ) : ℤ) + 1))
  have ha_sum : Summable a :=
    (summable_waveletLevel b x).comp_injective (fun _ _ h ↦ by omega)
  have hc_eq : ∀ n, c n = (2 : ℝ) ^ (-((L : ℤ) + 1)) * (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [c]
    have hn : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [show -((L : ℤ) + (n : ℤ) + 1) = -((L : ℤ) + 1) + -(n : ℤ) by ring,
      zpow_add₀ (by norm_num), hn]
  have hc_fun : c = fun n ↦ (2 : ℝ) ^ (-((L : ℤ) + 1)) * (1 / 2 : ℝ) ^ n := funext hc_eq
  have hc_sum : Summable c := by
    rw [hc_fun]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_c : ∑' n, c n = (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [hc_fun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hinv, zpow_neg, zpow_add₀ (by norm_num), zpow_one, zpow_neg]
    ring
  have htsum_a : ∑' n, a n = (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [← waveletSeries_sub_waveletPartial L b x]
    exact hdiff
  have hnonneg : ∀ n, 0 ≤ c n - a n := fun n ↦
    sub_nonneg.mpr ((le_abs_self _).trans (abs_waveletLevel_le (L + n) b x))
  have hsub_zero : ∑' n, (c n - a n) = 0 := by
    rw [hc_sum.tsum_sub ha_sum, htsum_c, htsum_a, sub_self]
  have hle : c r - a r ≤ ∑' n, (c n - a n) := by
    simpa using (hc_sum.sub ha_sum).sum_le_tsum {r} (fun n _ ↦ hnonneg n)
  have hzero : c r - a r = 0 := le_antisymm (hle.trans_eq hsub_zero) (hnonneg r)
  exact (sub_eq_zero.mp hzero).symm

private lemma mem_dyadicU_succ_of_waveletLevel_eq {k : ℕ} {b : SignSeq} {m : Fin (2 ^ k)}
    {x : ℝ} (hx : x ∈ dyadicU k m.val)
    (hlev : waveletLevel k b x = (2 : ℝ) ^ (-((k : ℤ) + 1))) :
    x ∈ dyadicU (k + 1) (if b k m then 2 * m.val else 2 * m.val + 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℤ) + 1)) := by positivity
  rw [waveletLevel_on_dyadicU b hx] at hlev
  rw [dyadicU_eq_succ_union] at hx
  rcases hx with hL | hR
  · have hleft := haarChild_on_left hL
    rw [hleft] at hlev
    cases hb : b k m
    · simp only [hb, signVal_false] at hlev
      linarith
    · simp only [↓reduceIte]
      exact hL
  · have hright := haarChild_on_right hR
    rw [hright] at hlev
    cases hb : b k m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hR
    · simp only [hb, signVal_true] at hlev
      linarith

/-- The set of points in `dyadicU L i.val` attaining the upper tail bound `(2 : ℝ) ^ (-(L : ℤ))`
is a subsingleton. -/
theorem subsingleton_waveletSeries_upper_boundary (L : ℕ) (b : SignSeq) (i : Fin (2 ^ L)) :
    Set.Subsingleton
      { x ∈ dyadicU L i.val |
        waveletSeries b x - waveletPartial L b x = (2 : ℝ) ^ (-(L : ℤ)) } := by
  intro x hx y hy
  rcases hx with ⟨hxU, hxdiff⟩
  rcases hy with ⟨hyU, hydiff⟩
  have hnest : ∀ r : ℕ, ∃ m : Fin (2 ^ (L + r)),
      x ∈ dyadicU (L + r) m.val ∧ y ∈ dyadicU (L + r) m.val := by
    intro r
    induction r with
    | zero => exact ⟨i, hxU, hyU⟩
    | succ r ih =>
      rcases ih with ⟨m, hxm, hym⟩
      have hmx := mem_dyadicU_succ_of_waveletLevel_eq hxm
        (waveletLevel_eq_upper_of_diff_eq hxdiff r)
      have hmy := mem_dyadicU_succ_of_waveletLevel_eq hym
        (waveletLevel_eq_upper_of_diff_eq hydiff r)
      have hlt : (if b (L + r) m then 2 * m.val else 2 * m.val + 1) < 2 ^ (L + (r + 1)) := by
        have hm := m.isLt
        rw [← add_assoc, pow_succ']
        split_ifs <;> omega
      exact ⟨⟨_, hlt⟩, hmx, hmy⟩
  have hbound : ∀ r : ℕ, |x - y| ≤ (2 : ℝ) ^ (-((L + r : ℕ) : ℤ)) := by
    intro r
    rcases hnest r with ⟨m, hxm, hym⟩
    rw [mem_dyadicU] at hxm hym
    rw [abs_le]
    constructor <;> linarith
  have htend : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (-((L + r : ℕ) : ℤ))) atTop (𝓝 0) := by
    have heq : (fun r : ℕ ↦ (2 : ℝ) ^ (-((L + r : ℕ) : ℤ))) =
        fun r : ℕ ↦ (2 : ℝ) ^ (-(L : ℤ)) * (1 / 2 : ℝ) ^ r := by
      ext r
      rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast,
        zpow_natCast, one_div, inv_pow]
    rw [heq, ← mul_zero ((2 : ℝ) ^ (-(L : ℤ)))]
    exact tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hle : |x - y| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- Almost everywhere with respect to `unitMeasure`, points in `dyadicU L i.val` are mapped by
`waveletSeries b` into `dyadicV L (permDyadic L b i).val`. -/
theorem ae_waveletSeries_mem_dyadicV (L : ℕ) (b : SignSeq) (i : Fin (2 ^ L)) :
    ∀ᵐ x ∂unitMeasure, x ∈ dyadicU L i.val →
      waveletSeries b x ∈ dyadicV L (permDyadic L b i).val := by
  let S : Set ℝ :=
    { x ∈ dyadicU L i.val | waveletSeries b x - waveletPartial L b x = (2 : ℝ) ^ (-(L : ℤ)) }
  have hvol : volume S = 0 :=
    (subsingleton_waveletSeries_upper_boundary L b i).measure_zero volume
  have hunit : unitMeasure S = 0 := by
    rw [unitMeasure_def]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (Set.Icc (0 : ℝ) 1) S).trans_eq hvol)
  have hae : ∀ᵐ x ∂unitMeasure, x ∉ S := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact hunit
  filter_upwards [hae] with x hxS hxU
  have hne : waveletSeries b x - waveletPartial L b x ≠ (2 : ℝ) ^ (-(L : ℤ)) :=
    fun heq ↦ hxS ⟨hxU, heq⟩
  have hle := abs_le.mp (abs_waveletSeries_sub_waveletPartial_le L b x)
  have hlt : waveletSeries b x - waveletPartial L b x < (2 : ℝ) ^ (-(L : ℤ)) :=
    lt_of_le_of_ne hle.2 hne
  rw [waveletPartial_on_dyadicU L b i hxU] at hle hlt
  rw [mem_dyadicV, mem_dyadicU]
  constructor <;> linarith [hle.1, hlt]

private lemma ae_exists_dyadicU_mem_dyadicV (L : ℕ) (b : SignSeq) :
    ∀ᵐ x ∂unitMeasure, ∃ i : Fin (2 ^ L),
      x ∈ dyadicU L i.val ∧ waveletSeries b x ∈ dyadicV L (permDyadic L b i).val := by
  have hIco : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [unitMeasure_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ico
  have hV : ∀ᵐ x ∂unitMeasure, ∀ i : Fin (2 ^ L),
      x ∈ dyadicU L i.val → waveletSeries b x ∈ dyadicV L (permDyadic L b i).val :=
    ae_all_iff.mpr (ae_waveletSeries_mem_dyadicV L b)
  filter_upwards [hIco, hV] with x hxIco hxV
  rw [← iUnion_dyadicU_eq_Ico L, Set.mem_iUnion] at hxIco
  rcases hxIco with ⟨i, hi⟩
  exact ⟨i, hi, hxV i hi⟩

/-! ### 3. Walsh Composition Simplification in `L^∞([0, 1])` -/

private noncomputable def walshStep (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) (x : ℝ) : ℝ :=
  ∑ m : Fin (2 ^ L), (dyadicU L m.val).indicator (fun _ ↦ W (permDyadic L b m) i) x

private lemma measurable_walshStep (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) : Measurable (walshStep L W i b) := by
  unfold walshStep
  exact Finset.measurable_sum _ fun m _ ↦
    measurable_const.indicator (measurableSet_dyadicU L m.val)

private lemma abs_walshStep_le (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) (x : ℝ) :
    |walshStep L W i b x| ≤ ∑ m : Fin (2 ^ L), |W m i| := by
  rw [walshStep]
  have hle : |∑ m : Fin (2 ^ L),
      (dyadicU L m.val).indicator (fun _ ↦ W (permDyadic L b m) i) x| ≤
      ∑ m : Fin (2 ^ L), |W (permDyadic L b m) i| := by
    calc |∑ m : Fin (2 ^ L), (dyadicU L m.val).indicator (fun _ ↦ W (permDyadic L b m) i) x|
        ≤ ∑ m : Fin (2 ^ L),
            |(dyadicU L m.val).indicator (fun _ ↦ W (permDyadic L b m) i) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin (2 ^ L), |W (permDyadic L b m) i| := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          by_cases hx : x ∈ dyadicU L m.val
          · simp [hx]
          · simp [hx, abs_nonneg]
  rwa [Equiv.sum_comp (permDyadic L b) (fun m ↦ |W m i|)] at hle

private lemma walsh_partial_comp_ae_eq_step (L : ℕ)
    (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) (i : Fin (2 ^ L)) (b : SignSeq) :
    (fun x ↦ walshStretched L W i (waveletPartial L b x)) =ᵐ[unitMeasure] walshStep L W i b := by
  filter_upwards [ae_exists_dyadicU_mem_dyadicV L b] with x ⟨m, hxm, _⟩
  rw [walshStretched_waveletPartial_on_dyadicU L W b i m hxm, walshStep,
    Finset.sum_eq_single m (fun m' _ hm' ↦ by
      rw [Set.indicator_of_notMem fun hxm' ↦
        Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hm')) hxm' hxm])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Set.indicator_of_mem hxm]

/-- `MemLp` membership in `L^∞([0, 1])` for `ω_i^{(L)} ∘ g_{L-1}(·; b)`. -/
lemma memLp_walshStretched_partial_comp {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    MemLp (fun x ↦ walshStretched L W i (waveletPartial L b x)) ⊤ unitMeasure := by
  have hstep : MemLp (walshStep L W i b) ⊤ unitMeasure :=
    memLp_top_of_bound (measurable_walshStep L W i b).aestronglyMeasurable
      (∑ m : Fin (2 ^ L), |W m i|)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_walshStep_le L W i b x)
  exact hstep.ae_eq (walsh_partial_comp_ae_eq_step L W i b).symm

/-- Almost-everywhere equality between `ω_i^{(L)} ∘ g(·; b)` and `ω_i^{(L)} ∘ g_{L-1}(·; b)`. -/
theorem walsh_comp_ae_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (fun x ↦ walshStretched L W i (waveletSeries b x)) =ᵐ[unitMeasure]
      (fun x ↦ walshStretched L W i (waveletPartial L b x)) := by
  filter_upwards [ae_exists_dyadicU_mem_dyadicV L b] with x ⟨m, hxm, hxg⟩
  rw [walshStretched_on_dyadicV W i (permDyadic L b m) hxg,
    walshStretched_waveletPartial_on_dyadicU L W b i m hxm]

/-- `MemLp` membership in `L^∞([0, 1])` for `ω_i^{(L)} ∘ g(·; b)`. -/
lemma memLp_walshStretched_comp {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    MemLp (fun x ↦ walshStretched L W i (waveletSeries b x)) ⊤ unitMeasure :=
  (memLp_walshStretched_partial_comp W i b).ae_eq (walsh_comp_ae_eq L W i b).symm

/-- Realization of `ω_i^{(L)} ∘ g(·; b)` in `L^∞([0, 1])`. -/
noncomputable def walshCompLp (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) : Lp ℝ ⊤ unitMeasure :=
  (memLp_walshStretched_comp W i b).toLp (fun x ↦ walshStretched L W i (waveletSeries b x))

lemma walshCompLp_ae_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (walshCompLp L W i b : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ walshStretched L W i (waveletSeries b x) := by
  rw [walshCompLp]
  exact MemLp.coeFn_toLp _

/-- Realization of `ω_i^{(L)} ∘ g_{L-1}(·; b)` in `L^∞([0, 1])`. -/
noncomputable def walshPartialCompLp (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) : Lp ℝ ⊤ unitMeasure :=
  (memLp_walshStretched_partial_comp W i b).toLp
    (fun x ↦ walshStretched L W i (waveletPartial L b x))

lemma walshPartialCompLp_ae_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (walshPartialCompLp L W i b : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ walshStretched L W i (waveletPartial L b x) := by
  rw [walshPartialCompLp]
  exact MemLp.coeFn_toLp _

/-- Equality of `ω_i^{(L)} ∘ g(·; b)` and `ω_i^{(L)} ∘ g_{L-1}(·; b)` in `L^∞([0, 1])`. -/
theorem walshCompLp_eq_walshPartialCompLp (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    walshCompLp L W i b = walshPartialCompLp L W i b := by
  apply Lp.ext
  filter_upwards [walshCompLp_ae_eq L W i b, walshPartialCompLp_ae_eq L W i b,
    walsh_comp_ae_eq L W i b] with x hx1 hx2 hxeq
  rw [hx1, hx2, hxeq]

/-- The `L^∞([0, 1])` norm of `ω_i^{(L)} ∘ g - ω_i^{(L)} ∘ g_{L-1}` vanishes. -/
theorem norm_walsh_comp_sub_eq_zero (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    ‖walshCompLp L W i b - walshPartialCompLp L W i b‖ = 0 := by
  rw [walshCompLp_eq_walshPartialCompLp, sub_self, norm_zero]

/-! ### 4. Multiplicative Sawtooth–Walsh Identity in `L^∞([0, 1])` -/

private lemma sawtoothFactor_on_dyadicV {L p : ℕ} {y : ℝ} (hy : y ∈ dyadicV L p) :
    sawtoothFactor L y =
      (2 : ℝ) ^ L * Real.sqrt 3 * (y - (-1 + (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℤ)))) := by
  rw [mem_dyadicV, mem_dyadicU] at hy
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpow : (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hpow] at hy
  have hlo : (p : ℝ) ≤ (2 : ℝ) ^ L * (y + 1) / 2 := by
    calc (p : ℝ) = (p : ℝ) * ((2 : ℝ) ^ L)⁻¹ * (2 : ℝ) ^ L := by field_simp
      _ ≤ (y + 1) / 2 * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_right hy.1 hpos.le
      _ = (2 : ℝ) ^ L * (y + 1) / 2 := by ring
  have hhi : (2 : ℝ) ^ L * (y + 1) / 2 < (p : ℝ) + 1 := by
    calc (2 : ℝ) ^ L * (y + 1) / 2 = (y + 1) / 2 * (2 : ℝ) ^ L := by ring
      _ < ((p : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ * (2 : ℝ) ^ L :=
          mul_lt_mul_of_pos_right hy.2 hpos
      _ = (p : ℝ) + 1 := by field_simp
  have hfl : ⌊(2 : ℝ) ^ L * (y + 1) / 2⌋ = (p : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [sawtoothFactor_def, psiZero_def, hfl]
  push_cast
  rw [hpow]
  field_simp
  ring

/-- Almost-everywhere multiplicative representation of `f_i ∘ g(·; b)`. -/
theorem sawtoothWalsh_comp_ae_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (fun x ↦ sawtoothWalsh L W i (waveletSeries b x)) =ᵐ[unitMeasure]
      (fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
        walshStretched L W i (waveletPartial L b x)) := by
  filter_upwards [ae_exists_dyadicU_mem_dyadicV L b] with x ⟨m, hxm, hxg⟩
  rw [sawtoothWalsh_def, sawtoothFactor_on_dyadicV hxg, ← waveletPartial_on_dyadicU L b m hxm,
    walshStretched_on_dyadicV W i (permDyadic L b m) hxg,
    ← walshStretched_waveletPartial_on_dyadicU L W b i m hxm]

/-- `MemLp` membership in `L^∞([0, 1])` for the multiplicative representation of `f_i ∘ g`. -/
lemma memLp_sawtoothWalsh_mul {L : ℕ} (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    MemLp (fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
      walshStretched L W i (waveletPartial L b x)) ⊤ unitMeasure := by
  let rhs : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 *
    (waveletSeries b x - waveletPartial L b x) * walshStep L W i b x
  have hm : Measurable rhs :=
    (measurable_const.mul ((measurable_waveletSeries b).sub (measurable_waveletPartial L b))).mul
      (measurable_walshStep L W i b)
  have hmem : MemLp rhs ⊤ unitMeasure := by
    refine memLp_top_of_bound hm.aestronglyMeasurable
      (Real.sqrt 3 * ∑ m : Fin (2 ^ L), |W m i|) (ae_of_all _ fun x ↦ ?_)
    dsimp [rhs]
    rw [abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ L * Real.sqrt 3)]
    have hdiff : (2 : ℝ) ^ L * Real.sqrt 3 * |waveletSeries b x - waveletPartial L b x| ≤
        Real.sqrt 3 := by
      have hpow : (2 : ℝ) ^ L * (2 : ℝ) ^ (-(L : ℤ)) = 1 := by
        rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
      calc (2 : ℝ) ^ L * Real.sqrt 3 * |waveletSeries b x - waveletPartial L b x|
          ≤ (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(L : ℤ)) :=
            mul_le_mul_of_nonneg_left (abs_waveletSeries_sub_waveletPartial_le L b x)
              (by positivity)
        _ = Real.sqrt 3 * ((2 : ℝ) ^ L * (2 : ℝ) ^ (-(L : ℤ))) := by ring
        _ = Real.sqrt 3 := by rw [hpow, mul_one]
    exact mul_le_mul hdiff (abs_walshStep_le L W i b x) (abs_nonneg _) (by positivity)
  have hae : rhs =ᵐ[unitMeasure]
      fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
        walshStretched L W i (waveletPartial L b x) := by
    filter_upwards [walsh_partial_comp_ae_eq_step L W i b] with x hx
    dsimp [rhs]
    rw [hx]
  exact hmem.ae_eq hae

/-- `MemLp` membership in `L^∞([0, 1])` for `f_i ∘ g(·; b)` with arbitrary matrix `W`. -/
lemma memLp_sawtoothWalsh_comp_of_matrix {L : ℕ}
    (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) (i : Fin (2 ^ L)) (b : SignSeq) :
    MemLp (fun x ↦ sawtoothWalsh L W i (waveletSeries b x)) ⊤ unitMeasure :=
  (memLp_sawtoothWalsh_mul W i b).ae_eq (sawtoothWalsh_comp_ae_eq L W i b).symm

/-- Realization of `f_i ∘ g(·; b)` in `L^∞([0, 1])`. -/
noncomputable def sawtoothWalshCompLp (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) : Lp ℝ ⊤ unitMeasure :=
  (memLp_sawtoothWalsh_comp_of_matrix W i b).toLp
    (fun x ↦ sawtoothWalsh L W i (waveletSeries b x))

lemma sawtoothWalshCompLp_ae_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (sawtoothWalshCompLp L W i b : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ sawtoothWalsh L W i (waveletSeries b x) := by
  rw [sawtoothWalshCompLp]
  exact MemLp.coeFn_toLp _

/-- Realization of `2^L √3 (g - g_{L-1}) · (ω_i^{(L)} ∘ g_{L-1})` in `L^∞([0, 1])`. -/
noncomputable def sawtoothWalshMulLp (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) : Lp ℝ ⊤ unitMeasure :=
  (memLp_sawtoothWalsh_mul W i b).toLp
    (fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
      walshStretched L W i (waveletPartial L b x))

lemma sawtoothWalshMulLp_ae_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (sawtoothWalshMulLp L W i b : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
        walshStretched L W i (waveletPartial L b x) := by
  rw [sawtoothWalshMulLp]
  exact MemLp.coeFn_toLp _

/-- Equality of `f_i ∘ g` and `2^L √3 (g - g_{L-1}) · (ω_i^{(L)} ∘ g_{L-1})` in `L^∞([0, 1])`. -/
theorem sawtoothWalshCompLp_eq_mul (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    sawtoothWalshCompLp L W i b = sawtoothWalshMulLp L W i b := by
  apply Lp.ext
  filter_upwards [sawtoothWalshCompLp_ae_eq L W i b, sawtoothWalshMulLp_ae_eq L W i b,
    sawtoothWalsh_comp_ae_eq L W i b] with x hx1 hx2 hxeq
  rw [hx1, hx2, hxeq]

/-- The `L^∞([0, 1])` norm of `f_i ∘ g - 2^L √3 (g - g_{L-1}) · (ω_i^{(L)} ∘ g_{L-1})`
vanishes. -/
theorem norm_sawtoothWalsh_comp_sub_eq_zero (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    ‖sawtoothWalshCompLp L W i b - sawtoothWalshMulLp L W i b‖ = 0 := by
  rw [sawtoothWalshCompLp_eq_mul, sub_self, norm_zero]

/-! ### 5. `L^2([0, 1])` Orthonormality of the Composed Sawtooth–Walsh Modes -/

private lemma integrableOn_dyadicU_of_bounded {f : ℝ → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) (L m : ℕ) :
    IntegrableOn f (dyadicU L m) volume := by
  rw [IntegrableOn, ← dyadicMeasure_def]
  exact (memLp_top_of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).integrable le_top

private lemma integral_waveletLevel_dyadicU (K : ℕ) (b : SignSeq) (j : Fin (2 ^ K)) :
    ∫ x in dyadicU K j.val, waveletLevel K b x = 0 := by
  rw [dyadicU_eq_succ_union K j.val]
  have hdisj : Disjoint (dyadicU (K + 1) (2 * j.val)) (dyadicU (K + 1) (2 * j.val + 1)) :=
    dyadicU_disjoint (by omega)
  have hintL : IntegrableOn (waveletLevel K b) (dyadicU (K + 1) (2 * j.val)) volume :=
    integrableOn_dyadicU_of_bounded (measurable_waveletLevel K b) _ (abs_waveletLevel_le K b) _ _
  have hintR : IntegrableOn (waveletLevel K b) (dyadicU (K + 1) (2 * j.val + 1)) volume :=
    integrableOn_dyadicU_of_bounded (measurable_waveletLevel K b) _ (abs_waveletLevel_le K b) _ _
  rw [setIntegral_union hdisj (measurableSet_dyadicU (K + 1) (2 * j.val + 1)) hintL hintR]
  let c : ℝ := signVal (b K j) * (2 : ℝ) ^ (-((K : ℤ) + 1))
  have hL : ∫ x in dyadicU (K + 1) (2 * j.val), waveletLevel K b x =
      ∫ _ in dyadicU (K + 1) (2 * j.val), c := by
    refine setIntegral_congr_fun (measurableSet_dyadicU (K + 1) (2 * j.val)) fun x hx ↦ ?_
    rw [waveletLevel_on_dyadicU b (dyadicU_succ_left K j.val hx), haarChild_on_left hx]
  have hR : ∫ x in dyadicU (K + 1) (2 * j.val + 1), waveletLevel K b x =
      ∫ _ in dyadicU (K + 1) (2 * j.val + 1), -c := by
    refine setIntegral_congr_fun (measurableSet_dyadicU (K + 1) (2 * j.val + 1)) fun x hx ↦ ?_
    rw [waveletLevel_on_dyadicU b (dyadicU_succ_right K j.val hx), haarChild_on_right hx]
    dsimp [c]
    ring
  rw [hL, hR, setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
    volume_dyadicU, volume_dyadicU, smul_eq_mul, smul_eq_mul]
  ring

private lemma waveletLevel_sq_on_Ico (K : ℕ) (b : SignSeq) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (waveletLevel K b x) ^ 2 = (2 : ℝ) ^ (-2 * ((K : ℤ) + 1)) := by
  rw [← iUnion_dyadicU_eq_Ico K, Set.mem_iUnion] at hx
  rcases hx with ⟨j, hxj⟩
  have hsq : ((2 : ℝ) ^ (-((K : ℤ) + 1))) ^ 2 = (2 : ℝ) ^ (-2 * ((K : ℤ) + 1)) := by
    rw [sq, ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  rw [dyadicU_eq_succ_union K j.val] at hxj
  rcases hxj with hL | hR
  · rw [waveletLevel_on_dyadicU b (dyadicU_succ_left K j.val hL), haarChild_on_left hL,
      mul_pow, signVal_sq, one_mul, hsq]
  · rw [waveletLevel_on_dyadicU b (dyadicU_succ_right K j.val hR), haarChild_on_right hR,
      mul_neg, neg_sq, mul_pow, signVal_sq, one_mul, hsq]

private noncomputable def tailPartialSum (L N : ℕ) (b : SignSeq) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range N, waveletLevel (L + r) b x

private lemma tailPartialSum_eq_sub (L N : ℕ) (b : SignSeq) (x : ℝ) :
    tailPartialSum L N b x = waveletPartial (L + N) b x - waveletPartial L b x := by
  induction N with
  | zero =>
    simp [tailPartialSum]
  | succ N ih =>
    rw [tailPartialSum, Finset.sum_range_succ, ← add_assoc, waveletPartial_succ]
    change tailPartialSum L N b x + waveletLevel (L + N) b x = _
    rw [ih]
    ring

private lemma measurable_tailPartialSum (L N : ℕ) (b : SignSeq) :
    Measurable (tailPartialSum L N b) := by
  unfold tailPartialSum
  exact Finset.measurable_sum _ fun r _ ↦ measurable_waveletLevel (L + r) b

private lemma abs_tailPartialSum_le (L N : ℕ) (b : SignSeq) (x : ℝ) :
    |tailPartialSum L N b x| ≤ (2 : ℝ) ^ (-(L : ℤ)) := by
  rw [tailPartialSum]
  have hpow : ∀ r : ℕ, (2 : ℝ) ^ (-(((L + r : ℕ) : ℤ) + 1)) =
      (2 : ℝ) ^ (-((L : ℤ) + 1)) * (1 / 2 : ℝ) ^ r := by
    intro r
    have hr : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [show -(((L + r : ℕ) : ℤ) + 1) = -((L : ℤ) + 1) + -(r : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num), hr]
  have hsum_le : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hgeom : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith
  calc |∑ r ∈ Finset.range N, waveletLevel (L + r) b x|
      ≤ ∑ r ∈ Finset.range N, |waveletLevel (L + r) b x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range N, (2 : ℝ) ^ (-(((L + r : ℕ) : ℤ) + 1)) :=
        Finset.sum_le_sum fun r _ ↦ abs_waveletLevel_le (L + r) b x
    _ = (2 : ℝ) ^ (-((L : ℤ) + 1)) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
        simp_rw [hpow, ← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (-((L : ℤ) + 1)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ (-(L : ℤ)) := two_zpow_neg_succ_eq L

private lemma integral_tailPartialSum_mul_waveletLevel (L N : ℕ) (b : SignSeq)
    (m : Fin (2 ^ L)) :
    ∫ x in dyadicU L m.val, tailPartialSum L N b x * waveletLevel (L + N) b x = 0 := by
  rw [dyadicU_eq_biUnion_Ico L N m.val]
  let idx : Finset ℕ := Finset.Ico (m.val * 2 ^ N) ((m.val + 1) * 2 ^ N)
  have hint : ∀ j ∈ idx, IntegrableOn
      (fun x ↦ tailPartialSum L N b x * waveletLevel (L + N) b x) (dyadicU (L + N) j) volume :=
    fun j _ ↦ integrableOn_dyadicU_of_bounded
      ((measurable_tailPartialSum L N b).mul (measurable_waveletLevel (L + N) b))
      ((2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-(((L + N : ℕ) : ℤ) + 1)))
      (fun x ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (abs_tailPartialSum_le L N b x) (abs_waveletLevel_le (L + N) b x)
          (abs_nonneg _) (by positivity))
      (L + N) j
  rw [integral_biUnion_finset idx (fun j _ ↦ measurableSet_dyadicU (L + N) j)
    (fun _ _ _ _ hne ↦ dyadicU_disjoint hne) hint]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hj_lt : j < 2 ^ (L + N) := by
    have hm1 : m.val + 1 ≤ 2 ^ L := m.isLt
    calc j < (m.val + 1) * 2 ^ N := hj.2
      _ ≤ 2 ^ L * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) hm1
      _ = 2 ^ (L + N) := (pow_add 2 L N).symm
  let x₀ : ℝ := (j : ℝ) * (2 : ℝ) ^ (-((L + N : ℕ) : ℤ))
  have hx₀ : x₀ ∈ dyadicU (L + N) j := by
    rw [mem_dyadicU]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((L + N : ℕ) : ℤ)) := by positivity
    exact ⟨le_rfl, mul_lt_mul_of_pos_right (by linarith) hpos⟩
  have hcongr : ∫ x in dyadicU (L + N) j,
      tailPartialSum L N b x * waveletLevel (L + N) b x =
      ∫ x in dyadicU (L + N) j, tailPartialSum L N b x₀ * waveletLevel (L + N) b x := by
    refine setIntegral_congr_fun (measurableSet_dyadicU (L + N) j) fun x hx ↦ ?_
    rw [tailPartialSum_eq_sub, tailPartialSum_eq_sub,
      waveletPartial_const_on_dyadicU le_rfl b hj_lt hx hx₀,
      waveletPartial_const_on_dyadicU (Nat.le_add_right L N) b hj_lt hx hx₀]
  rw [hcongr, integral_const_mul,
    integral_waveletLevel_dyadicU (L + N) b ⟨j, hj_lt⟩, mul_zero]

private lemma integral_tailPartialSum_sq (L N : ℕ) (b : SignSeq) (m : Fin (2 ^ L)) :
    ∫ x in dyadicU L m.val, (tailPartialSum L N b x) ^ 2 =
      (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) *
        ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r := by
  induction N with
  | zero =>
    simp [tailPartialSum]
  | succ N ih =>
    have hstep : (fun x ↦ (tailPartialSum L (N + 1) b x) ^ 2) =
        fun x ↦ ((tailPartialSum L N b x) ^ 2 +
          2 * (tailPartialSum L N b x * waveletLevel (L + N) b x)) +
          (waveletLevel (L + N) b x) ^ 2 := by
      ext x
      have hsum : tailPartialSum L (N + 1) b x =
          tailPartialSum L N b x + waveletLevel (L + N) b x := by
        simp [tailPartialSum, Finset.sum_range_succ]
      rw [hsum]
      ring
    have hint1 : IntegrableOn (fun x ↦ (tailPartialSum L N b x) ^ 2) (dyadicU L m.val) volume :=
      integrableOn_dyadicU_of_bounded ((measurable_tailPartialSum L N b).pow_const 2)
        (((2 : ℝ) ^ (-(L : ℤ))) ^ 2)
        (fun x ↦ by
          rw [abs_sq]
          exact sq_le_sq' (abs_le.mp (abs_tailPartialSum_le L N b x)).1
            (abs_le.mp (abs_tailPartialSum_le L N b x)).2)
        L m.val
    have hint2 : IntegrableOn (fun x ↦ 2 * (tailPartialSum L N b x * waveletLevel (L + N) b x))
        (dyadicU L m.val) volume :=
      integrableOn_dyadicU_of_bounded
        (measurable_const.mul
          ((measurable_tailPartialSum L N b).mul (measurable_waveletLevel (L + N) b)))
        (2 * ((2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-(((L + N : ℕ) : ℤ) + 1))))
        (fun x ↦ by
          rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (abs_tailPartialSum_le L N b x) (abs_waveletLevel_le (L + N) b x)
              (abs_nonneg _) (by positivity))
            (by norm_num))
        L m.val
    have hint3 : IntegrableOn (fun x ↦ (waveletLevel (L + N) b x) ^ 2)
        (dyadicU L m.val) volume :=
      integrableOn_dyadicU_of_bounded ((measurable_waveletLevel (L + N) b).pow_const 2)
        (((2 : ℝ) ^ (-(((L + N : ℕ) : ℤ) + 1))) ^ 2)
        (fun x ↦ by
          rw [abs_sq]
          exact sq_le_sq' (abs_le.mp (abs_waveletLevel_le (L + N) b x)).1
            (abs_le.mp (abs_waveletLevel_le (L + N) b x)).2)
        L m.val
    have hdiag : ∫ x in dyadicU L m.val, (waveletLevel (L + N) b x) ^ 2 =
        (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) * (1 / 4 : ℝ) ^ N := by
      have hcongr : ∫ x in dyadicU L m.val, (waveletLevel (L + N) b x) ^ 2 =
          ∫ _ in dyadicU L m.val, (2 : ℝ) ^ (-2 * (((L + N : ℕ) : ℤ) + 1)) := by
        refine setIntegral_congr_fun (measurableSet_dyadicU L m.val) fun x hx ↦ ?_
        exact waveletLevel_sq_on_Ico (L + N) b (dyadicU_subset_Ico m.isLt hx)
      rw [hcongr, setIntegral_const, Measure.real_def, volume_dyadicU, smul_eq_mul,
        ENNReal.toReal_ofReal (by positivity)]
      have hpow : (2 : ℝ) ^ (-2 * (((L + N : ℕ) : ℤ) + 1)) =
          (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) * (1 / 4 : ℝ) ^ N := by
        have h4 : (1 / 4 : ℝ) ^ N = (2 : ℝ) ^ (-2 * (N : ℤ)) := by
          rw [show (-2 * (N : ℤ)) = (-2 : ℤ) * (N : ℤ) by rfl, zpow_mul, zpow_natCast]
          norm_num
        rw [h4, ← zpow_add₀ (by norm_num)]
        congr 1
        push_cast
        ring
      rw [hpow]
      ring
    have hsplit1 : (∫ x in dyadicU L m.val,
        ((tailPartialSum L N b x) ^ 2 +
          2 * (tailPartialSum L N b x * waveletLevel (L + N) b x)) +
          (waveletLevel (L + N) b x) ^ 2) =
        (∫ x in dyadicU L m.val,
          ((tailPartialSum L N b x) ^ 2 +
            2 * (tailPartialSum L N b x * waveletLevel (L + N) b x))) +
        (∫ x in dyadicU L m.val, (waveletLevel (L + N) b x) ^ 2) :=
      integral_add (f := fun x ↦ (tailPartialSum L N b x) ^ 2 +
          2 * (tailPartialSum L N b x * waveletLevel (L + N) b x))
        (g := fun x ↦ (waveletLevel (L + N) b x) ^ 2) (hint1.add hint2) hint3
    have hsplit2 : (∫ x in dyadicU L m.val,
        ((tailPartialSum L N b x) ^ 2 +
          2 * (tailPartialSum L N b x * waveletLevel (L + N) b x))) =
        (∫ x in dyadicU L m.val, (tailPartialSum L N b x) ^ 2) +
        (∫ x in dyadicU L m.val, 2 * (tailPartialSum L N b x * waveletLevel (L + N) b x)) :=
      integral_add (f := fun x ↦ (tailPartialSum L N b x) ^ 2)
        (g := fun x ↦ 2 * (tailPartialSum L N b x * waveletLevel (L + N) b x)) hint1 hint2
    rw [hstep, hsplit1, hsplit2, integral_const_mul, integral_tailPartialSum_mul_waveletLevel,
      mul_zero, add_zero, ih, hdiag, Finset.sum_range_succ]
    ring

private lemma integral_waveletSeries_sub_sq_dyadicU (L : ℕ) (b : SignSeq) (m : Fin (2 ^ L)) :
    ∫ x in dyadicU L m.val, (waveletSeries b x - waveletPartial L b x) ^ 2 =
      (3 : ℝ)⁻¹ * (2 : ℝ) ^ (-3 * (L : ℤ)) := by
  have hmeas : ∀ N, AEStronglyMeasurable (fun x ↦ (tailPartialSum L N b x) ^ 2)
      (dyadicMeasure L m.val) :=
    fun N ↦ ((measurable_tailPartialSum L N b).pow_const 2).aestronglyMeasurable
  have hbound_int : Integrable (fun _ : ℝ ↦ ((2 : ℝ) ^ (-(L : ℤ))) ^ 2)
      (dyadicMeasure L m.val) :=
    integrable_const _
  have hbound : ∀ N, ∀ᵐ x ∂dyadicMeasure L m.val,
      ‖(tailPartialSum L N b x) ^ 2‖ ≤ ((2 : ℝ) ^ (-(L : ℤ))) ^ 2 := by
    intro N
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq' (abs_le.mp (abs_tailPartialSum_le L N b x)).1
      (abs_le.mp (abs_tailPartialSum_le L N b x)).2
  have hlim : ∀ᵐ x ∂dyadicMeasure L m.val,
      Tendsto (fun N ↦ (tailPartialSum L N b x) ^ 2) atTop
        (𝓝 ((waveletSeries b x - waveletPartial L b x) ^ 2)) := by
    refine ae_of_all _ fun x ↦ ?_
    have hsum : Summable (fun r ↦ waveletLevel (L + r) b x) :=
      (summable_waveletLevel b x).comp_injective (fun _ _ h ↦ by omega)
    have htend : Tendsto (fun N ↦ tailPartialSum L N b x) atTop
        (𝓝 (waveletSeries b x - waveletPartial L b x)) := by
      rw [waveletSeries_sub_waveletPartial L b x]
      exact hsum.hasSum.tendsto_sum_nat
    exact htend.pow 2
  have htend_lhs := tendsto_integral_of_dominated_convergence
    (fun _ : ℝ ↦ ((2 : ℝ) ^ (-(L : ℤ))) ^ 2) hmeas hbound_int hbound hlim
  have hgeom : HasSum (fun r : ℕ ↦ (1 / 4 : ℝ) ^ r) (4 / 3 : ℝ) := by
    convert hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1) using 1
    norm_num
  have htend_rhs : Tendsto (fun N ↦ (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) *
      ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r) atTop
      (𝓝 ((2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) * (4 / 3 : ℝ))) :=
    tendsto_const_nhds.mul hgeom.tendsto_sum_nat
  have heq_seq : (fun N ↦ ∫ x in dyadicU L m.val, (tailPartialSum L N b x) ^ 2) =
      fun N ↦ (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) *
        ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r := by
    ext N
    exact integral_tailPartialSum_sq L N b m
  rw [dyadicMeasure_def] at htend_lhs
  change Tendsto (fun N ↦ ∫ x in dyadicU L m.val, (tailPartialSum L N b x) ^ 2) atTop
    (𝓝 (∫ x in dyadicU L m.val, (waveletSeries b x - waveletPartial L b x) ^ 2)) at htend_lhs
  rw [heq_seq] at htend_lhs
  have hval := tendsto_nhds_unique htend_lhs htend_rhs
  rw [hval]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
  calc (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) * (4 / 3 : ℝ)
      = (3 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ (-2 * ((L : ℤ) + 1)) *
          (2 : ℝ) ^ (2 : ℤ)) := by rw [← h4]; ring
    _ = (3 : ℝ)⁻¹ * (2 : ℝ) ^ (-(L : ℤ) + -2 * ((L : ℤ) + 1) + 2) := by
        rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    _ = (3 : ℝ)⁻¹ * (2 : ℝ) ^ (-3 * (L : ℤ)) := by congr 2; ring

/-- `L^2([0, 1])` orthogonality of the composed sawtooth–Walsh modes in integral form. -/
theorem integral_sawtoothWalsh_comp_mul {L : ℕ}
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard)
    (b : SignSeq) (i j : Fin (2 ^ L)) :
    ∫ x, sawtoothWalsh L W i (waveletSeries b x) *
      sawtoothWalsh L W j (waveletSeries b x) ∂unitMeasure = if i = j then 1 else 0 := by
  have hcongr1 :
      (fun x ↦ sawtoothWalsh L W i (waveletSeries b x) *
        sawtoothWalsh L W j (waveletSeries b x)) =ᵐ[unitMeasure]
      fun x ↦ 3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (waveletSeries b x - waveletPartial L b x) ^ 2 *
        (walshStretched L W i (waveletPartial L b x) *
          walshStretched L W j (waveletPartial L b x)) := by
    filter_upwards [sawtoothWalsh_comp_ae_eq L W i b,
      sawtoothWalsh_comp_ae_eq L W j b] with x hi hj
    rw [hi, hj]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hpow2 : ((2 : ℝ) ^ L) * ((2 : ℝ) ^ L) = (2 : ℝ) ^ (2 * (L : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) L, ← zpow_add₀ (by norm_num)]
      congr 1
      ring
    calc ((2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
            walshStretched L W i (waveletPartial L b x)) *
          ((2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b x - waveletPartial L b x) *
            walshStretched L W j (waveletPartial L b x))
        = (Real.sqrt 3 * Real.sqrt 3) * ((2 : ℝ) ^ L * (2 : ℝ) ^ L) *
            (waveletSeries b x - waveletPartial L b x) ^ 2 *
            (walshStretched L W i (waveletPartial L b x) *
              walshStretched L W j (waveletPartial L b x)) := by ring
      _ = 3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (waveletSeries b x - waveletPartial L b x) ^ 2 *
            (walshStretched L W i (waveletPartial L b x) *
              walshStretched L W j (waveletPartial L b x)) := by rw [hsq3, hpow2]
  rw [integral_congr_ae hcongr1, unitMeasure_eq_restrict_Ico, ← iUnion_dyadicU_eq_Ico L]
  have hint : ∀ m : Fin (2 ^ L), IntegrableOn
      (fun x ↦ 3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (waveletSeries b x - waveletPartial L b x) ^ 2 *
        (walshStretched L W i (waveletPartial L b x) *
          walshStretched L W j (waveletPartial L b x))) (dyadicU L m.val) volume := by
    intro m
    refine integrableOn_dyadicU_of_bounded ?_ (3 * (2 : ℝ) ^ (2 * (L : ℤ)) *
        ((2 : ℝ) ^ (-(L : ℤ))) ^ 2 * 1) (fun x ↦ ?_) L m.val
    · exact ((measurable_const.mul
        (((measurable_waveletSeries b).sub (measurable_waveletPartial L b)).pow_const 2)).mul
        (((measurable_walshStretched W i).comp (measurable_waveletPartial L b)).mul
          ((measurable_walshStretched W j).comp (measurable_waveletPartial L b))))
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (L : ℤ))), abs_sq]
      have hsq : (waveletSeries b x - waveletPartial L b x) ^ 2 ≤ ((2 : ℝ) ^ (-(L : ℤ))) ^ 2 :=
        sq_le_sq' (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le L b x)).1
          (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le L b x)).2
      have hw : |walshStretched L W i (waveletPartial L b x) *
          walshStretched L W j (waveletPartial L b x)| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (abs_walshStretched_le_one hW i _)
          (abs_walshStretched_le_one hW j _) (abs_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hw (by positivity)
        (by positivity)
  rw [integral_iUnion_fintype (fun m ↦ measurableSet_dyadicU L m.val)
    (fun _ _ hne ↦ dyadicU_disjoint (Fin.val_ne_of_ne hne)) hint]
  have hterm : ∀ m : Fin (2 ^ L),
      ∫ x in dyadicU L m.val,
        3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (waveletSeries b x - waveletPartial L b x) ^ 2 *
          (walshStretched L W i (waveletPartial L b x) *
            walshStretched L W j (waveletPartial L b x)) =
        (2 : ℝ) ^ (-(L : ℤ)) * (W (permDyadic L b m) i * W (permDyadic L b m) j) := by
    intro m
    have hcongr_m : ∫ x in dyadicU L m.val,
        3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (waveletSeries b x - waveletPartial L b x) ^ 2 *
          (walshStretched L W i (waveletPartial L b x) *
            walshStretched L W j (waveletPartial L b x)) =
        ∫ x in dyadicU L m.val,
          (3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (W (permDyadic L b m) i * W (permDyadic L b m) j)) *
            (waveletSeries b x - waveletPartial L b x) ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_dyadicU L m.val) fun x hx ↦ ?_
      rw [walshStretched_waveletPartial_on_dyadicU L W b i m hx,
        walshStretched_waveletPartial_on_dyadicU L W b j m hx]
      ring
    rw [hcongr_m, integral_const_mul, integral_waveletSeries_sub_sq_dyadicU L b m]
    have hpow : (2 : ℝ) ^ (2 * (L : ℤ)) * (2 : ℝ) ^ (-3 * (L : ℤ)) = (2 : ℝ) ^ (-(L : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]
      congr 1
      ring
    calc (3 * (2 : ℝ) ^ (2 * (L : ℤ)) * (W (permDyadic L b m) i * W (permDyadic L b m) j)) *
          ((3 : ℝ)⁻¹ * (2 : ℝ) ^ (-3 * (L : ℤ)))
        = (3 * (3 : ℝ)⁻¹) * ((2 : ℝ) ^ (2 * (L : ℤ)) * (2 : ℝ) ^ (-3 * (L : ℤ))) *
            (W (permDyadic L b m) i * W (permDyadic L b m) j) := by ring
      _ = (2 : ℝ) ^ (-(L : ℤ)) * (W (permDyadic L b m) i * W (permDyadic L b m) j) := by
          rw [mul_inv_cancel₀ (by norm_num), one_mul, hpow]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Equiv.sum_comp (permDyadic L b) (fun p ↦ W p i * W p j)]
  by_cases hij : i = j
  · subst hij
    have hsum : ∑ p : Fin (2 ^ L), W p i * W p i = (2 : ℝ) ^ (L : ℤ) := by
      have h1 : ∀ p : Fin (2 ^ L), W p i * W p i = 1 := fun p ↦ by
        rw [← sq, hadamard_entry_sq hW p i]
      simp [h1]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsum, ← zpow_add₀ (by norm_num),
      neg_add_cancel, zpow_zero]
  · have hdot : ∑ p : Fin (2 ^ L), W p i * W p j = 0 := by
      simpa [dotProduct] using hadamard_dotProduct_col_eq_zero hW hij
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hdot, mul_zero]

/-- Realization of `f_i ∘ g(·; b)` in `L^2([0, 1])`. -/
noncomputable def sawtoothWalshL2 (L : ℕ)
    (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) (hW : W.IsHadamard)
    (i : Fin (2 ^ L)) (b : SignSeq) : Lp ℝ 2 unitMeasure :=
  ((memLp_sawtoothWalsh_comp hW i b).mono_exponent (by simp)).toLp
    (fun x ↦ sawtoothWalsh L W i (waveletSeries b x))

lemma sawtoothWalshL2_ae_eq (L : ℕ)
    (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ) (hW : W.IsHadamard)
    (i : Fin (2 ^ L)) (b : SignSeq) :
    (sawtoothWalshL2 L W hW i b : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ sawtoothWalsh L W i (waveletSeries b x) := by
  rw [sawtoothWalshL2]
  exact MemLp.coeFn_toLp _

/-- `L^2([0, 1])` orthonormality of the composed sawtooth–Walsh modes. -/
theorem inner_sawtoothWalsh_comp_lp2 {L : ℕ}
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard)
    (b : SignSeq) (i j : Fin (2 ^ L)) :
    @inner ℝ (Lp ℝ 2 unitMeasure) _
      (sawtoothWalshL2 L W hW i b) (sawtoothWalshL2 L W hW j b) =
      if i = j then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr :
      (fun x ↦ @inner ℝ ℝ _ (sawtoothWalshL2 L W hW i b x) (sawtoothWalshL2 L W hW j b x))
        =ᵐ[unitMeasure]
      fun x ↦ sawtoothWalsh L W i (waveletSeries b x) *
        sawtoothWalsh L W j (waveletSeries b x) := by
    filter_upwards [sawtoothWalshL2_ae_eq L W hW i b,
      sawtoothWalshL2_ae_eq L W hW j b] with x hi hj
    rw [Real.inner_apply, hi, hj]
  rw [integral_congr_ae hcongr]
  exact integral_sawtoothWalsh_comp_mul hW b i j

end Papers.arxiv_2606_16028
