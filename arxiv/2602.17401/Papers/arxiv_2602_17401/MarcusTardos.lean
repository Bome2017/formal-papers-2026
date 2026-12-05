module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "On a Quadratic Relation
   Between Stanley-Wilf Limits and Füredi-Hajnal Limits", arXiv:2602.17401 (v2),
   https://arxiv.org/abs/2602.17401v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_17401.MatrixPattern

import PaperLib.Combinatorics.PermutationPattern.SkewSum
import Mathlib.Tactic.Ring

/-!
# Monotonicity, Superadditivity, and the Marcus–Tardos Linear Bound

This module establishes the structural monotonicity, block-sum superadditivity, and linear
extremal bound underlying the Füredi–Hajnal and Stanley–Wilf limits in Mohamed Omar's
*On a Quadratic Relation Between Stanley-Wilf limits and Füredi-Hajnal limits*
(`arXiv:2602.17401v2`), formalized under standard Lean axioms.

## Main declarations

- `card_avoidingZeroOneMatrices_mono`, `extremalOnes_mono`: zero-padding monotonicity of
  `#(avoidingZeroOneMatrices P n)` and `extremalOnes P n` for nonempty permutation patterns `P`.
- `card_avoidingZeroOneMatrices_of_size_one`, `extremalOnes_of_size_one`,
  `stanleyWilfCount_of_size_one`: exact evaluations in the trivial `1 × 1` pattern case.
- `pred_mul_le_extremalOnes`, `one_le_stanleyWilfCount`: the `(k - 1) n` lower bound on
  `extremalOnes P n` and nonemptiness of `avoidingPermMatrices P n` for `2 ≤ k`.
- `extremalOnes_add_le`, `card_avoidingZeroOneMatrices_mul_le`,
  `card_avoidingZeroOneMatrices_pow_le`, `stanleyWilfCount_mul_le`: superadditivity of
  `\mathrm{ex}(n, P)` and supermultiplicativity of `|T_n(P)|` and `S_P(n)` for `2 ≤ k` via the
  sum-reducible versus skew-reducible dichotomy (`PatternPerm.IsSumReducible` /
  `PatternPerm.IsSkewReducible`) for permutation patterns.
- `nat_extremalOnes_le_furediHajnalConst_mul`, `exists_linear_bound_extremalOnes`: the
  Marcus–Tardos theorem `\mathrm{ex}(n, P) = O(n)` for permutation matrices `P`, derived via
  `PatternPerm.BoolMatrix.weight_le_furediHajnal_of_avoids_permMatrix`.

## Source correspondence

Corresponds to Section 1 (lines 42–58) of `main__8_.tex`
(`arXiv:2602.17401v2`):
- Section 1 (lines 44–58): `card_avoidingZeroOneMatrices_mono`, `extremalOnes_mono`,
  `card_avoidingZeroOneMatrices_of_size_one`, `extremalOnes_of_size_one`,
  `stanleyWilfCount_of_size_one`, `pred_mul_le_extremalOnes`, `one_le_stanleyWilfCount`,
  `extremalOnes_add_le`, `card_avoidingZeroOneMatrices_mul_le`,
  `card_avoidingZeroOneMatrices_pow_le`, `stanleyWilfCount_mul_le`.
- Section 1 (lines 42 and 54, citing Marcus–Tardos): `nat_extremalOnes_le_furediHajnalConst_mul`,
  `exists_linear_bound_extremalOnes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17401

open Finset

/-! ### Internal Permutation Matrix and Reflection Helpers -/

private theorem permMatrix_nat_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    π.permMatrix ℕ i j = if π i = j then 1 else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]

private theorem permMatrix_nat_apply_eq_one_iff {k : ℕ} (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    π.permMatrix ℕ i j = 1 ↔ π i = j := by
  rw [permMatrix_nat_apply]; split_ifs with h <;> simp [h]

private theorem val_le_orderEmbedding_apply {k n : ℕ} (r : Fin k ↪o Fin n) (i : Fin k) :
    i.val ≤ (r i).val := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < k := Nat.lt_of_succ_lt hm
    have hlt : r ⟨m, hm'⟩ < r ⟨m + 1, hm⟩ :=
      r.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm') hlt)

private def revCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun r c ↦ A r c.rev

private theorem revCols_revCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    revCols (revCols A) = A := by
  ext r c; simp [revCols]

private theorem revCols_injective (n : ℕ) : Function.Injective (@revCols n) :=
  Function.Involutive.injective revCols_revCols

private theorem isZeroOneMatrix_revCols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : IsZeroOneMatrix (revCols A) := by
  rw [isZeroOneMatrix_def] at hA ⊢; exact fun r c ↦ hA r c.rev

private theorem matrixOnes_revCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    matrixOnes (revCols A) = matrixOnes A := by
  rw [matrixOnes_eq_sum_rowOnes, matrixOnes_eq_sum_rowOnes]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.card_filter]
  change (∑ c : Fin n, if A r (Fin.revPerm c) = 1 then 1 else 0) =
    ∑ c : Fin n, if A r c = 1 then 1 else 0
  exact Equiv.sum_comp Fin.revPerm (fun c ↦ if A r c = 1 then 1 else 0)

private theorem revCols_permMatrix {k : ℕ} (π : Equiv.Perm (Fin k)) :
    revCols (π.permMatrix ℕ) = (Fin.revPerm * π).permMatrix ℕ := by
  ext r c
  change π.permMatrix ℕ r c.rev = (Fin.revPerm * π).permMatrix ℕ r c
  rw [permMatrix_nat_apply, permMatrix_nat_apply]
  refine if_congr ?_ rfl rfl
  change π r = c.rev ↔ (π r).rev = c
  constructor <;> intro h <;> simpa using congrArg Fin.rev h

private theorem isPermMatrix_revCols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsPermMatrix A) : IsPermMatrix (revCols A) := by
  rw [isPermMatrix_def] at hA ⊢; rcases hA with ⟨π, rfl⟩
  exact ⟨Fin.revPerm * π, revCols_permMatrix π⟩

private theorem matrixAvoids_revCols {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hA : MatrixAvoids A P) :
    MatrixAvoids (revCols A) (revCols P) := by
  rw [matrixAvoids_def, matrixContains_def] at hA ⊢
  rintro ⟨r, c, hrc⟩
  let c' : Fin k ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun j ↦ (c j.rev).rev)
      (fun _ _ hj ↦ Fin.rev_lt_rev.mpr (c.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hj)))
  refine hA ⟨r, c', fun i j hp ↦ ?_⟩
  have h1 := hrc i j.rev (by simpa [revCols] using hp)
  change A (r i) (c j.rev).rev = 1 at h1
  exact h1

/-! ### Zero-Padding Monotonicity, Size-`1` Patterns, and Basic Bounds -/

private def zeroPad (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun r c ↦
    if hr : r.val < m then if hc : c.val < m then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0

private theorem zeroPad_castLE {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin m) ℕ)
    (i j : Fin m) : zeroPad m n A (Fin.castLE hmn i) (Fin.castLE hmn j) = A i j := by
  simp [zeroPad]

private theorem zeroPad_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (zeroPad m n) := fun A₁ A₂ h ↦
  Matrix.ext fun i j ↦ by
    simpa [zeroPad_castLE] using congrArg (fun M ↦ M (Fin.castLE hmn i) (Fin.castLE hmn j)) h

private theorem isZeroOneMatrix_zeroPad (m n : ℕ)
    {A : Matrix (Fin m) (Fin m) ℕ} (hA : IsZeroOneMatrix A) :
    IsZeroOneMatrix (zeroPad m n A) := by
  rw [isZeroOneMatrix_def] at hA ⊢; intro r c; dsimp [zeroPad]
  split_ifs with hr hc
  · exact hA ⟨r.val, hr⟩ ⟨c.val, hc⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem matrixOnes_zeroPad {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin m) ℕ) :
    matrixOnes (zeroPad m n A) = matrixOnes A := by
  rw [matrixOnes_def, matrixOnes_def]
  let emb : Fin m × Fin m ↪ Fin n × Fin n :=
    ⟨fun p ↦ (Fin.castLE hmn p.1, Fin.castLE hmn p.2), fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castLE_injective hmn h.1) (Fin.castLE_injective hmn h.2)⟩
  have heq : ({q : Fin n × Fin n | zeroPad m n A q.1 q.2 = 1} : Finset (Fin n × Fin n)) =
      ({p : Fin m × Fin m | A p.1 p.2 = 1} : Finset (Fin m × Fin m)).map emb := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb, Prod.exists]
    constructor
    · intro h1; dsimp [zeroPad] at h1; split_ifs at h1 with hr hc
      exact ⟨⟨r.val, hr⟩, ⟨c.val, hc⟩, h1, by ext <;> rfl⟩
    · rintro ⟨i, j, hij, hrc⟩
      rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
      rwa [zeroPad_castLE]
  rw [heq, Finset.card_map]

private theorem matrixAvoids_zeroPad {k m n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P)
    {A : Matrix (Fin m) (Fin m) ℕ} (hA : MatrixAvoids A P) :
    MatrixAvoids (zeroPad m n A) P := by
  rw [isPermMatrix_def] at hP; rcases hP with ⟨π, rfl⟩
  rw [matrixAvoids_def, matrixContains_def] at hA ⊢
  rintro ⟨r, c, hrc⟩
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hrlast : (r last).val < m := by
    have h1 := hrc last (π last) ((permMatrix_nat_apply_eq_one_iff π last (π last)).mpr rfl)
    dsimp [zeroPad] at h1; split_ifs at h1 with hr; exact hr
  have hclast : (c last).val < m := by
    have hp : π.permMatrix ℕ (π.symm last) last = 1 :=
      (permMatrix_nat_apply_eq_one_iff π (π.symm last) last).mpr (Equiv.apply_symm_apply π last)
    have h1 := hrc (π.symm last) last hp
    dsimp [zeroPad] at h1; split_ifs at h1 with hr hc; exact hc
  have hr_lt : ∀ i : Fin k, (r i).val < m := fun i ↦
    lt_of_le_of_lt (r.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))) hrlast
  have hc_lt : ∀ j : Fin k, (c j).val < m := fun j ↦
    lt_of_le_of_lt (c.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))) hclast
  let r' : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono (fun i ↦ ⟨(r i).val, hr_lt i⟩)
    (fun _ _ hi ↦ Fin.mk_lt_mk.mpr (r.lt_iff_lt.mpr hi))
  let c' : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono (fun j ↦ ⟨(c j).val, hc_lt j⟩)
    (fun _ _ hj ↦ Fin.mk_lt_mk.mpr (c.lt_iff_lt.mpr hj))
  refine hA ⟨r', c', fun i j hp ↦ ?_⟩
  change A ⟨(r i).val, hr_lt i⟩ ⟨(c j).val, hc_lt j⟩ = 1
  simpa [zeroPad, hr_lt i, hc_lt j] using hrc i j hp

/-- Zero-padding embeds `avoidingZeroOneMatrices P m` injectively into
`avoidingZeroOneMatrices P n` whenever `1 ≤ k`, `P` is a `k × k` permutation matrix, and
`m ≤ n`. -/
theorem card_avoidingZeroOneMatrices_mono {k m n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (hmn : m ≤ n) :
    #(avoidingZeroOneMatrices P m) ≤ #(avoidingZeroOneMatrices P n) := by
  let emb : Matrix (Fin m) (Fin m) ℕ ↪ Matrix (Fin n) (Fin n) ℕ :=
    ⟨zeroPad m n, zeroPad_injective hmn⟩
  have hsub : (avoidingZeroOneMatrices P m).map emb ⊆ avoidingZeroOneMatrices P n := by
    intro B hB; rcases Finset.mem_map.mp hB with ⟨A, hA, rfl⟩
    rw [mem_avoidingZeroOneMatrices] at hA ⊢
    exact ⟨isZeroOneMatrix_zeroPad m n hA.1, matrixAvoids_zeroPad hk hP hA.2⟩
  simpa using Finset.card_le_card hsub

/-- The Füredi–Hajnal extremal function `extremalOnes P n` is monotone in `n` for every nonempty
permutation matrix `P` (`1 ≤ k`). -/
theorem extremalOnes_mono {k m n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (hmn : m ≤ n) :
    extremalOnes P m ≤ extremalOnes P n := by
  obtain ⟨A, hA, hones⟩ := exists_mem_avoidingZeroOneMatrices_matrixOnes_eq hk hP m
  rw [mem_avoidingZeroOneMatrices] at hA
  have hpad : zeroPad m n A ∈ avoidingZeroOneMatrices P n :=
    mem_avoidingZeroOneMatrices.mpr
      ⟨isZeroOneMatrix_zeroPad m n hA.1, matrixAvoids_zeroPad hk hP hA.2⟩
  calc extremalOnes P m
    _ = matrixOnes A := hones.symm
    _ = matrixOnes (zeroPad m n A) := (matrixOnes_zeroPad hmn A).symm
    _ ≤ extremalOnes P n := matrixOnes_le_extremalOnes hpad

private theorem avoidingZeroOneMatrices_eq_singleton_zero_of_size_one
    {P : Matrix (Fin 1) (Fin 1) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    avoidingZeroOneMatrices P n = {0} := by
  ext A; simp only [Finset.mem_singleton]
  constructor
  · intro hA; rw [mem_avoidingZeroOneMatrices] at hA; ext r₀ c₀
    rcases (isZeroOneMatrix_def A).mp hA.1 r₀ c₀ with h0 | h1
    · exact h0
    · exfalso; rw [matrixAvoids_def, matrixContains_def] at hA
      let r : Fin 1 ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun _ ↦ r₀) (fun _ _ hij ↦ absurd hij (by omega))
      let c : Fin 1 ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun _ ↦ c₀) (fun _ _ hij ↦ absurd hij (by omega))
      exact hA.2 ⟨r, c, fun _ _ _ ↦ h1⟩
  · rintro rfl; exact zero_mem_avoidingZeroOneMatrices (le_refl 1) hP n

/-- For a `1 × 1` permutation matrix `P`, the zero matrix is the unique `n × n` `0`–`1` matrix
avoiding `P`, so `#(avoidingZeroOneMatrices P n) = 1`. -/
theorem card_avoidingZeroOneMatrices_of_size_one {P : Matrix (Fin 1) (Fin 1) ℕ}
    (hP : IsPermMatrix P) (n : ℕ) : #(avoidingZeroOneMatrices P n) = 1 := by
  rw [avoidingZeroOneMatrices_eq_singleton_zero_of_size_one hP n, Finset.card_singleton]

/-- For a `1 × 1` permutation matrix `P`, `extremalOnes P n = 0` for all `n`. -/
theorem extremalOnes_of_size_one {P : Matrix (Fin 1) (Fin 1) ℕ}
    (hP : IsPermMatrix P) (n : ℕ) : extremalOnes P n = 0 := by
  rw [extremalOnes_def, avoidingZeroOneMatrices_eq_singleton_zero_of_size_one hP n,
    Finset.sup_singleton, matrixOnes_zero]

/-- For a `1 × 1` permutation matrix `P` and `1 ≤ n`, no `n × n` permutation matrix avoids `P`,
so `stanleyWilfCount P n = 0`. -/
theorem stanleyWilfCount_of_size_one {P : Matrix (Fin 1) (Fin 1) ℕ}
    (hP : IsPermMatrix P) {n : ℕ} (hn : 1 ≤ n) : stanleyWilfCount P n = 0 := by
  have hemp : avoidingPermMatrices P n = ∅ := by
    ext A; simp only [Finset.notMem_empty, iff_false]; intro hA
    have h0 := avoidingPermMatrices_subset_avoidingZeroOneMatrices P n hA
    rw [avoidingZeroOneMatrices_eq_singleton_zero_of_size_one hP n, Finset.mem_singleton] at h0
    have hones := (mem_avoidingPermMatrices.mp hA).1.matrixOnes_eq
    rw [h0, matrixOnes_zero] at hones; omega
  rw [stanleyWilfCount_def, hemp, Finset.card_empty]

private def topRowsMatrix (k n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun r _ ↦ if r.val < k - 1 then 1 else 0

/-- Every `k × k` permutation matrix `P` (`1 ≤ k`) satisfies `(k - 1) * n ≤ extremalOnes P n`
whenever `k - 1 ≤ n`, witnessed by filling the first `k - 1` rows with `1`s. -/
theorem pred_mul_le_extremalOnes {k n : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (hn : k - 1 ≤ n) :
    (k - 1) * n ≤ extremalOnes P n := by
  have h01 : IsZeroOneMatrix (topRowsMatrix k n) := by
    rw [isZeroOneMatrix_def]; intro r c; dsimp [topRowsMatrix]; split_ifs <;> simp
  have hav : MatrixAvoids (topRowsMatrix k n) P := by
    rw [isPermMatrix_def] at hP; rcases hP with ⟨π, rfl⟩
    rw [matrixAvoids_def, matrixContains_def]; rintro ⟨r, c, hrc⟩
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    have h1 := hrc last (π last) ((permMatrix_nat_apply_eq_one_iff π last (π last)).mpr rfl)
    dsimp [topRowsMatrix] at h1; split_ifs at h1 with hlt
    have hle : k - 1 ≤ (r last).val := val_le_orderEmbedding_apply r last
    omega
  have hones : matrixOnes (topRowsMatrix k n) = (k - 1) * n := by
    rw [← h01.sum_eq_matrixOnes]
    have hrow : ∀ r : Fin n, (∑ c : Fin n, topRowsMatrix k n r c) =
        if r.val < k - 1 then n else 0 := fun r ↦ by dsimp [topRowsMatrix]; split_ifs <;> simp
    simp_rw [hrow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have heq : ({r : Fin n | r.val < k - 1} : Finset (Fin n)) =
        Finset.univ.map (Fin.castLEEmb hn) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [← hones]
  exact matrixOnes_le_extremalOnes (mem_avoidingZeroOneMatrices.mpr ⟨h01, hav⟩)

/-- For every `k × k` permutation matrix `P` of size `2 ≤ k` and every `n : ℕ`, at least one
`n × n` permutation matrix avoids `P`, so `1 ≤ stanleyWilfCount P n`. -/
theorem one_le_stanleyWilfCount {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    1 ≤ stanleyWilfCount P n := by
  let idM : Matrix (Fin n) (Fin n) ℕ := (1 : Equiv.Perm (Fin n)).permMatrix ℕ
  let revM : Matrix (Fin n) (Fin n) ℕ := (Fin.revPerm : Equiv.Perm (Fin n)).permMatrix ℕ
  have hor : MatrixAvoids idM P ∨ MatrixAvoids revM P := by
    by_contra hboth; push Not at hboth
    rw [not_matrixAvoids_iff, not_matrixAvoids_iff] at hboth
    rw [isPermMatrix_def] at hP; rcases hP with ⟨π, rfl⟩
    rw [matrixContains_def, matrixContains_def] at hboth
    rcases hboth with ⟨⟨r₁, c₁, h₁⟩, ⟨r₂, c₂, h₂⟩⟩
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    have eq₁ : ∀ i : Fin k, r₁ i = c₁ (π i) := fun i ↦
      (permMatrix_nat_apply_eq_one_iff 1 (r₁ i) (c₁ (π i))).mp
        (h₁ i (π i) ((permMatrix_nat_apply_eq_one_iff π i (π i)).mpr rfl))
    have eq₂ : ∀ i : Fin k, (r₂ i).rev = c₂ (π i) := fun i ↦
      (permMatrix_nat_apply_eq_one_iff Fin.revPerm (r₂ i) (c₂ (π i))).mp
        (h₂ i (π i) ((permMatrix_nat_apply_eq_one_iff π i (π i)).mpr rfl))
    have hlt_inc : π i₀ < π i₁ := by
      have hr : r₁ i₀ < r₁ i₁ := r₁.lt_iff_lt.mpr hi₀₁
      rw [eq₁ i₀, eq₁ i₁] at hr; exact c₁.lt_iff_lt.mp hr
    have hlt_dec : π i₁ < π i₀ := by
      have hr : (r₂ i₁).rev < (r₂ i₀).rev := Fin.rev_lt_rev.mpr (r₂.lt_iff_lt.mpr hi₀₁)
      rw [eq₂ i₁, eq₂ i₀] at hr; exact c₂.lt_iff_lt.mp hr
    exact lt_asymm hlt_inc hlt_dec
  rw [stanleyWilfCount_def]
  rcases hor with hid | hrev
  · exact Finset.card_pos.mpr ⟨idM, mem_avoidingPermMatrices.mpr ⟨isPermMatrix_permMatrix 1, hid⟩⟩
  · exact Finset.card_pos.mpr
      ⟨revM, mem_avoidingPermMatrices.mpr ⟨isPermMatrix_permMatrix Fin.revPerm, hrev⟩⟩

/-! ### Sum/Skew Reducibility Dichotomy and Block-Sum Superadditivity -/

private def diagJoin {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) ℕ :=
  Matrix.of fun r c ↦
    if hr : r.val < m then
      if hc : c.val < m then A₁ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < m then 0 else A₂ ⟨r.val - m, by omega⟩ ⟨c.val - m, by omega⟩

private theorem diagJoin_castAdd_castAdd {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) (i j : Fin m) :
    diagJoin A₁ A₂ (Fin.castAdd n i) (Fin.castAdd n j) = A₁ i j := by simp [diagJoin]

private theorem diagJoin_castAdd_natAdd {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    diagJoin A₁ A₂ (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by simp [diagJoin]

private theorem diagJoin_natAdd_castAdd {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) (j : Fin m) :
    diagJoin A₁ A₂ (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by simp [diagJoin]

private theorem diagJoin_natAdd_natAdd {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    diagJoin A₁ A₂ (Fin.natAdd m i) (Fin.natAdd m j) = A₂ i j := by simp [diagJoin]

private theorem diagJoin_injective (m n : ℕ) :
    Function.Injective (fun p : Matrix (Fin m) (Fin m) ℕ × Matrix (Fin n) (Fin n) ℕ ↦
      diagJoin p.1 p.2) := by
  rintro ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ h; ext i j
  · simpa [diagJoin_castAdd_castAdd] using
      congrArg (fun M ↦ M (Fin.castAdd n i) (Fin.castAdd n j)) h
  · simpa [diagJoin_natAdd_natAdd] using
      congrArg (fun M ↦ M (Fin.natAdd m i) (Fin.natAdd m j)) h

private theorem isZeroOneMatrix_diagJoin {m n : ℕ} {A₁ : Matrix (Fin m) (Fin m) ℕ}
    {A₂ : Matrix (Fin n) (Fin n) ℕ} (h₁ : IsZeroOneMatrix A₁) (h₂ : IsZeroOneMatrix A₂) :
    IsZeroOneMatrix (diagJoin A₁ A₂) := by
  rw [isZeroOneMatrix_def] at h₁ h₂ ⊢; intro r c; dsimp [diagJoin]
  split_ifs with hr hc hc'
  · exact h₁ _ _
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact h₂ _ _

private theorem matrixOnes_diagJoin {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) :
    matrixOnes (diagJoin A₁ A₂) = matrixOnes A₁ + matrixOnes A₂ := by
  simp only [matrixOnes_eq_sum_rowOnes, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add, diagJoin_castAdd_castAdd, diagJoin_castAdd_natAdd,
    diagJoin_natAdd_castAdd, diagJoin_natAdd_natAdd]
  simp

private def diagJoinPerm {m n : ℕ} (σ₁ : Equiv.Perm (Fin m)) (σ₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) where
  toFun r :=
    if hr : r.val < m then ⟨(σ₁ ⟨r.val, hr⟩).val, by omega⟩
    else ⟨m + (σ₂ ⟨r.val - m, by omega⟩).val, by omega⟩
  invFun c :=
    if hc : c.val < m then ⟨(σ₁.symm ⟨c.val, hc⟩).val, by omega⟩
    else ⟨m + (σ₂.symm ⟨c.val - m, by omega⟩).val, by omega⟩
  left_inv r := by
    ext; by_cases hr : r.val < m
    · simp [hr, (σ₁ ⟨r.val, hr⟩).isLt]
    · have h1 : ¬ m + (σ₂ ⟨r.val - m, by omega⟩).val < m := by omega
      simp only [hr, dite_false, h1, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      omega
  right_inv c := by
    ext; by_cases hc : c.val < m
    · simp [hc, (σ₁.symm ⟨c.val, hc⟩).isLt]
    · have h1 : ¬ m + (σ₂.symm ⟨c.val - m, by omega⟩).val < m := by omega
      simp only [hc, dite_false, h1, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
      omega

private theorem isPermMatrix_diagJoin {m n : ℕ} {A₁ : Matrix (Fin m) (Fin m) ℕ}
    {A₂ : Matrix (Fin n) (Fin n) ℕ} (h₁ : IsPermMatrix A₁) (h₂ : IsPermMatrix A₂) :
    IsPermMatrix (diagJoin A₁ A₂) := by
  rw [isPermMatrix_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨σ₁, rfl⟩; rcases h₂ with ⟨σ₂, rfl⟩
  refine ⟨diagJoinPerm σ₁ σ₂, Matrix.ext fun r c ↦ ?_⟩
  by_cases hr : r.val < m <;> by_cases hc : c.val < m
  · simp only [diagJoin, Matrix.of_apply, hr, hc, dite_true]
    rw [permMatrix_nat_apply, permMatrix_nat_apply]
    exact if_congr (by simp [diagJoinPerm, hr, Fin.ext_iff]) rfl rfl
  · simp only [diagJoin, Matrix.of_apply, hr, hc, dite_true, dite_false]; rw [permMatrix_nat_apply]
    have hne : diagJoinPerm σ₁ σ₂ r ≠ c := fun heq ↦ by
      have hv := congrArg Fin.val heq
      simp only [diagJoinPerm, Equiv.coe_fn_mk, hr, dite_true] at hv
      exact hc (hv ▸ (σ₁ ⟨r.val, hr⟩).isLt)
    simp [hne]
  · simp only [diagJoin, Matrix.of_apply, hr, hc, dite_true, dite_false]; rw [permMatrix_nat_apply]
    have hne : diagJoinPerm σ₁ σ₂ r ≠ c := fun heq ↦ by
      have hv := congrArg Fin.val heq
      simp only [diagJoinPerm, Equiv.coe_fn_mk, hr, dite_false] at hv; omega
    simp [hne]
  · simp only [diagJoin, Matrix.of_apply, hr, hc, dite_false]
    rw [permMatrix_nat_apply, permMatrix_nat_apply]
    refine if_congr ?_ rfl rfl
    simp only [diagJoinPerm, Equiv.coe_fn_mk, hr, dite_false, Fin.ext_iff]; omega

private theorem matrixAvoids_diagJoin {k m n : ℕ} (hk : 0 < k) {π : Equiv.Perm (Fin k)}
    (hnsum : ¬ (PatternPerm.ofPerm hk π).IsSumReducible)
    {A₁ : Matrix (Fin m) (Fin m) ℕ} {A₂ : Matrix (Fin n) (Fin n) ℕ}
    (hA₁ : MatrixAvoids A₁ (π.permMatrix ℕ)) (hA₂ : MatrixAvoids A₂ (π.permMatrix ℕ)) :
    MatrixAvoids (diagJoin A₁ A₂) (π.permMatrix ℕ) := by
  classical
  rw [matrixAvoids_def, matrixContains_def] at hA₁ hA₂ ⊢; rintro ⟨r, c, hrc⟩
  have hiff : ∀ i : Fin k, (r i).val < m ↔ (c (π i)).val < m := fun i ↦ by
    have h1 := hrc i (π i) ((permMatrix_nat_apply_eq_one_iff π i (π i)).mpr rfl)
    dsimp [diagJoin] at h1; split_ifs at h1 with hr hc hc'
    · exact ⟨fun _ ↦ hc, fun _ ↦ hr⟩
    · exact ⟨fun h ↦ absurd h hr, fun h ↦ absurd h hc'⟩
  by_cases hall_lt : ∀ i : Fin k, (r i).val < m
  · have hc_lt : ∀ j : Fin k, (c j).val < m := fun j ↦ by
      simpa using (hiff (π.symm j)).mp (hall_lt (π.symm j))
    let r' : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono (fun i ↦ ⟨(r i).val, hall_lt i⟩)
      (fun _ _ h ↦ Fin.mk_lt_mk.mpr (r.lt_iff_lt.mpr h))
    let c' : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono (fun j ↦ ⟨(c j).val, hc_lt j⟩)
      (fun _ _ h ↦ Fin.mk_lt_mk.mpr (c.lt_iff_lt.mpr h))
    refine hA₁ ⟨r', c', fun i j hp ↦ ?_⟩
    change A₁ ⟨(r i).val, hall_lt i⟩ ⟨(c j).val, hc_lt j⟩ = 1
    simpa [diagJoin, hall_lt i, hc_lt j] using hrc i j hp
  · push Not at hall_lt
    by_cases hall_ge : ∀ i : Fin k, m ≤ (r i).val
    · have hc_ge : ∀ j : Fin k, m ≤ (c j).val := fun j ↦ by
        have hnot := mt (hiff (π.symm j)).mpr (not_lt.mpr (hall_ge (π.symm j)))
        have hnot' : ¬ (c j).val < m := by simpa using hnot
        omega
      let r' : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(r i).val - m, by have := (r i).isLt; have := hall_ge i; omega⟩)
        (fun i₁ i₂ h ↦ by
          have := r.lt_iff_lt.mpr h; have := hall_ge i₁; exact Fin.mk_lt_mk.mpr (by omega))
      let c' : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun j ↦ ⟨(c j).val - m, by have := (c j).isLt; have := hc_ge j; omega⟩)
        (fun j₁ j₂ h ↦ by
          have := c.lt_iff_lt.mpr h; have := hc_ge j₁; exact Fin.mk_lt_mk.mpr (by omega))
      refine hA₂ ⟨r', c', fun i j hp ↦ ?_⟩
      change A₂ ⟨(r i).val - m, _⟩ ⟨(c j).val - m, _⟩ = 1
      simpa [diagJoin, not_lt.mpr (hall_ge i), not_lt.mpr (hc_ge j)] using hrc i j hp
    · push Not at hall_ge
      rcases hall_lt with ⟨i_ge, hi_ge⟩; rcases hall_ge with ⟨i_lt, hi_lt⟩
      have hex : ∃ x : ℕ, ∃ hx : x < k, m ≤ (r ⟨x, hx⟩).val := ⟨i_ge.val, i_ge.isLt, hi_ge⟩
      have hex_s : ∃ s : ℕ, ∃ hsk : s < k,
          m ≤ (r ⟨s, hsk⟩).val ∧ ∀ i : Fin k, i.val < s → (r i).val < m :=
        ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi ↦ by
          by_contra hge; exact Nat.find_min hex hi ⟨i.isLt, not_lt.mp hge⟩⟩
      obtain ⟨s, hsk, hrs_ge, hr_below⟩ := hex_s
      have hs0 : 0 < s := by
        by_contra hs
        have hmono : (r ⟨s, hsk⟩).val ≤ (r i_lt).val := r.monotone (Fin.mk_le_mk.mpr (by omega))
        omega
      refine hnsum (Iff.mpr (PatternPerm.isSumReducible_iff _) ⟨s, hs0, hsk, fun i j hi hj ↦ ?_⟩)
      have hci_lt : (c (π i)).val < m := (hiff i).mp (hr_below i hi)
      have hrj_ge : m ≤ (r j).val := hrs_ge.trans (r.monotone (Fin.mk_le_mk.mpr hj))
      have hcj_ge : m ≤ (c (π j)).val := by
        by_contra hcj_lt
        exact absurd ((hiff j).mpr (lt_of_not_ge hcj_lt)) (not_lt.mpr hrj_ge)
      exact c.lt_iff_lt.mp (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hci_lt hcj_ge))

private def antiDiagJoin {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) ℕ :=
  revCols (diagJoin (revCols A₁) (revCols A₂))

private theorem antiDiagJoin_injective (m n : ℕ) :
    Function.Injective (fun p : Matrix (Fin m) (Fin m) ℕ × Matrix (Fin n) (Fin n) ℕ ↦
      antiDiagJoin p.1 p.2) := by
  rintro ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ h
  have h12 : diagJoin (revCols A₁) (revCols A₂) = diagJoin (revCols B₁) (revCols B₂) :=
    revCols_injective (m + n) h
  rcases Prod.mk.inj (@diagJoin_injective m n (revCols A₁, revCols A₂) (revCols B₁, revCols B₂) h12)
    with ⟨h1, h2⟩
  exact Prod.ext (revCols_injective m h1) (revCols_injective n h2)

private theorem isZeroOneMatrix_antiDiagJoin {m n : ℕ} {A₁ : Matrix (Fin m) (Fin m) ℕ}
    {A₂ : Matrix (Fin n) (Fin n) ℕ} (h₁ : IsZeroOneMatrix A₁) (h₂ : IsZeroOneMatrix A₂) :
    IsZeroOneMatrix (antiDiagJoin A₁ A₂) :=
  isZeroOneMatrix_revCols (isZeroOneMatrix_diagJoin (isZeroOneMatrix_revCols h₁)
    (isZeroOneMatrix_revCols h₂))

private theorem isPermMatrix_antiDiagJoin {m n : ℕ} {A₁ : Matrix (Fin m) (Fin m) ℕ}
    {A₂ : Matrix (Fin n) (Fin n) ℕ} (h₁ : IsPermMatrix A₁) (h₂ : IsPermMatrix A₂) :
    IsPermMatrix (antiDiagJoin A₁ A₂) :=
  isPermMatrix_revCols (isPermMatrix_diagJoin (isPermMatrix_revCols h₁) (isPermMatrix_revCols h₂))

private theorem matrixOnes_antiDiagJoin {m n : ℕ} (A₁ : Matrix (Fin m) (Fin m) ℕ)
    (A₂ : Matrix (Fin n) (Fin n) ℕ) :
    matrixOnes (antiDiagJoin A₁ A₂) = matrixOnes A₁ + matrixOnes A₂ := by
  dsimp [antiDiagJoin]
  rw [matrixOnes_revCols, matrixOnes_diagJoin, matrixOnes_revCols, matrixOnes_revCols]

private theorem matrixAvoids_antiDiagJoin {k m n : ℕ} (hk : 0 < k) {π : Equiv.Perm (Fin k)}
    (hnskew : ¬ (PatternPerm.ofPerm hk π).IsSkewReducible)
    {A₁ : Matrix (Fin m) (Fin m) ℕ} {A₂ : Matrix (Fin n) (Fin n) ℕ}
    (hA₁ : MatrixAvoids A₁ (π.permMatrix ℕ)) (hA₂ : MatrixAvoids A₂ (π.permMatrix ℕ)) :
    MatrixAvoids (antiDiagJoin A₁ A₂) (π.permMatrix ℕ) := by
  have hnsum : ¬ (PatternPerm.ofPerm hk (Fin.revPerm * π)).IsSumReducible := by
    have hcomp : PatternPerm.ofPerm hk (Fin.revPerm * π) = (PatternPerm.ofPerm hk π).complement :=
      PatternPerm.eq_of_size_eq rfl fun _ ↦ rfl
    rwa [hcomp, PatternPerm.isSumReducible_complement_iff]
  have h₁ : MatrixAvoids (revCols A₁) ((Fin.revPerm * π).permMatrix ℕ) :=
    revCols_permMatrix π ▸ matrixAvoids_revCols hA₁
  have h₂ : MatrixAvoids (revCols A₂) ((Fin.revPerm * π).permMatrix ℕ) :=
    revCols_permMatrix π ▸ matrixAvoids_revCols hA₂
  have hjoin := matrixAvoids_diagJoin hk hnsum h₁ h₂
  rw [← revCols_permMatrix] at hjoin
  have hrev := matrixAvoids_revCols hjoin
  rwa [revCols_revCols] at hrev

private theorem exists_blockJoin {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (m n : ℕ) :
    ∃ J : Matrix (Fin m) (Fin m) ℕ × Matrix (Fin n) (Fin n) ℕ →
        Matrix (Fin (m + n)) (Fin (m + n)) ℕ,
      Function.Injective J ∧
      (∀ p, IsZeroOneMatrix p.1 → IsZeroOneMatrix p.2 → IsZeroOneMatrix (J p)) ∧
      (∀ p, IsPermMatrix p.1 → IsPermMatrix p.2 → IsPermMatrix (J p)) ∧
      (∀ p, matrixOnes (J p) = matrixOnes p.1 + matrixOnes p.2) ∧
      (∀ p, MatrixAvoids p.1 P → MatrixAvoids p.2 P → MatrixAvoids (J p) P) := by
  rw [isPermMatrix_def] at hP; rcases hP with ⟨π, rfl⟩
  have hk0 : 0 < k := by omega
  by_cases hsum : (PatternPerm.ofPerm hk0 π).IsSumReducible
  · have hnskew : ¬ (PatternPerm.ofPerm hk0 π).IsSkewReducible := fun hskew ↦
      PatternPerm.not_isSumReducible_and_isSkewReducible (PatternPerm.ofPerm hk0 π) ⟨hsum, hskew⟩
    exact ⟨fun p ↦ antiDiagJoin p.1 p.2, antiDiagJoin_injective m n,
      fun _ ↦ isZeroOneMatrix_antiDiagJoin, fun _ ↦ isPermMatrix_antiDiagJoin,
      fun p ↦ matrixOnes_antiDiagJoin p.1 p.2, fun _ ↦ matrixAvoids_antiDiagJoin hk0 hnskew⟩
  · exact ⟨fun p ↦ diagJoin p.1 p.2, diagJoin_injective m n,
      fun _ ↦ isZeroOneMatrix_diagJoin, fun _ ↦ isPermMatrix_diagJoin,
      fun p ↦ matrixOnes_diagJoin p.1 p.2, fun _ ↦ matrixAvoids_diagJoin hk0 hsum⟩

/-- Superadditivity of the Füredi–Hajnal extremal function `extremalOnes P` for every `k × k`
permutation matrix `P` of size `2 ≤ k`:
`extremalOnes P m + extremalOnes P n ≤ extremalOnes P (m + n)`. -/
theorem extremalOnes_add_le {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (m n : ℕ) :
    extremalOnes P m + extremalOnes P n ≤ extremalOnes P (m + n) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨A₁, hA₁, h1⟩ := exists_mem_avoidingZeroOneMatrices_matrixOnes_eq hk1 hP m
  obtain ⟨A₂, hA₂, h2⟩ := exists_mem_avoidingZeroOneMatrices_matrixOnes_eq hk1 hP n
  obtain ⟨J, -, h01, -, hones, hav⟩ := exists_blockJoin hk hP m n
  rw [mem_avoidingZeroOneMatrices] at hA₁ hA₂
  have hmem : J (A₁, A₂) ∈ avoidingZeroOneMatrices P (m + n) :=
    mem_avoidingZeroOneMatrices.mpr ⟨h01 (A₁, A₂) hA₁.1 hA₂.1, hav (A₁, A₂) hA₁.2 hA₂.2⟩
  calc extremalOnes P m + extremalOnes P n
    _ = matrixOnes A₁ + matrixOnes A₂ := by rw [h1, h2]
    _ = matrixOnes (J (A₁, A₂)) := (hones (A₁, A₂)).symm
    _ ≤ extremalOnes P (m + n) := matrixOnes_le_extremalOnes hmem

/-- Supermultiplicativity of `#(avoidingZeroOneMatrices P ·)` for every `k × k` permutation matrix
`P` of size `2 ≤ k`:
`#(avoidingZeroOneMatrices P m) * #(avoidingZeroOneMatrices P n) ≤
#(avoidingZeroOneMatrices P (m + n))`. -/
theorem card_avoidingZeroOneMatrices_mul_le {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (m n : ℕ) :
    #(avoidingZeroOneMatrices P m) * #(avoidingZeroOneMatrices P n) ≤
      #(avoidingZeroOneMatrices P (m + n)) := by
  obtain ⟨J, hinj, h01, -, -, hav⟩ := exists_blockJoin hk hP m n
  let emb : Matrix (Fin m) (Fin m) ℕ × Matrix (Fin n) (Fin n) ℕ ↪
      Matrix (Fin (m + n)) (Fin (m + n)) ℕ := ⟨J, hinj⟩
  have hsub : (avoidingZeroOneMatrices P m ×ˢ avoidingZeroOneMatrices P n).map emb ⊆
      avoidingZeroOneMatrices P (m + n) := by
    intro B hB; rcases Finset.mem_map.mp hB with ⟨⟨A₁, A₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hA₁, hA₂⟩
    rw [mem_avoidingZeroOneMatrices] at hA₁ hA₂ ⊢
    exact ⟨h01 (A₁, A₂) hA₁.1 hA₂.1, hav (A₁, A₂) hA₁.2 hA₂.2⟩
  simpa [Finset.card_product] using Finset.card_le_card hsub

/-- Iterated supermultiplicativity of `#(avoidingZeroOneMatrices P ·)` for every `k × k`
permutation matrix `P` of size `2 ≤ k`:
`(#(avoidingZeroOneMatrices P n)) ^ r ≤ #(avoidingZeroOneMatrices P (r * n))`. -/
theorem card_avoidingZeroOneMatrices_pow_le {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n r : ℕ) :
    (#(avoidingZeroOneMatrices P n)) ^ r ≤ #(avoidingZeroOneMatrices P (r * n)) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact Finset.card_pos.mpr (avoidingZeroOneMatrices_nonempty (by omega) hP 0)
  | succ r ih =>
    calc (#(avoidingZeroOneMatrices P n)) ^ (r + 1)
      _ = (#(avoidingZeroOneMatrices P n)) ^ r * #(avoidingZeroOneMatrices P n) := pow_succ _ _
      _ ≤ #(avoidingZeroOneMatrices P (r * n)) * #(avoidingZeroOneMatrices P n) :=
        Nat.mul_le_mul_right _ ih
      _ ≤ #(avoidingZeroOneMatrices P (r * n + n)) :=
        card_avoidingZeroOneMatrices_mul_le hk hP (r * n) n
      _ = #(avoidingZeroOneMatrices P ((r + 1) * n)) := by rw [Nat.succ_mul]

/-- Supermultiplicativity of the Stanley–Wilf count `stanleyWilfCount P` for every `k × k`
permutation matrix `P` of size `2 ≤ k`:
`stanleyWilfCount P m * stanleyWilfCount P n ≤ stanleyWilfCount P (m + n)`. -/
theorem stanleyWilfCount_mul_le {k : ℕ} (hk : 2 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (m n : ℕ) :
    stanleyWilfCount P m * stanleyWilfCount P n ≤ stanleyWilfCount P (m + n) := by
  obtain ⟨J, hinj, -, hperm, -, hav⟩ := exists_blockJoin hk hP m n
  let emb : Matrix (Fin m) (Fin m) ℕ × Matrix (Fin n) (Fin n) ℕ ↪
      Matrix (Fin (m + n)) (Fin (m + n)) ℕ := ⟨J, hinj⟩
  have hsub : (avoidingPermMatrices P m ×ˢ avoidingPermMatrices P n).map emb ⊆
      avoidingPermMatrices P (m + n) := by
    intro B hB; rcases Finset.mem_map.mp hB with ⟨⟨A₁, A₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hA₁, hA₂⟩
    rw [mem_avoidingPermMatrices] at hA₁ hA₂ ⊢
    exact ⟨hperm (A₁, A₂) hA₁.1 hA₂.1, hav (A₁, A₂) hA₁.2 hA₂.2⟩
  rw [stanleyWilfCount_def, stanleyWilfCount_def, stanleyWilfCount_def]
  simpa [Finset.card_product] using Finset.card_le_card hsub

/-! ### The Marcus–Tardos Linear Bound -/

/-- Füredi–Hajnal linear upper bound in `ℕ`: every `k × k` permutation matrix `P` satisfies
`extremalOnes P n ≤ 2 * PatternPerm.BoolMatrix.furediHajnalConst k * n` for all `n : ℕ`. -/
theorem nat_extremalOnes_le_furediHajnalConst_mul {k : ℕ}
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) (n : ℕ) :
    extremalOnes P n ≤ 2 * PatternPerm.BoolMatrix.furediHajnalConst k * n := by
  rw [isPermMatrix_def] at hP
  rcases hP with ⟨σ, rfl⟩
  rw [extremalOnes_def]
  refine Finset.sup_le fun A hA ↦ ?_
  have hav : (toBoolMatrix A).AvoidsPattern (PatternPerm.BoolMatrix.permMatrix σ) := by
    have h1 := (matrixAvoids_iff_boolMatrix_avoidsPattern
      (isPermMatrix_permMatrix σ).isZeroOneMatrix).mp (mem_avoidingZeroOneMatrices.mp hA).2
    rwa [toBoolMatrix_permMatrix σ] at h1
  have hw := PatternPerm.BoolMatrix.weight_le_furediHajnal_of_avoids_permMatrix σ (toBoolMatrix A)
    hav
  rw [weight_toBoolMatrix_eq_matrixOnes] at hw
  calc matrixOnes A
    _ ≤ PatternPerm.BoolMatrix.furediHajnalConst k * (n + n) := hw
    _ = 2 * PatternPerm.BoolMatrix.furediHajnalConst k * n := by ring

/-- The Marcus–Tardos theorem: for every nonempty `k × k` permutation matrix `P` (`1 ≤ k`),
there exists a nonnegative constant `C : ℝ` such that `extremalOnes P n ≤ C * n` for all
`n : ℕ`. -/
theorem exists_linear_bound_extremalOnes {k : ℕ} (hk : 1 ≤ k)
    {P : Matrix (Fin k) (Fin k) ℕ} (hP : IsPermMatrix P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (extremalOnes P n : ℝ) ≤ C * (n : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | _
  · exact ⟨0, le_refl 0, fun n ↦ by simp [extremalOnes_of_size_one hP n]⟩
  · exact ⟨((2 * PatternPerm.BoolMatrix.furediHajnalConst k : ℕ) : ℝ), Nat.cast_nonneg _,
      fun n ↦ by exact_mod_cast nat_extremalOnes_le_furediHajnalConst_mul hP n⟩

end Papers.arxiv_2602_17401
