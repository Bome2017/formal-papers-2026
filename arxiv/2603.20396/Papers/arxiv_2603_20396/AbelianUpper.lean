module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20396.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Quasi-Exponential Upper Bound for Polylogarithmic Abelian Macros

This module formalizes Theorem 2 (`\label{thm:abelian-upper}`, `arxiv_version.tex:429-492`) of
*Compression is all you need: Modeling Mathematics* (`arXiv:2603.20396v1`):

- **Stars-and-bars cardinality of `B_G(r)`**: `(abelianBall n r).ncard = Nat.choose (r + n) n`
  and the factorial lower bound `r ^ n / n! ≤ (abelianBall n r).ncard`.
- **Word-count bound**: every element of `abelianBall n r ∩ abelianAugBall n M s` is represented
  by a word of length `≤ s` over `abelianGenSet n ∪ (M ∩ abelianBall n r)`.
- **Quasi-exponential expansion upper bound (`abelian_polylog_upper_bound`)**: if `1 ≤ n` and
  `|(M ∩ B_G(r))| ≤ c (log(e + r))^q` for all `r : ℕ`, then there exists `K > 0` such that
  `f_{G'}(s) ≤ exp(K s log s)` for all `s ≥ 2`.

## Main declarations

- `Papers.arxiv_2603_20396.abelianBall_ncard`
- `Papers.arxiv_2603_20396.pow_div_factorial_le_abelianBall_ncard`
- `Papers.arxiv_2603_20396.abelianBall_ncard_le_sum_pow`
- `Papers.arxiv_2603_20396.abelianBall_ncard_le_word_bound`
- `Papers.arxiv_2603_20396.abelian_polylog_upper_bound`

## Source correspondence

- Theorem 2 (`\label{thm:abelian-upper}`, `arxiv_version.tex:429-492`):
  `abelianBall_ncard`, `pow_div_factorial_le_abelianBall_ncard`,
  `abelianBall_ncard_le_sum_pow`, `abelianBall_ncard_le_word_bound`, and
  `abelian_polylog_upper_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20396

/-! ### 1. Stars-and-Bars Cardinality of `abelianBall n r` -/

section BallCardinality

private def barPosNat {n : ℕ} (w : Fin n →₀ ℕ) (i : Fin n) : ℕ :=
  i.val + ∑ j ∈ Finset.univ.filter (· ≤ i), w j

private theorem barPosNat_strictMono {n : ℕ} (w : Fin n →₀ ℕ) :
    StrictMono (barPosNat w) := by
  intro a b hab
  have hsub : Finset.univ.filter (· ≤ a) ⊆ Finset.univ.filter (· ≤ b) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_trans hj hab.le
  have hsum :
      ∑ j ∈ Finset.univ.filter (· ≤ a), w j ≤ ∑ j ∈ Finset.univ.filter (· ≤ b), w j :=
    Finset.sum_le_sum_of_subset hsub
  have hval : a.val < b.val := hab
  dsimp [barPosNat]
  omega

private theorem barPosNat_lt_add {n r : ℕ} {w : Fin n →₀ ℕ} (hw : w ∈ abelianBall n r)
    (i : Fin n) : barPosNat w i < r + n := by
  rw [mem_abelianBall_iff, abelianLength_def] at hw
  have hsum : ∑ j ∈ Finset.univ.filter (· ≤ i), w j ≤ ∑ j : Fin n, w j :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hi : i.val < n := i.isLt
  dsimp [barPosNat]
  omega

private def barPos {n r : ℕ} (w : Fin n →₀ ℕ) (hw : w ∈ abelianBall n r) (i : Fin n) :
    Fin (r + n) :=
  ⟨barPosNat w i, barPosNat_lt_add hw i⟩

private theorem barPos_strictMono {n r : ℕ} {w : Fin n →₀ ℕ} (hw : w ∈ abelianBall n r) :
    StrictMono (barPos w hw) :=
  fun _ _ hab ↦ barPosNat_strictMono w hab

private def barsFinset {n r : ℕ} (w : Fin n →₀ ℕ) (hw : w ∈ abelianBall n r) :
    Finset (Fin (r + n)) :=
  Finset.univ.image (barPos w hw)

private theorem barsFinset_mem_powersetCard {n r : ℕ} {w : Fin n →₀ ℕ}
    (hw : w ∈ abelianBall n r) :
    barsFinset w hw ∈ (Finset.univ : Finset (Fin (r + n))).powersetCard n := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [barsFinset, Finset.card_image_of_injective _ (barPos_strictMono hw).injective,
    Finset.card_univ, Fintype.card_fin]

private noncomputable def vecOfOrderEmb {n r : ℕ} (f : Fin n ↪o Fin (r + n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n ↦
    if h : i.val = 0 then
      (f i).val
    else
      (f i).val - (f ⟨i.val - 1, by omega⟩).val - 1

private theorem vecOfOrderEmb_apply {n r : ℕ} (f : Fin n ↪o Fin (r + n)) (i : Fin n) :
    vecOfOrderEmb f i =
      if h : i.val = 0 then (f i).val else (f i).val - (f ⟨i.val - 1, by omega⟩).val - 1 := by
  change (Finsupp.equivFunOnFinite (vecOfOrderEmb f)) i = _
  simp [vecOfOrderEmb]

private theorem barPosNat_vecOfOrderEmb {n r : ℕ} (f : Fin n ↪o Fin (r + n)) (i : Fin n) :
    barPosNat (vecOfOrderEmb f) i = (f i).val := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have hfilt :
        Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨0, hk⟩) = ({⟨0, hk⟩} : Finset (Fin n)) := by
      ext j
      simp [Fin.le_iff_val_le_val, Fin.ext_iff]
    dsimp [barPosNat]
    rw [hfilt, Finset.sum_singleton, vecOfOrderEmb_apply]
    simp
  | succ m ih =>
    have hm : m < n := by omega
    have hsplit :
        Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨m + 1, hk⟩) =
          insert ⟨m + 1, hk⟩ (Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨m, hm⟩)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnotmem :
        (⟨m + 1, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨m, hm⟩) := by
      simp [Fin.le_iff_val_le_val]
    have hlt : (f ⟨m, hm⟩).val < (f ⟨m + 1, hk⟩).val :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hprev := ih hm
    dsimp [barPosNat] at hprev ⊢
    rw [hsplit, Finset.sum_insert hnotmem, vecOfOrderEmb_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    omega

private theorem vecOfOrderEmb_mem_abelianBall {n r : ℕ} (f : Fin n ↪o Fin (r + n)) :
    vecOfOrderEmb f ∈ abelianBall n r := by
  rw [mem_abelianBall_iff, abelianLength_def]
  cases n with
  | zero => simp
  | succ m =>
    have hall :
        (Finset.univ : Finset (Fin (m + 1))) =
          Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≤ ⟨m, Nat.lt_succ_self m⟩) := by
      ext j
      simp [Fin.le_iff_val_le_val, Nat.lt_succ_iff.mp j.isLt]
    have hpos := barPosNat_vecOfOrderEmb f ⟨m, Nat.lt_succ_self m⟩
    have hlt : (f ⟨m, Nat.lt_succ_self m⟩).val < r + (m + 1) :=
      (f ⟨m, Nat.lt_succ_self m⟩).isLt
    dsimp [barPosNat] at hpos
    rw [hall]
    omega

/-- Stars-and-bars cardinality of the `G`-ball `B_G(r)` in `A_n`:
`|(abelianBall n r)| = Nat.choose (r + n) n`. -/
theorem abelianBall_ncard (n r : ℕ) :
    (abelianBall n r).ncard = Nat.choose (r + n) n := by
  let target : Set (Finset (Fin (r + n))) :=
    ↑((Finset.univ : Finset (Fin (r + n))).powersetCard n)
  have hcongr : (abelianBall n r).ncard = target.ncard := by
    refine Set.ncard_congr (fun w hw ↦ barsFinset w hw)
      (fun w hw ↦ Finset.mem_coe.mpr (barsFinset_mem_powersetCard hw)) ?_ ?_
    · intro w₁ w₂ hw₁ hw₂ heq
      have hS : (barsFinset w₁ hw₁).card = n :=
        (Finset.mem_powersetCard.mp (barsFinset_mem_powersetCard hw₁)).2
      have hf₁ : barPos w₁ hw₁ = (barsFinset w₁ hw₁).orderEmbOfFin hS :=
        Finset.orderEmbOfFin_unique hS (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (barPos_strictMono hw₁)
      have hf₂ : barPos w₂ hw₂ = (barsFinset w₁ hw₁).orderEmbOfFin hS :=
        Finset.orderEmbOfFin_unique hS
          (fun i ↦ heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (barPos_strictMono hw₂)
      have hbar : ∀ i : Fin n, barPosNat w₁ i = barPosNat w₂ i := by
        intro i
        have hi := congrFun (hf₁.trans hf₂.symm) i
        exact congrArg Fin.val hi
      ext i
      obtain ⟨k, hk⟩ := i
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hsum_eq :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < ⟨k, hk⟩), w₁ j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < ⟨k, hk⟩), w₂ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
          exact ih j.val hj j.isLt
        have hsplit (w : Fin n →₀ ℕ) :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨k, hk⟩), w j =
              w ⟨k, hk⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < ⟨k, hk⟩), w j := by
          have hs :
              Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨k, hk⟩) =
                insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n ↦ j < ⟨k, hk⟩)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_iff_val_le_val, Fin.lt_def, Fin.ext_iff]
            omega
          have hnm :
              (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j < ⟨k, hk⟩) := by
            simp [Fin.lt_def]
          rw [hs, Finset.sum_insert hnm]
        have hbk := hbar ⟨k, hk⟩
        dsimp [barPosNat] at hbk
        rw [hsplit w₁, hsplit w₂, hsum_eq] at hbk
        omega
    · intro S hS
      have hScard : S.card = n := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)).2
      let f := S.orderEmbOfFin hScard
      refine ⟨vecOfOrderEmb f, vecOfOrderEmb_mem_abelianBall f, ?_⟩
      ext x
      simp only [barsFinset, barPos, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hfi : barPos (vecOfOrderEmb f) (vecOfOrderEmb_mem_abelianBall f) i = f i :=
          Fin.ext (barPosNat_vecOfOrderEmb f i)
        have hmem := Finset.orderEmbOfFin_mem S hScard i
        rwa [← hfi] at hmem
      · intro hx
        have hmem_range : x ∈ Set.range f := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hx
        obtain ⟨i, hi⟩ := hmem_range
        exact ⟨i, (Fin.ext (barPosNat_vecOfOrderEmb f i)).trans hi⟩
  rw [hcongr, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem pow_le_descFactorial_add (n r : ℕ) :
    r ^ n ≤ (r + n).descFactorial n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.add_succ, Nat.succ_descFactorial_succ]
    exact Nat.mul_le_mul (Nat.le_add_right r (k + 1)) ih

/-- Polynomial lower bound `r ^ n / n! ≤ |(abelianBall n r)|` on the volume of `B_G(r)`. -/
theorem pow_div_factorial_le_abelianBall_ncard (n r : ℕ) :
    ((r : ℝ) ^ n) / (n.factorial : ℝ) ≤ ((abelianBall n r).ncard : ℝ) := by
  rw [abelianBall_ncard]
  have hnat : r ^ n ≤ Nat.choose (r + n) n * n.factorial := by
    calc r ^ n ≤ (r + n).descFactorial n := pow_le_descFactorial_add n r
      _ = n.factorial * Nat.choose (r + n) n := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ = Nat.choose (r + n) n * n.factorial := Nat.mul_comm _ _
  have hreal : ((r : ℝ) ^ n) ≤ (Nat.choose (r + n) n : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (div_le_iff₀ hfac).mpr hreal

end BallCardinality

/-! ### 2. Word-Count Bound Over Relevant Generators `G ∪ (M ∩ B_G(r))` -/

section WordCount

private theorem abelianBall_finite (n r : ℕ) : (abelianBall n r).Finite := by
  refine Set.Finite.subset (s := Set.range (fun f : Fin n → Fin (r + 1) ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (f i : ℕ))) (Set.finite_range _) ?_
  intro w hw
  rw [mem_abelianBall_iff] at hw
  refine ⟨fun i ↦ ⟨w i, Nat.lt_succ_of_le ((coord_le_abelianLength w i).trans hw)⟩, ?_⟩
  ext i
  simp

private theorem relevant_alphabet_finite (n r : ℕ) (M : Set (Fin n →₀ ℕ)) :
    (abelianGenSet n ∪ (M ∩ abelianBall n r)).Finite :=
  (Set.finite_range (@abelianGen n)).union ((abelianBall_finite n r).inter_of_right M)

private theorem relevant_alphabet_ncard_le (n r : ℕ) (M : Set (Fin n →₀ ℕ)) :
    (abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard ≤ n + (M ∩ abelianBall n r).ncard := by
  have hgen_fin : (abelianGenSet n).Finite := Set.finite_range _
  have hM_fin : (M ∩ abelianBall n r).Finite := (abelianBall_finite n r).inter_of_right M
  have hgen_card : (abelianGenSet n).ncard = n := by
    rw [abelianGenSet_def, Set.ncard_range_of_injective (abelianGen_injective n), Nat.card_fin]
  calc (abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard
      ≤ (abelianGenSet n).ncard + (M ∩ abelianBall n r).ncard :=
        Set.ncard_union_le _ _
    _ = n + (M ∩ abelianBall n r).ncard := by rw [hgen_card]

private theorem word_rep_mem_relevant_alphabet {n r s : ℕ} {M : Set (Fin n →₀ ℕ)}
    {w : Fin n →₀ ℕ} (hw : w ∈ abelianBall n r) (haug : w ∈ abelianAugBall n M s) :
    ∃ l : List (Fin n →₀ ℕ),
      (∀ y ∈ l, y ∈ abelianGenSet n ∪ (M ∩ abelianBall n r)) ∧
      l.sum = w ∧ l.length ≤ s := by
  rw [mem_abelianBall_iff] at hw
  rw [mem_abelianAugBall_iff] at haug
  obtain ⟨l, hl, hsum, hlen⟩ := haug
  refine ⟨l, fun y hy ↦ ?_, hsum, hlen⟩
  rcases hl y hy with hgen | hM
  · exact Or.inl hgen
  · refine Or.inr ⟨hM, ?_⟩
    rw [mem_abelianBall_iff]
    have hle_sum : abelianLength y ≤ (l.map abelianLength).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hy)
    rw [← abelianLength_list_sum, hsum] at hle_sum
    exact hle_sum.trans hw

/-- Word-count bound: if `B_G(r) ⊆ B_{G'}(s)`, then `|B_G(r)|` is bounded by the total
number of words of length `≤ s` over `G ∪ (M ∩ B_G(r))`. -/
theorem abelianBall_ncard_le_sum_pow {n r s : ℕ} {M : Set (Fin n →₀ ℕ)}
    (hsub : abelianBall n r ⊆ abelianAugBall n M s) :
    (abelianBall n r).ncard ≤
      ∑ k ∈ Finset.range (s + 1), (abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard ^ k := by
  let A : Set (Fin n →₀ ℕ) := abelianGenSet n ∪ (M ∩ abelianBall n r)
  have hAfin : A.Finite := relevant_alphabet_finite n r M
  let α := hAfin.toFinset
  let decode : (Σ k : Fin (s + 1), (Fin k → α)) → (Fin n →₀ ℕ) :=
    fun ⟨k, f⟩ ↦ (List.ofFn fun i : Fin k ↦ (f i : Fin n →₀ ℕ)).sum
  have hcover : abelianBall n r ⊆ Set.range decode := by
    intro w hw
    obtain ⟨l, hl, hsum, hlen⟩ := word_rep_mem_relevant_alphabet hw (hsub hw)
    let k : Fin (s + 1) := ⟨l.length, Nat.lt_succ_of_le hlen⟩
    let f : Fin k → α := fun i ↦
      ⟨l[i.val], hAfin.mem_toFinset.mpr (hl l[i.val] (List.getElem_mem i.isLt))⟩
    refine ⟨⟨k, f⟩, ?_⟩
    dsimp [decode]
    have hlist : (List.ofFn fun i : Fin k ↦ (f i : Fin n →₀ ℕ)) = l := by
      apply List.ext_getElem (by simp [k])
      intro i hi₁ hi₂
      simp [f]
    rw [hlist, hsum]
  calc (abelianBall n r).ncard
      ≤ (Set.range decode).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ = (decode '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Σ k : Fin (s + 1), (Fin k → α))).ncard := Set.ncard_image_le
    _ = ∑ k : Fin (s + 1), α.card ^ (k : ℕ) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp
    _ = ∑ k ∈ Finset.range (s + 1), A.ncard ^ k := by
        rw [Fin.sum_univ_eq_sum_range, Set.ncard_eq_toFinset_card A hAfin]

/-- Simplified word-count bound `(abelianBall n r).ncard ≤ (s + 1) * |G ∪ (M ∩ B_G(r))| ^ s`
when `1 ≤ n`. -/
theorem abelianBall_ncard_le_word_bound {n r s : ℕ} (hn : 1 ≤ n) {M : Set (Fin n →₀ ℕ)}
    (hsub : abelianBall n r ⊆ abelianAugBall n M s) :
    (abelianBall n r).ncard ≤
      (s + 1) * (abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard ^ s := by
  let A : Set (Fin n →₀ ℕ) := abelianGenSet n ∪ (M ∩ abelianBall n r)
  have hApos : 1 ≤ A.ncard := by
    have hgen_card : (abelianGenSet n).ncard = n := by
      rw [abelianGenSet_def, Set.ncard_range_of_injective (abelianGen_injective n), Nat.card_fin]
    have hle : (abelianGenSet n).ncard ≤ A.ncard :=
      Set.ncard_le_ncard Set.subset_union_left (relevant_alphabet_finite n r M)
    omega
  calc (abelianBall n r).ncard
      ≤ ∑ k ∈ Finset.range (s + 1), A.ncard ^ k := abelianBall_ncard_le_sum_pow hsub
    _ ≤ ∑ _k ∈ Finset.range (s + 1), A.ncard ^ s := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact Nat.pow_le_pow_right hApos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = (s + 1) * A.ncard ^ s := by simp

private theorem polylog_word_count_bound {n r s : ℕ} (hn : 1 ≤ n) {M : Set (Fin n →₀ ℕ)}
    {c q : ℝ} (hq : 0 < q)
    (hM : ((M ∩ abelianBall n r).ncard : ℝ) ≤ c * (Real.log (Real.exp 1 + r)) ^ q)
    (hsub : abelianBall n r ⊆ abelianAugBall n M s) :
    ((r : ℝ) ^ n) / (n.factorial : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) * ((n + c) * (Real.log (Real.exp 1 + r)) ^ q) ^ s := by
  have he_le : Real.exp 1 ≤ Real.exp 1 + (r : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg r)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (Real.exp 1 + (r : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + (r : ℝ)) := Real.log_le_log he_pos he_le
  have hrpow_ge_one : (1 : ℝ) ≤ (Real.log (Real.exp 1 + (r : ℝ))) ^ q :=
    Real.one_le_rpow hlog_ge_one hq.le
  have hA_card :
      ((abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard : ℝ) ≤
        (n + c) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q := by
    have hnat : ((abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard : ℝ) ≤
        (n : ℝ) + ((M ∩ abelianBall n r).ncard : ℝ) := by
      exact_mod_cast relevant_alphabet_ncard_le n r M
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc ((abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard : ℝ)
        ≤ (n : ℝ) + ((M ∩ abelianBall n r).ncard : ℝ) := hnat
      _ ≤ (n : ℝ) + c * (Real.log (Real.exp 1 + (r : ℝ))) ^ q := by linarith
      _ ≤ (n : ℝ) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q +
            c * (Real.log (Real.exp 1 + (r : ℝ))) ^ q := by
          nlinarith
      _ = (n + c) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q := by ring
  have hword_real :
      ((abelianBall n r).ncard : ℝ) ≤
        ((s + 1 : ℕ) : ℝ) * ((abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard : ℝ) ^ s := by
    exact_mod_cast abelianBall_ncard_le_word_bound hn hsub
  have hnonneg : (0 : ℝ) ≤ ((abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard : ℝ) :=
    Nat.cast_nonneg _
  have hs_nonneg : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((r : ℝ) ^ n) / (n.factorial : ℝ)
      ≤ ((abelianBall n r).ncard : ℝ) := pow_div_factorial_le_abelianBall_ncard n r
    _ ≤ ((s + 1 : ℕ) : ℝ) * ((abelianGenSet n ∪ (M ∩ abelianBall n r)).ncard : ℝ) ^ s :=
        hword_real
    _ ≤ ((s + 1 : ℕ) : ℝ) * ((n + c) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q) ^ s := by
        gcongr

end WordCount

/-! ### 3. Quasi-Exponential Upper Bound (`thm:abelian-upper`) -/

section PolylogUpper

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : (1 : ℝ) < Real.log (2 ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by norm_num [he])
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem polylog_step_contradiction {n r s : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    {M : Set (Fin n →₀ ℕ)} {c q K : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hK1 : 1 ≤ K) (hK2 : 4 * q ≤ K)
    (hK3 : 2 * (n.factorial : ℝ) + 1 + 2 * Real.log ((n : ℝ) + c) +
      2 * q * Real.log (8 * q + 1) + 2 * q < (1 / 2 : ℝ) * K)
    (hM : ((M ∩ abelianBall n r).ncard : ℝ) ≤ c * (Real.log (Real.exp 1 + r)) ^ q)
    (hr : Real.exp (K * (s : ℝ) * Real.log s) < (r : ℝ)) :
    ¬ abelianBall n r ⊆ abelianAugBall n M s := by
  intro hsub
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_gt : (1 / 2 : ℝ) < Real.log (s : ℝ) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hs_real)
  have hlogs_pos : (0 : ℝ) < Real.log (s : ℝ) := by linarith
  have hslogs_gt_one : (1 : ℝ) < (s : ℝ) * Real.log (s : ℝ) := by nlinarith
  set u₀ : ℝ := K * (s : ℝ) * Real.log (s : ℝ)
  have hu₀_ge_one : (1 : ℝ) ≤ u₀ := by
    dsimp [u₀]
    nlinarith
  have hu₀_ge_2qs : 2 * q * (s : ℝ) ≤ u₀ := by
    dsimp [u₀]
    nlinarith
  have hr_gt_e : Real.exp 1 < (r : ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hu₀_ge_one) hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans (Real.exp_pos 1) hr_gt_e
  set u : ℝ := Real.log (r : ℝ)
  have hu_gt : u₀ < u := by
    rw [← Real.log_exp u₀]
    exact Real.log_lt_log (Real.exp_pos u₀) hr
  have hu_gt_one : (1 : ℝ) < u := lt_of_le_of_lt hu₀_ge_one hu_gt
  have hlog_er_le : Real.log (Real.exp 1 + (r : ℝ)) ≤ 2 * u := by
    have h1 : Real.exp 1 + (r : ℝ) ≤ 2 * (r : ℝ) := by linarith
    calc Real.log (Real.exp 1 + (r : ℝ))
        ≤ Real.log (2 * (r : ℝ)) := Real.log_le_log (by linarith [Real.exp_pos 1]) h1
      _ = Real.log 2 + u := Real.log_mul (by norm_num) hr_pos.ne'
      _ ≤ 1 + u := by linarith [log_two_le_one]
      _ ≤ 2 * u := by linarith
  have hlog_er_ge_one : (1 : ℝ) ≤ Real.log (Real.exp 1 + (r : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + (r : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_er_pos : (0 : ℝ) < Real.log (Real.exp 1 + (r : ℝ)) := by linarith
  have hloglog_le :
      Real.log (Real.log (Real.exp 1 + (r : ℝ))) ≤
        Real.log (2 * u₀) + (u - u₀) / u₀ := by
    have hstep1 :
        Real.log (Real.log (Real.exp 1 + (r : ℝ))) ≤ Real.log (2 * u) :=
      Real.log_le_log hlog_er_pos hlog_er_le
    have hstep2 : Real.log (2 * u) - Real.log (2 * u₀) ≤ (u - u₀) / u₀ := by
      have hdiv : (2 * u) / (2 * u₀) = u / u₀ := by field_simp
      rw [← Real.log_div (by positivity) (by positivity), hdiv]
      have hsub1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < u)
        (by linarith : (0 : ℝ) < u₀))
      have heq : u / u₀ - 1 = (u - u₀) / u₀ := by rw [sub_div, div_self (by linarith)]
      linarith
    linarith
  have hq_term :
      (q * (s : ℝ)) * Real.log (Real.log (Real.exp 1 + (r : ℝ))) ≤
        (q * (s : ℝ)) * Real.log (2 * u₀) + (u - u₀) := by
    have hqs_pos : (0 : ℝ) < q * (s : ℝ) := by positivity
    have hratio : (q * (s : ℝ)) * ((u - u₀) / u₀) ≤ u - u₀ := by
      have hqs_le : q * (s : ℝ) ≤ u₀ := by linarith
      have h1 : (q * (s : ℝ)) * (u - u₀) ≤ u₀ * (u - u₀) :=
        mul_le_mul_of_nonneg_right hqs_le (by linarith)
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
    nlinarith [hloglog_le, hqs_pos, hratio]
  have hlog2u₀ :
      Real.log (2 * u₀) ≤
        (Real.log (8 * q + 1) + 2 * K / (8 * q + 1) + 1) * (2 * Real.log (s : ℝ)) := by
    have hlogs_le_s : Real.log (s : ℝ) ≤ (s : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h2u₀_le : 2 * u₀ ≤ (2 * K) * (s : ℝ) ^ 2 := by
      dsimp [u₀]
      calc 2 * (K * (s : ℝ) * Real.log (s : ℝ))
          = (2 * K * (s : ℝ)) * Real.log (s : ℝ) := by ring
        _ ≤ (2 * K * (s : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_left hlogs_le_s (by positivity)
        _ = (2 * K) * (s : ℝ) ^ 2 := by ring
    have hA_pos : (0 : ℝ) < 8 * q + 1 := by positivity
    have hlog2K : Real.log (2 * K) ≤ Real.log (8 * q + 1) + 2 * K / (8 * q + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < 2 * K) hA_pos)
      rw [Real.log_div (by linarith) hA_pos.ne'] at h1
      linarith
    have h2logs_ge_one : (1 : ℝ) ≤ 2 * Real.log (s : ℝ) := by linarith
    have hlog2K_nonneg : (0 : ℝ) ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
    calc Real.log (2 * u₀)
        ≤ Real.log ((2 * K) * (s : ℝ) ^ 2) := Real.log_le_log (by linarith) h2u₀_le
      _ = Real.log (2 * K) + Real.log ((s : ℝ) ^ 2) := Real.log_mul (by linarith) (by positivity)
      _ = Real.log (2 * K) + 2 * Real.log (s : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (2 * K) * (2 * Real.log (s : ℝ)) + 1 * (2 * Real.log (s : ℝ)) := by
          linarith [le_mul_of_one_le_right hlog2K_nonneg h2logs_ge_one]
      _ = (Real.log (2 * K) + 1) * (2 * Real.log (s : ℝ)) := by ring
      _ ≤ (Real.log (8 * q + 1) + 2 * K / (8 * q + 1) + 1) * (2 * Real.log (s : ℝ)) := by gcongr
  have hq2u₀ :
      (q * (s : ℝ)) * Real.log (2 * u₀) ≤
        (2 * q * Real.log (8 * q + 1) + (1 / 2 : ℝ) * K + 2 * q) *
          ((s : ℝ) * Real.log (s : ℝ)) := by
    have hfrac : 2 * q * (2 * K / (8 * q + 1)) ≤ (1 / 2 : ℝ) * K := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 8 * q + 1)]
      linarith [show 4 * q * K ≤ (1 / 2 : ℝ) * K * (8 * q + 1) by linarith]
    have hqs_nonneg : (0 : ℝ) ≤ q * (s : ℝ) := by positivity
    calc (q * (s : ℝ)) * Real.log (2 * u₀)
        ≤ (q * (s : ℝ)) *
            ((Real.log (8 * q + 1) + 2 * K / (8 * q + 1) + 1) * (2 * Real.log (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog2u₀ hqs_nonneg
      _ = (2 * q * Real.log (8 * q + 1) + 2 * q * (2 * K / (8 * q + 1)) + 2 * q) *
            ((s : ℝ) * Real.log (s : ℝ)) := by ring
      _ ≤ (2 * q * Real.log (8 * q + 1) + (1 / 2 : ℝ) * K + 2 * q) *
            ((s : ℝ) * Real.log (s : ℝ)) := by gcongr
  have hpoly := polylog_word_count_bound hn hq hM hsub
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul_ineq :
      (r : ℝ) ^ n ≤
        (n.factorial : ℝ) * ((s + 1 : ℕ) : ℝ) *
          ((n + c) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q) ^ s := by
    have h1 := (div_le_iff₀ hfac_pos).mp hpoly
    linarith [show ((s + 1 : ℕ) : ℝ) * ((n + c) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q) ^ s *
        (n.factorial : ℝ) =
      (n.factorial : ℝ) * ((s + 1 : ℕ) : ℝ) *
        ((n + c) * (Real.log (Real.exp 1 + (r : ℝ))) ^ q) ^ s by ring]
  have hnc_gt_one : (1 : ℝ) < (n : ℝ) + c := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrpow_pos : (0 : ℝ) < (Real.log (Real.exp 1 + (r : ℝ))) ^ q :=
    Real.rpow_pos_of_pos hlog_er_pos q
  have hlog_ineq :
      (n : ℝ) * u ≤
        Real.log (n.factorial : ℝ) + Real.log ((s + 1 : ℕ) : ℝ) +
          (s : ℝ) * Real.log ((n : ℝ) + c) +
          (q * (s : ℝ)) * Real.log (Real.log (Real.exp 1 + (r : ℝ))) := by
    have hlog_both := Real.log_le_log (pow_pos hr_pos n) hmul_ineq
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hfac_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul (by linarith) hrpow_pos.ne', Real.log_rpow hlog_er_pos] at hlog_both
    calc (n : ℝ) * u
        ≤ Real.log (n.factorial : ℝ) + Real.log ((s + 1 : ℕ) : ℝ) +
            (s : ℝ) * (Real.log ((n : ℝ) + c) + q * Real.log (Real.log (Real.exp 1 + (r : ℝ)))) :=
          hlog_both
      _ = Real.log (n.factorial : ℝ) + Real.log ((s + 1 : ℕ) : ℝ) +
            (s : ℝ) * Real.log ((n : ℝ) + c) +
            (q * (s : ℝ)) * Real.log (Real.log (Real.exp 1 + (r : ℝ))) := by ring
  have hterm_fac :
      Real.log (n.factorial : ℝ) ≤ 2 * (n.factorial : ℝ) * ((s : ℝ) * Real.log (s : ℝ)) := by
    have h1 : Real.log (n.factorial : ℝ) ≤ (n.factorial : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hfac_pos) (by linarith)
    have h2 : (n.factorial : ℝ) ≤ (n.factorial : ℝ) * ((s : ℝ) * Real.log (s : ℝ)) :=
      le_mul_of_one_le_right hfac_pos.le hslogs_gt_one.le
    have h3 : (0 : ℝ) ≤ (n.factorial : ℝ) * ((s : ℝ) * Real.log (s : ℝ)) := by positivity
    linarith
  have hterm_s1 :
      Real.log ((s + 1 : ℕ) : ℝ) ≤ 1 * ((s : ℝ) * Real.log (s : ℝ)) := by
    have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
      have : s + 1 ≤ s ^ 2 := by nlinarith
      exact_mod_cast this
    calc Real.log ((s + 1 : ℕ) : ℝ)
        ≤ Real.log ((s : ℝ) ^ 2) := Real.log_le_log (by positivity) hs1_le
      _ = 2 * Real.log (s : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ (s : ℝ) * Real.log (s : ℝ) := mul_le_mul_of_nonneg_right hs_real hlogs_pos.le
      _ = 1 * ((s : ℝ) * Real.log (s : ℝ)) := (one_mul _).symm
  have hterm_nc :
      (s : ℝ) * Real.log ((n : ℝ) + c) ≤
        2 * Real.log ((n : ℝ) + c) * ((s : ℝ) * Real.log (s : ℝ)) := by
    have hlog_nc_pos : (0 : ℝ) < Real.log ((n : ℝ) + c) := Real.log_pos hnc_gt_one
    have h2logs_ge_one : (1 : ℝ) ≤ 2 * Real.log (s : ℝ) := by linarith
    calc (s : ℝ) * Real.log ((n : ℝ) + c) = (s : ℝ) * (Real.log ((n : ℝ) + c) * 1) := by ring
      _ ≤ (s : ℝ) * (Real.log ((n : ℝ) + c) * (2 * Real.log (s : ℝ))) := by gcongr
      _ = 2 * Real.log ((n : ℝ) + c) * ((s : ℝ) * Real.log (s : ℝ)) := by ring
  have hnu_ge_u : u ≤ (n : ℝ) * u := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using mul_le_mul_of_nonneg_right hn1 (by linarith : (0 : ℝ) ≤ u)
  have hrhs_lt :
      Real.log (n.factorial : ℝ) + Real.log ((s + 1 : ℕ) : ℝ) +
        (s : ℝ) * Real.log ((n : ℝ) + c) +
        (q * (s : ℝ)) * Real.log (Real.log (Real.exp 1 + (r : ℝ))) < u := by
    have hsum_coeff :
        (2 * (n.factorial : ℝ) + 1 + 2 * Real.log ((n : ℝ) + c) +
          2 * q * Real.log (8 * q + 1) + 2 * q + (1 / 2 : ℝ) * K) *
            ((s : ℝ) * Real.log (s : ℝ)) < K * ((s : ℝ) * Real.log (s : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have hu₀_eq : K * ((s : ℝ) * Real.log (s : ℝ)) = u₀ := by dsimp [u₀]; ring
    linarith
  linarith

/-- Quasi-exponential expansion upper bound under polylogarithmic macro growth: for `A_n` with
`1 ≤ n` and constants `c, q > 0`, there exists `K > 0` (depending only on `n, c, q`) such that for
every macro set `M ⊆ A_n` satisfying `|(M ∩ B_G(r))| ≤ c (log(e + r))^q` for all `r : ℕ`,
`f_{G'}(s) ≤ exp(K s log s)` holds for all `s ≥ 2`. -/
theorem abelian_polylog_upper_bound {n : ℕ} (hn : 1 ≤ n)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∃ K > 0, ∀ (M : Set (Fin n →₀ ℕ)),
      (∀ r : ℕ, ((M ∩ abelianBall n r).ncard : ℝ) ≤ c * (Real.log (Real.exp 1 + r)) ^ q) →
      ∀ s ≥ 2, ∃ fVal : ℕ,
        abelianExpansion n M s = fVal ∧ (fVal : ℝ) ≤ Real.exp (K * s * Real.log s) := by
  let C₀ : ℝ :=
    2 * (n.factorial : ℝ) + 1 + 2 * Real.log ((n : ℝ) + c) +
      2 * q * Real.log (8 * q + 1) + 2 * q
  let K : ℝ := max 1 (max (4 * q) (2 * C₀ + 1))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 4 * q ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3 : C₀ < (1 / 2 : ℝ) * K := by
    have h2 : 2 * C₀ + 1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨K, by linarith, fun M hM s hs ↦ ?_⟩
  let B : ℝ := Real.exp (K * (s : ℝ) * Real.log (s : ℝ))
  let R : ℕ := Nat.floor B + 1
  have hB_pos : (0 : ℝ) < B := Real.exp_pos _
  have hR_gt : B < (R : ℝ) := by
    push_cast [R]
    exact Nat.lt_floor_add_one B
  have hnot_sub : ¬ abelianBall n R ⊆ abelianAugBall n M s :=
    polylog_step_contradiction hn hs hc hq hK1 hK2 hK3 (hM R) hR_gt
  have hlt : abelianExpansion n M s < (R : ℕ∞) :=
    abelianExpansion_lt_of_not_subset hnot_sub
  have hne_top : abelianExpansion n M s ≠ ⊤ := ne_of_lt (lt_trans hlt (WithTop.coe_lt_top R))
  lift abelianExpansion n M s to ℕ using hne_top with fVal hfVal
  refine ⟨fVal, rfl, ?_⟩
  have hf_lt_R : fVal < R := Nat.cast_lt.mp hlt
  have hf_le_floor : fVal ≤ Nat.floor B := Nat.lt_succ_iff.mp hf_lt_R
  exact le_trans (Nat.cast_le.mpr hf_le_floor) (Nat.floor_le hB_pos.le)

end PolylogUpper

end Papers.arxiv_2603_20396
