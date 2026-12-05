module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06837.StrongMetricTableDelsarte

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Exact Strong Metric Dimensions of $K_{9,4}$ and $K_{11,5}$ and Small-Kneser Summary

This module proves the remaining two exact strong metric dimensions (`K_{9,4}` and `K_{11,5}`) via
symmetry reduction and kernel-verified bitmask clique-cover colorings, and packages all five exact
values together with the sixth upper bound from Section 2 of Kratica, Čangalović, and
Kovačević-Vujčić (*The strong and doubly metric dimensions of Johnson and Kneser graphs*,
`arXiv:2605.06837v1`), under standard Lean axioms:

1. **Symmetry reduction and kernel-verified clique-cover colorings**:
   - `strongMetricDim_kneserGraph_fin_nine_four`: `strongMetricDim (K_{9,4}) = 115`
     (`indepNum ((K_{9,4})_{SR}) ≤ 11`).
   - `strongMetricDim_kneserGraph_fin_eleven_five`: `strongMetricDim (K_{11,5}) = 425`
     (`indepNum ((K_{11,5})_{SR}) ≤ 37`), combining `delsarte_card_bound` (`≤ 36`) in the
     intersecting case with symmetry reduction and finite coloring certificates in the disjoint-pair
     case.
2. **Complete summary**:
   - `table1_exact_values_and_bound`: joint statement of all five exact values (`K_{7,3} = 30`,
     `K_{9,4} = 115`, `K_{10,4} = 182`, `K_{11,5} = 425`, `K_{12,5} = 756`) together with the upper
     bound `K_{13,5} ≤ 1122`.

## Main declarations

* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_nine_four`
* `Papers.arxiv_2605_06837.strongMetricDim_kneserGraph_fin_eleven_five`
* `Papers.arxiv_2605_06837.table1_exact_values_and_bound`

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Section 2, Table `\ref{gurk}`
  (lines 465–484).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06837

open Finset

/-! ### 1. Symmetry Reduction and Kernel-Verified Bitmask Coloring Engine -/

section SymmetryAndBitmaskColoring

private def mapSlice {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (X : {s : Finset (Fin n) // s.card = k}) : {s : Finset (Fin n) // s.card = k} :=
  ⟨X.1.map σ.toEmbedding, by rw [Finset.card_map, X.2]⟩

private lemma mapSlice_injective {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (mapSlice (k := k) σ) := by
  intro X Y h
  exact Subtype.ext (Finset.map_inj.mp (congrArg Subtype.val h))

private lemma mapSlice_inter_card {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (X Y : {s : Finset (Fin n) // s.card = k}) :
    ((mapSlice σ X).1 ∩ (mapSlice σ Y).1).card = (X.1 ∩ Y.1).card := by
  change ((X.1.map σ.toEmbedding) ∩ (Y.1.map σ.toEmbedding)).card = _
  rw [← Finset.map_inter, Finset.card_map]

private lemma image_mapSlice_no_two {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {I : Finset {s : Finset (Fin n) // s.card = k}}
    (hI : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → (X.1 ∩ Y.1).card ≠ 2) :
    ∀ X' ∈ I.image (mapSlice σ), ∀ Y' ∈ I.image (mapSlice σ),
      X' ≠ Y' → (X'.1 ∩ Y'.1).card ≠ 2 := by
  intro X' hX' Y' hY' hne
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
  rw [mapSlice_inter_card]
  exact hI X hX Y hY (fun h ↦ hne (congrArg (mapSlice σ) h))

private lemma exists_perm_subset {α : Type*} [Finite α]
    {U S T : Finset α} (hSU : S ⊆ U) (hTU : T ⊆ U) (hST : S.card = T.card) :
    ∃ σ : Equiv.Perm α, (∀ x, x ∉ U → σ x = x) ∧
      U.map σ.toEmbedding = U ∧ S.map σ.toEmbedding = T := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let W := {x : α // x ∈ U}
  let pS : W → Prop := fun u ↦ u.1 ∈ S
  let pT : W → Prop := fun u ↦ u.1 ∈ T
  have hcardS : Fintype.card {u : W // pS u} = S.card := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun s ↦ ⟨⟨s.1, hSU s.2⟩, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcardT : Fintype.card {u : W // pT u} = T.card := by
    rw [← Fintype.card_coe T]
    exact Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun t ↦ ⟨⟨t.1, hTU t.2⟩, t.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have he1_card : Fintype.card {u : W // pS u} = Fintype.card {u : W // pT u} := by
    rw [hcardS, hcardT, hST]
  have he2_card : Fintype.card {u : W // ¬ pS u} = Fintype.card {u : W // ¬ pT u} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, he1_card]
  let e1 := Fintype.equivOfCardEq he1_card
  let e2 := Fintype.equivOfCardEq he2_card
  let eU : Equiv.Perm W :=
    (Equiv.sumCompl pS).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl pT))
  let pU : α → Prop := fun x ↦ x ∈ U
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl pU).symm.trans
      ((eU.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl pU))
  have hfix : ∀ x, x ∉ U → σ x = x := fun x hx ↦ by
    have hx' : ¬ pU x := hx
    simp [σ, Equiv.sumCompl_symm_apply_of_neg hx']; rfl
  have hmemU : ∀ x ∈ U, σ x ∈ U := fun x hx ↦ by
    have hx' : pU x := hx
    have h : σ x = (eU ⟨x, hx⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hx']; rfl
    rw [h]; exact (eU ⟨x, hx⟩).2
  have hmemS : ∀ x ∈ S, σ x ∈ T := fun x hxS ↦ by
    have hxU : pU x := hSU hxS
    have h1 : σ x = (eU ⟨x, hxU⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hxU]; rfl
    have hxS' : pS ⟨x, hxU⟩ := hxS
    have h2 : eU ⟨x, hxU⟩ = (e1 ⟨⟨x, hxU⟩, hxS⟩).1 := by
      simp [eU, Equiv.sumCompl_symm_apply_of_pos hxS', Equiv.sumCompl_apply_inl]
    rw [h1, h2]
    exact (e1 ⟨⟨x, hxU⟩, hxS⟩).2
  refine ⟨σ, hfix, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [Finset.card_map])
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hmemU x hx
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [Finset.card_map, hST])
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hmemS x hx

private lemma map_eq_self_of_disjoint {α : Type*} {U Z : Finset α}
    {σ : Equiv.Perm α} (hfix : ∀ x, x ∉ U → σ x = x) (hd : Disjoint Z U) :
    Z.map σ.toEmbedding = Z := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hy ↦ ⟨y, hy, hfix y (Finset.disjoint_left.mp hd hy)⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [hfix x (Finset.disjoint_left.mp hd hx)]

private lemma exists_perm_pair {n k s : ℕ} {A B A₀ B₀ : Finset (Fin n)}
    (hA : A.card = k) (hB : B.card = k) (hAB : (A ∩ B).card = s)
    (hA₀ : A₀.card = k) (hB₀ : B₀.card = k) (hAB₀ : (A₀ ∩ B₀).card = s) :
    ∃ σ : Equiv.Perm (Fin n),
      A.map σ.toEmbedding = A₀ ∧ B.map σ.toEmbedding = B₀ := by
  obtain ⟨σ₁, -, -, hI₁⟩ := exists_perm_subset (Finset.subset_univ (A ∩ B))
    (Finset.subset_univ (A₀ ∩ B₀)) (hAB.trans hAB₀.symm)
  let A₁ := A.map σ₁.toEmbedding
  let B₁ := B.map σ₁.toEmbedding
  have hAB₁ : A₁ ∩ B₁ = A₀ ∩ B₀ := by rw [← Finset.map_inter, hI₁]
  have hsubA₁ : A₀ ∩ B₀ ⊆ A₁ := hAB₁ ▸ Finset.inter_subset_left
  have hcA₁ : (A₁ \ (A₀ ∩ B₀)).card = (A₀ \ (A₀ ∩ B₀)).card := by
    rw [Finset.card_sdiff_of_subset hsubA₁, Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_map, hA, hA₀]
  obtain ⟨σ₂, hfix₂, -, hA₂_sdiff⟩ := exists_perm_subset (U := Finset.univ \ (A₀ ∩ B₀))
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩) hcA₁
  have hfixI₂ : (A₀ ∩ B₀).map σ₂.toEmbedding = A₀ ∩ B₀ :=
    map_eq_self_of_disjoint hfix₂
      (Finset.disjoint_left.mpr fun x hx hxU ↦ (Finset.mem_sdiff.mp hxU).2 hx)
  have hA₂ : A₁.map σ₂.toEmbedding = A₀ := by
    rw [← Finset.sdiff_union_of_subset hsubA₁, Finset.map_union, hA₂_sdiff, hfixI₂,
      Finset.sdiff_union_of_subset Finset.inter_subset_left]
  let B₂ := B₁.map σ₂.toEmbedding
  have hAB₂ : A₀ ∩ B₂ = A₀ ∩ B₀ := by
    calc A₀ ∩ B₂ = (A₁.map σ₂.toEmbedding) ∩ (B₁.map σ₂.toEmbedding) := by rw [hA₂]
      _ = (A₁ ∩ B₁).map σ₂.toEmbedding := by rw [Finset.map_inter]
      _ = A₀ ∩ B₀ := by rw [hAB₁, hfixI₂]
  have hcB₂ : (B₂ \ A₀).card = (B₀ \ A₀).card := by
    have h1 := Finset.card_sdiff_add_card_inter B₂ A₀
    have h2 := Finset.card_sdiff_add_card_inter B₀ A₀
    have hcB₂_card : #B₂ = k := by simp [B₂, B₁, hB]
    rw [Finset.inter_comm B₂ A₀, hAB₂, hcB₂_card] at h1
    rw [Finset.inter_comm B₀ A₀, hB₀] at h2
    omega
  obtain ⟨σ₃, hfix₃, -, hB₃_sdiff⟩ := exists_perm_subset (U := Finset.univ \ A₀)
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩) hcB₂
  have hA₀_disj : Disjoint A₀ (Finset.univ \ A₀) :=
    Finset.disjoint_left.mpr fun x hx hxU ↦ (Finset.mem_sdiff.mp hxU).2 hx
  have hA₃ : A₀.map σ₃.toEmbedding = A₀ := map_eq_self_of_disjoint hfix₃ hA₀_disj
  have hI₃ : (A₀ ∩ B₀).map σ₃.toEmbedding = A₀ ∩ B₀ :=
    map_eq_self_of_disjoint hfix₃ (hA₀_disj.mono_left Finset.inter_subset_left)
  have hB₃ : B₂.map σ₃.toEmbedding = B₀ := by
    have hB₂_eq : B₂ = (B₂ \ A₀) ∪ (A₀ ∩ B₀) := by
      rw [← hAB₂, Finset.inter_comm, Finset.sdiff_union_inter]
    have hB₀_eq : B₀ = (B₀ \ A₀) ∪ (A₀ ∩ B₀) := by
      rw [Finset.inter_comm, Finset.sdiff_union_inter]
    rw [hB₂_eq, Finset.map_union, hB₃_sdiff, hI₃, ← hB₀_eq]
  refine ⟨σ₁.trans (σ₂.trans σ₃), ?_, ?_⟩
  · rw [show (σ₁.trans (σ₂.trans σ₃)).toEmbedding =
        σ₁.toEmbedding.trans (σ₂.toEmbedding.trans σ₃.toEmbedding) from rfl,
      ← Finset.map_map, ← Finset.map_map, hA₂, hA₃]
  · rw [show (σ₁.trans (σ₂.trans σ₃)).toEmbedding =
        σ₁.toEmbedding.trans (σ₂.toEmbedding.trans σ₃.toEmbedding) from rfl,
      ← Finset.map_map, ← Finset.map_map]
    exact hB₃

private def maskAux : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, p => maskAux k p ||| (if p k then 1 <<< k else 0)

private lemma testBit_maskAux (n : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (maskAux n p).testBit i = (decide (i < n) && p i) := by
  induction n with
  | zero => simp [maskAux]
  | succ k ih =>
    simp only [maskAux, Nat.testBit_or]
    by_cases hpk : p k = true
    · simp only [hpk, ↓reduceIte, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik; simp [hpk]
      · have hne : decide (k = i) = false := decide_eq_false (Ne.symm hik)
        rw [hne, Bool.or_false, ih]
        by_cases hlt : i < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ i < k + 1 := by omega
          simp [hlt, hlt']
    · simp only [Bool.not_eq_true] at hpk
      simp only [hpk, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false, ih]
      by_cases hik : i = k
      · subst hik; simp [hpk]
      · by_cases hlt : i < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ i < k + 1 := by omega
          simp [hlt, hlt']

private lemma maskAux_lt (n : ℕ) (p : ℕ → Bool) : maskAux n p < 2 ^ n := by
  induction n with
  | zero => simp [maskAux]
  | succ k ih =>
    simp only [maskAux]
    refine Nat.or_lt_two_pow (ih.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))) ?_
    split_ifs
    · rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
    · positivity

private def maskOf {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  maskAux n fun i ↦ if h : i < n then decide (⟨i, h⟩ ∈ s) else false

private lemma testBit_maskOf {n : ℕ} (s : Finset (Fin n)) (i : ℕ) :
    (maskOf s).testBit i = if h : i < n then decide (⟨i, h⟩ ∈ s) else false := by
  rw [maskOf, testBit_maskAux]
  by_cases h : i < n <;> simp [h]

private lemma testBit_maskOf_fin {n : ℕ} (s : Finset (Fin n)) (x : Fin n) :
    (maskOf s).testBit x.1 = decide (x ∈ s) := by
  rw [testBit_maskOf]
  simp [x.2]

private lemma maskOf_inj {n : ℕ} {s t : Finset (Fin n)} (h : maskOf s = maskOf t) : s = t := by
  ext x
  have htb := congrArg (fun m ↦ m.testBit x.1) h
  simpa [testBit_maskOf_fin] using htb

private lemma maskOf_inter {n : ℕ} (s t : Finset (Fin n)) :
    maskOf (s ∩ t) = (maskOf s &&& maskOf t) := by
  apply Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  by_cases h : i < n
  · simp [h, Finset.mem_inter]
  · simp [h]

private def popcountAt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => popcountAt k m + if m.testBit k = true then 1 else 0

private lemma popcountAt_eq_sum (n m : ℕ) :
    popcountAt n m = ∑ x : Fin n, if m.testBit x.1 = true then 1 else 0 := by
  induction n with
  | zero => simp [popcountAt]
  | succ k ih =>
    rw [popcountAt, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]

private lemma popcountAt_maskOf {n : ℕ} (s : Finset (Fin n)) :
    popcountAt n (maskOf s) = s.card := by
  rw [popcountAt_eq_sum]
  have hcongr : ∀ x : Fin n,
      (if (maskOf s).testBit x.1 = true then 1 else 0) = if x ∈ s then 1 else 0 := fun x ↦ by
    rw [testBit_maskOf_fin]; simp
  simp_rw [hcongr]
  simp

private def allCardMasks (n : ℕ) (valid : ℕ → Bool) (pairs : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Bool
  | 0, 0, acc => !valid acc || pairs.any (fun p ↦ p.1 == acc)
  | 0, _ + 1, _ => true
  | _ + 1, 0, acc => !valid acc || pairs.any (fun p ↦ p.1 == acc)
  | j + 1, r + 1, acc =>
      allCardMasks n valid pairs j (r + 1) acc &&
      allCardMasks n valid pairs j r (acc + 2 ^ j)

private lemma maskAux_eq_add_pow (p : ℕ → Bool) (j : ℕ) :
    maskAux (j + 1) p = maskAux j p + (if p j then 2 ^ j else 0) := by
  have hlt : maskAux j p < 2 ^ j := maskAux_lt j p
  by_cases hpk : p j = true
  · simp only [maskAux, hpk, ↓reduceIte, Nat.one_shiftLeft]
    apply Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst hij
      have htb0 : (maskAux i p).testBit i = false := Nat.testBit_lt_two_pow hlt
      have hadd_bit : (maskAux i p + 2 ^ i).testBit i = true := by
        have hq : (maskAux i p + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
      simp [htb0, hadd_bit]
    · have hlt_or_gt := lt_or_gt_of_ne hij
      rcases hlt_or_gt with hlt_i | hgt_i
      · have hmod : (maskAux j p + 2 ^ j) % 2 ^ j = maskAux j p := by
          rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
        have htb := congrArg (fun x ↦ x.testBit i) hmod
        rw [Nat.testBit_mod_two_pow, decide_eq_true hlt_i, Bool.true_and] at htb
        simp [htb, Ne.symm hij]
      · have hlt2 : maskAux j p + 2 ^ j < 2 ^ (j + 1) := by
          rw [pow_succ]; omega
        have hpow_le : j + 1 ≤ i := hgt_i
        have hlt_i : maskAux j p + 2 ^ j < 2 ^ i :=
          hlt2.trans_le (Nat.pow_le_pow_right (by omega) hpow_le)
        have hlt_m : maskAux j p < 2 ^ i :=
          (hlt.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j))).trans_le
            (Nat.pow_le_pow_right (by omega) hpow_le)
        simp [Nat.testBit_lt_two_pow hlt_i, Nat.testBit_lt_two_pow hlt_m, Ne.symm hij]
  · simp only [Bool.not_eq_true] at hpk
    simp [maskAux, hpk]

private lemma allCardMasks_sound {n : ℕ} {valid : ℕ → Bool} {pairs : List (ℕ × ℕ)} :
    ∀ (j r acc : ℕ) (p : ℕ → Bool),
      allCardMasks n valid pairs j r acc = true →
      (∑ i ∈ Finset.range j, if p i = true then 1 else 0) = r →
      valid (acc + maskAux j p) = true →
      ∃ v, (acc + maskAux j p, v) ∈ pairs := by
  intro j
  induction j with
  | zero =>
    intro r acc p hall hsum hval
    simp only [Finset.range_zero, Finset.sum_empty] at hsum
    subst hsum
    simp only [allCardMasks, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      beq_iff_eq] at hall
    rw [maskAux, add_zero] at hval ⊢
    rcases hall with hnv | ⟨⟨k, v⟩, hmem, hkeq⟩
    · simp [hval] at hnv
    · dsimp only at hkeq; subst hkeq; exact ⟨v, hmem⟩
  | succ j ih =>
    intro r acc p hall hsum hval
    by_cases hr0 : r = 0
    · subst hr0
      simp only [allCardMasks, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
        beq_iff_eq] at hall
      have hzero : ∀ i ∈ Finset.range (j + 1), p i = false := fun i hi ↦ by
        by_contra hpt
        have hpt' : p i = true := Bool.eq_true_of_not_eq_false hpt
        have h1 : 1 ≤ ∑ x ∈ Finset.range (j + 1), if p x = true then 1 else 0 := by
          have hle := Finset.single_le_sum (f := fun x ↦ if p x = true then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hi
          simpa [hpt'] using hle
        omega
      have hm0 : maskAux (j + 1) p = 0 := by
        apply Nat.eq_of_testBit_eq fun i ↦ ?_
        rw [testBit_maskAux, Nat.zero_testBit]
        by_cases hi : i < j + 1
        · simp [hi, hzero i (Finset.mem_range.mpr hi)]
        · simp [hi]
      rw [hm0, add_zero] at hval ⊢
      rcases hall with hnv | ⟨⟨k, v⟩, hmem, hkeq⟩
      · simp [hval] at hnv
      · dsimp only at hkeq; subst hkeq; exact ⟨v, hmem⟩
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      simp only [allCardMasks, Bool.and_eq_true] at hall
      rw [Finset.sum_range_succ] at hsum
      rw [maskAux_eq_add_pow] at hval ⊢
      by_cases hpj : p j = true
      · simp only [hpj, ↓reduceIte] at hsum hval ⊢
        have hsum' : (∑ i ∈ Finset.range j, if p i = true then 1 else 0) = r' := by omega
        have heq_acc : acc + 2 ^ j + maskAux j p = acc + (maskAux j p + 2 ^ j) := by omega
        have hval' : valid (acc + 2 ^ j + maskAux j p) = true := by rwa [heq_acc]
        obtain ⟨v, hv⟩ := ih r' (acc + 2 ^ j) p hall.2 hsum' hval'
        exact ⟨v, heq_acc ▸ hv⟩
      · simp only [Bool.not_eq_true] at hpj
        simp only [hpj, Bool.false_eq_true, ↓reduceIte, add_zero] at hsum hval ⊢
        exact ih (r' + 1) acc p hall.1 hsum hval

private def checkPairsFast (n numColors : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  let rec loop : List (ℕ × ℕ) → Bool
    | [] => true
    | (m₁, c₁) :: rest =>
        decide (c₁ < numColors) &&
        rest.all (fun (m₂, c₂) ↦
          decide (c₁ ≠ c₂) || decide (popcountAt n (m₁ &&& m₂) = 2)) &&
        loop rest
  loop pairs

private lemma checkPairsFast_sound (n numColors : ℕ) :
    ∀ pairs : List (ℕ × ℕ), checkPairsFast n numColors pairs = true →
      (∀ m c, (m, c) ∈ pairs → c < numColors) ∧
      (∀ m₁ c₁ m₂ c₂, (m₁, c₁) ∈ pairs → (m₂, c₂) ∈ pairs → m₁ ≠ m₂ →
        c₁ = c₂ → popcountAt n (m₁ &&& m₂) = 2) := by
  intro pairs
  induction pairs with
  | nil => simp [checkPairsFast, checkPairsFast.loop]
  | cons hd tl ih =>
    rcases hd with ⟨m₀, c₀⟩
    intro hchk
    simp only [checkPairsFast, checkPairsFast.loop, Bool.and_eq_true,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hc₀, hall⟩, htl⟩
    obtain ⟨ih_lt, ih_sep⟩ := ih htl
    refine ⟨fun m c hmem ↦ ?_, fun m₁ c₁ m₂ c₂ h₁ h₂ hm_ne hceq ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with h | h
      · cases h; exact hc₀
      · exact ih_lt m c h
    · rcases List.mem_cons.mp h₁ with h1 | h1 <;> rcases List.mem_cons.mp h₂ with h2 | h2
      · cases h1; cases h2; exact absurd rfl hm_ne
      · cases h1
        rcases hall (m₂, c₂) h2 with hne_c | hp2
        · exact absurd hceq hne_c
        · exact hp2
      · cases h2
        rcases hall (m₁, c₁) h1 with hne_c | hp2
        · exact absurd hceq.symm hne_c
        · rw [Nat.and_comm] at hp2; exact hp2
      · exact ih_sep m₁ c₁ m₂ c₂ h1 h2 hm_ne hceq

private def lookupColor : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, m => if m = k then v else lookupColor rest m

private lemma lookupColor_mem {pairs : List (ℕ × ℕ)} {m v : ℕ} (hv : (m, v) ∈ pairs) :
    (m, lookupColor pairs m) ∈ pairs := by
  induction pairs with
  | nil => cases hv
  | cons hd tl ih =>
    rcases hd with ⟨m₀, c₀⟩
    simp only [lookupColor]
    by_cases hm : m = m₀
    · subst m₀; simp
    · simp only [hm, ↓reduceIte]
      rcases List.mem_cons.mp hv with h | h
      · cases h; exact absurd rfl hm
      · exact List.mem_cons_of_mem _ (ih h)

private lemma card_le_of_maskPairs {n k numColors : ℕ}
    {valid : ℕ → Bool} {pairs : List (ℕ × ℕ)}
    (hcov : allCardMasks n valid pairs n k 0 = true)
    (hchk : checkPairsFast n numColors pairs = true)
    {S : Finset {s : Finset (Fin n) // s.card = k}}
    (hvalid : ∀ X ∈ S, valid (maskOf X.1) = true)
    (hno2 : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (X.1 ∩ Y.1).card ≠ 2) :
    S.card ≤ numColors := by
  obtain ⟨hlt, hsep⟩ := checkPairsFast_sound n numColors pairs hchk
  have hmem_pairs : ∀ X ∈ S, ∃ v, (maskOf X.1, v) ∈ pairs := fun X hX ↦ by
    let p : ℕ → Bool := fun i ↦ if h : i < n then decide (⟨i, h⟩ ∈ X.1) else false
    have hsum : (∑ i ∈ Finset.range n, if p i = true then 1 else 0) = k := by
      have heq : (∑ i ∈ Finset.range n, if p i = true then 1 else 0) =
          ∑ x : Fin n, if x ∈ X.1 then 1 else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [p]
      rw [heq]
      simpa using X.2
    have hval' : valid (0 + maskAux n p) = true := by
      simpa [maskOf, p] using hvalid X hX
    obtain ⟨v, hv⟩ := allCardMasks_sound n k 0 p hcov hsum hval'
    exact ⟨v, by simpa [maskOf, p] using hv⟩
  have hlookup_mem : ∀ X ∈ S, (maskOf X.1, lookupColor pairs (maskOf X.1)) ∈ pairs :=
    fun X hX ↦ let ⟨_, hv⟩ := hmem_pairs X hX; lookupColor_mem hv
  let f : {s : Finset (Fin n) // s.card = k} → ℕ := fun X ↦ lookupColor pairs (maskOf X.1)
  have hmaps : Set.MapsTo f (S : Set _) (Finset.range numColors : Set ℕ) := fun X hX ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt _ _ (hlookup_mem X hX)))
  have hinj : Set.InjOn f (S : Set _) := by
    intro X hX Y hY hfeq
    by_contra hXY
    have hm_ne : maskOf X.1 ≠ maskOf Y.1 := fun h ↦ hXY (Subtype.ext (maskOf_inj h))
    have hp2 := hsep (maskOf X.1) (f X) (maskOf Y.1) (f Y)
      (hlookup_mem X hX) (hlookup_mem Y hY) hm_ne hfeq
    rw [← maskOf_inter, popcountAt_maskOf] at hp2
    exact hno2 X hX Y hY hXY hp2
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq (Finset.card_range numColors)

private lemma card_erase2_add_two {α : Type*} [DecidableEq α] {S : Finset α}
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    S.card = ((S.erase a).erase b).card + 2 := by
  have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h1 := Finset.card_erase_add_one ha
  have h2 := Finset.card_erase_add_one hb_er
  omega

private lemma card_erase3_add_three {α : Type*} [DecidableEq α] {S : Finset α}
    {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    S.card = (((S.erase a).erase b).erase c).card + 3 := by
  have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc_er : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have h1 := Finset.card_erase_add_one ha
  have h2 := Finset.card_erase_add_one hb_er
  have h3 := Finset.card_erase_add_one hc_er
  omega

private lemma card_slice_le_choose {n k : ℕ}
    {S : Finset {s : Finset (Fin n) // s.card = k}} {U : Finset (Fin n)}
    (h : ∀ X ∈ S, X.1 ⊆ U) : S.card ≤ U.card.choose k := by
  have himg : S.image Subtype.val ⊆ U.powersetCard k := fun s hs ↦ by
    obtain ⟨X, hXS, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powersetCard.mpr ⟨h X hXS, X.2⟩
  calc S.card = (S.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (U.powersetCard k).card := Finset.card_le_card himg
    _ = U.card.choose k := Finset.card_powersetCard _ _

end SymmetryAndBitmaskColoring

/-! ### 2. Exact Strong Metric Dimension of `K_{9,4}` (`= 115`) -/

section NineFour

private lemma kneser94_dist_eq_diam_of_inter_two
    {A B : {s : Finset (Fin 9) // s.card = 4}} (h2 : (A.1 ∩ B.1).card = 2) :
    (SimpleGraph.kneserGraph (Fin 9) 4).dist A B =
      (SimpleGraph.kneserGraph (Fin 9) 4).diam := by
  have hdiam : (SimpleGraph.kneserGraph (Fin 9) 4).diam = 4 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
  rw [hdiam, dist_kneserGraph_eq_min_ceil (by omega) (by simp) A B, Fintype.card_fin, h2]
  norm_num

private def valid21 (m : ℕ) : Bool :=
  m != 15 && m != 23 && m != 39 &&
    popcountAt 9 (m &&& 15) != 2 && popcountAt 9 (m &&& 23) != 2 &&
    popcountAt 9 (m &&& 39) != 2

private def pairs21 : List (ℕ × ℕ) :=
  [(71, 0), (120, 3), (135, 1), (184, 4), (216, 5), (232, 6), (240, 7), (263, 2), (312, 5),
   (344, 7), (360, 4), (368, 6), (408, 6), (424, 7), (432, 3), (449, 0), (450, 1), (452, 2),
   (456, 3), (464, 4), (480, 5)]

private def valid30 (m : ℕ) : Bool :=
  m != 15 && m != 23 && (m &&& 7) != 7 &&
    popcountAt 9 (m &&& 15) != 2 && popcountAt 9 (m &&& 23) != 2

private def pairs30 : List (ℕ × ℕ) :=
  [(27, 0), (29, 1), (30, 2), (120, 2), (184, 0), (216, 1), (225, 4), (226, 5), (228, 6),
   (232, 7), (240, 8), (312, 1), (344, 0), (353, 5), (354, 8), (356, 4), (360, 6), (368, 7),
   (408, 2), (417, 6), (418, 4), (420, 7), (424, 8), (432, 5), (449, 7), (450, 6), (452, 8),
   (456, 5), (464, 4), (480, 3)]

/-- Exact strong metric dimension of the Kneser graph on `4`-subsets of `Fin 9`:
$\beta_S(K_{9,4}) = 115$. -/
theorem strongMetricDim_kneserGraph_fin_nine_four :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 9) 4) = 115 := by
  refine eq_of_strongMetricDim_le_and_indep_bound (α := 11) (by omega) (by omega)
    (by decide) strongMetricDim_kneserGraph_fin_nine_four_le fun I hI_dist ↦ ?_
  have hI : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → (X.1 ∩ Y.1).card ≠ 2 := fun X hX Y hY hne h2 ↦
    hI_dist X hX Y hY hne (kneser94_dist_eq_diam_of_inter_two h2)
  by_cases hex3 : ∃ A ∈ I, ∃ B ∈ I, (A.1 ∩ B.1).card = 3
  · obtain ⟨A, hAI, B, hBI, hAB3⟩ := hex3
    let A₀ : Finset (Fin 9) := {0, 1, 2, 3}
    let B₀ : Finset (Fin 9) := {0, 1, 2, 4}
    let S₀ : Finset (Fin 9) := {0, 1, 2}
    have hA₀_mask : maskOf A₀ = 15 := by decide
    have hB₀_mask : maskOf B₀ = 23 := by decide
    have hS₀_mask : maskOf S₀ = 7 := by decide
    obtain ⟨σ₁, hσ₁A, hσ₁B⟩ := exists_perm_pair A.2 B.2 hAB3
      (by decide : A₀.card = 4) (by decide : B₀.card = 4) (by decide : (A₀ ∩ B₀).card = 3)
    let I₁ := I.image (mapSlice σ₁)
    have hI₁_card : I₁.card = I.card := Finset.card_image_of_injective _ (mapSlice_injective σ₁)
    have hI₁_no2 := image_mapSlice_no_two σ₁ hI
    let a₀ : {s : Finset (Fin 9) // s.card = 4} := ⟨A₀, by decide⟩
    let b₀ : {s : Finset (Fin 9) // s.card = 4} := ⟨B₀, by decide⟩
    have ha₀ : a₀ ∈ I₁ := Finset.mem_image.mpr ⟨A, hAI, Subtype.ext hσ₁A⟩
    have hb₀ : b₀ ∈ I₁ := Finset.mem_image.mpr ⟨B, hBI, Subtype.ext hσ₁B⟩
    let I₂ := (I₁.erase a₀).erase b₀
    have hI₁_split : I₁.card = I₂.card + 2 := card_erase2_add_two ha₀ hb₀ (by decide)
    rw [← hI₁_card, hI₁_split]
    by_cases hexS₀ : ∃ C ∈ I₂, S₀ ⊆ C.1
    · obtain ⟨C, hCI₂, hS₀C⟩ := hexS₀
      obtain ⟨hCb, hCI₁_er⟩ := Finset.mem_erase.mp hCI₂
      obtain ⟨hCa, hCI₁⟩ := Finset.mem_erase.mp hCI₁_er
      let U : Finset (Fin 9) := {5, 6, 7, 8}
      have hCU_sub : C.1 \ S₀ ⊆ U := by
        intro x hx
        obtain ⟨hxC, hxS₀⟩ := Finset.mem_sdiff.mp hx
        have hx3 : x ≠ 3 := fun h3 ↦ hCa <| Subtype.ext <|
          Finset.eq_of_subset_of_card_le
            (fun z hz ↦ by
              have hz' : z ∈ S₀ ∨ z = 3 := by revert hz; fin_cases z <;> decide
              rcases hz' with hzS | rfl
              · exact hS₀C hzS
              · exact h3 ▸ hxC)
            (by rw [C.2, a₀.2]) |>.symm
        have hx4 : x ≠ 4 := fun h4 ↦ hCb <| Subtype.ext <|
          Finset.eq_of_subset_of_card_le
            (fun z hz ↦ by
              have hz' : z ∈ S₀ ∨ z = 4 := by revert hz; fin_cases z <;> decide
              rcases hz' with hzS | rfl
              · exact hS₀C hzS
              · exact h4 ▸ hxC)
            (by rw [C.2, b₀.2]) |>.symm
        fin_cases x <;> simp_all [S₀, U]
      have hC_sdiff_card : (C.1 \ S₀).card = ({(5 : Fin 9)} : Finset (Fin 9)).card := by
        rw [Finset.card_sdiff_of_subset hS₀C, C.2]; decide
      obtain ⟨σ₂, hfix₂, -, hC_map⟩ := exists_perm_subset hCU_sub (by decide) hC_sdiff_card
      let C₀ : Finset (Fin 9) := {0, 1, 2, 5}
      have hC₀_mask : maskOf C₀ = 39 := by decide
      have hA₀_fix : A₀.map σ₂.toEmbedding = A₀ := map_eq_self_of_disjoint hfix₂ (by decide)
      have hB₀_fix : B₀.map σ₂.toEmbedding = B₀ := map_eq_self_of_disjoint hfix₂ (by decide)
      have hS₀_fix : S₀.map σ₂.toEmbedding = S₀ := map_eq_self_of_disjoint hfix₂ (by decide)
      have hC_img : C.1.map σ₂.toEmbedding = C₀ := by
        rw [← Finset.sdiff_union_of_subset hS₀C, Finset.map_union, hC_map, hS₀_fix]
        decide
      let I₃ := I₁.image (mapSlice σ₂)
      have hI₃_card : I₃.card = I₁.card := Finset.card_image_of_injective _ (mapSlice_injective σ₂)
      have hI₃_no2 := image_mapSlice_no_two σ₂ hI₁_no2
      let c₀ : {s : Finset (Fin 9) // s.card = 4} := ⟨C₀, by decide⟩
      have ha₃ : a₀ ∈ I₃ := Finset.mem_image.mpr ⟨a₀, ha₀, Subtype.ext hA₀_fix⟩
      have hb₃ : b₀ ∈ I₃ := Finset.mem_image.mpr ⟨b₀, hb₀, Subtype.ext hB₀_fix⟩
      have hc₃ : c₀ ∈ I₃ := Finset.mem_image.mpr ⟨C, hCI₁, Subtype.ext hC_img⟩
      let I₄ := ((I₃.erase a₀).erase b₀).erase c₀
      have hI₃_split : I₃.card = I₄.card + 3 :=
        card_erase3_add_three ha₃ hb₃ hc₃ (by decide) (by decide) (by decide)
      have hI₄_le : I₄.card ≤ 8 := by
        refine card_le_of_maskPairs (valid := valid21) (pairs := pairs21) (numColors := 8)
          (by decide) (by decide) (fun X hX ↦ ?_) (fun X hX Y hY hne ↦ ?_)
        · obtain ⟨hXc, hX₂⟩ := Finset.mem_erase.mp hX
          obtain ⟨hXb, hX₁⟩ := Finset.mem_erase.mp hX₂
          obtain ⟨hXa, hXI₃⟩ := Finset.mem_erase.mp hX₁
          have hm15 : maskOf X.1 ≠ 15 := fun h ↦
            hXa (Subtype.ext (maskOf_inj (h.trans hA₀_mask.symm)))
          have hm23 : maskOf X.1 ≠ 23 := fun h ↦
            hXb (Subtype.ext (maskOf_inj (h.trans hB₀_mask.symm)))
          have hm39 : maskOf X.1 ≠ 39 := fun h ↦
            hXc (Subtype.ext (maskOf_inj (h.trans hC₀_mask.symm)))
          have hpA : popcountAt 9 (maskOf X.1 &&& 15) ≠ 2 := by
            rw [← hA₀_mask, ← maskOf_inter, popcountAt_maskOf]
            exact hI₃_no2 X hXI₃ a₀ ha₃ hXa
          have hpB : popcountAt 9 (maskOf X.1 &&& 23) ≠ 2 := by
            rw [← hB₀_mask, ← maskOf_inter, popcountAt_maskOf]
            exact hI₃_no2 X hXI₃ b₀ hb₃ hXb
          have hpC : popcountAt 9 (maskOf X.1 &&& 39) ≠ 2 := by
            rw [← hC₀_mask, ← maskOf_inter, popcountAt_maskOf]
            exact hI₃_no2 X hXI₃ c₀ hc₃ hXc
          simp [valid21, hm15, hm23, hm39, hpA, hpB, hpC]
        · exact hI₃_no2 X
            (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hX)))
            Y (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hY))) hne
      omega
    · push Not at hexS₀
      have hI₂_le : I₂.card ≤ 9 := by
        refine card_le_of_maskPairs (valid := valid30) (pairs := pairs30) (numColors := 9)
          (by decide) (by decide) (fun X hX ↦ ?_) (fun X hX Y hY hne ↦ ?_)
        · obtain ⟨hXb, hX₁⟩ := Finset.mem_erase.mp hX
          obtain ⟨hXa, hXI₁⟩ := Finset.mem_erase.mp hX₁
          have hm15 : maskOf X.1 ≠ 15 := fun h ↦
            hXa (Subtype.ext (maskOf_inj (h.trans hA₀_mask.symm)))
          have hm23 : maskOf X.1 ≠ 23 := fun h ↦
            hXb (Subtype.ext (maskOf_inj (h.trans hB₀_mask.symm)))
          have hm7 : (maskOf X.1 &&& 7) ≠ 7 := fun h ↦ hexS₀ X hX <| by
            have heq : X.1 ∩ S₀ = S₀ := maskOf_inj
              ((maskOf_inter X.1 S₀).trans (by rw [hS₀_mask]; exact h))
            rw [← heq]
            exact Finset.inter_subset_left
          have hpA : popcountAt 9 (maskOf X.1 &&& 15) ≠ 2 := by
            rw [← hA₀_mask, ← maskOf_inter, popcountAt_maskOf]
            exact hI₁_no2 X hXI₁ a₀ ha₀ hXa
          have hpB : popcountAt 9 (maskOf X.1 &&& 23) ≠ 2 := by
            rw [← hB₀_mask, ← maskOf_inter, popcountAt_maskOf]
            exact hI₁_no2 X hXI₁ b₀ hb₀ hXb
          simp [valid30, hm15, hm23, hm7, hpA, hpB]
        · exact hI₁_no2 X (Finset.erase_subset _ _ (Finset.erase_subset _ _ hX))
            Y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hY)) hne
      omega
  · push Not at hex3
    have hdisj_pow : (I : Set {s : Finset (Fin 9) // s.card = 4}).PairwiseDisjoint
        (fun A ↦ A.1.powersetCard 2) := by
      intro A hA B hB hne
      refine Finset.disjoint_left.mpr fun P hPA hPB ↦ ?_
      have hsub : P ⊆ A.1 ∩ B.1 := Finset.subset_inter
        (Finset.mem_powersetCard.mp hPA).1 (Finset.mem_powersetCard.mp hPB).1
      have hge2 : 2 ≤ (A.1 ∩ B.1).card :=
        (Finset.mem_powersetCard.mp hPA).2 ▸ Finset.card_le_card hsub
      have hle4 : (A.1 ∩ B.1).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
      have hne4 : (A.1 ∩ B.1).card ≠ 4 := fun h4 ↦ hne <| Subtype.ext <| by
        have hAcard : #A.1 ≤ #(A.1 ∩ B.1) := by simp [h4, A.2]
        have hBcard : #B.1 ≤ #(A.1 ∩ B.1) := by simp [h4, B.2]
        have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hAcard
        have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hBcard
        exact h1.symm.trans h2
      have hne2 := hI A hA B hB hne
      have hne3 := hex3 A hA B hB
      omega
    have hbi_sub : I.biUnion (fun A ↦ A.1.powersetCard 2) ⊆
        (Finset.univ : Finset (Fin 9)).powersetCard 2 := fun P hP ↦ by
      obtain ⟨A, _, hPA⟩ := Finset.mem_biUnion.mp hP
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hPA).2⟩
    have hcard_bi := (Finset.card_biUnion hdisj_pow).symm.trans_le (Finset.card_le_card hbi_sub)
    have hsum6 : ∑ A ∈ I, (A.1.powersetCard 2).card = I.card * 6 := by
      have h6 : ∀ A ∈ I, (A.1.powersetCard 2).card = 6 := fun A _ ↦ by
        rw [Finset.card_powersetCard, A.2]; decide
      rw [Finset.sum_congr rfl h6, Finset.sum_const, smul_eq_mul]
    rw [hsum6, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard_bi
    have h36 : Nat.choose 9 2 = 36 := by decide
    omega

end NineFour

/-! ### 3. Exact Strong Metric Dimension of `K_{11,5}` (`= 425`) and Complete Summary -/

section ElevenFive

private lemma kneser115_dist_eq_diam_of_inter_two
    {A B : {s : Finset (Fin 11) // s.card = 5}} (h2 : (A.1 ∩ B.1).card = 2) :
    (SimpleGraph.kneserGraph (Fin 11) 5).dist A B =
      (SimpleGraph.kneserGraph (Fin 11) 5).diam := by
  have hdiam : (SimpleGraph.kneserGraph (Fin 11) 5).diam = 5 := by
    rw [diam_kneserGraph_fin_eq_ceil_add_one (by omega) (by omega)]; norm_num
  rw [hdiam, dist_kneserGraph_eq_min_ceil (by omega) (by simp) A B, Fintype.card_fin, h2]
  norm_num

private def w115 : ℕ → ℝ
  | 0 => 0
  | 1 => 21
  | 2 => -28
  | 3 => 30
  | 4 => -30
  | 5 => 30
  | _ => 0

private def valid80 (m : ℕ) : Bool :=
  m != 31 && decide (3 ≤ popcountAt 11 (m &&& 31)) && popcountAt 11 (m &&& 992) != 2

private def pairs80 : List (ℕ × ℕ) :=
  [(47, 5), (55, 10), (59, 16), (61, 22), (62, 26), (79, 6), (87, 11), (91, 19), (93, 23),
   (94, 27), (143, 7), (151, 12), (155, 15), (157, 24), (158, 28), (271, 8), (279, 13), (283, 17),
   (285, 25), (286, 29), (527, 9), (535, 14), (539, 18), (541, 20), (542, 21), (1039, 0),
   (1047, 1), (1051, 2), (1053, 3), (1054, 4), (1063, 15), (1067, 28), (1069, 11), (1070, 24),
   (1075, 20), (1077, 21), (1078, 8), (1081, 7), (1082, 12), (1084, 17), (1095, 16), (1099, 25),
   (1101, 26), (1102, 14), (1107, 22), (1109, 29), (1110, 7), (1113, 5), (1114, 13), (1116, 15),
   (1159, 17), (1163, 27), (1165, 10), (1166, 20), (1171, 23), (1173, 9), (1174, 6), (1177, 8),
   (1178, 11), (1180, 18), (1287, 18), (1291, 21), (1293, 12), (1294, 23), (1299, 24), (1301, 27),
   (1302, 5), (1305, 14), (1306, 9), (1308, 19), (1543, 19), (1547, 29), (1549, 13), (1550, 22),
   (1555, 26), (1557, 28), (1558, 25), (1561, 6), (1562, 10), (1564, 16)]

private def valid95 (m : ℕ) : Bool :=
  m != 31 && m != 992 && m != 1063 &&
    popcountAt 11 (m &&& 31) != 2 && popcountAt 11 (m &&& 992) != 2 &&
    popcountAt 11 (m &&& 1063) != 2

private def pairs95 : List (ℕ × ℕ) :=
  [(47, 15), (55, 16), (59, 6), (61, 7), (62, 19), (79, 20), (87, 24), (143, 27), (151, 22),
   (271, 28), (279, 23), (488, 9), (496, 22), (527, 29), (535, 13), (744, 19), (752, 24),
   (872, 11), (880, 25), (936, 31), (944, 26), (961, 8), (962, 20), (964, 21), (968, 17),
   (976, 18), (1039, 3), (1047, 4), (1051, 0), (1053, 1), (1054, 2), (1067, 9), (1069, 11),
   (1070, 13), (1075, 10), (1077, 12), (1078, 14), (1081, 22), (1082, 23), (1084, 24), (1095, 5),
   (1099, 12), (1101, 10), (1102, 30), (1107, 32), (1109, 29), (1110, 15), (1159, 6), (1163, 14),
   (1165, 19), (1166, 31), (1171, 28), (1173, 26), (1174, 18), (1249, 15), (1250, 2), (1252, 7),
   (1287, 7), (1291, 16), (1293, 21), (1294, 32), (1299, 30), (1301, 33), (1302, 20), (1377, 14),
   (1378, 17), (1380, 8), (1441, 3), (1442, 11), (1444, 10), (1480, 26), (1488, 1), (1543, 8),
   (1547, 17), (1549, 23), (1550, 33), (1555, 27), (1557, 25), (1558, 21), (1633, 16), (1634, 0),
   (1636, 9), (1697, 13), (1698, 12), (1700, 1), (1736, 25), (1744, 4), (1825, 6), (1826, 4),
   (1828, 15), (1864, 3), (1872, 2), (1928, 27), (1936, 0), (1984, 5)]

private def valid43 (m : ℕ) : Bool :=
  m != 31 && m != 992 && m != 47 &&
    popcountAt 11 (m &&& 31) != 2 && popcountAt 11 (m &&& 31) != 3 &&
    popcountAt 11 (m &&& 992) != 2 && popcountAt 11 (m &&& 992) != 3 &&
    popcountAt 11 (m &&& 47) != 2

private def pairs43 : List (ℕ × ℕ) :=
  [(55, 14), (59, 15), (61, 16), (62, 17), (79, 10), (87, 18), (91, 22), (93, 26), (94, 30),
   (143, 11), (151, 19), (155, 23), (157, 27), (158, 31), (271, 12), (279, 20), (283, 24),
   (285, 28), (286, 32), (496, 14), (527, 13), (535, 21), (539, 25), (541, 29), (542, 33),
   (752, 15), (880, 16), (944, 17), (961, 10), (962, 11), (964, 12), (968, 13), (976, 18),
   (1039, 0), (1047, 1), (1051, 2), (1053, 3), (1054, 4), (1504, 5), (1760, 6), (1888, 7),
   (1952, 8), (1984, 9)]

private lemma indep115_side_le_31
    {I₁ : Finset {s : Finset (Fin 11) // s.card = 5}}
    (ha₀ : (⟨{0, 1, 2, 3, 4}, by decide⟩ : {s : Finset (Fin 11) // s.card = 5}) ∈ I₁)
    (hb₀ : (⟨{5, 6, 7, 8, 9}, by decide⟩ : {s : Finset (Fin 11) // s.card = 5}) ∈ I₁)
    (hno2 : ∀ X ∈ I₁, ∀ Y ∈ I₁, X ≠ Y → (X.1 ∩ Y.1).card ≠ 2) :
    (I₁.filter fun X ↦ 3 ≤ (X.1 ∩ {0, 1, 2, 3, 4}).card).card ≤ 31 := by
  let A₀ : Finset (Fin 11) := {0, 1, 2, 3, 4}
  let B₀ : Finset (Fin 11) := {5, 6, 7, 8, 9}
  let a₀ : {s : Finset (Fin 11) // s.card = 5} := ⟨A₀, by decide⟩
  let b₀ : {s : Finset (Fin 11) // s.card = 5} := ⟨B₀, by decide⟩
  have hA₀_mask : maskOf A₀ = 31 := by decide
  have hB₀_mask : maskOf B₀ = 992 := by decide
  let L := I₁.filter fun X ↦ 3 ≤ (X.1 ∩ A₀).card
  have hL_er : (L.erase a₀).card ≤ 30 := by
    refine card_le_of_maskPairs (valid := valid80) (pairs := pairs80) (numColors := 30)
      (by decide) (by decide) (fun X hX ↦ ?_) (fun X hX Y hY hne ↦ ?_)
    · obtain ⟨hXa, hXL⟩ := Finset.mem_erase.mp hX
      obtain ⟨hXI₁, hX3⟩ := Finset.mem_filter.mp hXL
      have hm31 : maskOf X.1 ≠ 31 := fun h ↦
        hXa (Subtype.ext (maskOf_inj (h.trans hA₀_mask.symm)))
      have hpA : 3 ≤ popcountAt 11 (maskOf X.1 &&& 31) := by
        rwa [← hA₀_mask, ← maskOf_inter, popcountAt_maskOf]
      have hXb : X ≠ b₀ := fun h ↦ by
        subst h
        exact absurd hX3 (by decide)
      have hpB : popcountAt 11 (maskOf X.1 &&& 992) ≠ 2 := by
        rw [← hB₀_mask, ← maskOf_inter, popcountAt_maskOf]
        exact hno2 X hXI₁ b₀ hb₀ hXb
      simp [valid80, hm31, hpA, hpB]
    · exact hno2 X (Finset.filter_subset _ _ (Finset.erase_subset _ _ hX))
        Y (Finset.filter_subset _ _ (Finset.erase_subset _ _ hY)) hne
  have haL : a₀ ∈ L := Finset.mem_filter.mpr ⟨ha₀, by decide⟩
  have hadd := Finset.card_erase_add_one haL
  change #L ≤ 31
  omega

private lemma fin11_part (x : Fin 11) :
    x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 11)) ∨
      x ∈ ({5, 6, 7, 8, 9} : Finset (Fin 11)) ∨ x = 10 := by
  fin_cases x <;> decide

private lemma fin11_partition_eq (s : Finset (Fin 11)) :
    s = (s ∩ {0, 1, 2, 3, 4}) ∪ (s ∩ {5, 6, 7, 8, 9}) ∪ (s ∩ {10}) := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun hx ↦ by
    rcases fin11_part x with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · exact Or.inl (Or.inr ⟨hx, h2⟩)
    · exact Or.inr ⟨hx, h3⟩,
    by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx⟩

private lemma fin11_partition_sum (X : {s : Finset (Fin 11) // s.card = 5}) :
    (X.1 ∩ {0, 1, 2, 3, 4}).card + (X.1 ∩ {5, 6, 7, 8, 9}).card +
      (X.1 ∩ {10}).card = 5 := by
  have hdj1 : Disjoint (X.1 ∩ {0, 1, 2, 3, 4}) (X.1 ∩ {5, 6, 7, 8, 9}) :=
    (by decide : Disjoint ({0, 1, 2, 3, 4} : Finset (Fin 11)) {5, 6, 7, 8, 9}).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hdj2 : Disjoint ((X.1 ∩ {0, 1, 2, 3, 4}) ∪ (X.1 ∩ {5, 6, 7, 8, 9})) (X.1 ∩ {10}) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have hx10 : x = 10 := Finset.mem_singleton.mp (Finset.mem_inter.mp hx2).2
      subst hx10
      rcases Finset.mem_union.mp hx1 with h | h <;>
        exact absurd (Finset.mem_inter.mp h).2 (by decide)
  have hc := congrArg Finset.card (fin11_partition_eq X.1)
  rw [X.2, Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1] at hc
  exact hc.symm

private lemma indep115_case_has_three_A
    {I₁ : Finset {s : Finset (Fin 11) // s.card = 5}}
    (ha₀ : (⟨{0, 1, 2, 3, 4}, by decide⟩ : {s : Finset (Fin 11) // s.card = 5}) ∈ I₁)
    (hb₀ : (⟨{5, 6, 7, 8, 9}, by decide⟩ : {s : Finset (Fin 11) // s.card = 5}) ∈ I₁)
    (hno2 : ∀ X ∈ I₁, ∀ Y ∈ I₁, X ≠ Y → (X.1 ∩ Y.1).card ≠ 2)
    {C : {s : Finset (Fin 11) // s.card = 5}} (hC : C ∈ I₁)
    (hCA3 : (C.1 ∩ ({0, 1, 2, 3, 4} : Finset (Fin 11))).card = 3) :
    I₁.card ≤ 37 := by
  let A₀ : Finset (Fin 11) := {0, 1, 2, 3, 4}
  let B₀ : Finset (Fin 11) := {5, 6, 7, 8, 9}
  let a₀ : {s : Finset (Fin 11) // s.card = 5} := ⟨A₀, by decide⟩
  let b₀ : {s : Finset (Fin 11) // s.card = 5} := ⟨B₀, by decide⟩
  have hC_eq : C.1 = (C.1 ∩ A₀) ∪ (C.1 ∩ B₀) ∪ (C.1 ∩ {10}) := fin11_partition_eq C.1
  have hsum := fin11_partition_sum C
  have hCb_ne : C ≠ b₀ := fun h ↦ by subst h; exact absurd hCA3 (by decide)
  have hCB_ne2 : (C.1 ∩ B₀).card ≠ 2 := hno2 C hC b₀ hb₀ hCb_ne
  have hC10_le : (C.1 ∩ {10}).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton 10)
  have hcA_eq : (C.1 ∩ A₀).card = 3 := hCA3
  have hcB_eq : (C.1 ∩ B₀).card = (C.1 ∩ {5, 6, 7, 8, 9}).card := rfl
  have hCB1 : (C.1 ∩ B₀).card = 1 := by omega
  have hC10_card : #({(10 : Fin 11)} : Finset (Fin 11)) ≤ #(C.1 ∩ {10}) := by
    rw [Finset.card_singleton]; omega
  have hC10_eq : C.1 ∩ {10} = {10} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right hC10_card
  obtain ⟨σ₁, hfix₁, hA₀_1, hCA_1⟩ := exists_perm_subset (U := A₀)
    Finset.inter_subset_right (by decide : ({0, 1, 2} : Finset (Fin 11)) ⊆ A₀)
    (hCA3.trans (by decide))
  have hB₀_1 : B₀.map σ₁.toEmbedding = B₀ := map_eq_self_of_disjoint hfix₁ (by decide)
  have hCB_1 : (C.1 ∩ B₀).map σ₁.toEmbedding = C.1 ∩ B₀ :=
    map_eq_self_of_disjoint hfix₁ ((by decide : Disjoint B₀ A₀).mono_left Finset.inter_subset_right)
  have h10_1 : ({(10 : Fin 11)} : Finset (Fin 11)).map σ₁.toEmbedding = {10} :=
    map_eq_self_of_disjoint hfix₁ (by decide)
  obtain ⟨σ₂, hfix₂, hB₀_2, hCB_2⟩ := exists_perm_subset (U := B₀)
    Finset.inter_subset_right (by decide : ({5} : Finset (Fin 11)) ⊆ B₀)
    (hCB1.trans (by decide))
  have hA₀_2 : A₀.map σ₂.toEmbedding = A₀ := map_eq_self_of_disjoint hfix₂ (by decide)
  have h012_2 : ({0, 1, 2} : Finset (Fin 11)).map σ₂.toEmbedding = {0, 1, 2} :=
    map_eq_self_of_disjoint hfix₂ (by decide)
  have h10_2 : ({(10 : Fin 11)} : Finset (Fin 11)).map σ₂.toEmbedding = {10} :=
    map_eq_self_of_disjoint hfix₂ (by decide)
  let σ := σ₁.trans σ₂
  let C₁ : Finset (Fin 11) := {0, 1, 2, 5, 10}
  have hσ_emb : σ.toEmbedding = σ₁.toEmbedding.trans σ₂.toEmbedding := rfl
  have hσA : A₀.map σ.toEmbedding = A₀ := by rw [hσ_emb, ← Finset.map_map, hA₀_1, hA₀_2]
  have hσB : B₀.map σ.toEmbedding = B₀ := by rw [hσ_emb, ← Finset.map_map, hB₀_1, hB₀_2]
  have hσC : C.1.map σ.toEmbedding = C₁ := by
    rw [hσ_emb, ← Finset.map_map, hC_eq, hC10_eq]
    simp only [Finset.map_union, hCA_1, hCB_1, h10_1, h012_2, hCB_2, h10_2]
    decide
  let I₂ := I₁.image (mapSlice σ)
  have hI₂_card : I₂.card = I₁.card := Finset.card_image_of_injective _ (mapSlice_injective σ)
  have hI₂_no2 := image_mapSlice_no_two σ hno2
  let c₁ : {s : Finset (Fin 11) // s.card = 5} := ⟨C₁, by decide⟩
  have ha₂ : a₀ ∈ I₂ := Finset.mem_image.mpr ⟨a₀, ha₀, Subtype.ext hσA⟩
  have hb₂ : b₀ ∈ I₂ := Finset.mem_image.mpr ⟨b₀, hb₀, Subtype.ext hσB⟩
  have hc₂ : c₁ ∈ I₂ := Finset.mem_image.mpr ⟨C, hC, Subtype.ext hσC⟩
  let I₃ := ((I₂.erase a₀).erase b₀).erase c₁
  have hI₂_split : I₂.card = I₃.card + 3 :=
    card_erase3_add_three ha₂ hb₂ hc₂ (by decide) (by decide) (by decide)
  have hA₀_mask : maskOf A₀ = 31 := by decide
  have hB₀_mask : maskOf B₀ = 992 := by decide
  have hC₁_mask : maskOf C₁ = 1063 := by decide
  have hI₃_le : I₃.card ≤ 34 := by
    refine card_le_of_maskPairs (valid := valid95) (pairs := pairs95) (numColors := 34)
      (by decide) (by decide) (fun X hX ↦ ?_) (fun X hX Y hY hne ↦ ?_)
    · obtain ⟨hXc, hX₂⟩ := Finset.mem_erase.mp hX
      obtain ⟨hXb, hX₁⟩ := Finset.mem_erase.mp hX₂
      obtain ⟨hXa, hXI₂⟩ := Finset.mem_erase.mp hX₁
      have hm31 : maskOf X.1 ≠ 31 := fun h ↦
        hXa (Subtype.ext (maskOf_inj (h.trans hA₀_mask.symm)))
      have hm992 : maskOf X.1 ≠ 992 := fun h ↦
        hXb (Subtype.ext (maskOf_inj (h.trans hB₀_mask.symm)))
      have hm1063 : maskOf X.1 ≠ 1063 := fun h ↦
        hXc (Subtype.ext (maskOf_inj (h.trans hC₁_mask.symm)))
      have hpA : popcountAt 11 (maskOf X.1 &&& 31) ≠ 2 := by
        rw [← hA₀_mask, ← maskOf_inter, popcountAt_maskOf]
        exact hI₂_no2 X hXI₂ a₀ ha₂ hXa
      have hpB : popcountAt 11 (maskOf X.1 &&& 992) ≠ 2 := by
        rw [← hB₀_mask, ← maskOf_inter, popcountAt_maskOf]
        exact hI₂_no2 X hXI₂ b₀ hb₂ hXb
      have hpC : popcountAt 11 (maskOf X.1 &&& 1063) ≠ 2 := by
        rw [← hC₁_mask, ← maskOf_inter, popcountAt_maskOf]
        exact hI₂_no2 X hXI₂ c₁ hc₂ hXc
      simp [valid95, hm31, hm992, hm1063, hpA, hpB, hpC]
    · exact hI₂_no2 X
        (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hX)))
        Y (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hY))) hne
  omega

/-- Exact strong metric dimension of the Kneser graph on `5`-subsets of `Fin 11`:
$\beta_S(K_{11,5}) = 425$. -/
theorem strongMetricDim_kneserGraph_fin_eleven_five :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 11) 5) = 425 := by
  refine eq_of_strongMetricDim_le_and_indep_bound (α := 37) (by omega) (by omega)
    (by decide) strongMetricDim_kneserGraph_fin_eleven_five_le fun I hI_dist ↦ ?_
  have hI : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → (X.1 ∩ Y.1).card ≠ 2 := fun X hX Y hY hne h2 ↦
    hI_dist X hX Y hY hne (kneser115_dist_eq_diam_of_inter_two h2)
  by_cases hdisj_ex : ∃ A ∈ I, ∃ B ∈ I, Disjoint A.1 B.1
  · obtain ⟨A, hAI, B, hBI, hAB_disj⟩ := hdisj_ex
    have hAB0 : (A.1 ∩ B.1).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hAB_disj)
    let A₀ : Finset (Fin 11) := {0, 1, 2, 3, 4}
    let B₀ : Finset (Fin 11) := {5, 6, 7, 8, 9}
    let a₀ : {s : Finset (Fin 11) // s.card = 5} := ⟨A₀, by decide⟩
    let b₀ : {s : Finset (Fin 11) // s.card = 5} := ⟨B₀, by decide⟩
    obtain ⟨σ₀, hσ₀A, hσ₀B⟩ := exists_perm_pair A.2 B.2 hAB0
      (by decide : A₀.card = 5) (by decide : B₀.card = 5) (by decide : (A₀ ∩ B₀).card = 0)
    let I₁ := I.image (mapSlice σ₀)
    have hI₁_card : I₁.card = I.card := Finset.card_image_of_injective _ (mapSlice_injective σ₀)
    have hI₁_no2 := image_mapSlice_no_two σ₀ hI
    have ha₀ : a₀ ∈ I₁ := Finset.mem_image.mpr ⟨A, hAI, Subtype.ext hσ₀A⟩
    have hb₀ : b₀ ∈ I₁ := Finset.mem_image.mpr ⟨B, hBI, Subtype.ext hσ₀B⟩
    rw [← hI₁_card]
    obtain ⟨σ_swap, hswapBA, hswapAB⟩ := exists_perm_pair
      (by decide : B₀.card = 5) (by decide : A₀.card = 5) (by decide : (B₀ ∩ A₀).card = 0)
      (by decide : A₀.card = 5) (by decide : B₀.card = 5) (by decide : (A₀ ∩ B₀).card = 0)
    by_cases hex3A : ∃ C ∈ I₁, (C.1 ∩ A₀).card = 3
    · obtain ⟨C, hC, hCA3⟩ := hex3A
      exact indep115_case_has_three_A ha₀ hb₀ hI₁_no2 hC hCA3
    · by_cases hex3B : ∃ C ∈ I₁, (C.1 ∩ B₀).card = 3
      · obtain ⟨C, hC, hCB3⟩ := hex3B
        let I_sw := I₁.image (mapSlice σ_swap)
        have hsw_card : I_sw.card = I₁.card :=
          Finset.card_image_of_injective _ (mapSlice_injective σ_swap)
        have hsw_no2 := image_mapSlice_no_two σ_swap hI₁_no2
        have ha_sw : a₀ ∈ I_sw := Finset.mem_image.mpr ⟨b₀, hb₀, Subtype.ext hswapBA⟩
        have hb_sw : b₀ ∈ I_sw := Finset.mem_image.mpr ⟨a₀, ha₀, Subtype.ext hswapAB⟩
        have hC_sw : mapSlice σ_swap C ∈ I_sw := Finset.mem_image_of_mem _ hC
        have hC_sw3 : ((mapSlice σ_swap C).1 ∩ A₀).card = 3 := by
          change ((C.1.map σ_swap.toEmbedding) ∩ A₀).card = 3
          rw [← hswapBA, ← Finset.map_inter, Finset.card_map]
          exact hCB3
        rw [← hsw_card]
        exact indep115_case_has_three_A ha_sw hb_sw hsw_no2 hC_sw hC_sw3
      · push Not at hex3A hex3B
        let L := I₁.filter fun X ↦ 3 ≤ (X.1 ∩ A₀).card
        let R := I₁.filter fun X ↦ 3 ≤ (X.1 ∩ B₀).card
        have hI₁_sub : I₁ ⊆ L ∪ R := fun X hX ↦ by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          have hs := fin11_partition_sum X
          have h10_le : (X.1 ∩ {10}).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton 10)
          have hXA2 : (X.1 ∩ A₀).card ≠ 2 := by
            by_cases hXa : X = a₀
            · subst hXa; decide
            · exact hI₁_no2 X hX a₀ ha₀ hXa
          have hXB2 : (X.1 ∩ B₀).card ≠ 2 := by
            by_cases hXb : X = b₀
            · subst hXb; decide
            · exact hI₁_no2 X hX b₀ hb₀ hXb
          have hXA_eq : (X.1 ∩ A₀).card = (X.1 ∩ {0, 1, 2, 3, 4}).card := rfl
          have hXB_eq : (X.1 ∩ B₀).card = (X.1 ∩ {5, 6, 7, 8, 9}).card := rfl
          rcases (show 3 ≤ (X.1 ∩ A₀).card ∨ 3 ≤ (X.1 ∩ B₀).card by omega) with hA3 | hB3
          · exact Or.inl ⟨hX, hA3⟩
          · exact Or.inr ⟨hX, hB3⟩
        have hL_le : L.card ≤ 31 := indep115_side_le_31 ha₀ hb₀ hI₁_no2
        have hR_le : R.card ≤ 31 := by
          let I_sw := I₁.image (mapSlice σ_swap)
          have hsw_no2 := image_mapSlice_no_two σ_swap hI₁_no2
          have ha_sw : a₀ ∈ I_sw := Finset.mem_image.mpr ⟨b₀, hb₀, Subtype.ext hswapBA⟩
          have hb_sw : b₀ ∈ I_sw := Finset.mem_image.mpr ⟨a₀, ha₀, Subtype.ext hswapAB⟩
          have hle := indep115_side_le_31 ha_sw hb_sw hsw_no2
          have hR_img : R.image (mapSlice σ_swap) ⊆
              I_sw.filter (fun X ↦ 3 ≤ (X.1 ∩ A₀).card) := fun Y hY ↦ by
            obtain ⟨X, hXR, rfl⟩ := Finset.mem_image.mp hY
            obtain ⟨hXI₁, hXB3⟩ := Finset.mem_filter.mp hXR
            refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hXI₁, ?_⟩
            change 3 ≤ ((X.1.map σ_swap.toEmbedding) ∩ A₀).card
            rw [← hswapBA, ← Finset.map_inter, Finset.card_map]
            exact hXB3
          calc R.card = (R.image (mapSlice σ_swap)).card :=
                (Finset.card_image_of_injective _ (mapSlice_injective σ_swap)).symm
            _ ≤ (I_sw.filter fun X ↦ 3 ≤ (X.1 ∩ A₀).card).card := Finset.card_le_card hR_img
            _ ≤ 31 := hle
        by_cases hR_sub6 : ∀ X ∈ R, X.1 ⊆ insert (10 : Fin 11) B₀
        · have hR6 : R.card ≤ 6 := (card_slice_le_choose hR_sub6).trans_eq (by decide)
          have hcard_un := (Finset.card_le_card hI₁_sub).trans (Finset.card_union_le L R)
          omega
        · by_cases hL_sub6 : ∀ X ∈ L, X.1 ⊆ insert (10 : Fin 11) A₀
          · have hL6 : L.card ≤ 6 := (card_slice_le_choose hL_sub6).trans_eq (by decide)
            have hcard_un := (Finset.card_le_card hI₁_sub).trans (Finset.card_union_le L R)
            omega
          · push Not at hL_sub6
            obtain ⟨C, hCL, hC_not⟩ := hL_sub6
            obtain ⟨hCI₁, hCA_ge3⟩ := Finset.mem_filter.mp hCL
            have hCA_ne3 := hex3A C hCI₁
            have hCA_le5 : (C.1 ∩ A₀).card ≤ 5 :=
              (Finset.card_le_card Finset.inter_subset_left).trans_eq C.2
            have hCA_ne5 : (C.1 ∩ A₀).card ≠ 5 := fun h5 ↦ hC_not <| by
              have hCcard : #C.1 ≤ #(C.1 ∩ A₀) := by simp [h5, C.2]
              have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hCcard
              have hAcard : #A₀ ≤ #(C.1 ∩ A₀) := by simp [h5, A₀]
              have heqA := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hAcard
              exact (heq.symm.trans heqA) ▸ Finset.subset_insert _ _
            have hCA4 : (C.1 ∩ A₀).card = 4 := by omega
            have hCB_pos : 0 < (C.1 ∩ B₀).card := by
              obtain ⟨z, hzC, hz_not⟩ := Finset.not_subset.mp hC_not
              rcases fin11_part z with hzA | hzB | rfl
              · exact absurd (Finset.mem_insert_of_mem hzA) hz_not
              · exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzC, hzB⟩⟩
              · exact absurd (Finset.mem_insert_self 10 A₀) hz_not
            have hsC := fin11_partition_sum C
            have hcCA_eq : (C.1 ∩ A₀).card = (C.1 ∩ {0, 1, 2, 3, 4}).card := rfl
            have hcCB_eq : (C.1 ∩ B₀).card = (C.1 ∩ {5, 6, 7, 8, 9}).card := rfl
            have hCB1 : (C.1 ∩ B₀).card = 1 := by omega
            have hC_eq : C.1 = (C.1 ∩ A₀) ∪ (C.1 ∩ B₀) := by
              refine (Finset.eq_of_subset_of_card_le
                (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) ?_).symm
              have hdisj_inter : Disjoint (C.1 ∩ A₀) (C.1 ∩ B₀) :=
                (by decide : Disjoint A₀ B₀).mono Finset.inter_subset_right
                  Finset.inter_subset_right
              have hunion : #((C.1 ∩ A₀) ∪ (C.1 ∩ B₀)) = 5 := by
                rw [Finset.card_union_of_disjoint hdisj_inter]; omega
              simp [hunion, C.2]
            obtain ⟨σ₁, hfix₁, hA₀_1, hCA_1⟩ := exists_perm_subset (U := A₀)
              Finset.inter_subset_right (by decide : ({0, 1, 2, 3} : Finset (Fin 11)) ⊆ A₀)
              (hCA4.trans (by decide))
            have hB₀_1 : B₀.map σ₁.toEmbedding = B₀ := map_eq_self_of_disjoint hfix₁ (by decide)
            have hCB_1 : (C.1 ∩ B₀).map σ₁.toEmbedding = C.1 ∩ B₀ :=
              map_eq_self_of_disjoint hfix₁
                ((by decide : Disjoint B₀ A₀).mono_left Finset.inter_subset_right)
            obtain ⟨σ₂, hfix₂, hB₀_2, hCB_2⟩ := exists_perm_subset (U := B₀)
              Finset.inter_subset_right (by decide : ({5} : Finset (Fin 11)) ⊆ B₀)
              (hCB1.trans (by decide))
            have hA₀_2 : A₀.map σ₂.toEmbedding = A₀ := map_eq_self_of_disjoint hfix₂ (by decide)
            have h0123_2 : ({0, 1, 2, 3} : Finset (Fin 11)).map σ₂.toEmbedding = {0, 1, 2, 3} :=
              map_eq_self_of_disjoint hfix₂ (by decide)
            let σ := σ₁.trans σ₂
            let C₂ : Finset (Fin 11) := {0, 1, 2, 3, 5}
            have hσ_emb : σ.toEmbedding = σ₁.toEmbedding.trans σ₂.toEmbedding := rfl
            have hσA : A₀.map σ.toEmbedding = A₀ := by
              rw [hσ_emb, ← Finset.map_map, hA₀_1, hA₀_2]
            have hσB : B₀.map σ.toEmbedding = B₀ := by
              rw [hσ_emb, ← Finset.map_map, hB₀_1, hB₀_2]
            have hσC : C.1.map σ.toEmbedding = C₂ := by
              rw [hσ_emb, ← Finset.map_map, hC_eq, Finset.map_union, hCA_1, hCB_1,
                Finset.map_union, h0123_2, hCB_2]
              decide
            let I₂ := I₁.image (mapSlice σ)
            have hI₂_card : I₂.card = I₁.card :=
              Finset.card_image_of_injective _ (mapSlice_injective σ)
            have hI₂_no2 := image_mapSlice_no_two σ hI₁_no2
            let c₂ : {s : Finset (Fin 11) // s.card = 5} := ⟨C₂, by decide⟩
            have ha₂ : a₀ ∈ I₂ := Finset.mem_image.mpr ⟨a₀, ha₀, Subtype.ext hσA⟩
            have hb₂ : b₀ ∈ I₂ := Finset.mem_image.mpr ⟨b₀, hb₀, Subtype.ext hσB⟩
            have hc₂ : c₂ ∈ I₂ := Finset.mem_image.mpr ⟨C, hCI₁, Subtype.ext hσC⟩
            let I₃ := ((I₂.erase a₀).erase b₀).erase c₂
            have hI₂_split : I₂.card = I₃.card + 3 :=
              card_erase3_add_three ha₂ hb₂ hc₂ (by decide) (by decide) (by decide)
            have hA₀_mask : maskOf A₀ = 31 := by decide
            have hB₀_mask : maskOf B₀ = 992 := by decide
            have hC₂_mask : maskOf C₂ = 47 := by decide
            have hI₃_le : I₃.card ≤ 34 := by
              refine card_le_of_maskPairs (valid := valid43) (pairs := pairs43) (numColors := 34)
                (by decide) (by decide) (fun X hX ↦ ?_) (fun X hX Y hY hne ↦ ?_)
              · obtain ⟨hXc, hX₂⟩ := Finset.mem_erase.mp hX
                obtain ⟨hXb, hX₁⟩ := Finset.mem_erase.mp hX₂
                obtain ⟨hXa, hXI₂⟩ := Finset.mem_erase.mp hX₁
                obtain ⟨X₀, hX₀I₁, hX₀_eq⟩ := Finset.mem_image.mp hXI₂
                have hm31 : maskOf X.1 ≠ 31 := fun h ↦
                  hXa (Subtype.ext (maskOf_inj (h.trans hA₀_mask.symm)))
                have hm992 : maskOf X.1 ≠ 992 := fun h ↦
                  hXb (Subtype.ext (maskOf_inj (h.trans hB₀_mask.symm)))
                have hm47 : maskOf X.1 ≠ 47 := fun h ↦
                  hXc (Subtype.ext (maskOf_inj (h.trans hC₂_mask.symm)))
                have hpA2 : popcountAt 11 (maskOf X.1 &&& 31) ≠ 2 := by
                  rw [← hA₀_mask, ← maskOf_inter, popcountAt_maskOf]
                  exact hI₂_no2 X hXI₂ a₀ ha₂ hXa
                have hpA3 : popcountAt 11 (maskOf X.1 &&& 31) ≠ 3 := by
                  rw [← hA₀_mask, ← maskOf_inter, popcountAt_maskOf, ← hX₀_eq]
                  change ((X₀.1.map σ.toEmbedding) ∩ A₀).card ≠ 3
                  rw [← hσA, ← Finset.map_inter, Finset.card_map]
                  exact hex3A X₀ hX₀I₁
                have hpB2 : popcountAt 11 (maskOf X.1 &&& 992) ≠ 2 := by
                  rw [← hB₀_mask, ← maskOf_inter, popcountAt_maskOf]
                  exact hI₂_no2 X hXI₂ b₀ hb₂ hXb
                have hpB3 : popcountAt 11 (maskOf X.1 &&& 992) ≠ 3 := by
                  rw [← hB₀_mask, ← maskOf_inter, popcountAt_maskOf, ← hX₀_eq]
                  change ((X₀.1.map σ.toEmbedding) ∩ B₀).card ≠ 3
                  rw [← hσB, ← Finset.map_inter, Finset.card_map]
                  exact hex3B X₀ hX₀I₁
                have hpC2 : popcountAt 11 (maskOf X.1 &&& 47) ≠ 2 := by
                  rw [← hC₂_mask, ← maskOf_inter, popcountAt_maskOf]
                  exact hI₂_no2 X hXI₂ c₂ hc₂ hXc
                simp [valid43, hm31, hm992, hm47, hpA2, hpA3, hpB2, hpB3, hpC2]
              · exact hI₂_no2 X
                  (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hX)))
                  Y
                  (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hY)))
                  hne
            omega
  · push Not at hdisj_ex
    let ℱ : Finset (Finset (Fin 11)) := I.image Subtype.val
    have hcard : ℱ.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hsz : (ℱ : Set (Finset (Fin 11))).Sized 5 := by
      rintro s hs; obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hs; exact A.2
    have hno02 : ∀ s ∈ ℱ, ∀ t ∈ ℱ, s ≠ t → #(s ∩ t) ≠ 0 ∧ #(s ∩ t) ≠ 2 := by
      intro s hs t ht hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨fun h0 ↦ hdisj_ex A hA B hB
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)),
        hI A hA B hB (fun h ↦ hne (congrArg Subtype.val h))⟩
    have hdels := delsarte_card_bound (n := 11) (k := 5) (by omega) hsz w115 (μ₀ := 385)
      (by norm_num [w115])
      (fun A hA B hB hne ↦ by
        have hle : #(A ∩ B) ≤ 5 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq (hsz hA)
        have hne5 : #(A ∩ B) ≠ 5 := fun h5 ↦ hne <| by
          have hAcard : #A ≤ #(A ∩ B) := by simp [h5, hsz hA]
          have hBcard : #B ≤ #(A ∩ B) := by simp [h5, hsz hB]
          have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hAcard
          have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hBcard
          exact h1.symm.trans h2
        obtain ⟨hne0, hne2⟩ := hno02 A hA B hB hne
        rcases (show #(A ∩ B) = 1 ∨ #(A ∩ B) = 3 ∨ #(A ∩ B) = 4 by omega) with hs | hs | hs <;>
          · rw [hs]
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w115]
            norm_num [Nat.choose])
      (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w115]
        norm_num [Nat.choose])
      (fun i hi1 hik ↦ by
        rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl <;>
          · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w115]
            norm_num [Nat.choose])
    have hchoose : (Nat.choose 11 5 : ℝ) = 462 := by norm_num [Nat.choose]
    rw [hchoose, show w115 5 = 30 from rfl] at hdels
    have hle36 : (#ℱ : ℝ) ≤ 36 := by linarith
    have hnat36 : #ℱ ≤ 36 := by exact_mod_cast hle36
    omega

/-- Joint summary of the five exact strong metric dimensions and sixth upper bound for the
small Kneser graphs $K_{7,3}$, $K_{9,4}$, $K_{10,4}$, $K_{11,5}$, $K_{12,5}$, and $K_{13,5}$. -/
theorem table1_exact_values_and_bound :
    strongMetricDim (SimpleGraph.kneserGraph (Fin 7) 3) = 30 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 9) 4) = 115 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 10) 4) = 182 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 11) 5) = 425 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 12) 5) = 756 ∧
    strongMetricDim (SimpleGraph.kneserGraph (Fin 13) 5) ≤ 1122 :=
  ⟨strongMetricDim_kneserGraph_fin_seven_three,
   strongMetricDim_kneserGraph_fin_nine_four,
   strongMetricDim_kneserGraph_fin_ten_four,
   strongMetricDim_kneserGraph_fin_eleven_five,
   strongMetricDim_kneserGraph_fin_twelve_five,
   table1_upper_bounds.2.2⟩

end ElevenFive

end Papers.arxiv_2605_06837
