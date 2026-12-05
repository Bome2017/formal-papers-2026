module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Pawlowski, Vincent Froese,
   "Computational Complexity of the Interval Ordering Problem", arXiv:2604.24237,
   https://arxiv.org/abs/2604.24237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24237.Preproc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper-Subinterval-Respecting Optimal Orderings (Lemma 7 & Lemma 8 Cardinality)

This module formalizes Lemma 7 (`lem:sup-add-property`) and the cardinality characterization of
Lemma 8 (`lem:sup-add-subset`) from Section 4.2 of Pawlowski and Froese (arXiv:2604.24237):

* Whenever `f - f(0)` is superadditive, every instance admits an optimal ordering in which no
  interval comes before any of its proper subintervals.
* The set `ℰ'_sup ⊆ ℰ_ℐ` of non-empty exposed parts appearing in such orderings has size
  `|ℰ'_sup| ≤ 2 n^2`.

## Main definitions

* `Papers.arxiv_2604_24237.NoIntervalBeforeProperSubinterval`: no interval precedes any of its
  proper subintervals in an ordering `σ`.
* `Papers.arxiv_2604_24237.supAddExposedPartsFinset`: the subset `ℰ'_sup ⊆ ℰ_ℐ`.

## Main results

* `shiftedSuperadditive_two_rpow`: `f(x) = 2^x` satisfies `ShiftedSuperadditive`.
* `exists_optimal_noIntervalBeforeProperSubinterval_of_shiftedSuperadditive` (Lemma 7).
* `supAddExposed_eq_span_sdiff_properSubs`, `card_supAddExposedPartsFinset_le` (Lemma 8).
-/

public section

namespace Papers.arxiv_2604_24237
open scoped BigOperators
open Cslib.Algorithms.Lean (TimeM)

/-! ### Proper subintervals and `f(x) = 2^x` example -/

/-- Alias for `RealInterval.IsProperSubinterval` (`J.toSet ⊂ I.toSet`). -/
abbrev IsProperSubinterval (J I : RealInterval) : Prop :=
  RealInterval.IsProperSubinterval J I

theorem isProperSubinterval_iff (J I : RealInterval) :
    IsProperSubinterval J I ↔ I.startPt ≤ J.startPt ∧ J.endPt ≤ I.endPt ∧ J ≠ I := by
  rw [IsProperSubinterval, RealInterval.isProperSubinterval_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h => ?_⟩
    subst h
    rcases h3 with h3 | h3 <;> linarith
  · rintro ⟨h1, h2, hne⟩
    refine ⟨h1, h2, ?_⟩
    by_contra h
    push Not at h
    exact hne (RealInterval.ext (le_antisymm h.1 h1) (le_antisymm h2 h.2))

theorem IsProperSubinterval.length_lt {J I : RealInterval} (h : IsProperSubinterval J I) :
    J.length < I.length :=
  RealInterval.length_lt_of_isProperSubinterval h

theorem IsProperSubinterval.trans {A B C : RealInterval}
    (h1 : IsProperSubinterval A B) (h2 : IsProperSubinterval B C) :
    IsProperSubinterval A C :=
  RealInterval.isProperSubinterval_trans h1 h2

theorem IsProperSubinterval.subset {J I : RealInterval} (h : IsProperSubinterval J I) :
    J.toSet ⊆ I.toSet := by
  obtain ⟨h1, h2, _⟩ := (isProperSubinterval_iff J I).mp h
  exact (RealInterval.toSet_subset_iff J I).mpr ⟨h1, h2⟩

theorem IsProperSubinterval.of_subset {A B C : RealInterval}
    (h1 : IsProperSubinterval A B) (h2 : B.toSet ⊆ C.toSet) :
    IsProperSubinterval A C := by
  obtain ⟨ha1, ha2, ha3⟩ := (RealInterval.isProperSubinterval_iff A B).mp h1
  obtain ⟨hb1, hb2⟩ := (RealInterval.toSet_subset_iff B C).mp h2
  refine (RealInterval.isProperSubinterval_iff A C).mpr ⟨le_trans hb1 ha1, le_trans ha2 hb2, ?_⟩
  rcases ha3 with hlt | hlt
  · exact Or.inl (lt_of_le_of_lt hb1 hlt)
  · exact Or.inr (lt_of_lt_of_le hlt hb2)

/-- An ordering `σ` respects proper subintervals if no interval precedes any of its proper
subintervals. -/
def NoIntervalBeforeProperSubinterval {ℐ : Finset RealInterval} (σ : Ordering ℐ) : Prop :=
  ∀ i j : Fin ℐ.card, i < j →
    ¬ IsProperSubinterval (σ j : RealInterval) (σ i : RealInterval)

theorem noIntervalBeforeProperSubinterval_iff {ℐ : Finset RealInterval} (σ : Ordering ℐ) :
    NoIntervalBeforeProperSubinterval σ ↔
      ∀ i j : Fin ℐ.card, i < j →
        ¬ IsProperSubinterval (σ j : RealInterval) (σ i : RealInterval) := Iff.rfl

/-- The motivating cost function `f(x) = 2^x` satisfies `ShiftedSuperadditive`:
`2^(a + b) + 2^0 - 2^a - 2^b = (2^a - 1)(2^b - 1) ≥ 0` for all `a, b ≥ 0`. -/
theorem shiftedSuperadditive_two_rpow :
    ShiftedSuperadditive (fun x : ℝ => (2 : ℝ) ^ x) := by
  refine (shiftedSuperadditive_iff _).mpr fun a b ha hb => ?_
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ b := Real.one_le_rpow (by norm_num) hb
  have hadd : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b := Real.rpow_add (by norm_num) a b
  rw [hadd, Real.rpow_zero]
  nlinarith

/-! ### Lemma 7 (`lem:sup-add-property`): Optimal proper-subinterval-respecting orderings -/

/-- Underlying list of moving index `j` right before index `i` (`i < j`). -/
private noncomputable def moveBeforeList {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    (i j : Fin ℐ.card) : List ℐ :=
  let L : List ℐ := (List.finRange ℐ.card).map σ
  L.take i.val ++ [σ j] ++ (L.drop i.val).take (j.val - i.val) ++ L.drop (j.val + 1)

private theorem moveBeforeList_perm {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    {i j : Fin ℐ.card} (hij : i < j) :
    (moveBeforeList σ i j).Perm ((List.finRange ℐ.card).map σ) := by
  unfold moveBeforeList
  set L : List ℐ := (List.finRange ℐ.card).map σ
  have hL_len : L.length = ℐ.card := by simp [L]
  have hij_v : i.val < j.val := Fin.lt_def.mp hij
  have hj_lt : j.val < L.length := by rw [hL_len]; exact j.isLt
  have hsplit : L = L.take i.val ++ (L.drop i.val).take (j.val - i.val) ++ [σ j] ++
      L.drop (j.val + 1) := by
    have h1 : L.take j.val = L.take i.val ++ (L.drop i.val).take (j.val - i.val) := by
      have htake_eq : L.take j.val = (L.take i.val ++ L.drop i.val).take j.val := by
        rw [List.take_append_drop]
      rw [htake_eq, List.take_append]
      have hlen_i : (L.take i.val).length = i.val := by
        simp only [List.length_take, hL_len]; have := i.isLt; omega
      rw [hlen_i, List.take_of_length_le (by omega)]
    have h2 : L.take (j.val + 1) = L.take j.val ++ [σ j] := by
      have ht := List.take_succ_eq_append_getElem hj_lt
      have hget : L[j.val]'hj_lt = σ j := by simp [L]
      rwa [hget] at ht
    have h3 := (List.take_append_drop (j.val + 1) L).symm
    rw [h2, h1] at h3
    exact h3
  have hswap : (L.take i.val ++ [σ j] ++ (L.drop i.val).take (j.val - i.val)).Perm
      (L.take i.val ++ (L.drop i.val).take (j.val - i.val) ++ [σ j]) := by
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  exact (hswap.append_right _).trans (by rw [← hsplit])

/-- Move element `σ j` right before `σ i` (`i < j`), preserving the relative order of all other
elements. -/
private noncomputable def moveBefore {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    {i j : Fin ℐ.card} (hij : i < j) : Ordering ℐ := by
  let L : List ℐ := (List.finRange ℐ.card).map σ
  let L' : List ℐ := moveBeforeList σ i j
  have hL_nd : L.Nodup := (List.nodup_finRange ℐ.card).map σ.injective
  have hL_len : L.length = ℐ.card := by simp [L]
  have hperm : L'.Perm L := moveBeforeList_perm σ hij
  have hL'_nd : L'.Nodup := hperm.nodup_iff.mpr hL_nd
  have hL'_len : L'.length = ℐ.card := hperm.length_eq.trans hL_len
  have hL'_mem : ∀ x : ℐ, x ∈ L' := fun x =>
    hperm.mem_iff.mpr (List.mem_map.mpr ⟨σ.symm x, List.mem_finRange _, Equiv.apply_symm_apply _ _⟩)
  exact Equiv.ofBijective (fun k : Fin ℐ.card => L'[k.val]'(hL'_len.symm ▸ k.isLt))
    ⟨fun a b hab => by
       have hinj := List.nodup_iff_injective_getElem.mp hL'_nd
       have hfin : (⟨a.val, hL'_len.symm ▸ a.isLt⟩ : Fin L'.length) =
           ⟨b.val, hL'_len.symm ▸ b.isLt⟩ := hinj hab
       exact Fin.ext (congrArg (fun x : Fin L'.length => x.val) hfin),
     fun x => by
       obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (hL'_mem x)
       exact ⟨⟨p, hL'_len ▸ hp⟩, rfl⟩⟩

private theorem moveBefore_apply {ℐ : Finset RealInterval} (σ : Ordering ℐ)
    {i j : Fin ℐ.card} (hij : i < j) (k : Fin ℐ.card) :
    moveBefore σ hij k =
      if k < i then σ k
      else if k = i then σ j
      else if k ≤ j then σ ⟨k.val - 1, by omega⟩
      else σ k := by
  let L : List ℐ := (List.finRange ℐ.card).map σ
  let L' : List ℐ := moveBeforeList σ i j
  have hL_len : L.length = ℐ.card := by simp [L]
  have hL'_len : L'.length = ℐ.card := (moveBeforeList_perm σ hij).length_eq.trans hL_len
  have hij_v : i.val < j.val := Fin.lt_def.mp hij
  have hk_L' : k.val < L'.length := hL'_len.symm ▸ k.isLt
  have hget_σ' : moveBefore σ hij k = L'[k.val]'hk_L' := rfl
  rw [hget_σ']
  have hlen1 : (L.take i.val).length = i.val := by
    simp only [List.length_take, hL_len]; have := i.isLt; omega
  have hlen2 : ((L.drop i.val).take (j.val - i.val)).length = j.val - i.val := by
    simp only [List.length_take, List.length_drop, hL_len]; have := j.isLt; omega
  by_cases h1 : k < i
  · simp only [h1, ↓reduceIte]
    have hk_v : k.val < i.val := Fin.lt_def.mp h1
    have hsplit : L' = L.take i.val ++ ([σ j] ++ (L.drop i.val).take (j.val - i.val) ++
        L.drop (j.val + 1)) := by
      simp only [L', moveBeforeList, List.append_assoc, List.singleton_append]; rfl
    simp only [hsplit]
    rw [List.getElem_append_left (by omega : k.val < (L.take i.val).length), List.getElem_take]
    simp [L]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k = i
    · simp only [h2, ↓reduceIte]
      have hsplit : L' = L.take i.val ++ ([σ j] ++ (L.drop i.val).take (j.val - i.val) ++
          L.drop (j.val + 1)) := by
        simp only [L', moveBeforeList, List.append_assoc, List.singleton_append]; rfl
      simp only [hsplit]
      rw [List.getElem_append_right (by omega : (L.take i.val).length ≤ i.val)]
      simp [hlen1]
    · simp only [h2, ↓reduceIte]
      have hi_lt_k : i.val < k.val := by
        have hge : i.val ≤ k.val := not_lt.mp h1
        have hne : k.val ≠ i.val := fun h => h2 (Fin.ext h)
        omega
      by_cases h3 : k ≤ j
      · simp only [h3, ↓reduceIte]
        have hk_le_j : k.val ≤ j.val := h3
        have hsplit : L' = (L.take i.val ++ [σ j]) ++
            ((L.drop i.val).take (j.val - i.val) ++ L.drop (j.val + 1)) := by
          simp only [L', moveBeforeList, List.append_assoc, List.singleton_append]; rfl
        have hlen12 : (L.take i.val ++ [σ j]).length = i.val + 1 := by simp [hlen1]
        simp only [hsplit]
        rw [List.getElem_append_right (by omega : (L.take i.val ++ [σ j]).length ≤ k.val)]
        have hsub : k.val - (L.take i.val ++ [σ j]).length = k.val - 1 - i.val := by omega
        simp only [hsub]
        rw [List.getElem_append_left (by omega :
          k.val - 1 - i.val < ((L.drop i.val).take (j.val - i.val)).length),
          List.getElem_take, List.getElem_drop]
        have hidx : i.val + (k.val - 1 - i.val) = k.val - 1 := by omega
        simp [L, hidx]
      · simp only [h3, ↓reduceIte]
        have hj_lt_k : j.val < k.val := not_le.mp h3
        have hlen123 : (L.take i.val ++ [σ j] ++ (L.drop i.val).take (j.val - i.val)).length =
            j.val + 1 := by simp [hlen1, hlen2]; omega
        have hsplit : L' = (L.take i.val ++ [σ j] ++ (L.drop i.val).take (j.val - i.val)) ++
            L.drop (j.val + 1) := rfl
        simp only [hsplit]
        rw [List.getElem_append_right (by omega :
          (L.take i.val ++ [σ j] ++ (L.drop i.val).take (j.val - i.val)).length ≤ k.val)]
        simp only [hlen123, List.getElem_drop]
        have hidx : j.val + 1 + (k.val - (j.val + 1)) = k.val := by omega
        simp [L, hidx]

/-- **Lemma 7 (`lem:sup-add-property`)**: If `f - f(0)` is superadditive, then every instance `ℐ`
admits an optimal ordering in which no interval precedes any of its proper subintervals. -/
theorem exists_optimal_noIntervalBeforeProperSubinterval_of_shiftedSuperadditive {f : ℝ → ℝ}
    (hf : ShiftedSuperadditive f) (ℐ : Finset RealInterval) :
    ∃ σ : Ordering ℐ, IsOptimalOrdering f σ ∧ NoIntervalBeforeProperSubinterval σ := by
  classical
  let invSet (σ : Ordering ℐ) : Finset (Fin ℐ.card × Fin ℐ.card) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p =>
      p.1 < p.2 ∧ IsProperSubinterval (σ p.2 : RealInterval) (σ p.1 : RealInterval)
  let optSet : Finset (Ordering ℐ) :=
    Finset.univ.filter (fun σ : Ordering ℐ => IsOptimalOrdering f σ)
  have hopt_ne : optSet.Nonempty := by
    obtain ⟨σ, hσ⟩ := exists_optimalOrdering f ℐ
    exact ⟨σ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isOptimalOrdering_iff_eq_optCost f σ).mpr hσ⟩⟩
  obtain ⟨σ, hσ_mem, hσ_min⟩ := Finset.exists_min_image optSet (fun τ => (invSet τ).card) hopt_ne
  have hσ_opt : IsOptimalOrdering f σ := (Finset.mem_filter.mp hσ_mem).2
  refine ⟨σ, hσ_opt, ?_⟩
  by_contra hnot
  rw [noIntervalBeforeProperSubinterval_iff] at hnot
  push Not at hnot
  obtain ⟨i0, j0, hij0, hsub0⟩ := hnot
  have hinv_ne : (invSet σ).Nonempty :=
    ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hij0, hsub0⟩⟩
  -- Pick an inversion `(i, j)` minimizing `(σ j).length`
  obtain ⟨⟨i, j⟩, hij_mem, hmin_len⟩ :=
    Finset.exists_min_image (invSet σ) (fun p => (σ p.2 : RealInterval).length) hinv_ne
  obtain ⟨_, hij, hsub_ji⟩ := Finset.mem_filter.mp hij_mem
  have hij_v : i.val < j.val := Fin.lt_def.mp hij
  set σ' := moveBefore σ hij
  -- Helper: position of `σ k` inside `σ'`
  let pos (k : Fin ℐ.card) : Fin ℐ.card :=
    if k < i then k
    else if k = j then i
    else if hkj : k < j then ⟨k.val + 1, by have := Fin.lt_def.mp hkj; have := j.isLt; omega⟩
    else k
  have hσ'_pos : ∀ k : Fin ℐ.card, σ' (pos k) = σ k := by
    intro k
    dsimp only [σ', pos]
    by_cases h1 : k < i
    · simp only [h1, ↓reduceIte, moveBefore_apply]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k = j
      · subst h2; simp only [↓reduceIte, moveBefore_apply, lt_irrefl]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : k < j
        · simp only [h3, ↓reduceDIte, moveBefore_apply]
          have hnotlt : ¬ (⟨k.val + 1, by have := Fin.lt_def.mp h3; have := j.isLt; omega⟩ :
              Fin ℐ.card) < i := by
            have : i.val ≤ k.val := not_lt.mp h1
            exact not_lt.mpr (by change i.val ≤ k.val + 1; omega)
          have hne_i : (⟨k.val + 1, by have := Fin.lt_def.mp h3; have := j.isLt; omega⟩ :
              Fin ℐ.card) ≠ i := by
            have : i.val ≤ k.val := not_lt.mp h1
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hle_j : (⟨k.val + 1, by have := Fin.lt_def.mp h3; have := j.isLt; omega⟩ :
              Fin ℐ.card) ≤ j := by
            have : k.val < j.val := Fin.lt_def.mp h3; exact by change k.val + 1 ≤ j.val; omega
          simp only [hnotlt, hne_i, hle_j, ↓reduceIte, Nat.add_sub_cancel]
        · simp only [h3, ↓reduceDIte, moveBefore_apply]
          have hgt_j : j < k := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h2)
          have hnotle : ¬ k ≤ j := not_le.mpr hgt_j
          have hne_i : k ≠ i := ne_of_gt (lt_trans hij hgt_j)
          simp only [h1, hne_i, hnotle, ↓reduceIte]
  have hpos_symm : ∀ k : Fin ℐ.card, σ'.symm (σ k) = pos k := fun k => by
    rw [← hσ'_pos k, Equiv.symm_apply_apply]
  -- Compute `exposedPart σ' (pos k)` for every `k`
  have hbef_pos : ∀ k : Fin ℐ.card,
      beforeSet σ' (pos k) =
        if k < i then beforeSet σ k
        else if k = j then beforeSet σ i
        else if k < j then insert (σ j : RealInterval) (beforeSet σ k)
        else beforeSet σ k := by
    intro k
    ext I
    rw [mem_beforeSet]
    have hlhs : (∃ a : Fin ℐ.card, a < pos k ∧ (σ' a : RealInterval) = I) ↔
        ∃ m : Fin ℐ.card, pos m < pos k ∧ (σ m : RealInterval) = I := by
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨σ.symm (σ' a), ?_, by simp⟩
        rw [← hpos_symm]; simpa using ha
      · rintro ⟨m, hm, rfl⟩
        exact ⟨pos m, hm, congrArg Subtype.val (hσ'_pos m)⟩
    rw [hlhs]
    split_ifs with h1 h2 h3
    · rw [mem_beforeSet]
      refine exists_congr fun m => and_congr_left fun _ => ?_
      dsimp only [pos]
      have hki : k.val < i.val := Fin.lt_def.mp h1
      by_cases hm1 : m < i
      · simp [hm1, h1]
      · simp only [hm1, ↓reduceIte]
        have hmi : i.val ≤ m.val := not_lt.mp hm1
        have hnotmk : ¬ m < k := not_lt.mpr (le_trans (le_of_lt h1) (not_lt.mp hm1))
        simp only [hnotmk, iff_false, not_lt]
        split_ifs
        · exact Fin.le_def.mpr (by omega)
        · exact Fin.le_def.mpr (by change k.val ≤ m.val + 1; omega)
        · exact Fin.le_def.mpr (by omega)
    · rw [h2, mem_beforeSet]
      refine exists_congr fun m => and_congr_left fun _ => ?_
      dsimp only [pos]
      have hnotji : ¬ j < i := not_lt.mpr (le_of_lt hij)
      simp only [hnotji, ↓reduceIte]
      by_cases hm1 : m < i
      · simp [hm1]
      · simp only [hm1, ↓reduceIte, iff_false, not_lt]
        have hmi : i.val ≤ m.val := not_lt.mp hm1
        split_ifs
        · exact Fin.le_def.mpr (by omega)
        · exact Fin.le_def.mpr (by change i.val ≤ m.val + 1; omega)
        · exact Fin.le_def.mpr (by omega)
    · rw [Finset.mem_insert, mem_beforeSet]
      have hik : i.val ≤ k.val := not_lt.mp h1
      have hkj : k.val < j.val := Fin.lt_def.mp h3
      constructor
      · rintro ⟨m, hm, rfl⟩
        by_cases hmj : m = j
        · exact Or.inl (by rw [hmj])
        · right; refine ⟨m, ?_, rfl⟩
          dsimp only [pos] at hm
          simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte] at hm
          by_cases hm1 : m < i
          · exact lt_of_lt_of_le hm1 (not_lt.mp h1)
          · simp only [hm1, hmj, ↓reduceIte] at hm
            by_cases hm3 : m < j
            · simp only [hm3, ↓reduceDIte] at hm
              exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hm; simp only at this; omega)
            · simp only [hm3, ↓reduceDIte] at hm
              have : j.val ≤ m.val := not_lt.mp hm3
              have := Fin.lt_def.mp hm; simp only at this; omega
      · rintro (rfl | ⟨m, hmk, rfl⟩)
        · refine ⟨j, ?_, rfl⟩
          dsimp only [pos]
          have hnotji : ¬ j < i := not_lt.mpr (le_of_lt hij)
          simp only [hnotji, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          exact Fin.lt_def.mpr (by simp; omega)
        · refine ⟨m, ?_, rfl⟩
          have hmj : m < j := lt_trans hmk h3
          have hmj_ne : m ≠ j := ne_of_lt hmj
          dsimp only [pos]
          simp only [h1, h2, h3, hmj_ne, hmj, ↓reduceIte, ↓reduceDIte]
          by_cases hm1 : m < i
          · simp only [hm1, ↓reduceIte]
            exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hm1; simp only; omega)
          · simp only [hm1, ↓reduceIte]
            exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hmk; simp only; omega)
    · rw [mem_beforeSet]
      have hjk : j.val < k.val := by
        have h1' : j.val ≤ k.val := not_lt.mp h3
        have h2' : k.val ≠ j.val := fun h => h2 (Fin.ext h)
        omega
      refine exists_congr fun m => and_congr_left fun _ => ?_
      dsimp only [pos]
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      by_cases hm1 : m < i
      · simp [hm1]
      · simp only [hm1, ↓reduceIte]
        by_cases hmj : m = j
        · subst hmj; simp only [↓reduceIte]; constructor <;> intro _ <;>
            exact Fin.lt_def.mpr (by omega)
        · simp only [hmj, ↓reduceIte]
          by_cases hm3 : m < j
          · simp only [hm3, ↓reduceDIte]
            have hmv : m.val < j.val := Fin.lt_def.mp hm3
            constructor
            · intro _; exact Fin.lt_def.mpr (by omega)
            · intro _; exact Fin.lt_def.mpr (by change m.val + 1 < k.val; omega)
          · simp [hm3]
  -- Exposed parts of `σ'` at every `k ∉ {i, j}` coincide with `σ`!
  have hexp_same : ∀ k : Fin ℐ.card, k ≠ i → k ≠ j → exposedPart σ' (pos k) = exposedPart σ k := by
    intro k hki hkj
    rw [exposedPart_eq, exposedPart_eq, hσ'_pos k, hbef_pos k]
    by_cases h1 : k < i
    · simp [h1]
    · simp only [h1, hkj, ↓reduceIte]
      by_cases h3 : k < j
      · simp only [h3, ↓reduceIte]
        have hi_lt_k : i < k := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hki)
        have hi_bef : (σ i : RealInterval) ∈ beforeSet σ k :=
          (mem_beforeSet σ k).mpr ⟨i, hi_lt_k, rfl⟩
        have hcov_eq : coveredArea (insert (σ j : RealInterval) (beforeSet σ k)) =
            coveredArea (beforeSet σ k) := by
          ext x; simp only [mem_coveredArea, Finset.mem_insert]
          constructor
          · rintro ⟨K, rfl | hK, hx⟩
            · exact ⟨σ i, hi_bef, hsub_ji.subset hx⟩
            · exact ⟨K, hK, hx⟩
          · rintro ⟨K, hK, hx⟩; exact ⟨K, Or.inr hK, hx⟩
        rw [hcov_eq]
      · simp [h3]
  have hexp_j_old : exposedPart σ j = ∅ := by
    rw [exposedPart_eq, Set.sdiff_eq_empty]
    intro x hx
    exact mem_coveredArea.mpr ⟨σ i, (mem_beforeSet σ j).mpr ⟨i, hij, rfl⟩, hsub_ji.subset hx⟩
  have hexp_j_new : exposedPart σ' (pos j) = exposedPart σ i ∩ (σ j : RealInterval).toSet := by
    rw [exposedPart_eq, exposedPart_eq, hσ'_pos j, hbef_pos j]
    have hnotji : ¬ j < i := not_lt.mpr (le_of_lt hij)
    simp only [hnotji, ↓reduceIte]
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨hxj, hnot⟩ => ⟨⟨hsub_ji.subset hxj, hnot⟩, hxj⟩,
      fun ⟨⟨_, hnot⟩, hxj⟩ => ⟨hxj, hnot⟩⟩
  have hexp_i_new : exposedPart σ' (pos i) = exposedPart σ i \ (σ j : RealInterval).toSet := by
    rw [exposedPart_eq, exposedPart_eq, hσ'_pos i, hbef_pos i]
    have hnei : i ≠ j := ne_of_lt hij
    simp only [lt_irrefl, hnei, hij, ↓reduceIte]
    ext x
    simp only [Set.mem_sdiff, mem_coveredArea, Finset.mem_insert, exists_eq_or_imp, not_or]
    tauto
  -- Cost comparison via `ShiftedSuperadditive f`
  have hlen_split : intervalSetLength (exposedPart σ' (pos i)) +
      intervalSetLength (exposedPart σ' (pos j)) = intervalSetLength (exposedPart σ i) := by
    rw [hexp_i_new, hexp_j_new]
    have h := (gridOf ℐ).intervalSetLength_setOfMask_sdiff_add_inter
      (exposedDiffMask ℐ (σ i) (beforeSet σ i)) (intervalMask ℐ (σ j))
    rwa [setOfMask_exposedDiffMask (σ i).2 (beforeSet_subset σ i),
      ← exposedPart_eq, setOfMask_intervalMask_of_mem (σ j).2] at h
  have hcost_le : seqCost f σ' ≤ seqCost f σ := by
    have hreidx : seqCost f σ' =
        ∑ k : Fin ℐ.card, f (intervalSetLength (exposedPart σ' (pos k))) := by
      rw [seqCost_eq]
      refine Finset.sum_bij (fun a _ => σ.symm (σ' a)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => σ'.injective (σ.symm.injective h))
        (fun k _ => ⟨pos k, Finset.mem_univ _, by rw [hσ'_pos, Equiv.symm_apply_apply]⟩)
        (fun a _ => by rw [← hpos_symm]; simp)
    rw [hreidx, seqCost_eq]
    let S : Finset (Fin ℐ.card) := {i, j}
    rw [← Finset.sum_sdiff (Finset.subset_univ S), ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hrest : ∑ k ∈ Finset.univ \ S, f (intervalSetLength (exposedPart σ' (pos k))) =
        ∑ k ∈ Finset.univ \ S, f (intervalSetLength (exposedPart σ k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hnotS := (Finset.mem_sdiff.mp hk).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotS
      rw [hexp_same k hnotS.1 hnotS.2]
    rw [hrest]
    refine add_le_add_right ?_ _
    have hne_ij : i ≠ j := ne_of_lt hij
    rw [Finset.sum_pair hne_ij, Finset.sum_pair hne_ij, hexp_j_old, intervalSetLength_empty]
    have hsup := (shiftedSuperadditive_iff f).mp hf (intervalSetLength (exposedPart σ' (pos i)))
      (intervalSetLength (exposedPart σ' (pos j)))
      (intervalSetLength_nonneg _) (intervalSetLength_nonneg _)
    rw [hlen_split] at hsup
    linarith
  have hσ'_opt : IsOptimalOrdering f σ' := by
    rw [isOptimalOrdering_iff_eq_optCost] at hσ_opt ⊢
    exact le_antisymm (hσ_opt ▸ hcost_le) (optCost_le f σ')
  -- Strictly fewer inversions in `σ'`!
  have hinv_lt : (invSet σ').card < (invSet σ).card := by
    let mapInv : Fin ℐ.card × Fin ℐ.card → Fin ℐ.card × Fin ℐ.card :=
      fun p => (σ.symm (σ' p.1), σ.symm (σ' p.2))
    have hmaps : (invSet σ').image mapInv ⊂ invSet σ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨_, hp_lt, hp_sub⟩ := Finset.mem_filter.mp hp
        set a := σ.symm (σ' p.1)
        set b := σ.symm (σ' p.2)
        have ha_eq : σ a = σ' p.1 := Equiv.apply_symm_apply _ _
        have hb_eq : σ b = σ' p.2 := Equiv.apply_symm_apply _ _
        have hab_sub : IsProperSubinterval (σ b : RealInterval) (σ a : RealInterval) := by
          rwa [ha_eq, hb_eq]
        have hpos_lt : pos a < pos b := by
          have hp1 : pos a = p.1 := by rw [← hpos_symm, ha_eq, Equiv.symm_apply_apply]
          have hp2 : pos b = p.2 := by rw [← hpos_symm, hb_eq, Equiv.symm_apply_apply]
          rwa [hp1, hp2]
        have hab_lt : a < b := by
          by_contra hge; push Not at hge
          have hne_ab : a ≠ b := fun h => ne_of_lt hpos_lt (by rw [h])
          have hba : b < a := lt_of_le_of_ne hge hne_ab.symm
          -- The only pairs with `b < a` yet `pos a < pos b` have `a = j` and `i ≤ b < j`!
          have haj : a = j ∧ i ≤ b ∧ b < j := by
            dsimp only [pos] at hpos_lt
            by_cases hb1 : b < i
            · have ha1 : ¬ a < i := by
                intro ha1'; simp only [ha1', hb1, ↓reduceIte] at hpos_lt
                exact not_lt.mpr (le_of_lt hba) hpos_lt
              simp only [hb1, ha1, ↓reduceIte] at hpos_lt
              have hbi : b.val < i.val := Fin.lt_def.mp hb1
              have hba_v : b.val < a.val := Fin.lt_def.mp hba
              split_ifs at hpos_lt
              · have := Fin.lt_def.mp hpos_lt; omega
              · have h := Fin.lt_def.mp hpos_lt; change a.val + 1 < b.val at h; omega
              · have := Fin.lt_def.mp hpos_lt; omega
            · by_cases ha_j : a = j
              · refine ⟨ha_j, not_lt.mp hb1, ha_j ▸ hba⟩
              · have ha1 : ¬ a < i := fun h => hb1 (lt_trans hba h)
                have hb_j : b ≠ j := by
                  intro hbj
                  have hnot_aj : ¬ a < j := not_lt.mpr (hbj ▸ le_of_lt hba)
                  have hnot_ji : ¬ j < i := not_lt.mpr (le_of_lt hij)
                  simp only [ha1, ha_j, hnot_aj, hnot_ji, hbj, ↓reduceIte, ↓reduceDIte] at hpos_lt
                simp only [ha1, ha_j, hb1, hb_j, ↓reduceIte] at hpos_lt
                by_cases ha3 : a < j
                · have hb3 : b < j := lt_trans hba ha3
                  simp only [ha3, hb3, ↓reduceDIte] at hpos_lt
                  have h1 := Fin.lt_def.mp hpos_lt; have h2 := Fin.lt_def.mp hba
                  simp only at h1; omega
                · simp only [ha3, ↓reduceDIte] at hpos_lt
                  by_cases hb3 : b < j
                  · simp only [hb3, ↓reduceDIte] at hpos_lt
                    have : j.val < a.val :=
                      Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp ha3) (Ne.symm ha_j))
                    have : b.val < j.val := Fin.lt_def.mp hb3
                    have h1 := Fin.lt_def.mp hpos_lt; simp only at h1; omega
                  · simp only [hb3, ↓reduceDIte] at hpos_lt
                    exact absurd hpos_lt (not_lt.mpr (le_of_lt hba))
          obtain ⟨haj_eq, hib, hbj⟩ := haj
          rw [haj_eq] at hab_sub
          rcases eq_or_lt_of_le hib with hib_eq | hib_lt
          · rw [← hib_eq] at hab_sub
            have h1 := hab_sub.length_lt
            have h2 := hsub_ji.length_lt
            linarith
          · have hbi_inv : (i, b) ∈ invSet σ :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hib_lt, hab_sub.trans hsub_ji⟩
            have hle := hmin_len (i, b) hbi_inv
            linarith [hab_sub.length_lt]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab_lt, hab_sub⟩
      · intro heq
        have hmem_im : (i, j) ∈ (invSet σ').image mapInv := heq.symm ▸ hij_mem
        obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem_im
        obtain ⟨_, hp_lt, _⟩ := Finset.mem_filter.mp hp
        have hp1 : p.1 = pos i := by
          have := congrArg Prod.fst hp_eq; dsimp only [mapInv] at this
          rw [← hpos_symm, ← this, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        have hp2 : p.2 = pos j := by
          have := congrArg Prod.snd hp_eq; dsimp only [mapInv] at this
          rw [← hpos_symm, ← this, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rw [hp1, hp2] at hp_lt
        dsimp only [pos] at hp_lt
        have hnotji : ¬ j < i := not_lt.mpr (le_of_lt hij)
        have hneij : i ≠ j := ne_of_lt hij
        simp only [lt_irrefl, hneij, hij, hnotji, ↓reduceIte] at hp_lt
        have := Fin.lt_def.mp hp_lt; dsimp at this; omega
    have hinj : Set.InjOn mapInv (invSet σ') := by
      intro p _ q _ h
      exact Prod.ext (σ'.injective (σ.symm.injective (congrArg Prod.fst h)))
        (σ'.injective (σ.symm.injective (congrArg Prod.snd h)))
    calc (invSet σ').card = ((invSet σ').image mapInv).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ < (invSet σ).card := Finset.card_lt_card hmaps
  have hle_min := hσ_min σ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'_opt⟩)
  omega

/-! ### Lemma 8 (`lem:sup-add-subset`): `|ℰ'_sup| ≤ 2n^2` and `O(n^3)` computation -/

/-- The finite set `ℰ'_sup ⊆ ℰ_ℐ` of non-empty exposed parts appearing in orderings where no
interval precedes any of its proper subintervals. -/
noncomputable def supAddExposedPartsFinset (ℐ : Finset RealInterval) : Finset (Set ℝ) := by
  classical
  exact (exposedPartsFinset ℐ).filter fun E =>
    ∃ σ : Ordering ℐ, NoIntervalBeforeProperSubinterval σ ∧
      ∃ k : Fin ℐ.card, exposedPart σ k = E

theorem mem_supAddExposedPartsFinset {ℐ : Finset RealInterval} {E : Set ℝ} :
    E ∈ supAddExposedPartsFinset ℐ ↔
      E.Nonempty ∧ ∃ σ : Ordering ℐ, NoIntervalBeforeProperSubinterval σ ∧
        ∃ k : Fin ℐ.card, exposedPart σ k = E := by
  classical
  simp only [supAddExposedPartsFinset, Finset.mem_filter, mem_exposedPartsFinset, mem_exposedParts]
  constructor
  · rintro ⟨⟨hne, _⟩, h⟩; exact ⟨hne, h⟩
  · rintro ⟨hne, σ, hno, k, rfl⟩; exact ⟨⟨hne, σ, k, rfl⟩, σ, hno, k, rfl⟩

/-- The finite set of proper subintervals of `J` belonging to `ℐ`. -/
noncomputable def properSubintervals (ℐ : Finset RealInterval) (J : RealInterval) :
    Finset RealInterval := by
  classical
  exact ℐ.filter fun K => IsProperSubinterval K J

theorem mem_properSubintervals {ℐ : Finset RealInterval} {J K : RealInterval} :
    K ∈ properSubintervals ℐ J ↔ K ∈ ℐ ∧ IsProperSubinterval K J := by
  classical
  simp only [properSubintervals, Finset.mem_filter]

/-- Unique characterization of every `E ∈ ℰ'_sup` from its span `[s, t)`:
`E = [s, t) \ C({K ∈ ℐ | K ⊂ [s, t)})`. -/
theorem supAddExposed_eq_span_sdiff_properSubs {ℐ : Finset RealInterval} {E : Set ℝ}
    (hE : E ∈ supAddExposedPartsFinset ℐ) {cs : List RealInterval}
    (hcs : IsIntervalDecomposition E cs) (hcs_ne : cs ≠ []) :
    let s := (cs[0]'(List.length_pos_of_ne_nil hcs_ne)).startPt
    let t :=
      (cs[cs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hcs_ne) Nat.zero_lt_one)).endPt
    s < t ∧
    s ∈ endpointsFinset ℐ ∧
    t ∈ endpointsFinset ℐ ∧
    ∀ hst : s < t,
      let J : RealInterval := ⟨s, t, hst⟩
      E = J.toSet \ coveredArea (properSubintervals ℐ J) := by
  classical
  obtain ⟨_, σ, hno, k, rfl⟩ := mem_supAddExposedPartsFinset.mp hE
  have hlen_pos : 0 < cs.length := List.length_pos_of_ne_nil hcs_ne
  set c0 := cs[0]'hlen_pos
  set clast := cs[cs.length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one)
  have hst : c0.startPt < clast.endPt := by
    by_cases h1 : cs.length = 1
    · have heq : clast = c0 := by
        dsimp only [clast, c0]; congr 1; omega
      rw [heq]; exact c0.lt
    · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 (cs.length - 1) hlen_pos
        (by omega) (by omega)
      linarith [c0.lt, clast.lt]
  -- Endpoints of `E` belong to `endpointsFinset ℐ` via `gridOf ℐ`
  let g := gridOf ℐ
  let M := exposedDiffMask ℐ (σ k) (beforeSet σ k)
  have hEM : exposedPart σ k = g.setOfMask M := by
    rw [exposedPart_eq, setOfMask_exposedDiffMask (σ k).2 (beforeSet_subset σ k)]
  have hc0_mem : c0 ∈ cs := List.getElem_mem hlen_pos
  have hclast_mem : clast ∈ cs := List.getElem_mem (Nat.sub_lt hlen_pos Nat.zero_lt_one)
  have hs_ep : c0.startPt ∈ endpointsFinset ℐ := by
    have h0_in : c0.startPt ∈ g.setOfMask M := hEM ▸ hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
    obtain ⟨cell, hcell_M, h0_cell⟩ := g.mem_setOfMask.mp h0_in
    have hcell_sub : (g.cellInterval cell).toSet ⊆ exposedPart σ k := fun x hx =>
      hEM.symm ▸ g.mem_setOfMask.mpr ⟨cell, hcell_M, hx⟩
    have hle : c0.startPt ≤ (g.cellInterval cell).startPt := by
      obtain ⟨C, hC, hxC⟩ := hcs.mem_iff.mp (hcell_sub (g.cellInterval cell).startPt_mem)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
      rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hpos_idx
      · exact hxC.1
      · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 idx hlen_pos hidx hpos_idx
        linarith [c0.lt, hxC.1]
    have heq : c0.startPt = (g.cellInterval cell).startPt := le_antisymm hle h0_cell.1
    rw [heq]
    exact mem_gridOf_pts.mp (List.getElem_mem _)
  have ht_ep : clast.endPt ∈ endpointsFinset ℐ := by
    have hMne : M.Nonempty := by
      have h0_in : c0.startPt ∈ g.setOfMask M := hEM ▸ hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
      obtain ⟨cell, hcell_M, _⟩ := g.mem_setOfMask.mp h0_in
      exact ⟨cell, hcell_M⟩
    let cmax := M.max' hMne
    have hcmax_M : cmax ∈ M := Finset.max'_mem M hMne
    have hcmax_sub : (g.cellInterval cmax).toSet ⊆ exposedPart σ k := fun x hx =>
      hEM.symm ▸ g.mem_setOfMask.mpr ⟨cmax, hcmax_M, hx⟩
    have hle1 : (g.cellInterval cmax).endPt ≤ clast.endPt := by
      by_contra hgt; push Not at hgt
      -- Check a point inside `g.cellInterval cmax` past `clast.endPt`
      have hmid_in : (max (g.cellInterval cmax).startPt clast.endPt +
          (g.cellInterval cmax).endPt) / 2 ∈ (g.cellInterval cmax).toSet := by
        constructor
        · linarith [le_max_left (g.cellInterval cmax).startPt clast.endPt,
            max_lt (g.cellInterval cmax).lt hgt]
        · linarith [max_lt (g.cellInterval cmax).lt hgt]
      obtain ⟨C, hC, hxC⟩ := hcs.mem_iff.mp (hcmax_sub hmid_in)
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
      have hC_end_le : cs[idx].endPt ≤ clast.endPt := by
        rcases eq_or_lt_of_le (show idx ≤ cs.length - 1 by omega) with heq | hlt_i
        · have : cs[idx]'hidx = clast := by dsimp only [clast]; congr 1
          rw [this]
        · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) idx (cs.length - 1) hidx
            (by omega) hlt_i
          linarith [clast.lt]
      linarith [hxC.2, le_max_right (g.cellInterval cmax).startPt clast.endPt,
        max_lt (g.cellInterval cmax).lt hgt]
    have hle2 : clast.endPt ≤ (g.cellInterval cmax).endPt := by
      by_contra hlt; push Not at hlt
      let y := (max clast.startPt (g.cellInterval cmax).endPt + clast.endPt) / 2
      have hy_clast : y ∈ clast.toSet :=
        ⟨by dsimp only [y]; linarith [le_max_left clast.startPt (g.cellInterval cmax).endPt,
           max_lt clast.lt hlt],
         by dsimp only [y]; linarith [max_lt clast.lt hlt]⟩
      have hy_M : y ∈ g.setOfMask M := hEM ▸ hcs.mem_iff.mpr ⟨clast, hclast_mem, hy_clast⟩
      obtain ⟨cell, hcell_M, hy_cell⟩ := g.mem_setOfMask.mp hy_M
      have hcell_le : (g.cellInterval cell).endPt ≤ (g.cellInterval cmax).endPt := by
        have hgl : g.pts.length = (gridOf ℐ).pts.length := rfl
        exact g.getElem_le_getElem
          (by have := lt_of_lt_of_eq cell.isLt (EndpointGrid.numCells_eq _); omega)
          (by have := lt_of_lt_of_eq cmax.isLt (EndpointGrid.numCells_eq _); omega)
          (by have := Finset.le_max' M cell hcell_M; omega)
      have hy_gt : (g.cellInterval cmax).endPt < y := by
        dsimp only [y]; linarith [le_max_right clast.startPt (g.cellInterval cmax).endPt,
          max_lt clast.lt hlt]
      linarith [hy_cell.2]
    have heq : clast.endPt = (g.cellInterval cmax).endPt := le_antisymm hle2 hle1
    rw [heq]
    exact mem_gridOf_pts.mp (List.getElem_mem _)
  refine ⟨hst, hs_ep, ht_ep, fun _ => ?_⟩
  let J : RealInterval := ⟨c0.startPt, clast.endPt, hst⟩
  have hJ_sub_I : J.toSet ⊆ (σ k : RealInterval).toSet := by
    rw [RealInterval.toSet_subset_iff]
    have h1 := exposedPart_subset σ k (hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩)
    have h2 : clast.endPt ≤ (σ k : RealInterval).endPt :=
      ((RealInterval.toSet_subset_iff clast (σ k)).mp fun x hx =>
        exposedPart_subset σ k (hcs.mem_iff.mpr ⟨clast, hclast_mem, hx⟩)).2
    exact ⟨h1.1, h2⟩
  ext x
  rw [Set.mem_sdiff]
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := hcs.mem_iff.mp hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
    have hx_J : x ∈ J.toSet := by
      constructor
      · rcases eq_or_lt_of_le (Nat.zero_le idx) with rfl | hpos_idx
        · exact hxC.1
        · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) 0 idx hlen_pos hidx hpos_idx
          linarith [c0.lt, hxC.1]
      · rcases eq_or_lt_of_le (show idx ≤ cs.length - 1 by omega) with heq | hlt_i
        · have : cs[idx]'hidx = clast := by dsimp only [clast]; congr 1
          change x < clast.endPt
          rw [← this]; exact hxC.2
        · have hpw := (List.pairwise_iff_getElem.mp hcs.pairwise) idx (cs.length - 1) hidx
            (by omega) hlt_i
          linarith [hxC.2, clast.lt]
    refine ⟨hx_J, fun hcov => ?_⟩
    obtain ⟨K, hK_filt, hxK⟩ := mem_coveredArea.mp hcov
    obtain ⟨hK_ℐ, hK_sub_J⟩ := mem_properSubintervals.mp hK_filt
    have hK_sub_I : IsProperSubinterval K (σ k) :=
      hK_sub_J.of_subset hJ_sub_I
    have hK_bef : K ∈ beforeSet σ k := by
      let idxK := σ.symm ⟨K, hK_ℐ⟩
      have hne : idxK ≠ k := fun h => by
        have hEq : K = (σ k : RealInterval) := by
          have := congrArg (fun a => (σ a : RealInterval)) h
          simpa [idxK] using this
        exact ((isProperSubinterval_iff _ _).mp hK_sub_I).2.2 hEq
      have hlt : idxK < k := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact h
        · exfalso; apply hno k idxK h
          simpa [idxK] using hK_sub_I
      exact (mem_beforeSet σ k).mpr ⟨idxK, hlt, by simp [idxK]⟩
    rw [exposedPart_eq] at hx
    exact hx.2 (mem_coveredArea.mpr ⟨K, hK_bef, hxK⟩)
  · rintro ⟨hxJ, hnot_sub⟩
    rw [exposedPart_eq]
    refine ⟨hJ_sub_I hxJ, fun hcov => ?_⟩
    obtain ⟨K, hK_bef, hxK⟩ := mem_coveredArea.mp hcov
    have hK_ℐ : K ∈ ℐ := beforeSet_subset σ k hK_bef
    have hs_not_K : c0.startPt ∉ K.toSet := fun h => by
      have hs_exp := hcs.mem_iff.mpr ⟨c0, hc0_mem, c0.startPt_mem⟩
      rw [exposedPart_eq] at hs_exp
      exact hs_exp.2 (mem_coveredArea.mpr ⟨K, hK_bef, h⟩)
    have hKs_gt : c0.startPt < K.startPt := by
      by_contra hle; push Not at hle
      exact hs_not_K ⟨hle, lt_of_le_of_lt hxJ.1 hxK.2⟩
    have hKe_le : K.endPt ≤ clast.endPt := by
      by_contra hgt; push Not at hgt
      let y := (max clast.startPt K.startPt + clast.endPt) / 2
      have hK_lt_end : K.startPt < clast.endPt := lt_of_le_of_lt hxK.1 hxJ.2
      have hy_clast : y ∈ clast.toSet :=
        ⟨by dsimp only [y]; linarith [le_max_left clast.startPt K.startPt,
           max_lt clast.lt hK_lt_end],
         by dsimp only [y]; linarith [max_lt clast.lt hK_lt_end]⟩
      have hy_K : y ∈ K.toSet :=
        ⟨by dsimp only [y]; linarith [le_max_right clast.startPt K.startPt,
           max_lt clast.lt hK_lt_end],
         by dsimp only [y]; linarith [max_lt clast.lt hK_lt_end, hgt]⟩
      have hy_exp := hcs.mem_iff.mpr ⟨clast, hclast_mem, hy_clast⟩
      rw [exposedPart_eq] at hy_exp
      exact hy_exp.2 (mem_coveredArea.mpr ⟨K, hK_bef, hy_K⟩)
    have hK_sub_J : IsProperSubinterval K J :=
      (isProperSubinterval_iff K J).mpr ⟨le_of_lt hKs_gt, hKe_le, fun h => by
        have := congrArg RealInterval.startPt h; dsimp only [J] at this; linarith⟩
    exact hnot_sub (mem_coveredArea.mpr ⟨K, mem_properSubintervals.mpr ⟨hK_ℐ, hK_sub_J⟩, hxK⟩)

/-- Cardinality bound of **Lemma 8 (`lem:sup-add-subset`)**:
`|ℰ'_sup| ≤ 2 · |ℐ|^2` (`O(n^2)`). -/
theorem card_supAddExposedPartsFinset_le (ℐ : Finset RealInterval) :
    (supAddExposedPartsFinset ℐ).card ≤ 2 * ℐ.card ^ 2 := by
  classical
  let ep := endpointsFinset ℐ
  let pairs := (ep ×ˢ ep).filter fun p : ℝ × ℝ => p.1 < p.2
  have hcard_pairs : pairs.card ≤ 2 * ℐ.card ^ 2 := by
    have hdisj : Disjoint pairs ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; linarith
    have hswap : ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1).card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_p, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp_p
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        obtain ⟨hq_p, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq_p
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    have hsub : pairs ∪ ((ep ×ˢ ep).filter fun p : ℝ × ℝ => p.2 < p.1) ⊆ ep ×ˢ ep :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hswap, Finset.card_product] at hle
    have hep := card_endpointsFinset_le ℐ
    nlinarith
  refine le_trans ?_ hcard_pairs
  let spanOf (E : Set ℝ) : ℝ × ℝ :=
    if h : E ∈ supAddExposedPartsFinset ℐ then
      let hex := exists_intervalDecomposition_of_mem_exposedParts
        (mem_exposedPartsFinset.mp (Finset.mem_filter.mp h).1)
      let cs := hex.choose
      if hne : cs ≠ [] then
        ((cs[0]'(List.length_pos_of_ne_nil hne)).startPt,
         (cs[cs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).endPt)
      else (0, 0)
    else (0, 0)
  refine Finset.card_le_card_of_injOn spanOf ?_ ?_
  · intro E hE
    have hE' : E ∈ supAddExposedPartsFinset ℐ := hE
    dsimp only [spanOf]
    simp only [hE', ↓reduceDIte]
    set hex := exists_intervalDecomposition_of_mem_exposedParts
      (mem_exposedPartsFinset.mp (Finset.mem_filter.mp hE').1)
    set cs := hex.choose
    have hcs : IsIntervalDecomposition E cs := hex.choose_spec
    have hne : cs ≠ [] := by
      intro hemp
      have hEne := (mem_supAddExposedPartsFinset.mp hE').1
      rw [hcs.union_eq, hemp] at hEne; simp at hEne
    split_ifs with hne_sp
    · obtain ⟨hst, hs_ep, ht_ep, _⟩ := supAddExposed_eq_span_sdiff_properSubs hE' hcs hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs_ep, ht_ep⟩, hst⟩
    · exact absurd hne hne_sp
  · intro E₁ hE₁ E₂ hE₂ heq
    have h1 : E₁ ∈ supAddExposedPartsFinset ℐ := hE₁
    have h2 : E₂ ∈ supAddExposedPartsFinset ℐ := hE₂
    dsimp only [spanOf] at heq
    simp only [h1, h2, ↓reduceDIte] at heq
    set hex₁ := exists_intervalDecomposition_of_mem_exposedParts
      (mem_exposedPartsFinset.mp (Finset.mem_filter.mp h1).1)
    set hex₂ := exists_intervalDecomposition_of_mem_exposedParts
      (mem_exposedPartsFinset.mp (Finset.mem_filter.mp h2).1)
    have hne₁ : hex₁.choose ≠ [] := by
      intro hemp; have hEne := (mem_supAddExposedPartsFinset.mp h1).1
      rw [hex₁.choose_spec.union_eq, hemp] at hEne; simp at hEne
    have hne₂ : hex₂.choose ≠ [] := by
      intro hemp; have hEne := (mem_supAddExposedPartsFinset.mp h2).1
      rw [hex₂.choose_spec.union_eq, hemp] at hEne; simp at hEne
    split_ifs at heq
    obtain ⟨hst₁, _, _, hchar₁⟩ := supAddExposed_eq_span_sdiff_properSubs h1 hex₁.choose_spec hne₁
    obtain ⟨hst₂, _, _, hchar₂⟩ := supAddExposed_eq_span_sdiff_properSubs h2 hex₂.choose_spec hne₂
    have hs_eq : (hex₁.choose[0]'(List.length_pos_of_ne_nil hne₁)).startPt =
        (hex₂.choose[0]'(List.length_pos_of_ne_nil hne₂)).startPt := congrArg Prod.fst heq
    have ht_eq : (hex₁.choose[hex₁.choose.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne₁)
        Nat.zero_lt_one)).endPt =
        (hex₂.choose[hex₂.choose.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne₂)
        Nat.zero_lt_one)).endPt := congrArg Prod.snd heq
    rw [hchar₁ hst₁, hchar₂ hst₂]
    have hJeq : (⟨(hex₁.choose[0]'(List.length_pos_of_ne_nil hne₁)).startPt,
        (hex₁.choose[hex₁.choose.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne₁)
          Nat.zero_lt_one)).endPt, hst₁⟩ : RealInterval) =
        ⟨(hex₂.choose[0]'(List.length_pos_of_ne_nil hne₂)).startPt,
         (hex₂.choose[hex₂.choose.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne₂)
          Nat.zero_lt_one)).endPt, hst₂⟩ := RealInterval.ext hs_eq ht_eq
    rw [hJeq]


end Papers.arxiv_2604_24237
