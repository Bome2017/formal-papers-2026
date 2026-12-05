module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_00693.OrderedPartitionDefs
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound

/-!
# Strict-Chain Bijection and Ordered Bell Enumeration of Fubini Rankings

This module connects ordered set partitions of a finite type `ι` to endpoint-inclusive strict
chains in `[∅, Finset.univ]` (`PosetChain.strictChainFinsetsIcc`), derives the exact ordered Bell
enumeration `(fubiniRankings n).card = Nat.orderedBell n`, and verifies the 13 length-3 Fubini
rankings from Figure 1 and Section 2 examples of `arXiv:2603.00693v1`.

## Main declarations

- `Papers.arxiv_2603_00693.orderedPartitionEquivStrictChain`: bijection between ordered set
  partitions of `ι` and strict chains from `∅` to `Finset.univ`.
- `Papers.arxiv_2603_00693.card_fubiniRankings`: exact enumeration
  `(fubiniRankings n).card = Nat.orderedBell n` (`Lemma 2.2`).
- `Papers.arxiv_2603_00693.fubiniRankings_witness_fin3`: verification of all `13` length-`3`
  Fubini rankings (`Figure 1`) and the length-`6` examples.

## Source correspondence

- `Final.tex` & `13_Fubini_Rankings_of_Length3.tex`
  (`arXiv:2603.00693v1`):
  - Figure 1 (`\label{fig:Fubini ex}`, `13_Fubini_Rankings_of_Length3.tex`):
    `fubiniRankings_witness_fin3`.
  - Lemma 2.2:
    `orderedPartitionEquivStrictChain`, `card_fubiniRankings`.
  - Section 2 Examples (`L362–L365`, `L376–L379`): `fubiniRankings_witness_fin3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00693

private theorem list_eq_of_pairwise_ssubset_of_toFinset_eq {ι : Type*} [DecidableEq ι]
    {l₁ l₂ : List (Finset ι)} (h₁ : l₁.Pairwise (· ⊂ ·)) (h₂ : l₂.Pairwise (· ⊂ ·))
    (heq : l₁.toFinset = l₂.toFinset) : l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (h₁.imp fun h ↦ h.ne) (h₂.imp fun h ↦ h.ne)).2 fun x ↦ by
    simp only [← List.mem_toFinset, heq]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ (h1.trans h2).false.elim) h₁ h₂

private def prefixUnionsAux' {ι : Type*} [DecidableEq ι] (acc : Finset ι) :
    List (Finset ι) → List (Finset ι)
  | [] => []
  | B :: rest => (acc ∪ B) :: prefixUnionsAux' (acc ∪ B) rest

private lemma prefixUnionsAux'_eq_cons {ι : Type*} [DecidableEq ι] (acc B : Finset ι)
    (rest : List (Finset ι)) :
    prefixUnionsAux' acc (B :: rest) = (acc ∪ B) :: prefixUnionsAux' (acc ∪ B) rest :=
  rfl

private lemma prefixUnions_eq_toFinset {ι : Type*} [DecidableEq ι] (L : List (Finset ι)) :
    BooleanChain.prefixUnions L = (prefixUnionsAux' ∅ L).toFinset := by
  rw [BooleanChain.prefixUnions_def]
  congr 1
  suffices h : ∀ (acc : Finset ι) (l : List (Finset ι)),
      BooleanChain.prefixUnionsAux acc l = prefixUnionsAux' acc l by
    exact h ∅ L
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons B rest ih => exact congrArg (_ :: ·) (ih (acc ∪ B))

private theorem prefixUnionsAux_sub_and_ssubset {ι : Type*} [DecidableEq ι]
    (acc : Finset ι) (L : List (Finset ι)) (hne : ∀ B ∈ L, B.Nonempty)
    (hpw : L.Pairwise Disjoint) (hd : ∀ B ∈ L, Disjoint acc B) :
    (prefixUnionsAux' acc L).Pairwise (· ⊂ ·) ∧
      ∀ X ∈ prefixUnionsAux' acc L, acc ⊂ X ∧ X ⊆ acc ∪ L.foldr (· ∪ ·) ∅ := by
  induction L generalizing acc with
  | nil => simp [prefixUnionsAux']
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hBr, hpw'⟩
    have hne' := fun C hC ↦ hne C (List.mem_cons_of_mem B hC)
    have hd' := fun C hC ↦ Finset.disjoint_union_left.mpr
      ⟨hd C (List.mem_cons_of_mem B hC), hBr C hC⟩
    have hB_ne : B.Nonempty := hne B (List.mem_cons_self ..)
    have hB_disj : Disjoint acc B := hd B (List.mem_cons_self ..)
    have hacc_lt : acc ⊂ acc ∪ B := by
      obtain ⟨x, hxB⟩ := hB_ne
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
        fun h ↦ Finset.disjoint_left.mp hB_disj (h ▸ Finset.mem_union_right acc hxB) hxB⟩
    rcases ih (acc ∪ B) hne' hpw' hd' with ⟨ih_pw, ih_sub⟩
    refine ⟨List.pairwise_cons.mpr ⟨fun X hX ↦ (ih_sub X hX).1, ih_pw⟩, ?_⟩
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hXr
    · exact ⟨hacc_lt, Finset.union_subset_union Finset.Subset.rfl Finset.subset_union_left⟩
    · rcases ih_sub X hXr with ⟨h1, h2⟩
      exact ⟨hacc_lt.trans h1, by simpa only [List.foldr_cons, Finset.union_assoc] using h2⟩

private theorem prefixUnions_mem_last {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {L : List (Finset ι)} (hfold : L.foldr (· ∪ ·) ∅ = S) (hL : L ≠ []) :
    S ∈ BooleanChain.prefixUnions L := by
  rw [prefixUnions_eq_toFinset, List.mem_toFinset, ← hfold]
  suffices h : ∀ (acc : Finset ι) (l : List (Finset ι)), l ≠ [] →
      acc ∪ l.foldr (· ∪ ·) ∅ ∈ prefixUnionsAux' acc l by
    simpa using h ∅ L hL
  intro acc l hl
  induction l generalizing acc with
  | nil => exact (hl rfl).elim
  | cons B rest ih =>
    cases rest with
    | nil => simp [prefixUnionsAux']
    | cons C cs =>
      exact List.mem_cons_of_mem _ (by
        simpa only [List.foldr_cons, Finset.union_assoc] using
          ih (acc ∪ B) (List.cons_ne_nil C cs))

private theorem chainList_proof_irrel {ι : Type*} [DecidableEq ι]
    {S₁ S₂ : Finset (Finset ι)} (h₁ : IsChain (· ⊆ ·) (S₁ : Set (Finset ι)))
    (h₂ : IsChain (· ⊆ ·) (S₂ : Set (Finset ι))) (heq : S₁ = S₂) :
    BooleanChain.chainList S₁ h₁ = BooleanChain.chainList S₂ h₂ := by
  subst heq
  rfl

/-- Equivalence between ordered set partitions of a finite type `ι` and endpoint-inclusive
strict chains in `[∅, Finset.univ]` (`PosetChain.strictChainFinsetsIcc`). -/
noncomputable def orderedPartitionEquivStrictChain (ι : Type*) [Fintype ι] [DecidableEq ι] :
    {L : List (Finset ι) // BooleanChain.IsOrderedPartition Finset.univ L} ≃
      {C // C ∈ PosetChain.strictChainFinsetsIcc (∅ : Finset ι) Finset.univ} where
  toFun L := ⟨insert ∅ (BooleanChain.prefixUnions L.1), by
    rcases L with ⟨L, hne, hpw, hfold⟩
    have haux := prefixUnionsAux_sub_and_ssubset ∅ L hne hpw fun _ _ ↦ Finset.disjoint_empty_left _
    have hchain_pre : IsChain (· < ·)
        ((BooleanChain.prefixUnions L : Finset (Finset ι)) : Set (Finset ι)) := by
      intro X hX Y hY hne_xy
      rw [Finset.mem_coe, prefixUnions_eq_toFinset, List.mem_toFinset] at hX hY
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl ((List.pairwise_iff_getElem.mp haux.1) i j hi hj hij)
      · exact (hne_xy rfl).elim
      · exact Or.inr ((List.pairwise_iff_getElem.mp haux.1) j i hj hi hji)
    have hchain : IsChain (· < ·)
        ((insert (∅ : Finset ι) (BooleanChain.prefixUnions L) : Finset (Finset ι)) :
          Set (Finset ι)) := by
      rw [Finset.coe_insert]
      exact hchain_pre.insert fun X hX _ ↦ Or.inl (by
        rw [Finset.mem_coe, prefixUnions_eq_toFinset, List.mem_toFinset] at hX
        exact (haux.2 X hX).1)
    refine PosetChain.mem_strictChainFinsetsIcc.mpr ⟨fun X hX ↦ ?_, hchain,
      Finset.mem_insert_self _ _, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Finset.empty_subset _, Finset.subset_univ _⟩
    · by_cases hnil : L = []
      · have hfold_nil : ([] : List (Finset ι)).foldr (· ∪ ·) ∅ = Finset.univ := hnil ▸ hfold
        have huniv : (Finset.univ : Finset ι) = ∅ := hfold_nil.symm
        change (Finset.univ : Finset ι) ∈ insert (∅ : Finset ι) (BooleanChain.prefixUnions L)
        rw [huniv]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (prefixUnions_mem_last Finset.univ hfold hnil)⟩
  invFun C := ⟨((BooleanChain.chainList (C.1.erase ∅) (by
      have hlt := (PosetChain.mem_strictChainFinsetsIcc.mp C.2).2.1
      exact (BooleanChain.isChain_subset_iff_lt.mpr
        (hlt.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))))).map
      (BooleanChain.chainBlockAt C.1)), by
    rcases PosetChain.mem_strictChainFinsetsIcc.mp C.2 with ⟨_, hc_lt, _, hunivC⟩
    have hc : IsChain (· ⊆ ·) (C.1 : Set (Finset ι)) :=
      BooleanChain.isChain_subset_iff_lt.mpr hc_lt
    let C' := C.1.erase ∅
    have hc' : IsChain (· ⊆ ·) (C' : Set (Finset ι)) :=
      hc.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_map.mp hB with ⟨X, hX, rfl⟩
      have hXC' : X ∈ C' := (BooleanChain.mem_chainList hc').mp hX
      have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hXC').1
      exact BooleanChain.chainBlockAt_nonempty hc hXne
    · rw [List.pairwise_map]
      exact (BooleanChain.chainList_pairwise_ssubset C' hc').imp_of_mem fun {X Y} hX hY hXY ↦
        BooleanChain.disjoint_chainBlockAt_of_ne hc
          (Finset.erase_subset _ _ ((BooleanChain.mem_chainList hc').mp hX))
          (Finset.erase_subset _ _ ((BooleanChain.mem_chainList hc').mp hY)) hXY.ne
    · have hbi_eq : C.1.biUnion (BooleanChain.chainBlockAt C.1) = Finset.univ := by
        rw [BooleanChain.biUnion_chainBlockAt_eq_chainMax ⟨Finset.univ, hunivC⟩ hc,
          BooleanChain.chainMax_eq_of_mem ⟨Finset.univ, hunivC⟩ hunivC
            fun _ _ ↦ Finset.subset_univ _]
      ext a
      rw [foldr_union_mem_iff]
      simp only [List.mem_map, BooleanChain.mem_chainList, Finset.mem_erase]
      constructor
      · rintro ⟨B, ⟨X, ⟨_, hXC⟩, rfl⟩, haB⟩
        exact Finset.mem_univ a
      · intro ha
        have ha' : a ∈ C.1.biUnion (BooleanChain.chainBlockAt C.1) := hbi_eq.symm ▸ ha
        rcases Finset.mem_biUnion.mp ha' with ⟨X, hXC, haX⟩
        have hXne : X ≠ ∅ := fun h ↦ by
          subst h
          have : a ∈ (∅ : Finset ι) := BooleanChain.chainBlockAt_subset C.1 ∅ haX
          exact Finset.notMem_empty a this
        exact ⟨_, ⟨X, ⟨hXne, hXC⟩, rfl⟩, haX⟩⟩
  left_inv L := by
    rcases L with ⟨L, hne, hpw, hfold⟩
    ext1
    dsimp only
    have haux := prefixUnionsAux_sub_and_ssubset ∅ L hne hpw fun _ _ ↦ Finset.disjoint_empty_left _
    have hnot_empty : (∅ : Finset ι) ∉ BooleanChain.prefixUnions L := by
      rw [prefixUnions_eq_toFinset, List.mem_toFinset]
      intro hmem
      exact (Finset.not_ssubset_empty _) (haux.2 ∅ hmem).1
    have herase : (insert (∅ : Finset ι) (BooleanChain.prefixUnions L)).erase ∅ =
        BooleanChain.prefixUnions L := Finset.erase_insert hnot_empty
    have hpw_pre : (prefixUnionsAux' ∅ L).Pairwise (· ⊂ ·) := haux.1
    have hchain : IsChain (· ⊆ ·)
        ((BooleanChain.prefixUnions L : Finset (Finset ι)) : Set (Finset ι)) := by
      intro X hX Y hY hne_xy
      rw [Finset.mem_coe, prefixUnions_eq_toFinset, List.mem_toFinset] at hX hY
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hY
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inl ((List.pairwise_iff_getElem.mp hpw_pre) i j hi hj hij).le
      · exact (hne_xy rfl).elim
      · exact Or.inr ((List.pairwise_iff_getElem.mp hpw_pre) j i hj hi hji).le
    have hlist_eq : BooleanChain.chainList (BooleanChain.prefixUnions L) hchain =
        prefixUnionsAux' ∅ L :=
      list_eq_of_pairwise_ssubset_of_toFinset_eq
        (BooleanChain.chainList_pairwise_ssubset _ hchain) hpw_pre (by
          rw [BooleanChain.chainList_toFinset, prefixUnions_eq_toFinset])
    rw [chainList_proof_irrel _ hchain herase, hlist_eq]
    have hblock : ∀ (acc : Finset ι) (l : List (Finset ι)) (P : Finset (Finset ι)),
        (∀ B ∈ l, B.Nonempty) → l.Pairwise Disjoint → (∀ B ∈ l, Disjoint acc B) →
        (∀ X ∈ prefixUnionsAux' acc l, X ∈ P) →
        (∀ Y ∈ P, Y ∉ prefixUnionsAux' acc l → Y ⊆ acc) →
        (acc = ∅ ∨ acc ∈ P) →
        (prefixUnionsAux' acc l).map (BooleanChain.chainBlockAt P) = l := by
      intro acc l P hne_l hpw_l hd_l hsub_l hprev_l hacc_l
      induction l generalizing acc with
      | nil => rfl
      | cons B rest ih =>
        rcases List.pairwise_cons.mp hpw_l with ⟨hBr, hpw'⟩
        have hne' := fun C hC ↦ hne_l C (List.mem_cons_of_mem B hC)
        have hd' := fun C hC ↦ Finset.disjoint_union_left.mpr
          ⟨hd_l C (List.mem_cons_of_mem B hC), hBr C hC⟩
        have hhead : BooleanChain.chainBlockAt P (acc ∪ B) = B := by
          ext a
          rw [BooleanChain.mem_chainBlockAt]
          refine ⟨fun ⟨ha, hnot⟩ ↦ (Finset.mem_union.mp ha).resolve_left fun ha_acc ↦ ?_,
            fun haB ↦ ⟨Finset.mem_union_right acc haB, fun Y hYP hlt haY ↦ ?_⟩⟩
          · refine hnot acc (hacc_l.resolve_left ?_) ?_ ha_acc
            · rintro rfl; exact Finset.notMem_empty a ha_acc
            · obtain ⟨x, hxB⟩ := hne_l B (List.mem_cons_self ..)
              exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦
                Finset.disjoint_left.mp (hd_l B (List.mem_cons_self ..))
                  (h ▸ Finset.mem_union_right acc hxB) hxB⟩
          · have hrest := prefixUnionsAux_sub_and_ssubset (acc ∪ B) rest hne' hpw' hd'
            have hYn : Y ∉ prefixUnionsAux' acc (B :: rest) := by
              intro hYin
              rcases List.mem_cons.mp hYin with rfl | hYr
              · exact lt_irrefl _ hlt
              · exact hlt.not_ge (hrest.2 Y hYr).1.le
            exact Finset.disjoint_left.mp (hd_l B (List.mem_cons_self ..))
              (hprev_l Y hYP hYn haY) haB
        rw [prefixUnionsAux'_eq_cons, List.map_cons, hhead]
        congr 1
        refine ih (acc ∪ B) hne' hpw' hd'
          (fun X hX ↦ hsub_l X (List.mem_cons_of_mem _ hX)) ?_
          (Or.inr (hsub_l (acc ∪ B) (List.mem_cons_self ..)))
        intro Y hYP hYn
        by_cases hYeq : Y = acc ∪ B
        · exact hYeq.le
        · exact (hprev_l Y hYP (by simp [prefixUnionsAux', hYeq, hYn])).trans
            Finset.subset_union_left
    exact hblock ∅ L (insert ∅ (BooleanChain.prefixUnions L)) hne hpw
      (fun _ _ ↦ Finset.disjoint_empty_left _)
      (fun X hX ↦ Finset.mem_insert_of_mem
        (prefixUnions_eq_toFinset L ▸ List.mem_toFinset.mpr hX))
      (fun Y hYP hYn ↦ by
        rcases Finset.mem_insert.mp hYP with rfl | hYU
        · exact Finset.Subset.rfl
        · exact (hYn (List.mem_toFinset.mp (prefixUnions_eq_toFinset L ▸ hYU))).elim)
      (Or.inl rfl)
  right_inv C := by
    rcases C with ⟨C, hCmem⟩
    ext1
    dsimp only
    rcases PosetChain.mem_strictChainFinsetsIcc.mp hCmem with ⟨_, hc_lt, h0C, _⟩
    have hc : IsChain (· ⊆ ·) (C : Set (Finset ι)) := BooleanChain.isChain_subset_iff_lt.mpr hc_lt
    let C' := C.erase ∅
    have hc' : IsChain (· ⊆ ·) (C' : Set (Finset ι)) :=
      hc.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    have haux : ∀ (acc : Finset ι) (A : List (Finset ι)),
        A.Pairwise (· ⊂ ·) → (∀ Z ∈ A, acc ⊆ Z) → (∀ Y ∈ C, Y ∉ A → Y ⊆ acc) →
        prefixUnionsAux' acc (A.map (BooleanChain.chainBlockAt C)) = A := by
      intro acc A hApw hAacc hAcov
      induction A generalizing acc with
      | nil => rfl
      | cons X rest ih =>
        rcases List.pairwise_cons.mp hApw with ⟨hXlt, hpw'⟩
        have haccX : acc ⊆ X := hAacc X (List.mem_cons_self ..)
        have hstep : acc ∪ BooleanChain.chainBlockAt C X = X := by
          ext a
          simp only [Finset.mem_union, BooleanChain.mem_chainBlockAt]
          refine ⟨fun h ↦ h.elim (fun ha ↦ haccX ha) (·.1), fun haX ↦ ?_⟩
          by_cases ha : a ∈ acc
          · exact Or.inl ha
          · refine Or.inr ⟨haX, fun Y hYC hYX haY ↦ ha (hAcov Y hYC ?_ haY)⟩
            simp only [List.mem_cons, not_or]
            exact ⟨hYX.ne, fun hr ↦ (hYX.trans (hXlt Y hr)).false⟩
        rw [List.map_cons, prefixUnionsAux'_eq_cons, hstep]
        congr 1
        refine ih X hpw' (fun Z hZ ↦ (hXlt Z hZ).le) fun Y hYC hYn ↦ ?_
        by_cases hYX : Y = X
        · exact hYX.le
        · exact (hAcov Y hYC (by simp [hYX, hYn])).trans haccX
    have hpre := haux ∅ (BooleanChain.chainList C' hc')
      (BooleanChain.chainList_pairwise_ssubset C' hc')
      (fun _ _ ↦ Finset.empty_subset _)
      (fun Y hYC hYn ↦ by
        by_cases hY0 : Y = ∅
        · exact hY0.le
        · exfalso
          exact hYn ((BooleanChain.mem_chainList hc').mpr (Finset.mem_erase.mpr ⟨hY0, hYC⟩)))
    rw [prefixUnions_eq_toFinset, hpre, BooleanChain.chainList_toFinset,
      Finset.insert_erase h0C]

/-- **Fubini number enumeration (Eq. 2 / Lemma 2.2)**: the number of Fubini rankings with `n`
competitors equals the `n`-th ordered Bell number `Nat.orderedBell n`. -/
theorem card_fubiniRankings (n : ℕ) : (fubiniRankings n).card = Nat.orderedBell n := by
  have heq1 : (fubiniRankings n).card =
      Fintype.card {α : Fin n → Fin n // IsFubiniRanking α} := by
    rw [fubiniRankings_def, Fintype.card_subtype]
  rw [heq1, Fintype.card_congr ((fubiniEquivOrderedPartition n).trans
      (orderedPartitionEquivStrictChain (Fin n))), Fintype.card_subtype]
  have hfilt : Finset.univ.filter
      (· ∈ PosetChain.strictChainFinsetsIcc (∅ : Finset (Fin n)) Finset.univ) =
      PosetChain.strictChainFinsetsIcc (∅ : Finset (Fin n)) Finset.univ := by
    ext C; simp
  rw [hfilt, PosetChain.card_strictChainFinsetsIcc_finset_univ, Fintype.card_fin]

/-! ### Section 2 witnesses and Figure 1 enumeration for `n = 3` -/

/-- Figure 1 (`arXiv:2603.00693v1`, Section 1): there are exactly `13` Fubini rankings of
length `3`, and every entry in the explicit list `[(1,2,3), (1,3,2), (2,1,3), (3,1,2), (2,3,1),
(3,2,1), (1,1,3), (1,3,1), (3,1,1), (1,2,2), (2,1,2), (2,2,1), (1,1,1)]` (0-indexed) satisfies
`IsFubiniRanking`, while `(5,1,2,5,3,1)` (`![4,0,1,4,2,0]`) does not and `(5,1,5,2,2,2)`
(`![4,0,4,1,1,1]`) does (with ordered partition `[{1}, {3, 4, 5}, {0, 2}]`). -/
theorem fubiniRankings_witness_fin3 :
    (fubiniRankings 3).card = 13 ∧
      fubiniRankings 3 =
        {![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0],
         ![0, 0, 2], ![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0],
         ![0, 0, 0]} ∧
      ¬ IsFubiniRanking (![1, 0, 0] : Fin 3 → Fin 3) ∧
      ¬ IsFubiniRanking (![4, 0, 1, 4, 2, 0] : Fin 6 → Fin 6) ∧
      IsFubiniRanking (![4, 0, 4, 1, 1, 1] : Fin 6 → Fin 6) ∧
      orderedPartitionOfFubini (![4, 0, 4, 1, 1, 1] : Fin 6 → Fin 6) =
        [{1}, {3, 4, 5}, {0, 2}] := by
  refine ⟨by rw [card_fubiniRankings, Nat.orderedBell_three], ?_, by decide, by decide, by decide,
    ?_⟩
  · ext α
    rw [mem_fubiniRankings]
    fin_cases α <;> decide
  · let α : Fin 6 → Fin 6 := ![4, 0, 4, 1, 1, 1]
    have hdr : distinctRanksList α = [0, 1, 4] := by
      have hperm : (distinctRanksList α).Perm ([0, 1, 4] : List (Fin 6)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_distinctRanksList α) (by decide)).2 fun r ↦ ?_
        rw [mem_distinctRanksList]
        fin_cases r <;> decide
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) (by decide)
    rw [orderedPartitionOfFubini_def, hdr]
    decide

end Papers.arxiv_2603_00693
