module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_13585.KlrStageClaims

/-!
# Stage Exit-Sequence Bijection, Stage Proposition, and Step Expansion (`arXiv:2610.13585v1`)

Formalizes `LeafPoolInv`, `lemma_FR_exit_seqs`, `prop_stage`, and one-step `LeafExpansion`
lemmas `stageStep_leafExpansion_F` and
`stageStep_leafExpansion_R` for `KLR=_EMLR.tex` (`L702-781`).
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section StageExitsAndProp

/-- Pool invariant on a list of disjoint active stage leaves: distinct prefix-free relative
words, duplicate-free assignment positions, nonnegative `dotNu` capitals, and pairwise
disjoint cylinders. -/
def LeafPoolInv (leaves : List StageLeaf) : Prop :=
  (leaves.map Prod.fst).Nodup ∧
    (∀ l₁ ∈ leaves, ∀ l₂ ∈ leaves, l₁.1 <+: l₂.1 → l₁ = l₂) ∧
    (∀ l ∈ leaves, (assignPos l.2.1).Nodup ∧ 0 ≤ l.2.2) ∧
    (∀ l₁ ∈ leaves, ∀ l₂ ∈ leaves, l₁ ≠ l₂ → Disjoint (assignCyl l₁.2.1) (assignCyl l₂.2.1))

lemma leafPoolInv_def (leaves : List StageLeaf) :
    LeafPoolInv leaves =
      ((leaves.map Prod.fst).Nodup ∧
        (∀ l₁ ∈ leaves, ∀ l₂ ∈ leaves, l₁.1 <+: l₂.1 → l₁ = l₂) ∧
        (∀ l ∈ leaves, (assignPos l.2.1).Nodup ∧ 0 ≤ l.2.2) ∧
        (∀ l₁ ∈ leaves, ∀ l₂ ∈ leaves, l₁ ≠ l₂ →
          Disjoint (assignCyl l₁.2.1) (assignCyl l₂.2.1))) := by rfl

private lemma isPrefix_or_of_prefix_same {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  have ha' := List.prefix_iff_eq_take.mp ha
  have hb' := List.prefix_iff_eq_take.mp hb
  rcases le_total a.length b.length with h | h
  · left
    rw [List.prefix_iff_eq_take]
    conv_rhs => rw [hb', List.take_take, Nat.min_eq_left h]
    exact ha'
  · right
    rw [List.prefix_iff_eq_take]
    conv_rhs => rw [ha', List.take_take, Nat.min_eq_left h]
    exact hb'

lemma leafPoolInv_perm {L₁ L₂ : List StageLeaf} (hp : L₁.Perm L₂) (hL : LeafPoolInv L₂) :
    LeafPoolInv L₁ :=
  ⟨(hp.map Prod.fst).nodup_iff.mpr hL.1,
    fun l₁ h₁ l₂ h₂ hpf ↦ hL.2.1 l₁ (hp.mem_iff.mp h₁) l₂ (hp.mem_iff.mp h₂) hpf,
    fun l hl ↦ hL.2.2.1 l (hp.mem_iff.mp hl),
    fun l₁ h₁ l₂ h₂ hne ↦ hL.2.2.2 l₁ (hp.mem_iff.mp h₁) l₂ (hp.mem_iff.mp h₂) hne⟩

lemma leafPoolInv_of_perm_append {L A B : List StageLeaf} (hL : LeafPoolInv L)
    (hp : L.Perm (A ++ B)) : LeafPoolInv A ∧ LeafPoolInv B := by
  have hnd : ((A ++ B).map Prod.fst).Nodup := (hp.map Prod.fst).symm.nodup_iff.mpr hL.1
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨⟨hnd.1, ?_, ?_, ?_⟩, ⟨hnd.2.1, ?_, ?_, ?_⟩⟩ <;>
    intro l₁ h₁
  · intro l₂ h₂ hpf
    exact hL.2.1 l₁ (hp.mem_iff.mpr (List.mem_append_left _ h₁))
      l₂ (hp.mem_iff.mpr (List.mem_append_left _ h₂)) hpf
  · exact hL.2.2.1 l₁ (hp.mem_iff.mpr (List.mem_append_left _ h₁))
  · intro l₂ h₂ hne
    exact hL.2.2.2 l₁ (hp.mem_iff.mpr (List.mem_append_left _ h₁))
      l₂ (hp.mem_iff.mpr (List.mem_append_left _ h₂)) hne
  · intro l₂ h₂ hpf
    exact hL.2.1 l₁ (hp.mem_iff.mpr (List.mem_append_right _ h₁))
      l₂ (hp.mem_iff.mpr (List.mem_append_right _ h₂)) hpf
  · exact hL.2.2.1 l₁ (hp.mem_iff.mpr (List.mem_append_right _ h₁))
  · intro l₂ h₂ hne
    exact hL.2.2.2 l₁ (hp.mem_iff.mpr (List.mem_append_right _ h₁))
      l₂ (hp.mem_iff.mpr (List.mem_append_right _ h₂)) hne

lemma leafPoolInv_bind_list {xs : List StageLeaf} {L : StageLeaf → List StageLeaf}
    {E : StageLeaf → List BetEmit} (hxs : LeafPoolInv xs)
    (hsub : ∀ r ∈ xs, LeafExpansion r (L r) (E r)) :
    LeafPoolInv (xs.flatMap L) ∧
      (⋃ l ∈ xs.flatMap L, assignCyl l.2.1) = ⋃ r ∈ xs, assignCyl r.2.1 := by
  have hnd_xs : xs.Nodup := List.Nodup.of_map Prod.fst hxs.1
  have hpair : xs.Pairwise (Function.onFun List.Disjoint fun r ↦ (L r).map Prod.fst) := by
    refine (List.nodup_iff_pairwise_ne.mp hnd_xs).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne ↦ ?_
    intro u hu₁ hu₂
    obtain ⟨l₁, hl₁, heq₁⟩ := List.mem_map.mp hu₁
    obtain ⟨l₂, hl₂, heq₂⟩ := List.mem_map.mp hu₂
    have hp₁ : r₁.1 <+: u := heq₁ ▸ (hsub r₁ hr₁).mem_leaves_prefix hl₁
    have hp₂ : r₂.1 <+: u := heq₂ ▸ (hsub r₂ hr₂).mem_leaves_prefix hl₂
    rcases isPrefix_or_of_prefix_same hp₁ hp₂ with h12 | h21
    · exact hne (hxs.2.1 r₁ hr₁ r₂ hr₂ h12)
    · exact hne (hxs.2.1 r₂ hr₂ r₁ hr₁ h21).symm
  have hnd_map : ((xs.flatMap L).map Prod.fst).Nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    exact ⟨fun r hr ↦ (hsub r hr).prefix_leaves_eq.1, hpair⟩
  refine ⟨⟨hnd_map, ?_, ?_, ?_⟩, ?_⟩
  · intro l₁ hl₁ l₂ hl₂ hpf
    obtain ⟨r₁, hr₁, hl₁'⟩ := List.mem_flatMap.mp hl₁
    obtain ⟨r₂, hr₂, hl₂'⟩ := List.mem_flatMap.mp hl₂
    have hp₁ : r₁.1 <+: l₂.1 := ((hsub r₁ hr₁).mem_leaves_prefix hl₁').trans hpf
    have hp₂ : r₂.1 <+: l₂.1 := (hsub r₂ hr₂).mem_leaves_prefix hl₂'
    have hr_eq : r₁ = r₂ := by
      rcases isPrefix_or_of_prefix_same hp₁ hp₂ with h12 | h21
      · exact hxs.2.1 r₁ hr₁ r₂ hr₂ h12
      · exact (hxs.2.1 r₂ hr₂ r₁ hr₁ h21).symm
    subst hr_eq
    exact (hsub r₁ hr₁).prefix_leaves_eq.2 l₁ hl₁' l₂ hl₂' hpf
  · intro l hl
    obtain ⟨r, hr, hl'⟩ := List.mem_flatMap.mp hl
    have hp := (hsub r hr).mem_leaves_props (hxs.2.2.1 r hr).1 (hxs.2.2.1 r hr).2 hl'
    exact ⟨hp.2.2.2, hp.2.1⟩
  · intro l₁ hl₁ l₂ hl₂ hne
    obtain ⟨r₁, hr₁, hl₁'⟩ := List.mem_flatMap.mp hl₁
    obtain ⟨r₂, hr₂, hl₂'⟩ := List.mem_flatMap.mp hl₂
    by_cases hreq : r₁ = r₂
    · subst hreq
      exact (hsub r₁ hr₁).disjoint_assignCyl_leaves
        (hxs.2.2.1 r₁ hr₁).1 (hxs.2.2.1 r₁ hr₁).2 l₁ hl₁' l₂ hl₂' hne
    · have href₁ := ((hsub r₁ hr₁).mem_leaves_props
        (hxs.2.2.1 r₁ hr₁).1 (hxs.2.2.1 r₁ hr₁).2 hl₁').2.2.1
      have href₂ := ((hsub r₂ hr₂).mem_leaves_props
        (hxs.2.2.1 r₂ hr₂).1 (hxs.2.2.1 r₂ hr₂).2 hl₂').2.2.1
      exact Disjoint.mono href₁.assignCyl_subset href₂.assignCyl_subset
        (hxs.2.2.2 r₁ hr₁ r₂ hr₂ hreq)
  · ext α
    simp only [Set.mem_iUnion, List.mem_flatMap, exists_prop]
    constructor
    · rintro ⟨l, ⟨r, hr, hlr⟩, hα⟩
      refine ⟨r, hr, ?_⟩
      rw [← (hsub r hr).biUnion_assignCyl_leaves]
      exact Set.mem_iUnion₂.mpr ⟨l, hlr, hα⟩
    · rintro ⟨r, hr, hα⟩
      rw [← (hsub r hr).biUnion_assignCyl_leaves] at hα
      obtain ⟨l, hlr, hαl⟩ := Set.mem_iUnion₂.mp hα
      exact ⟨l, ⟨r, hr, hlr⟩, hαl⟩

private lemma perm_append_four_local {α : Type*} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  rw [List.append_assoc, List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right d List.perm_append_comm

private lemma flatMap_fst_append_snd_perm {α β γ : Type*} (xs : List α)
    (f : α → List β × List β × γ) :
    (xs.flatMap fun x ↦ (f x).1 ++ (f x).2.1).Perm
      ((xs.map f).flatMap Prod.fst ++ (xs.map f).flatMap (fun r ↦ r.2.1)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons]
    exact (List.Perm.append_left _ ih).trans (perm_append_four_local _ _ _ _).symm

private lemma eq_sdiff_and_eq_inter_of_union_disjoint {α : Type*} {A B C E : Set α}
    (hun : A ∪ B = C) (hdisj : Disjoint A E) (hsub : B ⊆ E) :
    A = C \ E ∧ B = C ∩ E := by
  refine ⟨Set.ext fun x ↦ ⟨fun hx ↦ ⟨hun ▸ Or.inl hx, Set.disjoint_left.mp hdisj hx⟩, ?_⟩,
      Set.ext fun x ↦ ⟨fun hx ↦ ⟨hun ▸ Or.inr hx, hsub hx⟩, ?_⟩⟩
  · rintro ⟨hxC, hxE⟩
    rcases hun.symm.subset hxC with hxA | hxB
    · exact hxA
    · exact False.elim (hxE (hsub hxB))
  · rintro ⟨hxC, hxE⟩
    rcases hun.symm.subset hxC with hxA | hxB
    · exact False.elim (Set.disjoint_left.mp hdisj hxA hxE)
    · exact hxB

private lemma biUnion_append_assignCyl (a b : List StageLeaf) :
    (⋃ l ∈ a ++ b, assignCyl l.2.1) =
      (⋃ l ∈ a, assignCyl l.2.1) ∪ (⋃ l ∈ b, assignCyl l.2.1) := by
  ext α
  simp only [Set.mem_iUnion, List.mem_append, Set.mem_union, exists_prop]
  exact ⟨fun ⟨l, hl, hα⟩ ↦ hl.elim (fun h ↦ Or.inl ⟨l, h, hα⟩) (fun h ↦ Or.inr ⟨l, h, hα⟩),
    fun h ↦ h.elim (fun ⟨l, h, hα⟩ ↦ ⟨l, Or.inl h, hα⟩) (fun ⟨l, h, hα⟩ ↦ ⟨l, Or.inr h, hα⟩)⟩

private lemma bool_not_eq_false_elim {v : Bool} (h : (!v) = v) : False := by
  cases v <;> simp at h

private lemma stageF_leaf_split (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) {f : StageLeaf} (hf : f ∈ stageFMinus c capF capR n) (hnn : 0 ≤ f.2.2) :
    let e_n := encAssign (stageWord c capF capR n)
    let res := phaseFOnLeaf e_n (stageAnchor c).length f
    (⋃ l ∈ res.1, assignCyl l.2.1) = assignCyl f.2.1 \ assignCyl e_n ∧
      (⋃ l ∈ res.2.1, assignCyl l.2.1) = assignCyl f.2.1 ∩ assignCyl e_n := by
  intro e_n res
  have hexp := phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign (stageWord c capF capR n))
    (stageAnchor c).length hnn
  have hun_f : (⋃ l ∈ res.1, assignCyl l.2.1) ∪ (⋃ l ∈ res.2.1, assignCyl l.2.1) =
      assignCyl f.2.1 :=
    (biUnion_append_assignCyl res.1 res.2.1).symm.trans hexp.biUnion_assignCyl_leaves
  by_cases hc : AssignConsistent f.2.1 e_n
  · have hclF := claim_cl_F c hF hFR n hf
    have hdisj : Disjoint (⋃ l ∈ res.1, assignCyl l.2.1) (assignCyl e_n) := by
      rw [Set.disjoint_left]
      intro α hα1 hα2
      obtain ⟨f', hf', hαf'⟩ := Set.mem_iUnion₂.mp hα1
      dsimp only [res] at hf'
      rw [phaseFOnLeaf_of_consistent hc] at hf'
      set missing := (e_n.drop (stageAnchor c).length).filter (fun pb ↦ !hasPos f.2.1 pb.1)
      obtain ⟨j, hj, hfa', _⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 f' hf'
      have hmem1 : (missing[j].1, !missing[j].2) ∈ f'.2.1 := by
        rw [hfa']; exact List.mem_append_right _ (List.mem_singleton_self _)
      have hmem2 : missing[j] ∈ e_n :=
        (List.drop_sublist _ _).subset (List.mem_filter.mp (List.getElem_mem hj)).1
      have h1 := mem_assignCyl_iff.mp hαf' _ hmem1
      have h2 := mem_assignCyl_iff.mp hα2 _ hmem2
      exact bool_not_eq_false_elim (h1.symm.trans h2)
    have hsub : (⋃ l ∈ res.2.1, assignCyl l.2.1) ⊆ assignCyl e_n := by
      intro α hα
      obtain ⟨fPlus, hfPlus, hαf⟩ := Set.mem_iUnion₂.mp hα
      obtain ⟨fp, hfp_eq, _, href_fp, _, _⟩ := hclF.2.2.1 hc
      rw [hfp_eq, List.mem_singleton] at hfPlus
      subst hfPlus
      exact href_fp.assignCyl_subset hαf
    exact eq_sdiff_and_eq_inter_of_union_disjoint hun_f hdisj hsub
  · have hnc := (claim_cl_F c hF hFR n hf).1 hc
    change res = ([f], [], []) at hnc
    rw [hnc]
    have hdisj := disjoint_assignCyl_of_not_assignConsistent hc
    refine ⟨?_, ?_⟩
    · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact hdisj.sdiff_eq_left.symm
    · simp only [List.not_mem_nil, Set.iUnion_false, Set.iUnion_empty]
      exact hdisj.inter_eq.symm

private lemma stageFMinus_pool_and_union (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageFMinus c capF capR n) ∧
      (⋃ f ∈ stageFMinus c capF capR n, assignCyl f.2.1) =
        assignCyl (stringAssign c) \ ⋃ i < n, paperEncoding.set (stageWord c capF capR i) := by
  let s := stageAnchor c
  induction n with
  | zero =>
    rw [stageFMinus_zero]
    refine ⟨⟨by simp, fun l₁ h₁ l₂ h₂ _ ↦ by
        rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂],
        fun l hl ↦ by
          rw [List.mem_singleton.mp hl]
          exact ⟨nodup_assignPos_stringAssign c, by rw [stageNuF_def]; positivity⟩,
        fun l₁ h₁ l₂ h₂ hne ↦ by
          rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂] at hne
          exact absurd rfl hne⟩, ?_⟩
    simp
  | succ n ih =>
    rcases ih with ⟨hpool, hunion⟩
    let s_n := stageWord c capF capR n
    let e_n := encAssign s_n
    let fStep : StageLeaf → List StageLeaf :=
      fun f ↦ (phaseFOnLeaf e_n s.length f).1 ++ (phaseFOnLeaf e_n s.length f).2.1
    have hbind := leafPoolInv_bind_list (L := fStep)
      (E := fun f ↦ (phaseFOnLeaf e_n s.length f).2.2) hpool fun f hf ↦
      phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (hpool.2.2.1 f hf).2
    have hperm : ((stageFMinus c capF capR n).flatMap fStep).Perm
        (stageFPrime c capF capR n ++ stageFPlus c capF capR n) := by
      rw [stageFPrime_def, stageFPlus_def, stagePhaseF_def]
      exact flatMap_fst_append_snd_perm (stageFMinus c capF capR n) (phaseFOnLeaf e_n s.length)
    have hpool' := (leafPoolInv_of_perm_append hbind.1 hperm).1
    rw [← stageFMinus_succ] at hpool'
    refine ⟨hpool', ?_⟩
    have hprime_eq : (⋃ f' ∈ stageFPrime c capF capR n, assignCyl f'.2.1) =
        (⋃ f ∈ stageFMinus c capF capR n, assignCyl f.2.1) \ assignCyl e_n := by
      rw [stageFPrime_def, stagePhaseF_def]
      ext α
      simp only [Set.mem_iUnion, Set.mem_sdiff, List.mem_flatMap, List.mem_map, exists_prop]
      constructor
      · rintro ⟨f', ⟨res, ⟨f, hf, rfl⟩, hf'⟩, hα⟩
        have hs := (stageF_leaf_split c hF hFR n hf (hpool.2.2.1 f hf).2).1
        have hmem := hs.subset (Set.mem_iUnion₂.mpr ⟨f', hf', hα⟩)
        exact ⟨⟨f, hf, hmem.1⟩, hmem.2⟩
      · rintro ⟨⟨f, hf, hαf⟩, hαe⟩
        have hs := (stageF_leaf_split c hF hFR n hf (hpool.2.2.1 f hf).2).1
        obtain ⟨f', hf', hαf'⟩ := Set.mem_iUnion₂.mp (hs.symm.subset ⟨hαf, hαe⟩)
        exact ⟨f', ⟨phaseFOnLeaf e_n s.length f, ⟨f, hf, rfl⟩, hf'⟩, hαf'⟩
    rw [stageFMinus_succ, hprime_eq, hunion, Set.sdiff_sdiff]
    congr 1
    rw [← paperEncoding_set_eq_assignCyl s_n]
    ext α
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact Or.inl ⟨i, hi', h⟩
      · exact Or.inr h

private lemma stageFPlus_pool_and_union (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageFPlus c capF capR n) ∧
      (⋃ fPlus ∈ stageFPlus c capF capR n, assignCyl fPlus.2.1) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) := by
  let s := stageAnchor c
  let s_n := stageWord c capF capR n
  let e_n := encAssign s_n
  obtain ⟨hpool, hunion⟩ := stageFMinus_pool_and_union c hF hFR n
  let fStep : StageLeaf → List StageLeaf :=
    fun f ↦ (phaseFOnLeaf e_n s.length f).1 ++ (phaseFOnLeaf e_n s.length f).2.1
  have hbind := leafPoolInv_bind_list (L := fStep)
    (E := fun f ↦ (phaseFOnLeaf e_n s.length f).2.2) hpool fun f hf ↦
    phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (hpool.2.2.1 f hf).2
  have hperm : ((stageFMinus c capF capR n).flatMap fStep).Perm
      (stageFPrime c capF capR n ++ stageFPlus c capF capR n) := by
    rw [stageFPrime_def, stageFPlus_def, stagePhaseF_def]
    exact flatMap_fst_append_snd_perm (stageFMinus c capF capR n) (phaseFOnLeaf e_n s.length)
  refine ⟨(leafPoolInv_of_perm_append hbind.1 hperm).2, ?_⟩
  have hplus_eq : (⋃ fPlus ∈ stageFPlus c capF capR n, assignCyl fPlus.2.1) =
      (⋃ f ∈ stageFMinus c capF capR n, assignCyl f.2.1) ∩ assignCyl e_n := by
    rw [stageFPlus_def, stagePhaseF_def]
    ext α
    simp only [Set.mem_iUnion, Set.mem_inter_iff, List.mem_flatMap, List.mem_map, exists_prop]
    constructor
    · rintro ⟨fPlus, ⟨res, ⟨f, hf, rfl⟩, hfp⟩, hα⟩
      have hs := (stageF_leaf_split c hF hFR n hf (hpool.2.2.1 f hf).2).2
      have hmem := hs.subset (Set.mem_iUnion₂.mpr ⟨fPlus, hfp, hα⟩)
      exact ⟨⟨f, hf, hmem.1⟩, hmem.2⟩
    · rintro ⟨⟨f, hf, hαf⟩, hαe⟩
      have hs := (stageF_leaf_split c hF hFR n hf (hpool.2.2.1 f hf).2).2
      obtain ⟨fPlus, hfp, hαfp⟩ := Set.mem_iUnion₂.mp (hs.symm.subset ⟨hαf, hαe⟩)
      exact ⟨fPlus, ⟨phaseFOnLeaf e_n s.length f, ⟨f, hf, rfl⟩, hfp⟩, hαfp⟩
  rw [hplus_eq, hunion, ← paperEncoding_set_eq_assignCyl s_n]
  ext α
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨⟨hc, _⟩, hsn⟩ ↦ ⟨hc, hsn⟩, fun ⟨hc, hsn⟩ ↦ ⟨⟨hc, ?_⟩, hsn⟩⟩
  rintro ⟨i, hi, hsi⟩
  rw [stageWord_def] at hsn hsi
  have hdisj := paperEncoding.disjoint_of_disjoint_wordCylinder
    (disjoint_wordCylinder_stageMStr (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) hi.ne)
  exact Set.disjoint_left.mp hdisj hsi hsn

private lemma stageR_leaf_split (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) {r : StageLeaf} (hr : r ∈ stageRMinus c capF capR n) (hnn : 0 ≤ r.2.2) :
    let s := stageAnchor c
    let s_n := stageWord c capF capR n
    let e_n := encAssign s_n
    let res := phaseROnLeaf e_n s.length (encPos s) (s_n.getD s.length false) r
    (⋃ l ∈ res.1, assignCyl l.2.1) = assignCyl r.2.1 \ assignCyl e_n ∧
      (⋃ l ∈ res.2.1, assignCyl l.2.1) = assignCyl r.2.1 ∩ assignCyl e_n := by
  intro s s_n e_n res
  let vAnc := s_n.getD s.length false
  have hexp := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length
    (encPos s) vAnc hnn
  have hun_r : (⋃ l ∈ res.1, assignCyl l.2.1) ∪ (⋃ l ∈ res.2.1, assignCyl l.2.1) =
      assignCyl r.2.1 :=
    (biUnion_append_assignCyl res.1 res.2.1).symm.trans hexp.biUnion_assignCyl_leaves
  have hsn_ext := stageWord_ext (c := c) hF hFR n
  have hbit_eq : s_n.getD s.length false = s_n[s.length]'hsn_ext.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn_ext.2, Option.getD_some]
  have hs_take : s_n.take s.length = s := by
    obtain ⟨t, ht⟩ := hsn_ext.1
    dsimp only [s, s_n]
    rw [← ht, List.take_left' rfl]
  by_cases hc : AssignConsistent r.2.1 e_n
  · have hclR := claim_cl_R c hF hFR n hr
    have hdisj : Disjoint (⋃ l ∈ res.1, assignCyl l.2.1) (assignCyl e_n) := by
      rw [Set.disjoint_left]
      intro α hα1 hα2
      obtain ⟨r', hr', hαr'⟩ := Set.mem_iUnion₂.mp hα1
      dsimp only [res] at hr'
      rw [phaseROnLeaf_of_consistent hc] at hr'
      dsimp only at hr'
      set missing := (e_n.drop (s.length + 1)).filter (fun pb ↦ !hasPos r.2.1 pb.1)
      set rr := phaseRHighBranch r.1 r.2.1 r.2.2 missing
      obtain ⟨_, hr1_eq, _, _, _⟩ := phaseRHighBranch_eq r.1 r.2.1 r.2.2 missing
      have hmem_high : ∀ l ∈ rr.1, ∃ pb ∈ e_n, (pb.1, !pb.2) ∈ l.2.1 := fun l hl ↦ by
        rw [hr1_eq] at hl
        obtain ⟨j, hj, hfa, _⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 l hl
        refine ⟨missing[j], (List.drop_sublist _ _).subset
          (List.mem_filter.mp (List.getElem_mem hj)).1, ?_⟩
        rw [hfa]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      by_cases hp : encPos s ∈ assignPos rr.2.1.2.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hr'
        obtain ⟨pb, hpb_en, hpb_neg⟩ := hmem_high r' hr'
        have h1 := mem_assignCyl_iff.mp hαr' _ hpb_neg
        have h2 := mem_assignCyl_iff.mp hα2 _ hpb_en
        exact bool_not_eq_false_elim (h1.symm.trans h2)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp] at hr'
        rcases List.mem_append.mp hr' with hl | hsing
        · obtain ⟨pb, hpb_en, hpb_neg⟩ := hmem_high r' hl
          have h1 := mem_assignCyl_iff.mp hαr' _ hpb_neg
          have h2 := mem_assignCyl_iff.mp hα2 _ hpb_en
          exact bool_not_eq_false_elim (h1.symm.trans h2)
        · rw [List.mem_singleton.mp hsing] at hαr'
          have hmem1 : (encPos s, !vAnc) ∈ rr.2.1.2.1 ++ [(encPos s, !vAnc)] :=
            List.mem_append_right _ (List.mem_singleton_self _)
          have hmem2 : (encPos s, vAnc) ∈ e_n := by
            have h0 := mem_encAssign_iff.mpr ⟨s.length, hsn_ext.2, rfl, rfl⟩
            dsimp only [s_n, e_n, vAnc]
            rwa [hs_take, ← hbit_eq] at h0
          have h1 := mem_assignCyl_iff.mp hαr' _ hmem1
          have h2 := mem_assignCyl_iff.mp hα2 _ hmem2
          exact bool_not_eq_false_elim (h1.symm.trans h2)
    have hsub : (⋃ l ∈ res.2.1, assignCyl l.2.1) ⊆ assignCyl e_n := by
      intro α hα
      obtain ⟨rPlus, hrPlus, hαr⟩ := Set.mem_iUnion₂.mp hα
      by_cases hp : encPos s ∈ assignPos r.2.1
      · obtain ⟨_, rp, hrp_eq, href_rp, _⟩ := hclR.2.1 hc hp
        rw [hrp_eq, List.mem_singleton] at hrPlus
        subst hrPlus
        exact href_rp.assignCyl_subset hαr
      · obtain ⟨⟨rp, hrp_eq, href_rp, _⟩, _⟩ := hclR.2.2 hc hp
        rw [hrp_eq, List.mem_singleton] at hrPlus
        subst hrPlus
        exact href_rp.assignCyl_subset hαr
    exact eq_sdiff_and_eq_inter_of_union_disjoint hun_r hdisj hsub
  · have hnc := (claim_cl_R c hF hFR n hr).1 hc
    change res = ([r], [], []) at hnc
    rw [hnc]
    have hdisj := disjoint_assignCyl_of_not_assignConsistent hc
    refine ⟨?_, ?_⟩
    · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact hdisj.sdiff_eq_left.symm
    · simp only [List.not_mem_nil, Set.iUnion_false, Set.iUnion_empty]
      exact hdisj.inter_eq.symm

private lemma stageRMinus_pool_and_union (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageRMinus c capF capR n) ∧
      (⋃ r ∈ stageRMinus c capF capR n, assignCyl r.2.1) =
        assignCyl (stringAssign c) \ ⋃ i < n, paperEncoding.set (stageWord c capF capR i) := by
  have hR : 0 < capR := hF.trans_le hFR
  let s := stageAnchor c
  induction n with
  | zero =>
    rw [stageRMinus_zero]
    refine ⟨⟨by simp, fun l₁ h₁ l₂ h₂ _ ↦ by
        rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂],
        fun l hl ↦ by
          rw [List.mem_singleton.mp hl]
          exact ⟨nodup_assignPos_stringAssign c, by rw [stageNuR_def]; positivity⟩,
        fun l₁ h₁ l₂ h₂ hne ↦ by
          rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂] at hne
          exact absurd rfl hne⟩, ?_⟩
    simp
  | succ n ih =>
    rcases ih with ⟨hpool, hunion⟩
    let s_n := stageWord c capF capR n
    let e_n := encAssign s_n
    let vAnc := s_n.getD s.length false
    let rStep : StageLeaf → List StageLeaf := fun r ↦
      (phaseROnLeaf e_n s.length (encPos s) vAnc r).1 ++
        (phaseROnLeaf e_n s.length (encPos s) vAnc r).2.1
    have hbind := leafPoolInv_bind_list (L := rStep)
      (E := fun r ↦ (phaseROnLeaf e_n s.length (encPos s) vAnc r).2.2) hpool fun r hr ↦
      phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s) vAnc
        (hpool.2.2.1 r hr).2
    have hperm : ((stageRMinus c capF capR n).flatMap rStep).Perm
        (stageRPrime c capF capR n ++ stageRPlus c capF capR n) := by
      rw [stageRPrime_def, stageRPlus_def]
      dsimp only
      rw [stagePhaseR_def]
      exact flatMap_fst_append_snd_perm (stageRMinus c capF capR n)
        (phaseROnLeaf e_n s.length (encPos s) vAnc)
    have hpool' := (leafPoolInv_of_perm_append hbind.1 hperm).1
    rw [← stageRMinus_succ] at hpool'
    refine ⟨hpool', ?_⟩
    have hprime_eq : (⋃ r' ∈ stageRPrime c capF capR n, assignCyl r'.2.1) =
        (⋃ r ∈ stageRMinus c capF capR n, assignCyl r.2.1) \ assignCyl e_n := by
      rw [stageRPrime_def]; dsimp only; rw [stagePhaseR_def]
      ext α
      simp only [Set.mem_iUnion, Set.mem_sdiff, List.mem_flatMap, List.mem_map, exists_prop]
      constructor
      · rintro ⟨r', ⟨res, ⟨r, hr, rfl⟩, hr'⟩, hα⟩
        have hs := (stageR_leaf_split c hF hFR n hr (hpool.2.2.1 r hr).2).1
        have hmem := hs.subset (Set.mem_iUnion₂.mpr ⟨r', hr', hα⟩)
        exact ⟨⟨r, hr, hmem.1⟩, hmem.2⟩
      · rintro ⟨⟨r, hr, hαr⟩, hαe⟩
        have hs := (stageR_leaf_split c hF hFR n hr (hpool.2.2.1 r hr).2).1
        obtain ⟨r', hr', hαr'⟩ := Set.mem_iUnion₂.mp (hs.symm.subset ⟨hαr, hαe⟩)
        exact ⟨r', ⟨phaseROnLeaf e_n s.length (encPos s) vAnc r, ⟨r, hr, rfl⟩, hr'⟩, hαr'⟩
    rw [stageRMinus_succ, hprime_eq, hunion, Set.sdiff_sdiff]
    congr 1
    rw [← paperEncoding_set_eq_assignCyl s_n]
    ext α
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact Or.inl ⟨i, hi', h⟩
      · exact Or.inr h

private lemma stageRPlus_pool_and_union (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageRPlus c capF capR n) ∧
      (⋃ rPlus ∈ stageRPlus c capF capR n, assignCyl rPlus.2.1) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) := by
  let s := stageAnchor c
  let s_n := stageWord c capF capR n
  let e_n := encAssign s_n
  let vAnc := s_n.getD s.length false
  obtain ⟨hpool, hunion⟩ := stageRMinus_pool_and_union c hF hFR n
  let rStep : StageLeaf → List StageLeaf := fun r ↦
    (phaseROnLeaf e_n s.length (encPos s) vAnc r).1 ++
      (phaseROnLeaf e_n s.length (encPos s) vAnc r).2.1
  have hbind := leafPoolInv_bind_list (L := rStep)
    (E := fun r ↦ (phaseROnLeaf e_n s.length (encPos s) vAnc r).2.2) hpool fun r hr ↦
    phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s) vAnc
      (hpool.2.2.1 r hr).2
  have hperm : ((stageRMinus c capF capR n).flatMap rStep).Perm
      (stageRPrime c capF capR n ++ stageRPlus c capF capR n) := by
    rw [stageRPrime_def, stageRPlus_def]; dsimp only; rw [stagePhaseR_def]
    exact flatMap_fst_append_snd_perm (stageRMinus c capF capR n)
      (phaseROnLeaf e_n s.length (encPos s) vAnc)
  refine ⟨(leafPoolInv_of_perm_append hbind.1 hperm).2, ?_⟩
  have hplus_eq : (⋃ rPlus ∈ stageRPlus c capF capR n, assignCyl rPlus.2.1) =
      (⋃ r ∈ stageRMinus c capF capR n, assignCyl r.2.1) ∩ assignCyl e_n := by
    rw [stageRPlus_def]; dsimp only; rw [stagePhaseR_def]
    ext α
    simp only [Set.mem_iUnion, Set.mem_inter_iff, List.mem_flatMap, List.mem_map, exists_prop]
    constructor
    · rintro ⟨rPlus, ⟨res, ⟨r, hr, rfl⟩, hrp⟩, hα⟩
      have hs := (stageR_leaf_split c hF hFR n hr (hpool.2.2.1 r hr).2).2
      have hmem := hs.subset (Set.mem_iUnion₂.mpr ⟨rPlus, hrp, hα⟩)
      exact ⟨⟨r, hr, hmem.1⟩, hmem.2⟩
    · rintro ⟨⟨r, hr, hαr⟩, hαe⟩
      have hs := (stageR_leaf_split c hF hFR n hr (hpool.2.2.1 r hr).2).2
      obtain ⟨rPlus, hrp, hαrp⟩ := Set.mem_iUnion₂.mp (hs.symm.subset ⟨hαr, hαe⟩)
      exact ⟨rPlus, ⟨phaseROnLeaf e_n s.length (encPos s) vAnc r, ⟨r, hr, rfl⟩, hrp⟩, hαrp⟩
  rw [hplus_eq, hunion, ← paperEncoding_set_eq_assignCyl s_n]
  ext α
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨⟨hc, _⟩, hsn⟩ ↦ ⟨hc, hsn⟩, fun ⟨hc, hsn⟩ ↦ ⟨⟨hc, ?_⟩, hsn⟩⟩
  rintro ⟨i, hi, hsi⟩
  rw [stageWord_def] at hsn hsi
  have hdisj := paperEncoding.disjoint_of_disjoint_wordCylinder
    (disjoint_wordCylinder_stageMStr (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) hi.ne)
  exact Set.disjoint_left.mp hdisj hsi hsn

private lemma stageFCirc_pool_and_union (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageFCirc c capF capR n) ∧
      (⋃ fCirc ∈ stageFCirc c capF capR n, assignCyl fCirc.2.1) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) := by
  let g := stageGrid c capF capR n
  let Z := stageZ c capF capR n
  obtain ⟨hpool, hunion⟩ := stageFPlus_pool_and_union c hF hFR n
  have hbind := leafPoolInv_bind_list (L := fun fPlus ↦ (phaseCOnFLeaf g Z fPlus).1)
    (E := fun fPlus ↦ (phaseCOnFLeaf g Z fPlus).2) hpool fun fPlus hfPlus ↦ by
    rw [phaseCOnFLeaf_def]
    exact (phaseCBranchF_spec Z fPlus.1 fPlus.2.1 (hpool.2.2.1 fPlus hfPlus).2 _
      (List.Nodup.filter _ List.nodup_range) fun p hp ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)).1
  have hflat : (stageFPlus c capF capR n).flatMap (fun fPlus ↦ (phaseCOnFLeaf g Z fPlus).1) =
      stageFCirc c capF capR n := by
    rw [stageFCirc_def, List.flatMap_map]
  rw [hflat] at hbind
  exact ⟨hbind.1, hbind.2.trans hunion⟩

private lemma stageRCirc_pool_and_union (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageRCirc c capF capR n) ∧
      (⋃ rCirc ∈ stageRCirc c capF capR n, assignCyl rCirc.2.1) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) := by
  let g := stageGrid c capF capR n
  obtain ⟨hpool, hunion⟩ := stageRPlus_pool_and_union c hF hFR n
  have hbind := leafPoolInv_bind_list (L := fun rPlus ↦ (phaseCOnRLeaf g rPlus).1)
    (E := fun rPlus ↦ (phaseCOnRLeaf g rPlus).2) hpool fun rPlus hrPlus ↦ by
    rw [phaseCOnRLeaf_def]
    exact (phaseCBranchEven_spec rPlus.1 rPlus.2.1 (hpool.2.2.1 rPlus hrPlus).2 _
      (List.Nodup.filter _ List.nodup_range) fun p hp ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)).1
  have hflat : (stageRPlus c capF capR n).flatMap (fun rPlus ↦ (phaseCOnRLeaf g rPlus).1) =
      stageRCirc c capF capR n := by
    rw [stageRCirc_def, List.flatMap_map]
  rw [hflat] at hbind
  exact ⟨hbind.1, hbind.2.trans hunion⟩

private lemma stageFCirc_cover_and_ref (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) {fCirc : StageLeaf} (hf : fCirc ∈ stageFCirc c capF capR n) :
    (∀ pb ∈ fCirc.2.1, pb.1 < stageGrid c capF capR n) ∧
      (∀ p < stageGrid c capF capR n, p ∈ assignPos fCirc.2.1) ∧
      AssignRefines fCirc.2.1 (stringAssign c) ∧
      c.length < stageGrid c capF capR n := by
  let g := stageGrid c capF capR n
  let Z := stageZ c capF capR n
  rw [stageFCirc_def, List.mem_flatMap] at hf
  obtain ⟨res, hres, hf_res⟩ := hf
  obtain ⟨fPlus, hfPlus, rfl⟩ := List.mem_map.mp hres
  have hpool_fp := (stageFPlus_pool_and_union c hF hFR n).1
  have hnd_rem : ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hdisj_rem : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p),
      p ∉ assignPos fPlus.2.1 := fun p hp ↦
    hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
  have hspec := phaseCBranchF_spec Z fPlus.1 fPlus.2.1 (hpool_fp.2.2.1 fPlus hfPlus).2 _
    hnd_rem hdisj_rem
  obtain ⟨suf, hsuf, hfa_eq⟩ := hspec.2.1 fCirc (by simpa [phaseCOnFLeaf_def] using hf_res)
  have hsuf_pos : assignPos suf = (List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p) :=
    mem_allBitAssignments_iff.mp hsuf
  have hfp_le_g : assignMaxPosSucc fPlus.2.1 ≤ g := by
    dsimp only [g]; rw [stageGrid_def]
    exact (le_stageGridBound _ c.length).2 fPlus
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hfPlus)))
  rw [stageFPlus_def, stagePhaseF_def, List.mem_flatMap] at hfPlus
  obtain ⟨rF, hrF, hfPlus_r⟩ := hfPlus
  obtain ⟨fMinus, hfMinus, rfl⟩ := List.mem_map.mp hrF
  have hclF := claim_cl_F c hF hFR n hfMinus
  have hcF : AssignConsistent fMinus.2.1 (encAssign (stageWord c capF capR n)) := by
    by_contra hnc; rw [hclF.1 hnc] at hfPlus_r; simp at hfPlus_r
  obtain ⟨fp, hfp_eq, heqv_fp, href_fp, _, _⟩ := hclF.2.2.1 hcF
  rw [hfp_eq, List.mem_singleton] at hfPlus_r
  subst hfPlus_r
  have hs_ext := stageWord_ext (c := c) hF hFR n
  have hs_mem : (encPos (stageAnchor c),
    (stageWord c capF capR n)[(stageAnchor c).length]'hs_ext.2) ∈
      encAssign (stageWord c capF capR n) := by
    have htake : (stageWord c capF capR n).take (stageAnchor c).length = stageAnchor c := by
      obtain ⟨t, ht⟩ := hs_ext.1; rw [← ht, List.take_left' rfl]
    have h0 := mem_encAssign_iff.mpr ⟨(stageAnchor c).length, hs_ext.2, rfl, rfl⟩
    rwa [htake] at h0
  have hanc_lt_g : encPos (stageAnchor c) < g :=
    (lt_assignMaxPosSucc (assignRefines_iff.mp href_fp _ hs_mem)).trans_le hfp_le_g
  refine ⟨?_, ?_, ?_, (length_le_encPos_stageAnchor c).trans_lt hanc_lt_g⟩
  · intro pb hpb
    rw [hfa_eq, List.mem_append] at hpb
    rcases hpb with h1 | h2
    · exact (lt_assignMaxPosSucc h1).trans_le hfp_le_g
    · have hp_mem : pb.1 ∈ assignPos suf := mem_assignPos_iff.mpr ⟨pb.2, h2⟩
      rw [hsuf_pos, List.mem_filter] at hp_mem
      exact List.mem_range.mp hp_mem.1
  · intro p hp
    rw [hfa_eq, assignPos_append, hsuf_pos, List.mem_append]
    by_cases hpa : p ∈ assignPos fPlus.2.1
    · exact Or.inl hpa
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hp,
        by simp [hasPos_eq_false_iff.mpr hpa]⟩)
  · rw [hfa_eq]
    exact assignRefines_iff.mpr fun pb hpb ↦ List.mem_append_left _
      ((assignEquiv_iff.mp heqv_fp pb).mpr (List.mem_append_left _ hpb))

private lemma stageRCirc_cover_and_ref (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) {rCirc : StageLeaf} (hr : rCirc ∈ stageRCirc c capF capR n) :
    (∀ pb ∈ rCirc.2.1, pb.1 < stageGrid c capF capR n) ∧
      (∀ p < stageGrid c capF capR n, p ∈ assignPos rCirc.2.1) ∧
      AssignRefines rCirc.2.1 (stringAssign c) := by
  have hR : 0 < capR := hF.trans_le hFR
  let g := stageGrid c capF capR n
  rw [stageRCirc_def, List.mem_flatMap] at hr
  obtain ⟨res, hres, hr_res⟩ := hr
  obtain ⟨rPlus, hrPlus, rfl⟩ := List.mem_map.mp hres
  have hpool_rp := (stageRPlus_pool_and_union c hF hFR n).1
  have hnd_rem : ((List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hdisj_rem : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p),
      p ∉ assignPos rPlus.2.1 := fun p hp ↦
    hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
  have hspec := phaseCBranchEven_spec rPlus.1 rPlus.2.1 (hpool_rp.2.2.1 rPlus hrPlus).2 _
    hnd_rem hdisj_rem
  obtain ⟨⟨suf, hsuf, hfa_eq⟩, _⟩ := hspec.2 rCirc (by simpa [phaseCOnRLeaf_def] using hr_res)
  have hsuf_pos : assignPos suf = (List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p) :=
    mem_allBitAssignments_iff.mp hsuf
  have hrp_le_g : assignMaxPosSucc rPlus.2.1 ≤ g := by
    dsimp only [g]; rw [stageGrid_def]
    exact (le_stageGridBound _ c.length).2 rPlus (List.mem_append_right _ hrPlus)
  rw [stageRPlus_def] at hrPlus; dsimp only at hrPlus; rw [stagePhaseR_def,
    List.mem_flatMap] at hrPlus
  obtain ⟨rR, hrR, hrPlus_r⟩ := hrPlus
  obtain ⟨rMinus, hrMinus, rfl⟩ := List.mem_map.mp hrR
  have hinv := stageRMinus_inv c hF hFR n rMinus hrMinus
  have hR_nn : 0 ≤ stageNuR capR := by rw [stageNuR_def]; positivity
  have hexp := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign (stageWord c capF capR n))
    (stageAnchor c).length (encPos (stageAnchor c))
    ((stageWord c capF capR n).getD (stageAnchor c).length false)
    (hinv.2.2.elim (fun ⟨_, h⟩ ↦ h ▸ hR_nn) fun ⟨_, h, _⟩ ↦ h.ge)
  have href_rp := (hexp.mem_leaves_props hinv.1
    (hinv.2.2.elim (fun ⟨_, h⟩ ↦ h ▸ hR_nn) fun ⟨_, h, _⟩ ↦ h.ge)
    (List.mem_append_right _ hrPlus_r)).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro pb hpb
    rw [hfa_eq, List.mem_append] at hpb
    rcases hpb with h1 | h2
    · exact (lt_assignMaxPosSucc h1).trans_le hrp_le_g
    · have hp_mem : pb.1 ∈ assignPos suf := mem_assignPos_iff.mpr ⟨pb.2, h2⟩
      rw [hsuf_pos, List.mem_filter] at hp_mem
      exact List.mem_range.mp hp_mem.1
  · intro p hp
    rw [hfa_eq, assignPos_append, hsuf_pos, List.mem_append]
    by_cases hpa : p ∈ assignPos rPlus.2.1
    · exact Or.inl hpa
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hp,
        by simp [hasPos_eq_false_iff.mpr hpa]⟩)
  · rw [hfa_eq]
    exact (assignRefines_iff.mpr fun pb hpb ↦ List.mem_append_left _ hpb).trans
      (href_rp.trans hinv.2.1)

private lemma stageCirc_pair_bounds (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) {fCirc rCirc : StageLeaf}
    (hf : fCirc ∈ stageFCirc c capF capR n) (hr : rCirc ∈ stageRCirc c capF capR n)
    (heqv : AssignEquiv fCirc.2.1 rCirc.2.1) :
    stageThresh capR ≤ max (stageEtaF capF + fCirc.2.2) (stageEtaR capR + rCirc.2.2) ∧
      stageEtaF capF ≤ stageEtaF capF + fCirc.2.2 ∧
      stageEtaR capR ≤ stageEtaR capR + rCirc.2.2 := by
  have hR : 0 < capR := hF.trans_le hFR
  let g := stageGrid c capF capR n
  let Z := stageZ c capF capR n
  have hpool_f := (stageFCirc_pool_and_union c hF hFR n).1
  have hpool_r := (stageRCirc_pool_and_union c hF hFR n).1
  have hnn_f : 0 ≤ fCirc.2.2 := (hpool_f.2.2.1 fCirc hf).2
  have hnn_r : 0 ≤ rCirc.2.2 := (hpool_r.2.2.1 rCirc hr).2
  refine ⟨?_, le_add_of_nonneg_right hnn_f, le_add_of_nonneg_right hnn_r⟩
  have hf0 := hf
  rw [stageFCirc_def, List.mem_flatMap] at hf
  obtain ⟨resF, hresF, hf_res⟩ := hf
  obtain ⟨fPlus, hfPlus, rfl⟩ := List.mem_map.mp hresF
  rw [stageRCirc_def, List.mem_flatMap] at hr
  obtain ⟨resR, hresR, hr_res⟩ := hr
  obtain ⟨rPlus, hrPlus, rfl⟩ := List.mem_map.mp hresR
  have hrPlus0 := hrPlus
  rw [stageRPlus_def] at hrPlus; dsimp only at hrPlus
  rw [stagePhaseR_def, List.mem_flatMap] at hrPlus
  obtain ⟨resR0, hresR0, hrPlus_r⟩ := hrPlus
  obtain ⟨rMinus, hrMinus, rfl⟩ := List.mem_map.mp hresR0
  have hclR := claim_cl_R c hF hFR n hrMinus
  have hcR : AssignConsistent rMinus.2.1 (encAssign (stageWord c capF capR n)) := by
    by_contra hnc; rw [hclR.1 hnc] at hrPlus_r; simp at hrPlus_r
  rcases claim_cl_R_minus c hF hFR n hrMinus with ⟨hp_not, hnu_r⟩ | ⟨hp_in, hnu_r⟩
  · obtain ⟨⟨rp, hrp_eq, _, hrp_nu, _, hrc_nu⟩, _⟩ := hclR.2.2 hcR hp_not
    rw [hrp_eq, List.mem_singleton] at hrPlus_r
    subst hrPlus_r
    have hcirc_nu := hrc_nu g rCirc hr_res
    rw [hcirc_nu, hrp_nu, hnu_r, stageNuR_def, stageEtaR_def, stageThresh_def]
    exact le_max_of_le_right (by linarith)
  · have hz_mem : rMinus.2.1 ∈ Z := by
      dsimp only [Z]
      rw [stageZ_def, List.mem_map]
      exact ⟨rMinus, List.mem_filter.mpr ⟨hrMinus, by simp [hnu_r]⟩, rfl⟩
    have hinv_r := stageRMinus_inv c hF hFR n rMinus hrMinus
    have hexp_r := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign (stageWord c capF capR n))
      (stageAnchor c).length (encPos (stageAnchor c))
      ((stageWord c capF capR n).getD (stageAnchor c).length false) hnu_r.ge
    have href_rp := (hexp_r.mem_leaves_props hinv_r.1 hnu_r.ge
      (List.mem_append_right _ hrPlus_r)).2.2.1
    have hpool_rp := (stageRPlus_pool_and_union c hF hFR n).1
    have hnd_rem_r : ((List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hdisj_rem_r : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos rPlus.2.1 p),
        p ∉ assignPos rPlus.2.1 := fun p hp ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
    obtain ⟨sufR, _, hfa_r⟩ := ((phaseCBranchEven_spec rPlus.1 rPlus.2.1
      (hpool_rp.2.2.1 rPlus hrPlus0).2 _ hnd_rem_r hdisj_rem_r).2 rCirc
      (by simpa [phaseCOnRLeaf_def] using hr_res)).1
    have href_f_z : AssignRefines fCirc.2.1 rMinus.2.1 :=
      ((assignEquiv_def _ _).mp heqv).1.trans ((assignRefines_iff.mpr fun pb hpb ↦
        by rw [hfa_r]; exact List.mem_append_left _ hpb).trans href_rp)
    have hpool_fp := (stageFPlus_pool_and_union c hF hFR n).1
    have hnd_rem_f : ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    have hdisj_rem_f : ∀ p ∈ (List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p),
        p ∉ assignPos fPlus.2.1 := fun p hp ↦
      hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)
    obtain ⟨sufF, _, hfa_f⟩ := (phaseCBranchF_spec Z fPlus.1 fPlus.2.1
      (hpool_fp.2.2.1 fPlus hfPlus).2 _ hnd_rem_f hdisj_rem_f).2.1 fCirc
      (by simpa [phaseCOnFLeaf_def] using hf_res)
    have href_f_fp : AssignRefines fCirc.2.1 fPlus.2.1 :=
      assignRefines_iff.mpr fun pb hpb ↦ by rw [hfa_f]; exact List.mem_append_left _ hpb
    obtain ⟨α, hα⟩ := nonempty_assignCyl_iff_isSelfConsistent.mpr
      (isSelfConsistent_of_nodup_assignPos (hpool_f.2.2.1 fCirc hf0).1)
    have hne_inter : ((⋃ z ∈ Z, assignCyl z) ∩ assignCyl fPlus.2.1).Nonempty :=
      ⟨α, Set.mem_iUnion₂.mpr ⟨rMinus.2.1, hz_mem, href_f_z.assignCyl_subset hα⟩,
        href_f_fp.assignCyl_subset hα⟩
    have hpos_cnt : 0 < countZCompletions Z fPlus.2.1
        ((List.range g).filter (fun p ↦ !hasPos fPlus.2.1 p)) :=
      (condMeasZ_eq_fairCoinMeasure Z fPlus.2.1 g (hpool_fp.2.2.1 fPlus hfPlus).1
        (stageGrid_stageZ_lt c hF hFR n)).2.mpr hne_inter
    have hlem := (lemma_Z_cond_f_plus c hF hFR n hfPlus).2.2 g
      (stageGrid_stageZ_lt c hF hFR n) hpos_cnt fCirc hf_res ⟨rMinus.2.1, hz_mem, href_f_z⟩
    have hetaF_nn : 0 ≤ stageEtaF capF := by rw [stageEtaF_def]; positivity
    exact le_max_of_le_left (hlem.trans (le_add_of_nonneg_left hetaF_nn))

/-- **Lemma (`\label{lem_FR_exit_seqs}`, `L702-709`)**: in every iteration `n` of stage
`(c, capF, capR)` (`0 < capF`, `capF ≤ capR`), `FCirc` and `RCirc` both cover
`assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n)`, are in 1-to-1
assignment-equivalence bijection with `stageExits`, extend `c` strictly, and achieve capital at
least `stageThresh capR` while keeping both capitals bounded below by `etaF, etaR`. -/
theorem lemma_FR_exit_seqs (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    (⋃ fCirc ∈ stageFCirc c capF capR n, assignCyl fCirc.2.1) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) ∧
      (⋃ rCirc ∈ stageRCirc c capF capR n, assignCyl rCirc.2.1) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) ∧
      (∀ fCirc ∈ stageFCirc c capF capR n,
        ∃ rCirc ∈ stageRCirc c capF capR n, ∃ c' : List Bool,
          c <+: c' ∧ c.length < c'.length ∧
          AssignEquiv fCirc.2.1 (stringAssign c') ∧ AssignEquiv rCirc.2.1 (stringAssign c') ∧
          stageThresh capR ≤ max (stageEtaF capF + fCirc.2.2) (stageEtaR capR + rCirc.2.2) ∧
          stageEtaF capF ≤ stageEtaF capF + fCirc.2.2 ∧
          stageEtaR capR ≤ stageEtaR capR + rCirc.2.2 ∧
          (fCirc.1, rCirc.1, c', stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2) ∈
            stageExits c capF capR n) ∧
      (∀ rCirc ∈ stageRCirc c capF capR n,
        ∃ fCirc ∈ stageFCirc c capF capR n,
          AssignEquiv fCirc.2.1 rCirc.2.1) ∧
      (∀ ex ∈ stageExits c capF capR n,
        ∃ fCirc ∈ stageFCirc c capF capR n, ∃ rCirc ∈ stageRCirc c capF capR n,
          ex = (fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
            stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2) ∧
          c <+: ex.2.2.1 ∧ c.length < ex.2.2.1.length ∧
          AssignEquiv fCirc.2.1 (stringAssign ex.2.2.1) ∧
          AssignEquiv rCirc.2.1 (stringAssign ex.2.2.1) ∧
          stageThresh capR ≤ max ex.2.2.2.1 ex.2.2.2.2 ∧
          stageEtaF capF ≤ ex.2.2.2.1 ∧ stageEtaR capR ≤ ex.2.2.2.2) := by
  obtain ⟨hpool_f, hun_f⟩ := stageFCirc_pool_and_union c hF hFR n
  obtain ⟨hpool_r, hun_r⟩ := stageRCirc_pool_and_union c hF hFR n
  let g := stageGrid c capF capR n
  have hex_match : ∀ fCirc ∈ stageFCirc c capF capR n,
      ∃ rCirc ∈ stageRCirc c capF capR n,
        (stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1) = some rCirc ∧
        AssignEquiv fCirc.2.1 rCirc.2.1 := by
    intro fCirc hf
    obtain ⟨α, hαf⟩ := nonempty_assignCyl_iff_isSelfConsistent.mpr
      (isSelfConsistent_of_nodup_assignPos (hpool_f.2.2.1 fCirc hf).1)
    have hα_r : α ∈ ⋃ r ∈ stageRCirc c capF capR n, assignCyl r.2.1 := by
      rw [hun_r, ← hun_f]; exact Set.mem_iUnion₂.mpr ⟨fCirc, hf, hαf⟩
    obtain ⟨r₀, hr₀, hαr₀⟩ := Set.mem_iUnion₂.mp hα_r
    have hcov_f := stageFCirc_cover_and_ref c hF hFR n hf
    have hcov_r0 := stageRCirc_cover_and_ref c hF hFR n hr₀
    have hcons0 : AssignConsistent fCirc.2.1 r₀.2.1 := assignConsistent_iff.mpr fun x hx y hy hfst ↦
      by rw [← mem_assignCyl_iff.mp hαf x hx, ← mem_assignCyl_iff.mp hαr₀ y hy, hfst]
    have heqv0 : AssignEquiv fCirc.2.1 r₀.2.1 :=
      assignEquiv_of_assignConsistent_of_cover hcons0 hcov_f.1 hcov_f.2.1 hcov_r0.1 hcov_r0.2.1
    obtain ⟨rCirc, hr_some⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r : StageLeaf ↦ assignEquivBool fCirc.2.1 r.2.1)).mpr
        ⟨r₀, hr₀, assignEquivBool_eq_true_iff.mpr heqv0⟩)
    have htrue : assignEquivBool fCirc.2.1 rCirc.2.1 = true :=
      List.find?_some (p := fun r : StageLeaf ↦ assignEquivBool fCirc.2.1 r.2.1) hr_some
    exact ⟨rCirc, List.mem_of_find?_eq_some hr_some, hr_some,
      assignEquivBool_eq_true_iff.mp htrue⟩
  have hexits_eq : stageExits c capF capR n =
      stageMakeExits g (stageEtaF capF) (stageEtaR capR)
        (stageFCirc c capF capR n) (stageRCirc c capF capR n) := by
    dsimp only [g]
    simp only [stageExits_def, stageStep_def, stageStepWithWord_def, stagePhaseC_def,
      stageGrid_def, stageZ_def, stageFCirc_def, stageRCirc_def, stageFPrime_def,
      stageFPlus_def, stageRPrime_def, stageRPlus_def, stageFMinus_def, stageRMinus_def]
  refine ⟨hun_f, hun_r, ?_, ?_, ?_⟩
  · intro fCirc hf
    obtain ⟨rCirc, hr, hfind, heqv⟩ := hex_match fCirc hf
    have hcov_f := stageFCirc_cover_and_ref c hF hFR n hf
    let c' := wordOfAssign g fCirc.2.1
    have hpref : c <+: c' := isPrefix_wordOfAssign (hpool_f.2.2.1 fCirc hf).1 hcov_f.2.2.1
      (by dsimp only [g]; rw [stageGrid_def]; exact (le_stageGridBound _ c.length).1)
    have hlen : c.length < c'.length := by rw [length_wordOfAssign]; exact hcov_f.2.2.2
    have heqv_f : AssignEquiv fCirc.2.1 (stringAssign c') :=
      assignEquiv_wordOfAssign (hpool_f.2.2.1 fCirc hf).1 hcov_f.1 hcov_f.2.1
    have heqv_r : AssignEquiv rCirc.2.1 (stringAssign c') :=
      (assignEquiv_def _ _).mpr
        ⟨((assignEquiv_def _ _).mp heqv).2.trans ((assignEquiv_def _ _).mp heqv_f).1,
         ((assignEquiv_def _ _).mp heqv_f).2.trans ((assignEquiv_def _ _).mp heqv).1⟩
    have hcap := stageCirc_pair_bounds c hF hFR n hf hr heqv
    refine ⟨rCirc, hr, c', hpref, hlen, heqv_f, heqv_r, hcap.1, hcap.2.1, hcap.2.2, ?_⟩
    rw [hexits_eq, stageMakeExits_def, List.mem_flatMap]
    exact ⟨fCirc, hf, by simp [hfind, c']⟩
  · intro rCirc hr
    obtain ⟨α, hαr⟩ := nonempty_assignCyl_iff_isSelfConsistent.mpr
      (isSelfConsistent_of_nodup_assignPos (hpool_r.2.2.1 rCirc hr).1)
    have hα_f : α ∈ ⋃ f ∈ stageFCirc c capF capR n, assignCyl f.2.1 := by
      rw [hun_f, ← hun_r]; exact Set.mem_iUnion₂.mpr ⟨rCirc, hr, hαr⟩
    obtain ⟨fCirc, hf, hαf⟩ := Set.mem_iUnion₂.mp hα_f
    have hcov_f := stageFCirc_cover_and_ref c hF hFR n hf
    have hcov_r := stageRCirc_cover_and_ref c hF hFR n hr
    have hcons : AssignConsistent fCirc.2.1 rCirc.2.1 :=
      assignConsistent_iff.mpr fun x hx y hy hfst ↦
      by rw [← mem_assignCyl_iff.mp hαf x hx, ← mem_assignCyl_iff.mp hαr y hy, hfst]
    exact ⟨fCirc, hf,
      assignEquiv_of_assignConsistent_of_cover hcons hcov_f.1 hcov_f.2.1 hcov_r.1 hcov_r.2.1⟩
  · intro ex hex
    rw [hexits_eq, stageMakeExits_def, List.mem_flatMap] at hex
    obtain ⟨fCirc, hf, hex_f⟩ := hex
    obtain ⟨rCirc, hr, hfind, heqv⟩ := hex_match fCirc hf
    rw [hfind, List.mem_singleton] at hex_f
    have hcov_f := stageFCirc_cover_and_ref c hF hFR n hf
    have hpref : c <+: wordOfAssign g fCirc.2.1 :=
      isPrefix_wordOfAssign (hpool_f.2.2.1 fCirc hf).1 hcov_f.2.2.1
        (by dsimp only [g]; rw [stageGrid_def]; exact (le_stageGridBound _ c.length).1)
    have hlen : c.length < (wordOfAssign g fCirc.2.1).length := by
      rw [length_wordOfAssign]; exact hcov_f.2.2.2
    have heqv_f : AssignEquiv fCirc.2.1 (stringAssign (wordOfAssign g fCirc.2.1)) :=
      assignEquiv_wordOfAssign (hpool_f.2.2.1 fCirc hf).1 hcov_f.1 hcov_f.2.1
    have heqv_r : AssignEquiv rCirc.2.1 (stringAssign (wordOfAssign g fCirc.2.1)) :=
      (assignEquiv_def _ _).mpr
        ⟨((assignEquiv_def _ _).mp heqv).2.trans ((assignEquiv_def _ _).mp heqv_f).1,
         ((assignEquiv_def _ _).mp heqv_f).2.trans ((assignEquiv_def _ _).mp heqv).1⟩
    have hcap := stageCirc_pair_bounds c hF hFR n hf hr heqv
    refine ⟨fCirc, hf, rCirc, hr, hex_f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hex_f]; exact hpref
    · rw [hex_f]; exact hlen
    · rw [hex_f]; exact heqv_f
    · rw [hex_f]; exact heqv_r
    · rw [hex_f]; exact hcap.1
    · rw [hex_f]; exact hcap.2.1
    · rw [hex_f]; exact hcap.2.2

/-- **Proposition (`\label{prop_stage}`, `L762-781`)**: every stage `(c, capF, capR)` with
`0 < capF` and `capF ≤ capR` covers all sequences extending `c` inside `paperEncoding.seqImage σ`
for any non-Martin-Löf-random `σ`, and every exit `ex ∈ stageExits c capF capR n` extends `c`
strictly with `max ex.2.2.2.1 ex.2.2.2.2 ≥ (3 / 2) * max capF capR` and
`0 < min ex.2.2.2.1 ex.2.2.2.2`. -/
theorem prop_stage (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR) :
    (∀ σ : ℕ → Bool, ¬ IsMartinLofRandom σ →
      ∀ ρ ∈ assignCyl (stringAssign c) ∩ paperEncoding.seqImage σ,
        ∃ n : ℕ, ∃ ex ∈ stageExits c capF capR n,
          ρ ∈ assignCyl (stringAssign ex.2.2.1)) ∧
      (∀ n : ℕ, ∀ ex ∈ stageExits c capF capR n,
        c <+: ex.2.2.1 ∧ c.length < ex.2.2.1.length ∧
          (3 / 2 : ℚ) * max capF capR ≤ max ex.2.2.2.1 ex.2.2.2.2 ∧
          min (stageEtaF capF) (stageEtaR capR) ≤ min ex.2.2.2.1 ex.2.2.2.2 ∧
          0 < min ex.2.2.2.1 ex.2.2.2.2) ∧
      (∀ n : ℕ, (⋃ ex ∈ stageExits c capF capR n, assignCyl (stringAssign ex.2.2.1)) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n)) := by
  have hR : 0 < capR := hF.trans_le hFR
  have hcov_n : ∀ n : ℕ,
      (⋃ ex ∈ stageExits c capF capR n, assignCyl (stringAssign ex.2.2.1)) =
        assignCyl (stringAssign c) ∩ paperEncoding.set (stageWord c capF capR n) := by
    intro n
    have hlem := lemma_FR_exit_seqs c hF hFR n
    rw [← hlem.1]
    ext ρ
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ex, hex, hρ⟩
      obtain ⟨fCirc, hf, _, _, _, _, _, heqv_f, _⟩ := hlem.2.2.2.2 ex hex
      exact ⟨fCirc, hf, heqv_f.assignCyl_eq.symm ▸ hρ⟩
    · rintro ⟨fCirc, hf, hρ⟩
      obtain ⟨rCirc, _, c', _, _, heqv_f, _, _, _, _, hex⟩ := hlem.2.2.1 fCirc hf
      exact ⟨_, hex, heqv_f.assignCyl_eq ▸ hρ⟩
  refine ⟨?_, ?_, hcov_n⟩
  · intro σ hσ ρ ⟨hρc, hρσ⟩
    let s := stageAnchor c
    have hne_set : (paperEncoding.set s ∩ paperEncoding.set (prefixWord σ s.length)).Nonempty :=
      ⟨ρ, wordCylinder_subset_paperEncoding_stageAnchor c (assignCyl_stringAssign c ▸ hρc),
        Encoding.mem_seqImage_iff.mp hρσ s.length⟩
    have hpref : prefixWord σ s.length = s :=
      (paperEncoding.eq_of_nonempty_inter (by rw [length_prefixWord]) hne_set).symm
    have hσs : σ ∈ PiNat.wordCylinder s :=
      mem_wordCylinder_iff_prefixWord.mpr hpref
    obtain ⟨n, hn⟩ := exists_stageMStr_extends_nonMLR
      (two_pow_length_stageAnchor_lt_stageHeight c hF hFR) hσs hσ
    let s_n := stageWord c capF capR n
    have hρsn : ρ ∈ paperEncoding.set s_n := by
      have hsub := paperEncoding.set_subset_of_isPrefix
        (isPrefix_prefixWord_of_mem_wordCylinder hn le_rfl)
      dsimp only [s_n]
      rw [stageWord_def]
      exact hsub (Encoding.mem_seqImage_iff.mp hρσ _)
    have hρ_u : ρ ∈ ⋃ ex ∈ stageExits c capF capR n, assignCyl (stringAssign ex.2.2.1) := by
      rw [hcov_n n]; exact ⟨hρc, hρsn⟩
    obtain ⟨ex, hex, hρex⟩ := Set.mem_iUnion₂.mp hρ_u
    exact ⟨n, ex, hex, hρex⟩
  · intro n ex hex
    obtain ⟨_, _, _, _, _, hpref, hlen, _, _, hthr, hetaF, hetaR⟩ :=
      (lemma_FR_exit_seqs c hF hFR n).2.2.2.2 ex hex
    have hmax : (3 / 2 : ℚ) * max capF capR ≤ max ex.2.2.2.1 ex.2.2.2.2 := by
      rw [max_eq_right hFR]; rwa [stageThresh_def] at hthr
    have hmin : min (stageEtaF capF) (stageEtaR capR) ≤ min ex.2.2.2.1 ex.2.2.2.2 :=
      le_min ((min_le_left _ _).trans hetaF) ((min_le_right _ _).trans hetaR)
    have hmin_pos : 0 < min ex.2.2.2.1 ex.2.2.2.2 := by
      rw [stageEtaF_def, stageEtaR_def] at hmin
      exact lt_of_lt_of_le (lt_min (by positivity) (by positivity)) hmin
    exact ⟨hpref, hlen, hmax, hmin, hmin_pos⟩

lemma stageExits_nodup_fst (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) : (stageExits c capF capR n).map Prod.fst |>.Nodup := by
  have hpool_f := (stageFCirc_pool_and_union c hF hFR n).1
  have hexits_eq : stageExits c capF capR n =
      stageMakeExits (stageGrid c capF capR n) (stageEtaF capF) (stageEtaR capR)
        (stageFCirc c capF capR n) (stageRCirc c capF capR n) := by
    simp only [stageExits_def, stageStep_def, stageStepWithWord_def, stagePhaseC_def,
      stageGrid_def, stageZ_def, stageFCirc_def, stageRCirc_def, stageFPrime_def,
      stageFPlus_def, stageRPrime_def, stageRPlus_def, stageFMinus_def, stageRMinus_def]
  have hlem := lemma_FR_exit_seqs c hF hFR n
  have hmap : (stageExits c capF capR n).map Prod.fst =
    (stageFCirc c capF capR n).map Prod.fst := by
    rw [hexits_eq, stageMakeExits_def]
    suffices ∀ xs : List StageLeaf, (∀ fCirc ∈ xs,
        ∃ rCirc ∈ stageRCirc c capF capR n,
          (stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1) =
            some rCirc) →
        (xs.flatMap fun fCirc ↦ Option.casesOn
          ((stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1)) []
          fun rCirc ↦ [(fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
            stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2)]).map Prod.fst =
        xs.map Prod.fst by
      refine this (stageFCirc c capF capR n) fun fCirc hf ↦ ?_
      obtain ⟨rCirc, hr, _, _, _, heqv_f, heqv_r, _⟩ := hlem.2.2.1 fCirc hf
      rcases hopt : (stageRCirc c capF capR n).find?
          (fun r ↦ assignEquivBool fCirc.2.1 r.2.1) with _ | rc
      · have := Option.isSome_iff_exists.mp
          ((List.find?_isSome (p := fun r : StageLeaf ↦ assignEquivBool fCirc.2.1 r.2.1)).mpr
            ⟨rCirc, hr, by
              rw [assignEquivBool_eq_true_iff]
              exact (assignEquiv_def _ _).mpr
                ⟨((assignEquiv_def _ _).mp heqv_f).1.trans ((assignEquiv_def _ _).mp heqv_r).2,
                 ((assignEquiv_def _ _).mp heqv_r).1.trans ((assignEquiv_def _ _).mp heqv_f).2⟩⟩)
        rw [hopt] at this; simp at this
      · exact ⟨rc, List.mem_of_find?_eq_some hopt, hopt⟩
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨r, _, hr⟩ := hxs x List.mem_cons_self
      simp only [List.flatMap_cons, List.map_cons, hr, List.singleton_append,
        ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)]
  rw [hmap]
  exact hpool_f.1

lemma stageStep_leafExpansion_F (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    let s := stageAnchor c
    let s_n := stageWord c capF capR n
    let g := stageGrid c capF capR n
    let Z := stageZ c capF capR n
    let L := fun fMinus : StageLeaf ↦
      let r := phaseFOnLeaf (encAssign s_n) s.length fMinus
      r.1 ++ ((r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.fst)
    let E := fun fMinus : StageLeaf ↦
      let r := phaseFOnLeaf (encAssign s_n) s.length fMinus
      r.2.2 ++ ((r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.snd)
    (∀ fMinus ∈ stageFMinus c capF capR n, LeafExpansion fMinus (L fMinus) (E fMinus)) ∧
      ((stageFMinus c capF capR n).flatMap L).Perm
        (stageFMinus c capF capR (n + 1) ++ stageFCirc c capF capR n) ∧
      ((stageFMinus c capF capR n).flatMap E).Perm (stageEmitsF c capF capR n) := by
  intro s s_n g Z L E
  have hpool_m := (stageFMinus_pool_and_union c hF hFR n).1
  have hpool_p := (stageFPlus_pool_and_union c hF hFR n).1
  refine ⟨fun fMinus hfMinus ↦ ?_, ?_, ?_⟩
  · have h1 := phaseFOnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length
      (hpool_m.2.2.1 fMinus hfMinus).2
    let r := phaseFOnLeaf (encAssign s_n) s.length fMinus
    let L2 : StageLeaf → List StageLeaf := fun l ↦
      if l ∈ r.2.1 then (phaseCOnFLeaf g Z l).1 else [l]
    let E2 : StageLeaf → List BetEmit := fun l ↦
      if l ∈ r.2.1 then (phaseCOnFLeaf g Z l).2 else []
    have h2 : ∀ l ∈ r.1 ++ r.2.1, LeafExpansion l (L2 l) (E2 l) := fun l hl ↦ by
      by_cases hlr : l ∈ r.2.1
      · simp only [L2, E2, hlr, ↓reduceIte, phaseCOnFLeaf_def]
        have hl_fp : l ∈ stageFPlus c capF capR n := by
          rw [stageFPlus_def, stagePhaseF_def, List.mem_flatMap]
          exact ⟨r, List.mem_map.mpr ⟨fMinus, hfMinus, rfl⟩, hlr⟩
        exact (phaseCBranchF_spec Z l.1 l.2.1 (hpool_p.2.2.1 l hl_fp).2 _
          (List.Nodup.filter _ List.nodup_range) fun p hp ↦
          hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)).1
      · simp only [L2, E2, hlr, ↓reduceIte]; exact LeafExpansion.leaf l
    have hbind := h1.bind_list h2
    have hnd_r : ((r.1 ++ r.2.1).map Prod.fst).Nodup := h1.prefix_leaves_eq.1
    have hdisj_r : ∀ l ∈ r.1, l ∉ r.2.1 := fun l hl₁ hl₂ ↦ by
      have hp := List.nodup_append.mp (List.map_append ▸ hnd_r)
      exact hp.2.2 l.1 (List.mem_map.mpr ⟨l, hl₁, rfl⟩) l.1 (List.mem_map.mpr ⟨l, hl₂, rfl⟩) rfl
    have hr1_L : r.1.flatMap L2 = r.1 := by
      suffices h : ∀ xs : List StageLeaf, (∀ l ∈ xs, l ∉ r.2.1) → xs.flatMap L2 = xs from
        h r.1 hdisj_r
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, L2, hxs x List.mem_cons_self, ↓reduceIte]
        rw [List.singleton_append, ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)]
    have hr1_E : r.1.flatMap E2 = [] := by
      suffices h : ∀ xs : List StageLeaf, (∀ l ∈ xs, l ∉ r.2.1) → xs.flatMap E2 = [] from
        h r.1 hdisj_r
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, E2, hxs x List.mem_cons_self, ↓reduceIte]
        exact ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
    have hr2_L : r.2.1.flatMap L2 = (r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.fst := by
      rw [List.flatMap_map]; exact List.flatMap_congr fun x hx ↦ by simp [L2, hx]
    have hr2_E : r.2.1.flatMap E2 = (r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.snd := by
      rw [List.flatMap_map]; exact List.flatMap_congr fun x hx ↦ by simp [E2, hx]
    rw [List.flatMap_append, hr1_L, hr2_L, List.flatMap_append, hr1_E, List.nil_append,
      hr2_E] at hbind
    exact hbind
  · have hperm := flatMap_fst_append_snd_perm (stageFMinus c capF capR n)
      (fun f ↦ let r := phaseFOnLeaf (encAssign s_n) s.length f
        (r.1, (r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.fst, ()))
    refine hperm.trans ?_
    simp only [stageFMinus_succ, stageFPrime_def, stagePhaseF_def, stageFCirc_def, stageFPlus_def,
      List.flatMap_map, List.flatMap_assoc]
    exact List.Perm.refl _
  · have hperm := flatMap_fst_append_snd_perm (stageFMinus c capF capR n)
      (fun f ↦ let r := phaseFOnLeaf (encAssign s_n) s.length f
        (r.2.2, (r.2.1.map (phaseCOnFLeaf g Z)).flatMap Prod.snd, ()))
    refine hperm.trans ?_
    dsimp only [s, s_n, g, Z]
    simp only [stageEmitsF_def, stageStep_def, stageStepWithWord_def, stagePhaseF_def,
      stagePhaseC_def, stageGrid_def, stageZ_def, stageFPrime_def, stageFPlus_def,
      stageRPrime_def, stageRPlus_def, stageFMinus_def, stageRMinus_def,
      List.flatMap_map, List.flatMap_assoc]
    exact List.Perm.refl _

lemma stageStep_leafExpansion_R (c : List Bool) {capF capR : ℚ} (hF : 0 < capF) (hFR : capF ≤ capR)
    (n : ℕ) :
    let s := stageAnchor c
    let s_n := stageWord c capF capR n
    let g := stageGrid c capF capR n
    let vAnc := s_n.getD s.length false
    let L := fun rMinus : StageLeaf ↦
      let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus
      r.1 ++ ((r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.fst)
    let E := fun rMinus : StageLeaf ↦
      let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus
      r.2.2 ++ ((r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.snd)
    (∀ rMinus ∈ stageRMinus c capF capR n, LeafExpansion rMinus (L rMinus) (E rMinus)) ∧
      ((stageRMinus c capF capR n).flatMap L).Perm
        (stageRMinus c capF capR (n + 1) ++ stageRCirc c capF capR n) ∧
      ((stageRMinus c capF capR n).flatMap E).Perm (stageEmitsR c capF capR n) := by
  intro s s_n g vAnc L E
  have hpool_m := (stageRMinus_pool_and_union c hF hFR n).1
  have hpool_p := (stageRPlus_pool_and_union c hF hFR n).1
  refine ⟨fun rMinus hrMinus ↦ ?_, ?_, ?_⟩
  · have h1 := phaseROnLeaf_leafExpansion (nodup_assignPos_encAssign s_n) s.length (encPos s) vAnc
      (hpool_m.2.2.1 rMinus hrMinus).2
    let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc rMinus
    let L2 : StageLeaf → List StageLeaf := fun l ↦
      if l ∈ r.2.1 then (phaseCOnRLeaf g l).1 else [l]
    let E2 : StageLeaf → List BetEmit := fun l ↦
      if l ∈ r.2.1 then (phaseCOnRLeaf g l).2 else []
    have h2 : ∀ l ∈ r.1 ++ r.2.1, LeafExpansion l (L2 l) (E2 l) := fun l hl ↦ by
      by_cases hlr : l ∈ r.2.1
      · simp only [L2, E2, hlr, ↓reduceIte, phaseCOnRLeaf_def]
        have hl_rp : l ∈ stageRPlus c capF capR n := by
          rw [stageRPlus_def]; dsimp only; rw [stagePhaseR_def, List.mem_flatMap]
          exact ⟨r, List.mem_map.mpr ⟨rMinus, hrMinus, rfl⟩, hlr⟩
        exact (phaseCBranchEven_spec l.1 l.2.1 (hpool_p.2.2.1 l hl_rp).2 _
          (List.Nodup.filter _ List.nodup_range) fun p hp ↦
          hasPos_eq_false_iff.mp (by simpa using (List.mem_filter.mp hp).2)).1
      · simp only [L2, E2, hlr, ↓reduceIte]; exact LeafExpansion.leaf l
    have hbind := h1.bind_list h2
    have hnd_r : ((r.1 ++ r.2.1).map Prod.fst).Nodup := h1.prefix_leaves_eq.1
    have hdisj_r : ∀ l ∈ r.1, l ∉ r.2.1 := fun l hl₁ hl₂ ↦ by
      have hp := List.nodup_append.mp (List.map_append ▸ hnd_r)
      exact hp.2.2 l.1 (List.mem_map.mpr ⟨l, hl₁, rfl⟩) l.1 (List.mem_map.mpr ⟨l, hl₂, rfl⟩) rfl
    have hr1_L : r.1.flatMap L2 = r.1 := by
      suffices h : ∀ xs : List StageLeaf, (∀ l ∈ xs, l ∉ r.2.1) → xs.flatMap L2 = xs from
        h r.1 hdisj_r
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, L2, hxs x List.mem_cons_self, ↓reduceIte]
        rw [List.singleton_append, ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)]
    have hr1_E : r.1.flatMap E2 = [] := by
      suffices h : ∀ xs : List StageLeaf, (∀ l ∈ xs, l ∉ r.2.1) → xs.flatMap E2 = [] from
        h r.1 hdisj_r
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, E2, hxs x List.mem_cons_self, ↓reduceIte]
        exact ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)
    have hr2_L : r.2.1.flatMap L2 = (r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.fst := by
      rw [List.flatMap_map]; exact List.flatMap_congr fun x hx ↦ by simp [L2, hx]
    have hr2_E : r.2.1.flatMap E2 = (r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.snd := by
      rw [List.flatMap_map]; exact List.flatMap_congr fun x hx ↦ by simp [E2, hx]
    rw [List.flatMap_append, hr1_L, hr2_L, List.flatMap_append, hr1_E, List.nil_append,
      hr2_E] at hbind
    exact hbind
  · have hperm := flatMap_fst_append_snd_perm (stageRMinus c capF capR n)
      (fun r_ ↦ let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc r_
        (r.1, (r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.fst, ()))
    refine hperm.trans ?_
    simp only [stageRMinus_succ, stageRPrime_def, stageRCirc_def, stageRPlus_def, stagePhaseR_def,
      List.flatMap_map, List.flatMap_assoc]
    exact List.Perm.refl _
  · have hperm := flatMap_fst_append_snd_perm (stageRMinus c capF capR n)
      (fun r_ ↦ let r := phaseROnLeaf (encAssign s_n) s.length (encPos s) vAnc r_
        (r.2.2, (r.2.1.map (phaseCOnRLeaf g)).flatMap Prod.snd, ()))
    refine hperm.trans ?_
    dsimp only [s, s_n, g, vAnc]
    simp only [stageEmitsR_def, stageStep_def, stageStepWithWord_def, stagePhaseR_def,
      stagePhaseC_def, stageGrid_def, stageFPrime_def, stageFPlus_def,
      stageRPrime_def, stageRPlus_def, stageFMinus_def, stageRMinus_def,
      List.flatMap_map, List.flatMap_assoc]
    exact List.Perm.refl _

end StageExitsAndProp

end Papers.arxiv_2610_13585
