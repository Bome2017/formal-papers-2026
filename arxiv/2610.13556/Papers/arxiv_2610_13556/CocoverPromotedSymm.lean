module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.CocoverFPT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Promoted-Singleton Symmetry and Representative Words (`arXiv:2610.13556`, Sec. 5.4)

Formalizes the word-fixing symmetry $T_\gamma$ and canonical full-color representative lemmas used
in the weak chromatic villainy $B_{\mathrm{w}}(G)$ part of
**Proposition 5.8** of Jiang, Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`, Sec. 5.4, lines 1681–1733):
1. `repWordOfCollapsedDesc` and `repWordOfCollapsedDesc_spec`: deterministic full-color
   representative realizing a valid singleton-collapsed description.
2. `minProperDist_eq_of_collapsed_desc_eq`: invariance of `minProperDist` across words sharing a
   profile and collapsed description.
3. `promotedColorsOf` and `exists_promoted_symm_coloring`: transitivity of word-fixing
   automorphism-plus-color-permutation symmetries $T_\gamma$ on promoted target colors.

## Main declarations

- `Papers.arxiv_2610_13556.repWordOfCollapsedDesc`,
  `Papers.arxiv_2610_13556.repWordOfCollapsedDesc_spec`,
  `Papers.arxiv_2610_13556.minProperDist_eq_of_collapsed_desc_eq`.
- `Papers.arxiv_2610_13556.promotedColorsOf`,
  `Papers.arxiv_2610_13556.exists_promoted_symm_coloring`.

## Source correspondence & errata

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`),
  Sec. 5.4, Proposition 5.8 (, lines 1681–1733). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section WeakCocoverAlgorithm

/-- Expands a run-length encoded list of `(label, count)` pairs into a flat list. -/
def listOfCounts {α : Type*} : List (α × ℕ) → List α
  | [] => []
  | (x, n) :: tl => List.replicate n x ++ listOfCounts tl

private lemma length_listOfCounts {α : Type*} :
    ∀ (l : List (α × ℕ)), (listOfCounts l).length = (l.map Prod.snd).sum
  | [] => rfl
  | (_, n) :: tl => by simp [listOfCounts, length_listOfCounts tl]

private lemma countP_listOfCounts {α : Type*} (p : α → Bool) :
    ∀ (l : List (α × ℕ)),
      (listOfCounts l).countP p = (l.map fun x ↦ if p x.1 then x.2 else 0).sum
  | [] => rfl
  | (x, n) :: tl => by
    simp [listOfCounts, List.countP_append, List.countP_replicate, List.map_cons,
      List.sum_cons, countP_listOfCounts p tl]

private lemma getD_of_lt {α : Type*} : ∀ (l : List α) (i : ℕ) (h : i < l.length) (d : α),
    l.getD i d = l[i]
  | [], _, h, _ => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: tl, i + 1, h, d => getD_of_lt tl i (Nat.lt_of_succ_lt_succ h) d

private lemma countP_eq_card_range {α : Type*} (d : α) (p : α → Bool) :
    ∀ (l : List α), l.countP p = #((Finset.range l.length).filter fun i ↦ p (l.getD i d))
  | [] => by simp
  | x :: xs => by
    simp only [List.countP_cons, countP_eq_card_range d p xs, List.length_cons]
    have hsplit : Finset.range (xs.length + 1) =
        insert 0 ((Finset.range xs.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext i; cases i with
      | zero => simp
      | succ j => simp
    rw [hsplit, Finset.filter_insert, Finset.filter_map]
    simp only [List.getD_cons_zero, Function.comp_def]
    split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Deterministic full-color representative `w : V → Fin k` realizing a valid collapsed
description `A : WordDescription U (Option (Fin k))` for profile `m` with singleton colors outside
`N`. -/
noncomputable def repWordOfCollapsedDesc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (hk : 0 < k)
    (N : Finset (Fin k)) (A : WordDescription U (Option (Fin k))) : V → Fin k :=
  let z : V → Option (Fin k) := fun v ↦
    if hvU : v ∈ U then A.core ⟨v, hvU⟩
    else
      let τ := vertexType G U v
      let lbls := listOfCounts
        ((none, A.counts τ none) :: N.toList.map fun c ↦ (some c, A.counts τ (some c)))
      lbls.getD ((typeClass G U τ).toList.idxOf v) none
  let starVerts := (univ.filter fun v : V ↦ z v = none).toList
  let singColors := ((univ : Finset (Fin k)) \ N).toList
  fun v ↦
    match z v with
    | some c => c
    | none => singColors.getD (starVerts.idxOf v) ⟨0, hk⟩

private lemma card_filter_eq_core_add_types {V L : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (z : V → L) (l : L) :
    #(univ.filter fun v : V ↦ z v = l) =
      #(univ.filter fun u : U ↦ (descriptionOf G U z).core u = l) +
        ∑ τ ∈ nonemptyTypes G U, (descriptionOf G U z).counts τ l := by
  have hpart : (univ : Finset V) = U ∪ (nonemptyTypes G U).biUnion (typeClass G U) := by
    rw [biUnion_nonemptyTypes]; ext v; simp
  have hdisj : Disjoint U ((nonemptyTypes G U).biUnion (typeClass G U)) := by
    rw [biUnion_nonemptyTypes]; exact disjoint_sdiff
  rw [hpart, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
    Finset.filter_biUnion, Finset.card_biUnion (fun τ₁ _ τ₂ _ hne ↦
      (typeClass_disjoint G U hne).mono (filter_subset _ _) (filter_subset _ _))]
  congr 1
  refine Finset.card_bij (fun v hv ↦ ⟨v, (mem_filter.mp hv).1⟩)
    (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u hu ↦ ⟨u.1, mem_filter.mpr ⟨u.2, (mem_filter.mp hu).2⟩, rfl⟩)

/-- Specification of `repWordOfCollapsedDesc`: whenever `IsValidCollapsedDesc G U N m A` holds
with `∑ c, m c = Fintype.card V` and `∀ c ∉ N, m c = 1`, `repWordOfCollapsedDesc` has profile `m`
and collapsed description `A`. -/
lemma repWordOfCollapsedDesc_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (hk : 0 < k)
    {N : Finset (Fin k)} {m : Fin k → ℕ} (hm_sum : ∑ c : Fin k, m c = Fintype.card V)
    (hsing : ∀ c ∉ N, m c = 1) {A : WordDescription U (Option (Fin k))}
    (hvalid : IsValidCollapsedDesc G U N m A) :
    profile (repWordOfCollapsedDesc G U hk N A) = m ∧
      descriptionOf G U (collapseSingletons N (repWordOfCollapsedDesc G U hk N A)) = A := by
  let z : V → Option (Fin k) := fun v ↦
    if hvU : v ∈ U then A.core ⟨v, hvU⟩
    else
      let τ := vertexType G U v
      let lbls := listOfCounts
        ((none, A.counts τ none) :: N.toList.map fun c ↦ (some c, A.counts τ (some c)))
      lbls.getD ((typeClass G U τ).toList.idxOf v) none
  have hz_desc : descriptionOf G U z = A := by
    refine WordDescription.ext (funext fun u ↦ ?_) (funext fun τ ↦ funext fun l ↦ ?_)
    · change z u.1 = A.core u; dsimp only [z]; simp [u.2]
    · change #((typeClass G U τ).filter fun v ↦ z v = l) = A.counts τ l
      by_cases hτ : τ ∈ nonemptyTypes G U
      · let tList := (typeClass G U τ).toList
        let lbls := listOfCounts
          ((none, A.counts τ none) :: N.toList.map fun c ↦ (some c, A.counts τ (some c)))
        have hlen_lbls : lbls.length = tList.length := by
          dsimp only [lbls, tList]
          rw [length_listOfCounts, List.map_cons, List.sum_cons, List.map_map,
            Function.comp_def, Finset.length_toList]
          have hsum_N : (N.toList.map fun x ↦ A.counts τ (some x)).sum =
              ∑ c ∈ N, A.counts τ (some c) := by
            have h := (List.sum_toFinset (fun c ↦ A.counts τ (some c)) N.nodup_toList).symm
            rwa [Finset.toList_toFinset] at h
          have hsum_all : (∑ c : Fin k, A.counts τ (some c)) = ∑ c ∈ N, A.counts τ (some c) :=
            (Finset.sum_subset (Finset.subset_univ N) fun c _ hcN ↦
              (hvalid.2.2.2 c hcN).2 τ).symm
          have htot := hvalid.1 τ hτ; rw [Fintype.sum_option] at htot
          change A.counts τ none + (N.toList.map fun x ↦ A.counts τ (some x)).sum =
            typeSize G U τ
          omega
        have hzv_eq : ∀ {v : V}, v ∈ typeClass G U τ →
            z v = lbls.getD (tList.idxOf v) none := fun {v} hv ↦ by
          obtain ⟨hvU, hτv⟩ := (mem_typeClass_iff G U τ v).mp hv
          dsimp only [z, lbls, tList]; simp only [hvU, ↓reduceDIte]; subst hτv; rfl
        have hcnt_eq : #((typeClass G U τ).filter fun v ↦ z v = l) =
            lbls.countP (fun x ↦ decide (x = l)) := by
          rw [countP_eq_card_range none]
          refine Finset.card_bij (fun v _ ↦ tList.idxOf v) (fun v hv ↦ ?_)
            (fun v₁ hv1 v₂ hv2 heq ↦ ?_) (fun i hi ↦ ?_)
          · have hlt : tList.idxOf v < tList.length :=
              List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (mem_filter.mp hv).1)
            refine mem_filter.mpr ⟨mem_range.mpr (hlen_lbls ▸ hlt), ?_⟩
            rw [← hzv_eq (mem_filter.mp hv).1, (mem_filter.mp hv).2]
            exact decide_eq_true rfl
          · have hlt1 : tList.idxOf v₁ < tList.length :=
              List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (mem_filter.mp hv1).1)
            have hlt2 : tList.idxOf v₂ < tList.length :=
              List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (mem_filter.mp hv2).1)
            have hget : tList[tList.idxOf v₁] = tList[tList.idxOf v₂] := by congr 1
            exact (List.getElem_idxOf hlt1).symm.trans (hget.trans (List.getElem_idxOf hlt2))
          · have hilt : i < tList.length := hlen_lbls ▸ (mem_range.mp (mem_filter.mp hi).1)
            refine ⟨tList[i], mem_filter.mpr ⟨Finset.mem_toList.mp (List.getElem_mem hilt), ?_⟩,
              list_idxOf_getElem_of_nodup (Finset.nodup_toList _) i hilt⟩
            rw [hzv_eq (Finset.mem_toList.mp (List.getElem_mem hilt)),
              list_idxOf_getElem_of_nodup (Finset.nodup_toList _) i hilt]
            exact decide_eq_true_eq.mp (mem_filter.mp hi).2
        rw [hcnt_eq]; dsimp only [lbls]; rw [countP_listOfCounts]
        cases l with
        | none =>
          simp only [List.map_cons, decide_true, ↓reduceIte, List.map_map, Function.comp_def,
            reduceCtorEq, decide_false, Bool.false_eq_true, List.sum_cons]
          have hz_map : (N.toList.map fun _ : Fin k ↦ 0) =
              List.replicate N.toList.length 0 :=
            List.map_eq_replicate_iff.mpr fun _ _ ↦ rfl
          rw [hz_map, List.sum_replicate, smul_eq_mul, mul_zero, Nat.add_zero]
        | some c =>
          simp only [List.map_cons, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.map_map, Function.comp_def, Option.some.injEq, List.sum_cons, Nat.zero_add]
          by_cases hcN : c ∈ N
          · have hsum_N : (N.toList.map fun x ↦ if decide (x = c) = true then
                A.counts τ (some x) else 0).sum =
                ∑ x ∈ N, if x = c then A.counts τ (some x) else 0 := by
              have h := (List.sum_toFinset
                (fun x ↦ if decide (x = c) = true then A.counts τ (some x) else 0)
                N.nodup_toList).symm
              rw [Finset.toList_toFinset] at h
              exact h.trans (Finset.sum_congr rfl fun x _ ↦ by
                by_cases hxc : x = c <;> simp [hxc])
            rw [hsum_N, Finset.sum_ite_eq' N c (fun x ↦ A.counts τ (some x))]
            simp only [hcN, ↓reduceIte]
          · have hzero_map : (N.toList.map fun x ↦ if decide (x = c) = true then
                A.counts τ (some x) else 0) = List.replicate N.toList.length 0 :=
              List.map_eq_replicate_iff.mpr fun x hx ↦ by
                have hne : x ≠ c := fun hxc ↦ hcN (hxc ▸ Finset.mem_toList.mp hx)
                simp [hne]
            rw [hzero_map, List.sum_replicate, smul_eq_mul, mul_zero,
              (hvalid.2.2.2 c hcN).2 τ]
      · rw [hvalid.2.1 τ hτ l, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        refine fun v hv ↦ hτ (mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ?_, ⟨v, (mem_filter.mp hv).1⟩⟩)
        exact ((mem_typeClass_iff G U τ v).mp (mem_filter.mp hv).1).2 ▸ Finset.inter_subset_right
  have hz_valid : IsValidCollapsedDesc G U N m (descriptionOf G U z) := hz_desc ▸ hvalid
  have hz_some_card : ∀ c ∈ N, #(univ.filter fun v : V ↦ z v = some c) = m c := fun c hcN ↦
    (card_filter_eq_core_add_types G U z (some c)).trans (hz_valid.2.2.1 c hcN)
  have hz_not_N : ∀ v : V, ∀ c : Fin k, z v = some c → c ∈ N := by
    intro v c hzv; by_contra hcN
    by_cases hvU : v ∈ U
    · exact (hz_valid.2.2.2 c hcN).1 ⟨v, hvU⟩ hzv
    · have hvτ : v ∈ typeClass G U (vertexType G U v) :=
        (mem_typeClass_iff G U _ v).mpr ⟨hvU, rfl⟩
      have hzero : #((typeClass G U (vertexType G U v)).filter fun w ↦ z w = some c) = 0 :=
        (hz_valid.2.2.2 c hcN).2 _
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
      exact hzero v (mem_filter.mpr ⟨hvτ, hzv⟩)
  let Rz := univ.filter fun v : V ↦ z v = none
  let S := (univ : Finset (Fin k)) \ N
  let starVerts := Rz.toList
  let singColors := S.toList
  have hcard_eq : starVerts.length = singColors.length := by
    dsimp only [starVerts, singColors]; rw [Finset.length_toList, Finset.length_toList]
    have hsplit : #Rz + #(univ.filter fun v : V ↦ (z v).isSome) = Fintype.card V := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
        (p := fun v ↦ z v = none)
      have hnot : (univ.filter fun v : V ↦ ¬ z v = none) =
          univ.filter fun v : V ↦ (z v).isSome := by
        ext v; cases hzv : z v <;> simp [hzv]
      rwa [hnot, Finset.card_univ] at h
    have hsome_fib : #(univ.filter fun v : V ↦ (z v).isSome) = ∑ c ∈ N, m c := by
      have heq : (univ.filter fun v : V ↦ (z v).isSome) =
          N.biUnion fun c ↦ univ.filter fun v : V ↦ z v = some c := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        cases hzv : z v with
        | none => simp
        | some c => simp [hz_not_N v c hzv]
      rw [heq, Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        hne (Option.some.inj ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)))]
      exact Finset.sum_congr rfl fun c hcN ↦ hz_some_card c hcN
    have hsum_split : ∑ c ∈ N, m c + ∑ c ∈ S, m c = Fintype.card V := by
      rw [← hm_sum, ← Finset.sum_union Finset.disjoint_sdiff]; congr 1; ext c; simp
    have hS_sum : ∑ c ∈ S, m c = #S := by
      calc ∑ c ∈ S, m c = ∑ _c ∈ S, 1 :=
            Finset.sum_congr rfl fun c hc ↦ hsing c (mem_sdiff.mp hc).2
        _ = #S := by simp
    omega
  let w := repWordOfCollapsedDesc G U hk N A
  have hw_some : ∀ {v : V} {c : Fin k}, z v = some c → w v = c := fun {v c} hz ↦ by
    dsimp only [w, repWordOfCollapsedDesc]; change (match z v with | some c => c | none => _) = c
    rw [hz]
  have hw_none : ∀ {v : V}, z v = none →
      w v = singColors.getD (starVerts.idxOf v) ⟨0, hk⟩ ∧ w v ∈ S := fun {v} hz ↦ by
    have h1 : w v = singColors.getD (starVerts.idxOf v) ⟨0, hk⟩ := by
      dsimp only [w, repWordOfCollapsedDesc]
      change (match z v with | some c => c | none => _) = _
      rw [hz]
    have hv_mem : v ∈ Rz := mem_filter.mpr ⟨mem_univ _, hz⟩
    have hlt : starVerts.idxOf v < singColors.length :=
      hcard_eq ▸ List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hv_mem)
    have hget : singColors.getD (starVerts.idxOf v) ⟨0, hk⟩ = singColors[starVerts.idxOf v] :=
      getD_of_lt singColors _ hlt ⟨0, hk⟩
    exact ⟨h1, h1 ▸ hget ▸ Finset.mem_toList.mp (List.getElem_mem hlt)⟩
  have hw_prof : profile w = m := by
    ext c; by_cases hcN : c ∈ N
    · have hfilt : (univ.filter fun v : V ↦ w v = c) = (univ.filter fun v : V ↦ z v = some c) := by
        ext v; simp only [mem_filter, mem_univ, true_and]
        cases hzv : z v with
        | none =>
          simp only [reduceCtorEq, iff_false]
          exact fun h ↦ (mem_sdiff.mp (hw_none hzv).2).2 (h ▸ hcN)
        | some c' => simp [hw_some hzv]
      rw [profile_def, hfilt]; exact hz_some_card c hcN
    · have hcS : c ∈ S := mem_sdiff.mpr ⟨mem_univ _, hcN⟩
      have hidx_lt : singColors.idxOf c < starVerts.length :=
        hcard_eq.symm ▸ List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hcS)
      let v₀ := starVerts[singColors.idxOf c]
      have hv₀_none : z v₀ = none :=
        (mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem hidx_lt))).2
      have hw_v₀ : w v₀ = c := by
        rw [(hw_none hv₀_none).1]
        have hidx_v₀ : starVerts.idxOf v₀ = singColors.idxOf c :=
          list_idxOf_getElem_of_nodup (Finset.nodup_toList _) _ hidx_lt
        have hlt_c : singColors.idxOf c < singColors.length := hcard_eq ▸ hidx_lt
        rw [hidx_v₀, getD_of_lt singColors _ hlt_c ⟨0, hk⟩, List.getElem_idxOf hlt_c]
      have hfilt : (univ.filter fun v : V ↦ w v = c) = {v₀} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hwc ↦ ?_, fun h ↦ h ▸ hw_v₀⟩
        cases hzv : z v with
        | some c' => rw [hw_some hzv] at hwc; exact (hcN (hwc ▸ hz_not_N v c' hzv)).elim
        | none =>
          have h1 := (hw_none hzv).1.symm.trans (hwc.trans hw_v₀.symm)
          rw [(hw_none hv₀_none).1] at h1
          have hlt1 : starVerts.idxOf v < singColors.length :=
            hcard_eq ▸ List.idxOf_lt_length_iff.mpr
              (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hzv⟩))
          have hlt2 : starVerts.idxOf v₀ < singColors.length :=
            hcard_eq ▸ List.idxOf_lt_length_iff.mpr
              (Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _, hv₀_none⟩))
          rw [getD_of_lt singColors _ hlt1 ⟨0, hk⟩, getD_of_lt singColors _ hlt2 ⟨0, hk⟩] at h1
          have hidx_eq : starVerts.idxOf v = starVerts.idxOf v₀ :=
            (List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp h1
          have hlt1' : starVerts.idxOf v < starVerts.length := hcard_eq.symm ▸ hlt1
          have hlt2' : starVerts.idxOf v₀ < starVerts.length := hcard_eq.symm ▸ hlt2
          have hget : starVerts[starVerts.idxOf v] = starVerts[starVerts.idxOf v₀] := by congr 1
          exact (List.getElem_idxOf hlt1').symm.trans (hget.trans (List.getElem_idxOf hlt2'))
      rw [profile_def, hfilt, Finset.card_singleton, hsing c hcN]
  have hcol : collapseSingletons N w = z := by
    refine funext fun v ↦ ?_
    change (if w v ∈ N then some (w v) else none) = z v
    cases hzv : z v with
    | some c => rw [hw_some hzv]; simp [hz_not_N v c hzv]
    | none => simp [(mem_sdiff.mp (hw_none hzv).2).2]
  exact ⟨hw_prof, by rw [hcol, hz_desc]⟩

private lemma exists_unique_of_sing {V : Type*} [Fintype V] {k : ℕ}
    {N : Finset (Fin k)} {m : Fin k → ℕ} (hsing : ∀ c ∉ N, m c = 1)
    {w : V → Fin k} (hw : profile w = m) {c : Fin k} (hc : c ∉ N) :
    ∃ v : V, w v = c ∧ ∀ u : V, w u = c → u = v := by
  classical
  have hfib : #(univ.filter fun u : V ↦ w u = c) = 1 := by
    rw [← profile_def, hw]; exact hsing c hc
  rw [Finset.card_eq_one] at hfib; rcases hfib with ⟨v₀, hv₀⟩
  have hm : v₀ ∈ ({v₀} : Finset V) := mem_singleton.mpr rfl
  rw [← hv₀, mem_filter] at hm
  refine ⟨v₀, hm.2, fun u hu ↦ ?_⟩
  have hmu : u ∈ ({v₀} : Finset V) := hv₀ ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
  exact mem_singleton.mp hmu

/-- Constructs a color permutation `π : Equiv.Perm (Fin k)` fixing `N` pointwise and mapping
`w₂ v ↦ w₁ (f v)` for every `v` with `w₂ v ∉ N`, whenever `w₁` and `w₂` share profile `m`
with singleton colors outside `N` and `f : V → V` is a bijection preserving `· ∈ N`. -/
private noncomputable def permOfSingletonBij {V : Type*} [Fintype V] {k : ℕ}
    {N : Finset (Fin k)} {m : Fin k → ℕ} (hsing : ∀ c ∉ N, m c = 1)
    {w₁ w₂ : V → Fin k} (hw₁ : profile w₁ = m) (hw₂ : profile w₂ = m)
    {f : V → V} (hf_bij : Function.Bijective f) (hf_N : ∀ v, w₂ v ∈ N ↔ w₁ (f v) ∈ N) :
    Equiv.Perm (Fin k) :=
  let pre : ∀ {c : Fin k}, c ∉ N → V := fun hc ↦
    (exists_unique_of_sing hsing hw₂ hc).choose
  have hpre_spec : ∀ {c : Fin k} (hc : c ∉ N),
      w₂ (pre hc) = c ∧ ∀ u : V, w₂ u = c → u = pre hc := fun hc ↦
    (exists_unique_of_sing hsing hw₂ hc).choose_spec
  let π_fn : Fin k → Fin k := fun c ↦ if hc : c ∈ N then c else w₁ (f (pre hc))
  have hinj : Function.Injective π_fn := by
    intro c₁ c₂ heq; dsimp only [π_fn] at heq
    by_cases h1 : c₁ ∈ N <;> by_cases h2 : c₂ ∈ N
    · simp only [h1, h2, ↓reduceDIte] at heq; exact heq
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h2_nN : w₂ (pre h2) ∉ N := (hpre_spec h2).1.symm ▸ h2
      exact ((hf_N _).not.mp h2_nN (heq ▸ h1)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h1_nN : w₂ (pre h1) ∉ N := (hpre_spec h1).1.symm ▸ h1
      exact ((hf_N _).not.mp h1_nN (heq.symm ▸ h2)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      have h1_nN : w₁ (f (pre h1)) ∉ N := (hf_N _).not.mp ((hpre_spec h1).1.symm ▸ h1)
      have hfv : f (pre h1) = f (pre h2) :=
        (exists_unique_of_sing hsing hw₁ h1_nN).choose_spec.2 (f (pre h1)) rfl |>.trans
          ((exists_unique_of_sing hsing hw₁ h1_nN).choose_spec.2 (f (pre h2)) heq.symm).symm
      exact (hpre_spec h1).1.symm.trans ((congrArg w₂ (hf_bij.1 hfv)).trans (hpre_spec h2).1)
  Equiv.ofBijective π_fn ((Fintype.bijective_iff_injective_and_card π_fn).mpr ⟨hinj, rfl⟩)

private lemma permOfSingletonBij_fix {V : Type*} [Fintype V] {k : ℕ}
    {N : Finset (Fin k)} {m : Fin k → ℕ} (hsing : ∀ c ∉ N, m c = 1)
    {w₁ w₂ : V → Fin k} (hw₁ : profile w₁ = m) (hw₂ : profile w₂ = m)
    {f : V → V} (hf_bij : Function.Bijective f) (hf_N : ∀ v, w₂ v ∈ N ↔ w₁ (f v) ∈ N)
    {c : Fin k} (hc : c ∈ N) :
    permOfSingletonBij hsing hw₁ hw₂ hf_bij hf_N c = c := by
  dsimp only [permOfSingletonBij]; simp [hc]

private lemma permOfSingletonBij_sing {V : Type*} [Fintype V] {k : ℕ}
    {N : Finset (Fin k)} {m : Fin k → ℕ} (hsing : ∀ c ∉ N, m c = 1)
    {w₁ w₂ : V → Fin k} (hw₁ : profile w₁ = m) (hw₂ : profile w₂ = m)
    {f : V → V} (hf_bij : Function.Bijective f) (hf_N : ∀ v, w₂ v ∈ N ↔ w₁ (f v) ∈ N)
    {v : V} (hv : w₂ v ∉ N) :
    permOfSingletonBij hsing hw₁ hw₂ hf_bij hf_N (w₂ v) = w₁ (f v) := by
  dsimp only [permOfSingletonBij]; simp only [Equiv.ofBijective_apply, hv, ↓reduceDIte]
  have hv_eq : v = (exists_unique_of_sing hsing hw₂ hv).choose :=
    (exists_unique_of_sing hsing hw₂ hv).choose_spec.2 v rfl
  rw [← hv_eq]

/-- Any two words with the same profile `m` (singleton outside `N`) and the same collapsed
description relative to `(U, N)` have the same `minProperDist G k`. -/
theorem minProperDist_eq_of_collapsed_desc_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} (hclique : G.IsClique (Uᶜ : Set V))
    {k : ℕ} (hc : G.Colorable k) {N : Finset (Fin k)} {m : Fin k → ℕ} (hsing : ∀ c ∉ N, m c = 1)
    {w₁ w₂ : V → Fin k} (hw₁ : profile w₁ = m) (hw₂ : profile w₂ = m)
    (hdesc : descriptionOf G U (collapseSingletons N w₁) =
      descriptionOf G U (collapseSingletons N w₂)) :
    minProperDist G k w₁ = minProperDist G k w₂ := by
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := (descriptionOf_eq_iff_exists_typeAutomorphism G U _ _).mp hdesc
  have hf_N : ∀ v : V, w₂ v ∈ N ↔ w₁ (γ v) ∈ N := fun v ↦ by
    have h : (if w₂ v ∈ N then some (w₂ v) else none) =
        (if w₁ (γ v) ∈ N then some (w₁ (γ v)) else none) := congrFun hγ_eq v
    by_cases h2 : w₂ v ∈ N <;> by_cases h1 : w₁ (γ v) ∈ N <;> simp [h2, h1] at h ⊢
  let π := permOfSingletonBij hsing hw₁ hw₂ γ.bijective hf_N
  have hπ_w : ∀ v : V, π (w₂ v) = w₁ (γ v) := fun v ↦ by
    by_cases h2 : w₂ v ∈ N
    · rw [permOfSingletonBij_fix hsing hw₁ hw₂ γ.bijective hf_N h2]
      have h : (if w₂ v ∈ N then some (w₂ v) else none) =
          (if w₁ (γ v) ∈ N then some (w₁ (γ v)) else none) := congrFun hγ_eq v
      simp only [h2, (hf_N v).mp h2, ↓reduceIte, Option.some.injEq] at h
      exact h
    · exact permOfSingletonBij_sing hsing hw₁ hw₂ γ.bijective hf_N h2
  let iso : G ≃g G := typeAutomorphisms.toGraphIso (Or.inr hclique) ⟨γ, hγ_mem⟩
  have hle_symm : ∀ {a b : V → Fin k} (e : G ≃g G) (σ : Equiv.Perm (Fin k)),
      (∀ v, σ (b v) = a (e v)) → minProperDist G k b ≤ minProperDist G k a := by
    intro a b e σ hσ
    obtain ⟨y, hy⟩ := exists_coloring_hammingDist_eq_minProperDist hc a
    let y' : G.Coloring (Fin k) :=
      Coloring.mk (fun v ↦ σ.symm (y (e v))) fun huv hadj ↦
        y.valid (e.map_rel_iff.mpr huv) (σ.symm.injective hadj)
    refine (minProperDist_le b y').trans (le_of_eq (hy ▸ ?_))
    dsimp only [hammingDist]
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun u hu ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [← hσ v]
      intro h; apply hv
      change b v = σ.symm (y (e v))
      exact (σ.symm_apply_eq.mpr h.symm).symm
    · refine ⟨e.symm u, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply u⟩
      simp only [mem_filter, mem_univ, true_and] at hu
      intro h; apply hu
      have h1 := hσ (e.symm u); rw [e.apply_symm_apply] at h1
      change b (e.symm u) = σ.symm (y (e (e.symm u))) at h
      have h2 : y (e (e.symm u)) = y u := congrArg y (e.apply_symm_apply u)
      rw [← h1, ← h2]; exact σ.eq_symm_apply.mp h
  apply le_antisymm
  · exact hle_symm iso.symm π.symm fun v ↦ by
      have h := hπ_w (γ.symm v)
      have happ : γ (γ.symm v) = v := γ.apply_symm_apply v
      change π (w₂ (iso.symm v)) = w₁ (γ (γ.symm v)) at h
      rw [happ] at h; exact π.symm_apply_eq.mpr h.symm
  · exact hle_symm iso π hπ_w

/-- Canonical choice of promoted singleton colors determined by a subset `P_U` of source-star
positions in `U` and a vector `h` of outside star counts per type `τ ∈ nonemptyTypes G U`. -/
noncomputable def promotedColorsOf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (N : Finset (Fin k)) (w : V → Fin k)
    (P_U : Finset U) (h : Finset V → ℕ) : Finset (Fin k) :=
  let chosenOut := (nonemptyTypes G U).biUnion fun τ ↦
    (((typeClass G U τ).filter fun v ↦ w v ∉ N).toList.take (h τ)).toFinset
  (P_U.image fun u : U ↦ w u.1) ∪ (chosenOut.image w)

private def markPromoted {V : Type*} {k : ℕ} (N P : Finset (Fin k)) (w : V → Fin k) :
    V → Option (Option (Fin k)) :=
  fun v ↦ if w v ∈ N then some (some (w v)) else if w v ∈ P then some none else none

/-- Every color class of an optimal proper `k`-coloring relative to a full-profile word `w`
is nonempty (`1 ≤ profile y c`). -/
lemma coloring_profile_pos_of_minProperDist {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {w : V → Fin k} (hw_pos : ∀ c : Fin k, 1 ≤ profile w c)
    {y : G.Coloring (Fin k)} (hy : hammingDist w y = minProperDist G k w) (c : Fin k) :
    1 ≤ profile (y : V → Fin k) c := by
  classical
  by_contra h0
  have hzero : profile (y : V → Fin k) c = 0 := by omega
  have hnone : ∀ v : V, y v ≠ c := fun v hv ↦ by
    have hm : v ∈ univ.filter fun u ↦ y u = c := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [profile_def, Finset.card_eq_zero] at hzero; rw [hzero] at hm; exact notMem_empty v hm
  have hfib : 0 < #(univ.filter fun v : V ↦ w v = c) := by
    rw [← profile_def]; exact hw_pos c
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hfib
  have hwv₀ : w v₀ = c := (mem_filter.mp hv₀).2
  let y' : G.Coloring (Fin k) :=
    Coloring.mk (fun v ↦ if v = v₀ then c else y v) fun {u v} huv heq ↦ by
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · subst hu hv; exact G.loopless.irrefl _ huv
      · simp only [hu, hv, ↓reduceIte] at heq; exact hnone v heq.symm
      · simp only [hu, hv, ↓reduceIte] at heq; exact hnone u heq
      · simp only [hu, hv, ↓reduceIte] at heq; exact y.valid huv heq
  have hlt : hammingDist w y' < hammingDist w y := by
    dsimp only [hammingDist]
    refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      change w u ≠ (if u = v₀ then c else y u) at hu
      by_cases huv₀ : u = v₀
      · subst huv₀; simp [hwv₀] at hu
      · simp only [huv₀, ↓reduceIte] at hu; exact hu
    · have hv₀_in : v₀ ∈ univ.filter fun u ↦ w u ≠ y u :=
        mem_filter.mpr ⟨mem_univ _, hwv₀.symm ▸ (hnone v₀).symm⟩
      have hv₀_out := hsub hv₀_in
      simp only [mem_filter, mem_univ, true_and] at hv₀_out
      change w v₀ ≠ (if v₀ = v₀ then c else y v₀) at hv₀_out
      simp [hwv₀] at hv₀_out
  have hle := minProperDist_le w y'
  omega

/-- **Promoted-color symmetry (, Lemma 5.8)**: Given `w` of profile `m`
(singleton outside `N`) and an optimal proper coloring `y`, there exists a proper coloring `y'`
with `hammingDist w y' = hammingDist w y` whose nonsingleton colors equal
`N₁ ∪ promotedColorsOf ...` for some `N₁ ⊆ N`, `P_U ⊆ {u : U | w u.1 ∉ N}`, and outside count
vector `h`. -/
theorem exists_promoted_symm_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} (hclique : G.IsClique (Uᶜ : Set V))
    {k : ℕ} {N : Finset (Fin k)} {m : Fin k → ℕ} (hm_pos : ∀ c : Fin k, 1 ≤ m c)
    (hsing : ∀ c ∉ N, m c = 1) {w : V → Fin k} (hw : profile w = m)
    {y : G.Coloring (Fin k)} (hy : hammingDist w y = minProperDist G k w) :
    ∃ N₁ ∈ N.powerset,
      ∃ P_U ∈ (U.attach.filter fun u : U ↦ w u.1 ∉ N).powerset,
        ∃ h : Finset V → ℕ,
          (∑ τ ∈ nonemptyTypes G U, h τ ≤ Fintype.card V - k) ∧
          (∀ τ ∉ nonemptyTypes G U, h τ = 0) ∧
          (∀ τ ∈ nonemptyTypes G U, h τ ≤ #((typeClass G U τ).filter fun v ↦ w v ∉ N)) ∧
          ∃ y' : G.Coloring (Fin k),
            hammingDist w y' = hammingDist w y ∧
            (univ.filter fun c : Fin k ↦ 2 ≤ profile (y' : V → Fin k) c) =
              N₁ ∪ promotedColorsOf G U N w P_U h := by
  let N' : Finset (Fin k) := univ.filter fun c ↦ 2 ≤ profile (y : V → Fin k) c
  let N₁ : Finset (Fin k) := N' ∩ N
  let P : Finset (Fin k) := N' \ N
  let P_U : Finset U := U.attach.filter fun u : U ↦ w u.1 ∈ P
  let h : Finset V → ℕ := fun τ ↦
    if τ ∈ nonemptyTypes G U then #((typeClass G U τ).filter fun v ↦ w v ∈ P) else 0
  have hPU_sub : P_U ⊆ U.attach.filter fun u : U ↦ w u.1 ∉ N := fun u hu ↦
    mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp (mem_filter.mp hu).2).2⟩
  have hh_le : ∀ τ ∈ nonemptyTypes G U,
      h τ ≤ #((typeClass G U τ).filter fun v ↦ w v ∉ N) := fun τ hτ ↦ by
    dsimp only [h]; simp only [hτ, ↓reduceIte]
    exact Finset.card_le_card fun v hv ↦
      mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_sdiff.mp (mem_filter.mp hv).2).2⟩
  have hw_inj_star : Set.InjOn w {v : V | w v ∉ N} := fun v₁ hv1 v₂ hv2 heq ↦ by
    have hfib : #(univ.filter fun u : V ↦ w u = w v₁) = 1 := by
      rw [← profile_def, hw]; exact hsing _ hv1
    rw [Finset.card_eq_one] at hfib; rcases hfib with ⟨u₀, hu₀⟩
    have hm1 : v₁ ∈ ({u₀} : Finset V) := hu₀ ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hm2 : v₂ ∈ ({u₀} : Finset V) := hu₀ ▸ mem_filter.mpr ⟨mem_univ _, heq.symm⟩
    exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
  have hP_card : #P ≤ Fintype.card V - k := by
    have hN'_card : #N' ≤ Fintype.card V - k := by
      have htot : ∑ c : Fin k, profile (y : V → Fin k) c = Fintype.card V :=
        sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k
          ((mem_feasibleProfilesOf_iff G k _).mpr ⟨y, rfl⟩))
      have hsum_all : ∑ c : Fin k, (profile (y : V → Fin k) c - 1) = Fintype.card V - k := by
        have h1 : ∑ c : Fin k, (profile (y : V → Fin k) c - 1) + ∑ _c : Fin k, 1 =
            ∑ c : Fin k, profile (y : V → Fin k) c := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by
            have := coloring_profile_pos_of_minProperDist (hw ▸ hm_pos) hy c; omega
        simp [htot] at h1; omega
      have hle_sum : ∑ c ∈ N', (profile (y : V → Fin k) c - 1) ≤ Fintype.card V - k :=
        (Finset.sum_le_sum_of_subset (Finset.subset_univ N')).trans_eq hsum_all
      have hN'_le_sum : #N' ≤ ∑ c ∈ N', (profile (y : V → Fin k) c - 1) := by
        calc #N' = ∑ _c ∈ N', 1 := by simp
          _ ≤ ∑ c ∈ N', (profile (y : V → Fin k) c - 1) :=
              Finset.sum_le_sum fun c hc ↦ by have := (mem_filter.mp hc).2; omega
      exact hN'_le_sum.trans hle_sum
    exact (Finset.card_le_card Finset.sdiff_subset).trans hN'_card
  have hh_sum : ∑ τ ∈ nonemptyTypes G U, h τ ≤ Fintype.card V - k := by
    have hsum_eq : ∑ τ ∈ nonemptyTypes G U, h τ =
        #((nonemptyTypes G U).biUnion fun τ ↦ (typeClass G U τ).filter fun v ↦ w v ∈ P) := by
      rw [Finset.card_biUnion (fun τ₁ _ τ₂ _ hne ↦
        (typeClass_disjoint G U hne).mono (filter_subset _ _) (filter_subset _ _))]
      exact Finset.sum_congr rfl fun τ hτ ↦ by dsimp only [h]; simp [hτ]
    rw [hsum_eq]
    have hle : #((nonemptyTypes G U).biUnion fun τ ↦
        (typeClass G U τ).filter fun v ↦ w v ∈ P) ≤ #P := by
      refine Finset.card_le_card_of_injOn w (fun v hv ↦ ?_) (hw_inj_star.mono fun v hv ↦ ?_)
      · rcases mem_biUnion.mp hv with ⟨_, _, hv2⟩; exact (mem_filter.mp hv2).2
      · rcases mem_biUnion.mp hv with ⟨_, _, hv2⟩; exact (mem_sdiff.mp (mem_filter.mp hv2).2).2
    exact hle.trans hP_card
  let P₀ := promotedColorsOf G U N w P_U h
  let chosenOut := (nonemptyTypes G U).biUnion fun τ ↦
    (((typeClass G U τ).filter fun v ↦ w v ∉ N).toList.take (h τ)).toFinset
  let allChosen := (P_U.image Subtype.val) ∪ chosenOut
  have hall_nN : ∀ v ∈ allChosen, w v ∉ N := fun v hv ↦ by
    rcases mem_union.mp hv with hv1 | hv2
    · rcases mem_image.mp hv1 with ⟨u, hu, rfl⟩
      exact (mem_filter.mp (hPU_sub hu)).2
    · rcases mem_biUnion.mp hv2 with ⟨τ, _, hv3⟩
      have hmem_l := List.mem_of_mem_take (List.mem_toFinset.mp hv3)
      exact (mem_filter.mp (Finset.mem_toList.mp hmem_l)).2
  have hP₀_eq : P₀ = allChosen.image w := by
    dsimp only [P₀, promotedColorsOf, allChosen, chosenOut]
    rw [Finset.image_union, Finset.image_image]; rfl
  have hP₀_iff : ∀ v : V, w v ∉ N → (w v ∈ P₀ ↔ v ∈ allChosen) := fun v hv ↦ by
    rw [hP₀_eq, mem_image]
    exact ⟨fun ⟨u, hu, hwu⟩ ↦ hw_inj_star (hall_nN u hu) hv hwu ▸ hu, fun hv_in ↦ ⟨v, hv_in, rfl⟩⟩
  have hdesc_mark : descriptionOf G U (markPromoted N P₀ w) =
      descriptionOf G U (markPromoted N P w) := by
    refine WordDescription.ext (funext fun u ↦ ?_) (funext fun τ ↦ funext fun l ↦ ?_)
    · change markPromoted N P₀ w u.1 = markPromoted N P w u.1
      dsimp only [markPromoted]
      by_cases huN : w u.1 ∈ N
      · simp [huN]
      · simp only [huN, ↓reduceIte]
        have h1 : w u.1 ∈ P₀ ↔ u ∈ P_U := by
          rw [hP₀_iff u.1 huN]; dsimp only [allChosen, chosenOut]; rw [mem_union, mem_image]
          refine ⟨fun hmem ↦ ?_, fun hu ↦ Or.inl ⟨u, hu, rfl⟩⟩
          rcases hmem with ⟨u', hu', heq⟩ | hv_out
          · exact Subtype.ext heq ▸ hu'
          · rcases mem_biUnion.mp hv_out with ⟨τ, _, hv3⟩
            have hτv := (mem_typeClass_iff G U τ u.1).mp (mem_filter.mp
              (Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hv3)))).1
            exact (hτv.1 u.2).elim
        have h2 : w u.1 ∈ P ↔ u ∈ P_U := by
          dsimp only [P_U]; rw [mem_filter]; simp
        by_cases huP : u ∈ P_U
        · simp [h1.mpr huP, h2.mpr huP]
        · have h1' : w u.1 ∉ P₀ := fun hm ↦ huP (h1.mp hm)
          have h2' : w u.1 ∉ P := fun hm ↦ huP (h2.mp hm)
          simp [h1', h2']
    · change #((typeClass G U τ).filter fun v ↦ markPromoted N P₀ w v = l) =
        #((typeClass G U τ).filter fun v ↦ markPromoted N P w v = l)
      by_cases hτ : τ ∈ nonemptyTypes G U
      · cases l with
        | some l' =>
          cases l' with
          | some c =>
            congr 1; refine Finset.filter_congr fun v _ ↦ ?_
            by_cases hvN : w v ∈ N <;> simp [markPromoted, hvN]
          | none =>
            have hleft : #((typeClass G U τ).filter fun v ↦
                markPromoted N P₀ w v = some none) = h τ := by
              have hfilt_eq : ((typeClass G U τ).filter fun v ↦ markPromoted N P₀ w v = some none) =
                  (((typeClass G U τ).filter fun v ↦ w v ∉ N).toList.take (h τ)).toFinset := by
                rw [Finset.ext_iff]; intro v
                refine ⟨fun hmem ↦ ?_, fun hv_take ↦ ?_⟩
                · obtain ⟨hvτ, hm⟩ := mem_filter.mp hmem
                  dsimp only [markPromoted] at hm
                  by_cases hvN : w v ∈ N
                  · simp [hvN] at hm
                  · simp only [hvN, ↓reduceIte] at hm
                    have hvP₀ : w v ∈ P₀ := by by_contra hnp; simp [hnp] at hm
                    rcases mem_union.mp ((hP₀_iff v hvN).mp hvP₀) with hvU | hv_out
                    · rcases mem_image.mp hvU with ⟨u, _, rfl⟩
                      exact (((mem_typeClass_iff G U τ u.1).mp hvτ).1 u.2).elim
                    · rcases mem_biUnion.mp hv_out with ⟨τ', _, hv3⟩
                      have hvτ' := (mem_filter.mp
                        (Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hv3)))).1
                      have hτeq : τ = τ' :=
                        ((mem_typeClass_iff G U τ v).mp hvτ).2.symm.trans
                          ((mem_typeClass_iff G U τ' v).mp hvτ').2
                      subst hτeq; exact hv3
                · have hv_take' := List.mem_toFinset.mp hv_take
                  have hv_mem := mem_filter.mp
                    (Finset.mem_toList.mp (List.mem_of_mem_take hv_take'))
                  refine mem_filter.mpr ⟨hv_mem.1, ?_⟩
                  have hv_in : v ∈ allChosen :=
                    mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨τ, hτ, hv_take⟩))
                  dsimp only [markPromoted]
                  simp [hv_mem.2, (hP₀_iff v hv_mem.2).mpr hv_in]
              rw [hfilt_eq, List.toFinset_card_of_nodup (Finset.nodup_toList _).take,
                List.length_take]
              have hlen_le : h τ ≤ ((typeClass G U τ).filter fun v ↦ w v ∉ N).toList.length := by
                rw [Finset.length_toList]; exact hh_le τ hτ
              exact Nat.min_eq_left hlen_le
            have hright : #((typeClass G U τ).filter fun v ↦
                markPromoted N P w v = some none) = h τ := by
              have hfilt_eq : ((typeClass G U τ).filter fun v ↦ markPromoted N P w v = some none) =
                  (typeClass G U τ).filter fun v ↦ w v ∈ P := by
                refine Finset.filter_congr fun v _ ↦ ?_
                simp only [markPromoted]
                refine ⟨fun hm ↦ ?_, fun hvP ↦ ?_⟩
                · by_cases hvN : w v ∈ N
                  · simp [hvN] at hm
                  · simp only [hvN, ↓reduceIte] at hm
                    by_contra hnp; simp [hnp] at hm
                · simp [(mem_sdiff.mp hvP).2, hvP]
              rw [hfilt_eq]; dsimp only [h]; simp [hτ]
            rw [hleft, hright]
        | none =>
          have hsum1 := sum_descriptionOf_counts G U (markPromoted N P₀ w) τ
          have hsum2 := sum_descriptionOf_counts G U (markPromoted N P w) τ
          rw [Fintype.sum_option, Fintype.sum_option] at hsum1 hsum2
          have hsome_eq : (descriptionOf G U (markPromoted N P₀ w)).counts τ (some none) +
              (∑ c : Fin k, (descriptionOf G U (markPromoted N P₀ w)).counts τ (some (some c))) =
              (descriptionOf G U (markPromoted N P w)).counts τ (some none) +
              (∑ c : Fin k, (descriptionOf G U (markPromoted N P w)).counts τ (some (some c))) := by
            have h1 : (descriptionOf G U (markPromoted N P₀ w)).counts τ (some none) =
                (descriptionOf G U (markPromoted N P w)).counts τ (some none) := by
              change #((typeClass G U τ).filter fun v ↦ markPromoted N P₀ w v = some none) =
                #((typeClass G U τ).filter fun v ↦ markPromoted N P w v = some none)
              have hleft : #((typeClass G U τ).filter fun v ↦
                  markPromoted N P₀ w v = some none) = h τ := by
                have hfilt_eq : ((typeClass G U τ).filter fun v ↦
                    markPromoted N P₀ w v = some none) =
                    (((typeClass G U τ).filter fun v ↦ w v ∉ N).toList.take (h τ)).toFinset := by
                  rw [Finset.ext_iff]; intro v
                  refine ⟨fun hmem ↦ ?_, fun hv_take ↦ ?_⟩
                  · obtain ⟨hvτ, hm⟩ := mem_filter.mp hmem
                    dsimp only [markPromoted] at hm
                    by_cases hvN : w v ∈ N
                    · simp [hvN] at hm
                    · simp only [hvN, ↓reduceIte] at hm
                      have hvP₀ : w v ∈ P₀ := by by_contra hnp; simp [hnp] at hm
                      rcases mem_union.mp ((hP₀_iff v hvN).mp hvP₀) with hvU | hv_out
                      · rcases mem_image.mp hvU with ⟨u, _, rfl⟩
                        exact (((mem_typeClass_iff G U τ u.1).mp hvτ).1 u.2).elim
                      · rcases mem_biUnion.mp hv_out with ⟨τ', _, hv3⟩
                        have hvτ' := (mem_filter.mp (Finset.mem_toList.mp
                          (List.mem_of_mem_take (List.mem_toFinset.mp hv3)))).1
                        have hτeq : τ = τ' :=
                          ((mem_typeClass_iff G U τ v).mp hvτ).2.symm.trans
                            ((mem_typeClass_iff G U τ' v).mp hvτ').2
                        subst hτeq; exact hv3
                  · have hv_take' := List.mem_toFinset.mp hv_take
                    have hv_mem := mem_filter.mp
                      (Finset.mem_toList.mp (List.mem_of_mem_take hv_take'))
                    refine mem_filter.mpr ⟨hv_mem.1, ?_⟩
                    have hv_in : v ∈ allChosen := mem_union.mpr
                      (Or.inr (mem_biUnion.mpr ⟨τ, hτ, hv_take⟩))
                    dsimp only [markPromoted]
                    simp [hv_mem.2, (hP₀_iff v hv_mem.2).mpr hv_in]
                rw [hfilt_eq, List.toFinset_card_of_nodup (Finset.nodup_toList _).take,
                  List.length_take]
                have hlen_le : h τ ≤ ((typeClass G U τ).filter fun v ↦ w v ∉ N).toList.length := by
                  rw [Finset.length_toList]; exact hh_le τ hτ
                exact Nat.min_eq_left hlen_le
              have hright : #((typeClass G U τ).filter fun v ↦
                  markPromoted N P w v = some none) = h τ := by
                have hfilt_eq : ((typeClass G U τ).filter fun v ↦
                    markPromoted N P w v = some none) =
                    (typeClass G U τ).filter fun v ↦ w v ∈ P := by
                  refine Finset.filter_congr fun v _ ↦ ?_
                  simp only [markPromoted]
                  refine ⟨fun hm ↦ ?_, fun hvP ↦ ?_⟩
                  · by_cases hvN : w v ∈ N
                    · simp [hvN] at hm
                    · simp only [hvN, ↓reduceIte] at hm
                      by_contra hnp; simp [hnp] at hm
                  · simp [(mem_sdiff.mp hvP).2, hvP]
                rw [hfilt_eq]; dsimp only [h]; simp [hτ]
              rw [hleft, hright]
            have h2 : (∑ c : Fin k,
                (descriptionOf G U (markPromoted N P₀ w)).counts τ (some (some c))) =
                ∑ c : Fin k,
                (descriptionOf G U (markPromoted N P w)).counts τ (some (some c)) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              change #((typeClass G U τ).filter fun v ↦ markPromoted N P₀ w v = some (some c)) =
                #((typeClass G U τ).filter fun v ↦ markPromoted N P w v = some (some c))
              congr 1; refine Finset.filter_congr fun v _ ↦ ?_
              by_cases hvN : w v ∈ N <;> simp [markPromoted, hvN]
            rw [h1, h2]
          change (descriptionOf G U (markPromoted N P₀ w)).counts τ none =
            (descriptionOf G U (markPromoted N P w)).counts τ none
          omega
      · have hemp : typeClass G U τ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv; apply hτ
          refine mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨v, hv⟩⟩
          exact ((mem_typeClass_iff G U τ v).mp hv).2 ▸ Finset.inter_subset_right
        simp [hemp]
  obtain ⟨γ, hγ_mem, hγ_eq⟩ :=
    (descriptionOf_eq_iff_exists_typeAutomorphism G U (markPromoted N P w) (markPromoted N P₀ w)).mp
      hdesc_mark.symm
  have hf_N : ∀ v : V, w v ∈ N ↔ w (γ v) ∈ N := fun v ↦ by
    have h := congrFun hγ_eq v; dsimp only [Function.comp_apply, markPromoted] at h
    by_cases h1 : w v ∈ N <;> by_cases h2 : w (γ v) ∈ N <;> simp [h1, h2] at h ⊢
  let π := permOfSingletonBij hsing hw hw γ.bijective hf_N
  have hπ_w : ∀ v : V, π (w v) = w (γ v) := fun v ↦ by
    by_cases h1 : w v ∈ N
    · rw [permOfSingletonBij_fix hsing hw hw γ.bijective hf_N h1]
      have h := congrFun hγ_eq v
      simp only [Function.comp_apply, markPromoted, h1, (hf_N v).mp h1, ↓reduceIte,
        Option.some.injEq] at h
      exact h
    · exact permOfSingletonBij_sing hsing hw hw γ.bijective hf_N h1
  let iso : G ≃g G := typeAutomorphisms.toGraphIso (Or.inr hclique) ⟨γ, hγ_mem⟩
  let y' : G.Coloring (Fin k) :=
    Coloring.mk (fun v ↦ π.symm (y (iso v))) fun huv hadj ↦
      y.valid (iso.map_rel_iff.mpr huv) (π.symm.injective hadj)
  have hdist : hammingDist w y' = hammingDist w y := by
    dsimp only [hammingDist]
    refine Finset.card_bij (fun v _ ↦ γ v) (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ γ.injective h) (fun u hu ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [← hπ_w v]
      intro h; apply hv
      change w v = π.symm (y (iso v))
      exact (π.symm_apply_eq.mpr h.symm).symm
    · refine ⟨γ.symm u, mem_filter.mpr ⟨mem_univ _, ?_⟩, γ.apply_symm_apply u⟩
      simp only [mem_filter, mem_univ, true_and] at hu
      intro h; apply hu
      have h1 := hπ_w (γ.symm u); rw [γ.apply_symm_apply] at h1
      change w (γ.symm u) = π.symm (y (iso (γ.symm u))) at h
      have h2 : y (iso (γ.symm u)) = y u := congrArg y (γ.apply_symm_apply u)
      rw [← h1, ← h2]; exact π.eq_symm_apply.mp h
  have hN'_eq : (univ.filter fun c : Fin k ↦ 2 ≤ profile (y' : V → Fin k) c) = N₁ ∪ P₀ := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_union]
    have hprof_c : profile (y' : V → Fin k) c = profile (y : V → Fin k) (π c) := by
      rw [profile_def, profile_def]
      refine Finset.card_bij (fun v _ ↦ γ v) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ γ.injective h) (fun u hu ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact π.symm_apply_eq.mp hv
      · refine ⟨γ.symm u, mem_filter.mpr ⟨mem_univ _, ?_⟩, γ.apply_symm_apply u⟩
        simp only [mem_filter, mem_univ, true_and] at hu
        change π.symm (y (γ (γ.symm u))) = c; rw [γ.apply_symm_apply]; exact π.symm_apply_eq.mpr hu
    rw [hprof_c]
    by_cases hcN : c ∈ N
    · have hπc : π c = c := permOfSingletonBij_fix hsing hw hw γ.bijective hf_N hcN
      rw [hπc]
      have hnotP₀ : c ∉ P₀ := fun hm ↦ by
        rw [hP₀_eq, mem_image] at hm; rcases hm with ⟨v, hv, hvc⟩
        exact hall_nN v hv (hvc ▸ hcN)
      simp [N₁, N', hcN, hnotP₀]
    · have hnotN₁ : c ∉ N₁ := fun hm ↦ hcN (mem_inter.mp hm).2
      have hfib : #(univ.filter fun v : V ↦ w v = c) = 1 := by
        rw [← profile_def, hw]; exact hsing c hcN
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (hfib ▸ Nat.zero_lt_one)
      have hwv₀ : w v₀ = c := (mem_filter.mp hv₀).2
      have hv₀_nN : w v₀ ∉ N := hwv₀.symm ▸ hcN
      have hπc : π c = w (γ v₀) :=
        hwv₀ ▸ permOfSingletonBij_sing hsing hw hw γ.bijective hf_N hv₀_nN
      have hγ_nN : w (γ v₀) ∉ N := (hf_N v₀).not.mp hv₀_nN
      have hm_mark := congrFun hγ_eq v₀
      simp only [Function.comp_apply, markPromoted, hv₀_nN, hγ_nN, ↓reduceIte] at hm_mark
      have hiff_P : w (γ v₀) ∈ P ↔ c ∈ P₀ := by
        rw [← hwv₀]; by_cases h1 : w (γ v₀) ∈ P <;> by_cases h2 : w v₀ ∈ P₀ <;>
          simp [h1, h2] at hm_mark ⊢
      rw [hπc]
      simp only [hnotN₁, false_or, ← hiff_P, P, N', mem_sdiff, mem_filter, mem_univ, true_and,
        hγ_nN, not_false_eq_true, and_true]
  exact ⟨N₁, mem_powerset.mpr Finset.inter_subset_right, P_U, mem_powerset.mpr hPU_sub,
    h, hh_sum, fun τ hτ ↦ by dsimp only [h]; simp [hτ], hh_le, y', hdist, hN'_eq⟩


end WeakCocoverAlgorithm

end Papers.arxiv_2610_13556
