module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.PositionCA

import Mathlib.Tactic.Linarith

/-!
# Preservation of Non-Replication under Infinite-Bound Rewriting

This module characterizes replication (`main.tex:887-891`) syntactically on position counter
automata of flat c-regexes and proves that rewriting unbounded counting operators `s^{l, ∞}` as
`s^{l, l} · s*` (`main.tex:414-416`, `918-928`) preserves non-replication.

## Main results

- `CRegex.rewriteInf_not_isReplicating`: if `positionCA B r` is non-replicating for a flat
  c-regex `r`, then `positionCA B r.rewriteInf` is also non-replicating.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib Cslib.Automata

universe u v

namespace CRegex

variable {A : Type u} {P : Type v}

/-- Syntactic characterization of replication inside a flat position CA: a position `p` in some
counter scope `c` has two distinct non-reset follow edges staying inside scope `c` whose target
predicates have nonempty intersection. -/
private def HasReplicatingPair (B : EffectiveBooleanAlgebra A P) (r : CRegex P) : Prop :=
  ∃ (c : CounterVar r) (p : Pos r), owner r p = some c ∧
    ∃ (k₁ k₂ : EdgeKind) (q₁ q₂ : Pos r),
      (k₁, q₁) ≠ (k₂, q₂) ∧
      (p, k₁, q₁) ∈ followList r ∧ (p, k₂, q₂) ∈ followList r ∧
      owner r q₁ = some c ∧ owner r q₂ = some c ∧
      k₁ ≠ .resetLoop ∧ k₂ ≠ .resetLoop ∧
      (B.denote (predOf r q₁) ∩ B.denote (predOf r q₂)).Nonempty

private theorem isReplicating_iff_hasReplicatingPair (B : EffectiveBooleanAlgebra A P)
    {r : CRegex P} (hf : r.IsFlat) :
    (positionCA B r).IsReplicating ↔ HasReplicatingPair B r := by
  constructor
  · rintro ⟨c, s, hsc, i, j, hij, hsi, hsj, hai, haj, hne⟩
    rw [positionCA_inScope_iff B hf] at hsc
    cases s with
    | none => simp at hsc
    | some p =>
      simp only [Option.bind_some] at hsc
      let fl := (firstList r).map (fun q ↦ mkPosTransition r none .normal q)
      let fw := (followList r).map (fun e ↦ mkPosTransition r (some e.1) e.2.1 e.2.2)
      have hlen : (positionCA B r).transitions = fl ++ fw := rfl
      have extract : ∀ (idx : Fin (positionCA B r).transitions.length),
          ((positionCA B r).transitions[idx]).src = some p →
          ∃ idx' : Fin (followList r).length,
            idx.val = fl.length + idx'.val ∧
            (positionCA B r).transitions[idx] =
              mkPosTransition r (some (followList r)[idx'].1)
                (followList r)[idx'].2.1 (followList r)[idx'].2.2 := by
        intro idx hsrc
        by_cases hlt : idx.val < fl.length
        · have hget : (positionCA B r).transitions[idx] = fl[idx.val] := by
            simp only [hlen]
            exact List.getElem_append_left hlt
          rw [hget] at hsrc
          simp [fl, mkPosTransition_src] at hsrc
        · have hge : fl.length ≤ idx.val := Nat.le_of_not_lt hlt
          have hlt2 : idx.val - fl.length < (followList r).length := by
            have := idx.isLt
            simp only [hlen, List.length_append, fw, List.length_map] at this
            omega
          refine ⟨⟨idx.val - fl.length, hlt2⟩, by dsimp; omega, ?_⟩
          have hget : (positionCA B r).transitions[idx] = fw[idx.val - fl.length]'(by
              simpa [fw] using hlt2) := by
            simp only [hlen]
            exact List.getElem_append_right hge
          rw [hget]
          simp [fw]
      obtain ⟨i', hi'eq, hti⟩ := extract i hsi
      obtain ⟨j', hj'eq, htj⟩ := extract j hsj
      have hij' : i' ≠ j' := by
        intro heq; apply hij; exact Fin.ext (by omega)
      let e₁ := (followList r)[i']
      let e₂ := (followList r)[j']
      have he₁_mem : e₁ ∈ followList r := List.getElem_mem _
      have he₂_mem : e₂ ∈ followList r := List.getElem_mem _
      have he_ne : e₁ ≠ e₂ := by
        intro heq
        exact hij' ((List.nodup_iff_injective_getElem.mp (nodup_followList r)) heq)
      have hp₁ : e₁.1 = p := by
        rw [hti] at hsi; exact Option.some.inj hsi
      have hp₂ : e₂.1 = p := by
        rw [htj] at hsj; exact Option.some.inj hsj
      have hpair_ne : (e₁.2.1, e₁.2.2) ≠ (e₂.2.1, e₂.2.2) := by
        intro heq
        apply he_ne
        exact Prod.ext (hp₁.trans hp₂.symm) heq
      have hact_info : ∀ (e : Pos r × EdgeKind × Pos r), e.1 = p →
          ((mkPosTransition r (some e.1) e.2.1 e.2.2).action c = .nop ∨
           (mkPosTransition r (some e.1) e.2.1 e.2.2).action c = .inc) →
          owner r e.2.2 = some c ∧ e.2.1 ≠ .resetLoop := by
        intro e hep hact
        rw [mkPosTransition_action] at hact
        by_cases ho : owner r e.2.2 = some c
        · rw [mkGuardAction_of_in_in r (by simpa [hep] using hsc) ho] at hact
          refine ⟨ho, ?_⟩
          cases hk : e.2.1 <;> simp [hk] at hact ⊢
        · rw [mkGuardAction_of_in_out r (by simpa [hep] using hsc) ho] at hact
          cases hact with | inl h => cases h | inr h => cases h
      rw [hti] at hai hne
      rw [htj] at haj hne
      obtain ⟨ho₁, hk₁⟩ := hact_info e₁ hp₁ hai
      obtain ⟨ho₂, hk₂⟩ := hact_info e₂ hp₂ haj
      refine ⟨c, p, hsc, e₁.2.1, e₂.2.1, e₁.2.2, e₂.2.2, hpair_ne, hp₁ ▸ he₁_mem, hp₂ ▸ he₂_mem,
        ho₁, ho₂, hk₁, hk₂, hne⟩
  · rintro ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, hm₁, hm₂, ho₁, ho₂, hk₁, hk₂, hpred⟩
    obtain ⟨i₁, hi₁_lt, hi₁⟩ := List.getElem_of_mem hm₁
    obtain ⟨i₂, hi₂_lt, hi₂⟩ := List.getElem_of_mem hm₂
    let fl := (firstList r).map (fun q ↦ mkPosTransition r none .normal q)
    let idx₁ : Fin (positionCA B r).transitions.length :=
      ⟨fl.length + i₁, by simp [positionCA_transitions, fl, hi₁_lt]⟩
    let idx₂ : Fin (positionCA B r).transitions.length :=
      ⟨fl.length + i₂, by simp [positionCA_transitions, fl, hi₂_lt]⟩
    have hget₁ : (positionCA B r).transitions[idx₁] = mkPosTransition r (some p) k₁ q₁ := by
      change (fl ++ (followList r).map _)[fl.length + i₁]'(by simp [fl, hi₁_lt]) = _
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp [hi₁]
    have hget₂ : (positionCA B r).transitions[idx₂] = mkPosTransition r (some p) k₂ q₂ := by
      change (fl ++ (followList r).map _)[fl.length + i₂]'(by simp [fl, hi₂_lt]) = _
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp [hi₂]
    have hidx_ne : idx₁ ≠ idx₂ := by
      intro heq
      have hi12 : i₁ = i₂ := by
        have := congrArg Fin.val heq
        dsimp [idx₁, idx₂] at this; omega
      subst hi12
      have heq' := hi₁.symm.trans hi₂
      injection heq' with _ hrest
      exact hne hrest
    refine ⟨c, some p, (positionCA_inScope_iff B hf c (some p)).mpr hsc, idx₁, idx₂, hidx_ne,
      by rw [hget₁]; rfl, by rw [hget₂]; rfl, ?_, ?_, by rw [hget₁, hget₂]; exact hpred⟩
    · rw [hget₁, mkPosTransition_action, mkGuardAction_of_in_in r (by simpa using hsc) ho₁]
      cases k₁ <;> simp at hk₁ ⊢
    · rw [hget₂, mkPosTransition_action, mkGuardAction_of_in_in r (by simpa using hsc) ho₂]
      cases k₂ <;> simp at hk₂ ⊢

private theorem rewriteInf_eq_self_of_height_zero {r : CRegex P} (h : r.countingHeight = 0) :
    r.rewriteInf = r := by
  induction r with
  | eps | pred _ => rfl
  | concat r₁ r₂ ih₁ ih₂ =>
    simp only [countingHeight_concat] at h
    rw [rewriteInf_concat, ih₁ (by omega), ih₂ (by omega)]
  | alt r₁ r₂ ih₁ ih₂ =>
    simp only [countingHeight_alt] at h
    rw [rewriteInf_alt, ih₁ (by omega), ih₂ (by omega)]
  | star _ ih => rw [rewriteInf_star, ih h]
  | plus _ ih => rw [rewriteInf_plus, ih h]
  | opt _ ih => rw [rewriteInf_opt, ih h]
  | count _ _ _ _ => simp [countingHeight_count] at h

private theorem hasReplicatingPair_of_rewriteInf (B : EffectiveBooleanAlgebra A P)
    {r : CRegex P} (hf : r.IsFlat) (hr : HasReplicatingPair B r.rewriteInf) :
    HasReplicatingPair B r := by
  induction r with
  | eps => obtain ⟨c, _⟩ := hr; exact c.elim
  | pred _ => obtain ⟨c, _⟩ := hr; exact c.elim
  | alt r₁ r₂ ih₁ ih₂ =>
    rw [isFlat_alt_iff] at hf
    obtain ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, hm₁, hm₂, ho₁, ho₂, hk₁, hk₂, hpred⟩ := hr
    cases p with
    | inl p₁ =>
      change (owner r₁.rewriteInf p₁).map Sum.inl = some c at hsc
      cases hc₁ : owner r₁.rewriteInf p₁ with
      | none => simp [hc₁] at hsc
      | some c₁ =>
        simp only [hc₁, Option.map_some] at hsc; injection hsc with hc; subst hc
        have extract : ∀ k q, (Sum.inl p₁, k, q) ∈
            followList (.alt r₁.rewriteInf r₂.rewriteInf) →
            ∃ q', q = Sum.inl q' ∧ (p₁, k, q') ∈ followList r₁.rewriteInf := by
          intro k q hm
          rcases (mem_followList_alt_iff _ _ (Sum.inl p₁, k, q)).mp hm with
            ⟨u, k', v, he, heq⟩ | ⟨_, _, _, _, heq⟩
          · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
            subst h1'; subst h2'; subst h3; exact ⟨v, rfl, he⟩
          · cases heq
        obtain ⟨q₁', rfl, hm₁'⟩ := extract k₁ q₁ hm₁
        obtain ⟨q₂', rfl, hm₂'⟩ := extract k₂ q₂ hm₂
        have ho₁' : owner r₁.rewriteInf q₁' = some c₁ := by
          rcases Option.map_eq_some_iff.mp ho₁ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        have ho₂' : owner r₁.rewriteInf q₂' = some c₁ := by
          rcases Option.map_eq_some_iff.mp ho₂ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        obtain ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀, hm₁₀, hm₂₀, ho₁₀, ho₂₀, hk₁₀, hk₂₀,
            hpred₀⟩ :=
          ih₁ hf.1 ⟨c₁, p₁, hc₁, k₁, k₂, q₁', q₂',
            fun h ↦ hne (by injection h with ha hb; rw [ha, hb]),
            hm₁', hm₂', ho₁', ho₂', hk₁, hk₂, hpred⟩
        refine ⟨Sum.inl c₀, Sum.inl p₀, congrArg (Option.map Sum.inl) hsc₀,
          k₁₀, k₂₀, Sum.inl q₁₀, Sum.inl q₂₀,
          fun h ↦ hne₀ (by injection h with ha hb; injection hb with hb'; rw [ha, hb']),
          (mem_followList_alt_iff r₁ r₂ _).mpr (Or.inl ⟨p₀, k₁₀, q₁₀, hm₁₀, rfl⟩),
          (mem_followList_alt_iff r₁ r₂ _).mpr (Or.inl ⟨p₀, k₂₀, q₂₀, hm₂₀, rfl⟩),
          congrArg (Option.map Sum.inl) ho₁₀,
          congrArg (Option.map Sum.inl) ho₂₀,
          hk₁₀, hk₂₀, hpred₀⟩
    | inr p₂ =>
      change (owner r₂.rewriteInf p₂).map Sum.inr = some c at hsc
      cases hc₂ : owner r₂.rewriteInf p₂ with
      | none => simp [hc₂] at hsc
      | some c₂ =>
        simp only [hc₂, Option.map_some] at hsc; injection hsc with hc; subst hc
        have extract : ∀ k q, (Sum.inr p₂, k, q) ∈
            followList (.alt r₁.rewriteInf r₂.rewriteInf) →
            ∃ q', q = Sum.inr q' ∧ (p₂, k, q') ∈ followList r₂.rewriteInf := by
          intro k q hm
          rcases (mem_followList_alt_iff _ _ (Sum.inr p₂, k, q)).mp hm with
            ⟨_, _, _, _, heq⟩ | ⟨u, k', v, he, heq⟩
          · cases heq
          · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
            subst h1'; subst h2'; subst h3; exact ⟨v, rfl, he⟩
        obtain ⟨q₁', rfl, hm₁'⟩ := extract k₁ q₁ hm₁
        obtain ⟨q₂', rfl, hm₂'⟩ := extract k₂ q₂ hm₂
        have ho₁' : owner r₂.rewriteInf q₁' = some c₂ := by
          rcases Option.map_eq_some_iff.mp ho₁ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        have ho₂' : owner r₂.rewriteInf q₂' = some c₂ := by
          rcases Option.map_eq_some_iff.mp ho₂ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        obtain ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀, hm₁₀, hm₂₀, ho₁₀, ho₂₀, hk₁₀, hk₂₀,
            hpred₀⟩ :=
          ih₂ hf.2 ⟨c₂, p₂, hc₂, k₁, k₂, q₁', q₂',
            fun h ↦ hne (by injection h with ha hb; rw [ha, hb]),
            hm₁', hm₂', ho₁', ho₂', hk₁, hk₂, hpred⟩
        refine ⟨Sum.inr c₀, Sum.inr p₀, congrArg (Option.map Sum.inr) hsc₀,
          k₁₀, k₂₀, Sum.inr q₁₀, Sum.inr q₂₀,
          fun h ↦ hne₀ (by injection h with ha hb; injection hb with hb'; rw [ha, hb']),
          (mem_followList_alt_iff r₁ r₂ _).mpr (Or.inr ⟨p₀, k₁₀, q₁₀, hm₁₀, rfl⟩),
          (mem_followList_alt_iff r₁ r₂ _).mpr (Or.inr ⟨p₀, k₂₀, q₂₀, hm₂₀, rfl⟩),
          congrArg (Option.map Sum.inr) ho₁₀,
          congrArg (Option.map Sum.inr) ho₂₀,
          hk₁₀, hk₂₀, hpred₀⟩
  | concat r₁ r₂ ih₁ ih₂ =>
    rw [isFlat_concat_iff] at hf
    obtain ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, hm₁, hm₂, ho₁, ho₂, hk₁, hk₂, hpred⟩ := hr
    cases p with
    | inl p₁ =>
      change (owner r₁.rewriteInf p₁).map Sum.inl = some c at hsc
      cases hc₁ : owner r₁.rewriteInf p₁ with
      | none => simp [hc₁] at hsc
      | some c₁ =>
        simp only [hc₁, Option.map_some] at hsc; injection hsc with hc; subst hc
        have extract : ∀ k q, (Sum.inl p₁, k, q) ∈
            followList (.concat r₁.rewriteInf r₂.rewriteInf) →
            owner (.concat r₁.rewriteInf r₂.rewriteInf) q = some (Sum.inl c₁) →
            ∃ q', q = Sum.inl q' ∧ (p₁, k, q') ∈ followList r₁.rewriteInf := by
          intro k q hm hoq
          rcases (mem_followList_concat_iff _ _ (Sum.inl p₁, k, q)).mp hm with
            ⟨u, k', v, he, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, v₂, _, heq⟩
          · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
            subst h1'; subst h2'; subst h3; exact ⟨v, rfl, he⟩
          · cases heq
          · injection heq with _ h2; injection h2 with _ h3; subst h3
            change (owner r₂.rewriteInf v₂).map Sum.inr = some (Sum.inl c₁) at hoq
            cases owner r₂.rewriteInf v₂ <;> simp at hoq
        obtain ⟨q₁', rfl, hm₁'⟩ := extract k₁ q₁ hm₁ ho₁
        obtain ⟨q₂', rfl, hm₂'⟩ := extract k₂ q₂ hm₂ ho₂
        have ho₁' : owner r₁.rewriteInf q₁' = some c₁ := by
          rcases Option.map_eq_some_iff.mp ho₁ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        have ho₂' : owner r₁.rewriteInf q₂' = some c₁ := by
          rcases Option.map_eq_some_iff.mp ho₂ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        obtain ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀, hm₁₀, hm₂₀, ho₁₀, ho₂₀, hk₁₀, hk₂₀,
            hpred₀⟩ :=
          ih₁ hf.1 ⟨c₁, p₁, hc₁, k₁, k₂, q₁', q₂',
            fun h ↦ hne (by injection h with ha hb; rw [ha, hb]),
            hm₁', hm₂', ho₁', ho₂', hk₁, hk₂, hpred⟩
        refine ⟨Sum.inl c₀, Sum.inl p₀, congrArg (Option.map Sum.inl) hsc₀,
          k₁₀, k₂₀, Sum.inl q₁₀, Sum.inl q₂₀,
          fun h ↦ hne₀ (by injection h with ha hb; injection hb with hb'; rw [ha, hb']),
          (mem_followList_concat_iff r₁ r₂ _).mpr (Or.inl ⟨p₀, k₁₀, q₁₀, hm₁₀, rfl⟩),
          (mem_followList_concat_iff r₁ r₂ _).mpr (Or.inl ⟨p₀, k₂₀, q₂₀, hm₂₀, rfl⟩),
          congrArg (Option.map Sum.inl) ho₁₀,
          congrArg (Option.map Sum.inl) ho₂₀,
          hk₁₀, hk₂₀, hpred₀⟩
    | inr p₂ =>
      change (owner r₂.rewriteInf p₂).map Sum.inr = some c at hsc
      cases hc₂ : owner r₂.rewriteInf p₂ with
      | none => simp [hc₂] at hsc
      | some c₂ =>
        simp only [hc₂, Option.map_some] at hsc; injection hsc with hc; subst hc
        have extract : ∀ k q, (Sum.inr p₂, k, q) ∈
            followList (.concat r₁.rewriteInf r₂.rewriteInf) →
            ∃ q', q = Sum.inr q' ∧ (p₂, k, q') ∈ followList r₂.rewriteInf := by
          intro k q hm
          rcases (mem_followList_concat_iff _ _ (Sum.inr p₂, k, q)).mp hm with
            ⟨_, _, _, _, heq⟩ | ⟨u, k', v, he, heq⟩ | ⟨_, _, _, _, heq⟩
          · cases heq
          · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
            subst h1'; subst h2'; subst h3; exact ⟨v, rfl, he⟩
          · cases heq
        obtain ⟨q₁', rfl, hm₁'⟩ := extract k₁ q₁ hm₁
        obtain ⟨q₂', rfl, hm₂'⟩ := extract k₂ q₂ hm₂
        have ho₁' : owner r₂.rewriteInf q₁' = some c₂ := by
          rcases Option.map_eq_some_iff.mp ho₁ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        have ho₂' : owner r₂.rewriteInf q₂' = some c₂ := by
          rcases Option.map_eq_some_iff.mp ho₂ with ⟨c', hc', hcc'⟩
          injection hcc' with hcc''; exact hcc'' ▸ hc'
        obtain ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀, hm₁₀, hm₂₀, ho₁₀, ho₂₀, hk₁₀, hk₂₀,
            hpred₀⟩ :=
          ih₂ hf.2 ⟨c₂, p₂, hc₂, k₁, k₂, q₁', q₂',
            fun h ↦ hne (by injection h with ha hb; rw [ha, hb]),
            hm₁', hm₂', ho₁', ho₂', hk₁, hk₂, hpred⟩
        refine ⟨Sum.inr c₀, Sum.inr p₀, congrArg (Option.map Sum.inr) hsc₀,
          k₁₀, k₂₀, Sum.inr q₁₀, Sum.inr q₂₀,
          fun h ↦ hne₀ (by injection h with ha hb; injection hb with hb'; rw [ha, hb']),
          (mem_followList_concat_iff r₁ r₂ _).mpr (Or.inr (Or.inl ⟨p₀, k₁₀, q₁₀, hm₁₀, rfl⟩)),
          (mem_followList_concat_iff r₁ r₂ _).mpr (Or.inr (Or.inl ⟨p₀, k₂₀, q₂₀, hm₂₀, rfl⟩)),
          congrArg (Option.map Sum.inr) ho₁₀,
          congrArg (Option.map Sum.inr) ho₂₀,
          hk₁₀, hk₂₀, hpred₀⟩
  | star r ih =>
    obtain ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, hm₁, hm₂, ho₁, ho₂, hk₁, hk₂, hpred⟩ := hr
    have extract : ∀ k q, (p, k, q) ∈ followList (.star r.rewriteInf) →
        owner r.rewriteInf q = some c → k ≠ .resetLoop → (p, k, q) ∈ followList r.rewriteInf := by
      intro k q hm hoq hk
      rcases (mem_followList_star_iff r.rewriteInf (p, k, q)).mp hm with
        h₁ | ⟨u, _, v, _, heq⟩
      · exact h₁
      · injection heq with h1 h2; injection h2 with h2' h3
        have hu : owner r.rewriteInf u = some c := h1 ▸ hsc
        have hv : owner r.rewriteInf v = some c := h3 ▸ hoq
        exact absurd
          (h2'.trans (by rw [hu, hv]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩))) hk
    obtain ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀, hm₁₀, hm₂₀, ho₁₀, ho₂₀, hk₁₀, hk₂₀, hpred₀⟩ :=
      ih hf ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, extract k₁ q₁ hm₁ ho₁ hk₁, extract k₂ q₂ hm₂ ho₂ hk₂,
        ho₁, ho₂, hk₁, hk₂, hpred⟩
    refine ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀,
      (mem_followList_star_iff r _).mpr (Or.inl hm₁₀),
      (mem_followList_star_iff r _).mpr (Or.inl hm₂₀), ho₁₀, ho₂₀, hk₁₀, hk₂₀, hpred₀⟩
  | plus r ih =>
    obtain ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, hm₁, hm₂, ho₁, ho₂, hk₁, hk₂, hpred⟩ := hr
    have extract : ∀ k q, (p, k, q) ∈ followList (.plus r.rewriteInf) →
        owner r.rewriteInf q = some c → k ≠ .resetLoop → (p, k, q) ∈ followList r.rewriteInf := by
      intro k q hm hoq hk
      rcases (mem_followList_plus_iff r.rewriteInf (p, k, q)).mp hm with
        h₁ | ⟨u, _, v, _, heq⟩
      · exact h₁
      · injection heq with h1 h2; injection h2 with h2' h3
        have hu : owner r.rewriteInf u = some c := h1 ▸ hsc
        have hv : owner r.rewriteInf v = some c := h3 ▸ hoq
        exact absurd
          (h2'.trans (by rw [hu, hv]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩))) hk
    obtain ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀, hm₁₀, hm₂₀, ho₁₀, ho₂₀, hk₁₀, hk₂₀, hpred₀⟩ :=
      ih hf ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, extract k₁ q₁ hm₁ ho₁ hk₁, extract k₂ q₂ hm₂ ho₂ hk₂,
        ho₁, ho₂, hk₁, hk₂, hpred⟩
    refine ⟨c₀, p₀, hsc₀, k₁₀, k₂₀, q₁₀, q₂₀, hne₀,
      (mem_followList_plus_iff r _).mpr (Or.inl hm₁₀),
      (mem_followList_plus_iff r _).mpr (Or.inl hm₂₀), ho₁₀, ho₂₀, hk₁₀, hk₂₀, hpred₀⟩
  | opt r ih => exact ih hf hr
  | count s l h hlh _ =>
    have hs : s.countingHeight = 0 := isFlat_count_iff.mp hf
    have hrw := rewriteInf_eq_self_of_height_zero hs
    cases h with
    | coe n =>
      change HasReplicatingPair B (.count s.rewriteInf l (n : ℕ∞) hlh) at hr
      rwa [hrw] at hr
    | top =>
      change HasReplicatingPair B (.concat (.count s.rewriteInf l (l : ℕ∞) le_rfl)
        (.star s.rewriteInf)) at hr
      rw [hrw] at hr
      obtain ⟨c, p, hsc, k₁, k₂, q₁, q₂, hne, hm₁, hm₂, ho₁, ho₂, hk₁, hk₂, hpred⟩ := hr
      cases p with
      | inr p₂ =>
        have hnone : Option.map (@Sum.inr (CounterVar (.count s l (l : ℕ∞) le_rfl)) _)
            (owner (.star s) p₂) = none := by
          rw [owner_eq_none_of_height_zero (r := .star s) hs p₂]; rfl
        have hbad : (none : Option (CounterVar (.concat (.count s l (l : ℕ∞) le_rfl) (.star s)))) =
            some c := hnone.symm.trans hsc
        cases hbad
      | inl p₁ =>
        change ((if (l : ℕ∞) = 0 then none else some (Sum.inl ())) :
          Option (CounterVar (.count s l (l : ℕ∞) le_rfl))).map Sum.inl = some c at hsc
        have hl0 : (l : ℕ∞) ≠ 0 := by
          intro h0; simp [h0] at hsc
        simp only [hl0, ↓reduceIte] at hsc
        injection hsc with hc; subst hc
        have extract : ∀ k q,
            (Sum.inl p₁, k, q) ∈ followList (.concat (.count s l (l : ℕ∞) le_rfl) (.star s)) →
            owner (.concat (.count s l (l : ℕ∞) le_rfl) (.star s)) q =
              some (Sum.inl (Sum.inl ())) →
            ∃ q', q = Sum.inl q' ∧ (p₁, k, q') ∈ followList (.count s l ⊤ hlh) := by
          intro k q hm hoq
          rcases (mem_followList_concat_iff _ _ (Sum.inl p₁, k, q)).mp hm with
            ⟨u, k', v, he, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, v₂, _, heq⟩
          · injection heq with h1 h2; injection h2 with h2' h3; injection h1 with h1'
            subst h1'; subst h2'; subst h3
            refine ⟨v, rfl, (mem_followList_count_iff s l ⊤ hlh _).mpr
              ⟨ENat.top_ne_zero, ((mem_followList_count_iff s l (l : ℕ∞) le_rfl _).mp he).2⟩⟩
          · cases heq
          · injection heq with _ h2; injection h2 with _ h3; subst h3
            change (owner (.star s) v₂).map Sum.inr = some (Sum.inl (Sum.inl ())) at hoq
            cases owner (.star s) v₂ <;> simp at hoq
        obtain ⟨q₁', rfl, hm₁'⟩ := extract k₁ q₁ hm₁ ho₁
        obtain ⟨q₂', rfl, hm₂'⟩ := extract k₂ q₂ hm₂ ho₂
        have how : ∀ x : Pos s, owner (.count s l ⊤ hlh) x = some (Sum.inl ()) := fun x ↦ by
          rw [owner_count]; simp only [ENat.top_ne_zero, ↓reduceIte]; rfl
        refine ⟨Sum.inl (), p₁, how p₁, k₁, k₂, q₁', q₂',
          fun h ↦ hne (by injection h with ha hb; rw [ha, hb]),
          hm₁', hm₂', how q₁', how q₂', hk₁, hk₂, hpred⟩

/-- Rewriting `s^{l, ∞}` as `s^{l, l} · s*` preserves non-replication (`main.tex:918-928`). -/
theorem rewriteInf_not_isReplicating (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) (hnr : ¬ (positionCA B r).IsReplicating) :
    ¬ (positionCA B r.rewriteInf).IsReplicating := by
  intro hrep
  apply hnr
  rw [isReplicating_iff_hasReplicatingPair B hf]
  rw [isReplicating_iff_hasReplicatingPair B (rewriteInf_isFlat hf)] at hrep
  exact hasReplicatingPair_of_rewriteInf B hf hrep

end CRegex

end Papers.arxiv_2606_26679
