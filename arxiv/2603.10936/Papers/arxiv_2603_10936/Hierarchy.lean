module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10936.Defs
public import Papers.arxiv_2603_10936.SequenceDefs
public import Papers.arxiv_2603_10936.Theorems
public import PaperLib.Logic.Constructive.Omniscience.Searchable

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# ARS Implication Hierarchy, Generalized Newman's Lemma, and Constructive SN/WN Bridges

Formalizes Section 4 (excluding Figure 1 counterexamples) of Sam Arkle and Andrew Polonsky,
*A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`). Constructive arrows and
tables are verified free of `Classical.choice` via `@[constructive_zf]`, while classical
equivalences (`SMseq ↔ SM`, `gBP ∧ gRP → gSM`, `gWN ∧ gUN ∧ gRP → gSM`, and `SN → WN` /
`SM → WM` without `IsPredMinDec`) are proved under standard Lean axioms.

## Main declarations

* Minimal-form properties: `isMinimalForm_of_isNormalForm`,
  `isSeqStronglyMinimalizingGlobal_iff_rp_and_bp`,
  `isSeqStronglyMinimalizing_of_isStronglyMinimalizing`,
  `isSeqStronglyMinimalizingGlobal_of_isStronglyMinimalizingGlobal`,
  `isStronglyMinimalizing_of_isSeqStronglyMinimalizing`,
  `isSeqStronglyMinimalizing_iff_isStronglyMinimalizing`,
  `isStronglyMinimalizingGlobal_of_isSeqStronglyMinimalizingGlobal`,
  `isSeqStronglyMinimalizingGlobal_iff_isStronglyMinimalizingGlobal`,
  `isStronglyMinimalizingGlobal_of_bp_of_rp`,
  `isSeqStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp`,
  `isStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp`,
  `isStronglyMinimalizingGlobal_of_wn_of_unConv_of_rp`.
* Hierarchies & normal-form bridges: `isConfluentAt_imp_hasMinimalFormPropAt`,
  `hasMinimalFormPropAt_imp_hasRedNormalFormPropAt`,
  `hasRedNormalFormProp_imp_hasUniqueNormalFormRed`,
  `isStronglyMinimalizing_of_isStronglyNormalizingAt`, `isPredMinDec_imp_sn_subset_wn`,
  `isPredMinDec_imp_sm_subset_wm`, `isWeaklyNormalizingAt_of_isStronglyNormalizingAt`,
  `isWeaklyNormalizing_of_isTerminating`, `isWeaklyMinimalizing_of_isStronglyMinimalizing`,
  `isWeaklyMinimalizingGlobal_of_isStronglyMinimalizingGlobal`,
  `sn_subset_sm_and_wn_of_isPredMinDec`, `sn_subset_sm_and_wn`,
  `isNormalForm_iff_isMinimalForm_and_wn`, `isNormalForm_iff_isMinimalForm_and_sn`.
* Generalized Newman's Lemma & TRS case analysis: `generalized_newmans_lemma`, `PaperTerm`,
  `PaperTrsStep`, `paperTrs_not_sm`, `paperTrs_not_isStronglyMinimalizingGlobal`,
  `RepairedTerm`, `RepairedTrsStep`, `repairedTrs_isConfluent`.
* `SM`/`WN`/`SN` & `SN → WN` reversals: `sn_of_wn_of_np_of_sm`, `sn_of_global_wn_of_sm`,
  `isTerminating_of_isWeaklyNormalizing_of_sm`, `excludedMiddleProp_of_sn_imp_wn_nat`,
  `isPredMinDec_flip_of_rDec_of_fb`, `wn_of_rDec_of_fb_of_sn`, `wn_of_decidable_of_fb_of_sn`,
  plus positive cells of `tab:localImplications` and `tab:globalImplications`.

## Source correspondence

* `Formalization.tex:90` (`Remark (ii)` on Thm. 1.2.3): `isStronglyMinimalizingGlobal_of_bp_of_rp`,
  `isSeqStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp`,
  `isStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp`,
  `isStronglyMinimalizingGlobal_of_wn_of_unConv_of_rp`.
* `Implications.tex:33-127`: `\label{prop:nftomf}`, `SMseq ↔ SM` (`Implications.tex:40`),
  constructive and classical hierarchy arrows (`SN → WN`, `SM → WM`,
  `SN ⊆ SM ∩ WN`), `\label{prop:MFtoNF}`.
* `Implications.tex:138-201`: positive cells of `tab:localImplications` and
  `tab:globalImplications`.
* `Implications.tex:375-419`: `\label{subsec:newnewman}` (`generalized_newmans_lemma`,
  `PaperTrsStep`, `RepairedTrsStep`), `\label{sec:SNtoWN}`
  (also `Introduction.tex:152` for `wn_of_rDec_of_fb_of_sn`).

## Formalization Notes

At `Implications.tex:383-386` (`arXiv:2603.10936v1`), the paper claims that the ground TRS
`p(a) → p(b)`, `p(b) → p(a)`, `f(p(a), p(a)) → k`, `f(p(b), p(b)) → k` satisfies global strong
minimalization (`gSM`). Under contextual closure, `f(p(a), p(a))` reduces both to the normal
form `k` (so neither `f(p(a), p(a))` nor `f(p(b), p(a))` is a minimal form) and cyclically via
`f(p(a), p(a)) ↔ f(p(b), p(a))`, refuting
`IsStronglyMinimalizing PaperTrsStep (.f (.p .a) (.p .a))` (`paperTrs_not_sm`) and
`IsStronglyMinimalizingGlobal PaperTrsStep` (`paperTrs_not_isStronglyMinimalizingGlobal`), even
though `PaperTrsStep` is locally confluent, confluent, and non-terminating. The repaired TRS
`RepairedTrsStep` (`p(a) ↔ p(b)`, `c → p(a)`, `c → p(b)`) satisfies `IsLocallyConfluent`,
`IsStronglyMinimalizingGlobal`, and `¬ IsTerminating`, and deduces `IsConfluent` via
`generalized_newmans_lemma`.
-/

public section

namespace Papers.arxiv_2603_10936

universe u

section MinimalFormProps

variable {α : Type u}

/-- Every normal form is a minimal form (`NF ⊆ MF`). -/
@[constructive_zf] theorem isMinimalForm_of_isNormalForm {r : α → α → Prop} {a : α}
    (ha : Relation.IsNormalForm r a) : IsMinimalForm r a := by
  rw [isMinimalForm_iff]; intro b hab; rw [← isNormalForm_reflTransGen_eq ha hab]

/-- Global sequential strong minimalization holds if and only if both the recurrence property
and the boundedness property hold (`gSMseq ↔ gRP ∧ gBP`). -/
@[constructive_zf] theorem isSeqStronglyMinimalizingGlobal_iff_rp_and_bp {r : α → α → Prop} :
    IsSeqStronglyMinimalizingGlobal r ↔
      HasRecurrenceProperty r ∧ HasBoundednessProperty r := by
  rw [isSeqStronglyMinimalizingGlobal_iff, hasRecurrenceProperty_iff, hasBoundednessProperty_iff]
  constructor
  · intro hsm
    refine ⟨fun s hs _ ↦ ?_, fun s hs ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (isSeqStronglyMinimalizing_iff.mp (hsm (s 0))) s rfl hs
      exact ⟨i, isMinimalForm_iff.mp hi⟩
    · obtain ⟨i, hi⟩ := (isSeqStronglyMinimalizing_iff.mp (hsm (s 0))) s rfl hs
      refine isBoundedSeq_iff.mpr ⟨s i, isSeqBound_iff.mpr fun j ↦ ?_⟩
      rcases Nat.le_total j i with hji | hij
      · exact hs.reflTransGen_of_le hji
      · exact isMinimalForm_iff.mp hi (s j) (hs.reflTransGen_of_le hij)
  · rintro ⟨hrp, hbp⟩ a
    refine isSeqStronglyMinimalizing_iff.mpr fun s _ hs ↦ ?_
    obtain ⟨i, hi⟩ := hrp s hs (hbp s hs); exact ⟨i, isMinimalForm_iff.mpr hi⟩

/-- Constructive forward implication: strong minimalization implies sequential strong
minimalization (`SM x → SMseq x`). -/
@[constructive_zf] theorem isSeqStronglyMinimalizing_of_isStronglyMinimalizing
    {r : α → α → Prop} {x : α} (hsm : IsStronglyMinimalizing r x) :
    IsSeqStronglyMinimalizing r x := by
  rw [isSeqStronglyMinimalizing_iff]
  induction hsm with
  | @minimal z hmf => intro s hs0 _; exact ⟨0, hs0 ▸ hmf⟩
  | @step z _ ih =>
    intro s hs0 hs
    have hz1 : r z (s 1) := hs0 ▸ (isIncreasingSeq_iff.mp hs) 0
    obtain ⟨i, hi⟩ := ih (s 1) hz1 (fun k ↦ s (k + 1)) rfl
      (isIncreasingSeq_iff.mpr fun k ↦ (isIncreasingSeq_iff.mp hs) (k + 1))
    exact ⟨i + 1, hi⟩

/-- Constructive global forward implication: `gSM → gSMseq`. -/
@[constructive_zf] theorem isSeqStronglyMinimalizingGlobal_of_isStronglyMinimalizingGlobal
    {r : α → α → Prop} (hsm : IsStronglyMinimalizingGlobal r) :
    IsSeqStronglyMinimalizingGlobal r :=
  isSeqStronglyMinimalizingGlobal_iff.mpr fun x ↦
    isSeqStronglyMinimalizing_of_isStronglyMinimalizing (isStronglyMinimalizingGlobal_iff.mp hsm x)

/-- Classical reverse implication (`SMseq x → SM x`) under standard Lean axioms. -/
theorem isStronglyMinimalizing_of_isSeqStronglyMinimalizing {r : α → α → Prop} {x : α}
    (hseq : IsSeqStronglyMinimalizing r x) : IsStronglyMinimalizing r x := by
  classical
  refine Classical.byContradiction fun hnsm ↦ ?_
  have hstep : ∀ z : α, ¬ IsStronglyMinimalizing r z →
      ∃ y : α, r z y ∧ ¬ IsStronglyMinimalizing r y := fun z hnz ↦
    Classical.byContradiction fun hnex ↦
      hnz (.step fun y hzy ↦ Classical.byContradiction fun hny ↦ hnex ⟨y, hzy, hny⟩)
  let seq : ℕ → {z : α // ¬ IsStronglyMinimalizing r z} := Nat.rec ⟨x, hnsm⟩ fun _ z ↦
    ⟨Classical.choose (hstep z.1 z.2), (Classical.choose_spec (hstep z.1 z.2)).2⟩
  let s : ℕ → α := fun k ↦ (seq k).1
  have hs : IsIncreasingSeq r s := isIncreasingSeq_iff.mpr fun k ↦
    (Classical.choose_spec (hstep (seq k).1 (seq k).2)).1
  obtain ⟨i, hi⟩ := isSeqStronglyMinimalizing_iff.mp hseq s rfl hs
  exact (seq i).2 (.minimal hi)

/-- Classical local equivalence between `SMseq` and `SM` (`SMseq x ↔ SM x`). -/
theorem isSeqStronglyMinimalizing_iff_isStronglyMinimalizing {r : α → α → Prop} {x : α} :
    IsSeqStronglyMinimalizing r x ↔ IsStronglyMinimalizing r x :=
  ⟨isStronglyMinimalizing_of_isSeqStronglyMinimalizing,
    isSeqStronglyMinimalizing_of_isStronglyMinimalizing⟩

/-- Classical global reverse implication (`gSMseq → gSM`). -/
theorem isStronglyMinimalizingGlobal_of_isSeqStronglyMinimalizingGlobal {r : α → α → Prop}
    (hseq : IsSeqStronglyMinimalizingGlobal r) : IsStronglyMinimalizingGlobal r :=
  isStronglyMinimalizingGlobal_iff.mpr fun x ↦
    isStronglyMinimalizing_of_isSeqStronglyMinimalizing
      (isSeqStronglyMinimalizingGlobal_iff.mp hseq x)

/-- Classical global equivalence between `gSMseq` and `gSM` (`gSMseq ↔ gSM`). -/
theorem isSeqStronglyMinimalizingGlobal_iff_isStronglyMinimalizingGlobal {r : α → α → Prop} :
    IsSeqStronglyMinimalizingGlobal r ↔ IsStronglyMinimalizingGlobal r :=
  ⟨isStronglyMinimalizingGlobal_of_isSeqStronglyMinimalizingGlobal,
    isSeqStronglyMinimalizingGlobal_of_isStronglyMinimalizingGlobal⟩

/-- Classical consequence of Remark (ii) on Theorem 1.2.3 (`Formalization.tex:90`):
`gBP ∧ gRP → gSM`. -/
theorem isStronglyMinimalizingGlobal_of_bp_of_rp {r : α → α → Prop}
    (hbp : HasBoundednessProperty r) (hrp : HasRecurrenceProperty r) :
    IsStronglyMinimalizingGlobal r :=
  isStronglyMinimalizingGlobal_of_isSeqStronglyMinimalizingGlobal
    (isSeqStronglyMinimalizingGlobal_iff_rp_and_bp.mpr ⟨hrp, hbp⟩)

/-- Constructive consequence of `Formalization.tex:90`: `gWN ∧ gUN^→ ∧ gRP → gSMseq`. -/
@[constructive_zf] theorem isSeqStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp
    {r : α → α → Prop} (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormRed r)
    (hrp : HasRecurrenceProperty r) : IsSeqStronglyMinimalizingGlobal r :=
  isSeqStronglyMinimalizingGlobal_iff_rp_and_bp.mpr
    ⟨hrp, isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_bp hwn hun⟩

/-- Classical consequence of `Formalization.tex:90`: `gWN ∧ gUN^→ ∧ gRP → gSM`. -/
theorem isStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormRed r)
    (hrp : HasRecurrenceProperty r) : IsStronglyMinimalizingGlobal r :=
  isStronglyMinimalizingGlobal_of_isSeqStronglyMinimalizingGlobal
    (isSeqStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp hwn hun hrp)

/-- Classical consequence of `Formalization.tex:90`: `gWN ∧ gUN^= ∧ gRP → gSM`. -/
theorem isStronglyMinimalizingGlobal_of_wn_of_unConv_of_rp {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormConv r)
    (hrp : HasRecurrenceProperty r) : IsStronglyMinimalizingGlobal r :=
  isStronglyMinimalizingGlobal_of_wn_of_unRed_of_rp hwn (hasUniqueNormalFormConv_imp_red hun) hrp

end MinimalFormProps

section ConfluenceAndTerminationHierarchy

variable {α : Type u}

/-- Local confluence implies the local minimal form property (`CR_a → MP_a`). -/
@[constructive_zf] theorem isConfluentAt_imp_hasMinimalFormPropAt {r : α → α → Prop} {a : α}
    (hconf : IsConfluentAt r a) : HasMinimalFormPropAt r a :=
  hasMinimalFormPropAt_iff.mpr fun c b hb hac hab ↦
    let ⟨d, hcd, hbd⟩ := isConfluentAt_iff.mp hconf b c hac hab
    hcd.trans (isMinimalForm_iff.mp hb d hbd)

/-- Global confluence implies the global minimal form property (`gCR → gMP`). -/
@[constructive_zf] theorem isConfluent_imp_hasMinimalFormProp {r : α → α → Prop}
    (hconf : Relation.IsConfluent r) : HasMinimalFormProp r :=
  hasMinimalFormProp_iff.mpr fun a ↦
    isConfluentAt_imp_hasMinimalFormPropAt (isConfluent_iff_forall_at.mp hconf a)

/-- Local minimal form property implies local reduction normal form property (`MP_a → NP^→_a`). -/
@[constructive_zf] theorem hasMinimalFormPropAt_imp_hasRedNormalFormPropAt {r : α → α → Prop}
    {a : α} (hmp : HasMinimalFormPropAt r a) : HasRedNormalFormPropAt r a :=
  hasRedNormalFormPropAt_iff.mpr fun b c hnb hac hab ↦
    hasMinimalFormPropAt_iff.mp hmp c b (isMinimalForm_of_isNormalForm hnb) hac hab

/-- Global minimal form property implies global reduction normal form property (`gMP → gNP^→`). -/
@[constructive_zf] theorem hasMinimalFormProp_imp_hasRedNormalFormProp {r : α → α → Prop}
    (hmp : HasMinimalFormProp r) : HasRedNormalFormProp r :=
  hasRedNormalFormProp_iff.mpr fun a ↦
    hasMinimalFormPropAt_imp_hasRedNormalFormPropAt (hasMinimalFormProp_iff.mp hmp a)

/-- Global reduction normal form property implies `UN^→` (`gNP^→ → gUN^→`). -/
@[constructive_zf] theorem hasRedNormalFormProp_imp_hasUniqueNormalFormRed {r : α → α → Prop}
    (hnp : HasRedNormalFormProp r) : HasUniqueNormalFormRed r :=
  hasUniqueNormalFormRed_iff.mpr fun a ↦
    hasRedNormalFormPropAt_imp_hasUniqueNormalFormRedAt (hasRedNormalFormProp_iff.mp hnp a)

/-- Global confluence implies the global reduction normal form property (`gCR → gNP^→`). -/
@[constructive_zf] theorem isConfluent_imp_hasRedNormalFormProp {r : α → α → Prop}
    (hconf : Relation.IsConfluent r) : HasRedNormalFormProp r :=
  hasMinimalFormProp_imp_hasRedNormalFormProp (isConfluent_imp_hasMinimalFormProp hconf)

/-- Global confluence implies the global reduction unique normal form property (`gCR → gUN^→`). -/
@[constructive_zf] theorem isConfluent_imp_hasUniqueNormalFormRed {r : α → α → Prop}
    (hconf : Relation.IsConfluent r) : HasUniqueNormalFormRed r :=
  hasRedNormalFormProp_imp_hasUniqueNormalFormRed (isConfluent_imp_hasRedNormalFormProp hconf)

/-- Every minimal form is strongly minimalizing (`MF ⊆ SM`). -/
@[constructive_zf] theorem isStronglyMinimalizing_of_isMinimalForm {r : α → α → Prop} {a : α}
    (hmf : IsMinimalForm r a) : IsStronglyMinimalizing r a := .minimal hmf

/-- Every strongly normalizing element is strongly minimalizing (`SN ⊆ SM`). -/
@[constructive_zf] theorem isStronglyMinimalizing_of_isStronglyNormalizingAt {r : α → α → Prop}
    {a : α} (hsn : IsStronglyNormalizingAt r a) : IsStronglyMinimalizing r a :=
  Acc.rec (motive := fun x _ ↦ IsStronglyMinimalizing r x)
    (fun _ _ ih ↦ .step fun b hxb ↦ ih b hxb) (isStronglyNormalizingAt_iff.mp hsn)

/-- Every terminating relation is globally strongly minimalizing (`gSN → gSM`). -/
@[constructive_zf] theorem isStronglyMinimalizingGlobal_of_isTerminating {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) : IsStronglyMinimalizingGlobal r :=
  isStronglyMinimalizingGlobal_iff.mpr fun a ↦ isStronglyMinimalizing_of_isStronglyNormalizingAt
    (forall_isStronglyNormalizingAt_iff_isTerminating.mpr hterm a)

/-- Every weakly normalizing element is weakly minimalizing (`WN ⊆ WM`). -/
@[constructive_zf] theorem isWeaklyMinimalizing_of_isWeaklyNormalizingAt {r : α → α → Prop}
    {a : α} (hwn : IsWeaklyNormalizingAt r a) : IsWeaklyMinimalizing r a :=
  let ⟨b, hab, hnb⟩ := isWeaklyNormalizingAt_iff.mp hwn
  isWeaklyMinimalizing_iff.mpr ⟨b, hab, isMinimalForm_of_isNormalForm hnb⟩

/-- Every globally weakly normalizing relation is globally weakly minimalizing (`gWN → gWM`). -/
@[constructive_zf] theorem isWeaklyMinimalizingGlobal_of_isWeaklyNormalizing {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) : IsWeaklyMinimalizingGlobal r :=
  isWeaklyMinimalizingGlobal_iff.mpr fun a ↦
    isWeaklyMinimalizing_of_isWeaklyNormalizingAt (isWeaklyNormalizing_iff.mp hwn a)

/-- Under `IsPredMinDec (flip r)`, strong normalization implies weak normalization (`SN ⊆ WN`). -/
@[constructive_zf] theorem isPredMinDec_imp_sn_subset_wn {r : α → α → Prop}
    (hdec : IsPredMinDec (flip r)) :
    ∀ x, IsStronglyNormalizingAt r x → IsWeaklyNormalizingAt r x := by
  intro x hsn; rw [isStronglyNormalizingAt_iff] at hsn
  refine Acc.rec (motive := fun z _ ↦ IsWeaklyNormalizingAt r z) (fun z _ ih ↦ ?_) hsn
  rcases isPredMinDec_iff.mp hdec z with ⟨b, hzb⟩ | hnf
  · obtain ⟨n, hbn, hn⟩ := isWeaklyNormalizingAt_iff.mp (ih b hzb)
    exact isWeaklyNormalizingAt_iff.mpr ⟨n, .head hzb hbn, hn⟩
  · exact isWeaklyNormalizingAt_of_isNormalForm hnf

/-- Under `IsPredMinDec (flip r)`, strong minimalization implies `WM` (`SM ⊆ WM`). -/
@[constructive_zf] theorem isPredMinDec_imp_sm_subset_wm {r : α → α → Prop}
    (hdec : IsPredMinDec (flip r)) :
    ∀ x, IsStronglyMinimalizing r x → IsWeaklyMinimalizing r x := by
  intro x hsm
  induction hsm with
  | @minimal z hmf => exact isWeaklyMinimalizing_iff.mpr ⟨z, .refl, hmf⟩
  | @step z _ ih =>
    rcases isPredMinDec_iff.mp hdec z with ⟨b, hzb⟩ | hnf
    · obtain ⟨m, hbm, hm⟩ := isWeaklyMinimalizing_iff.mp (ih b hzb)
      exact isWeaklyMinimalizing_iff.mpr ⟨m, .head hzb hbm, hm⟩
    · exact isWeaklyMinimalizing_iff.mpr ⟨z, .refl, isMinimalForm_of_isNormalForm hnf⟩

private theorem isPredMinDec_of_classical (r : α → α → Prop) : IsPredMinDec (flip r) :=
  isPredMinDec_iff.mpr fun x ↦
    (Classical.em (∃ b, r x b)).elim Or.inl fun hno ↦ Or.inr fun b hxb ↦ hno ⟨b, hxb⟩

/-- Classically, every strongly normalizing element is weakly normalizing (`SN ⊆ WN`). -/
theorem isWeaklyNormalizingAt_of_isStronglyNormalizingAt {r : α → α → Prop} {x : α}
    (hsn : IsStronglyNormalizingAt r x) : IsWeaklyNormalizingAt r x :=
  isPredMinDec_imp_sn_subset_wn (isPredMinDec_of_classical r) x hsn

/-- Classically, every terminating relation is globally weakly normalizing (`gSN → gWN`). -/
theorem isWeaklyNormalizing_of_isTerminating {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) : IsWeaklyNormalizing r :=
  isWeaklyNormalizing_iff.mpr fun x ↦
    isWeaklyNormalizingAt_of_isStronglyNormalizingAt
      (forall_isStronglyNormalizingAt_iff_isTerminating.mpr hterm x)

/-- Classically, every strongly minimalizing element is weakly minimalizing (`SM ⊆ WM`). -/
theorem isWeaklyMinimalizing_of_isStronglyMinimalizing {r : α → α → Prop} {x : α}
    (hsm : IsStronglyMinimalizing r x) : IsWeaklyMinimalizing r x :=
  isPredMinDec_imp_sm_subset_wm (isPredMinDec_of_classical r) x hsm

/-- Classically, every globally strongly minimalizing relation is globally weakly minimalizing
(`gSM → gWM`). -/
theorem isWeaklyMinimalizingGlobal_of_isStronglyMinimalizingGlobal {r : α → α → Prop}
    (hsm : IsStronglyMinimalizingGlobal r) : IsWeaklyMinimalizingGlobal r :=
  isWeaklyMinimalizingGlobal_iff.mpr fun x ↦
    isWeaklyMinimalizing_of_isStronglyMinimalizing (isStronglyMinimalizingGlobal_iff.mp hsm x)

/-- Under `IsPredMinDec (flip r)`, strong normalization implies both strong minimalization
and weak normalization (`SN ⊆ SM ∩ WN`). -/
@[constructive_zf] theorem sn_subset_sm_and_wn_of_isPredMinDec {r : α → α → Prop}
    (hdec : IsPredMinDec (flip r)) :
    ∀ x, IsStronglyNormalizingAt r x → IsStronglyMinimalizing r x ∧ IsWeaklyNormalizingAt r x :=
  fun x hsn ↦
    ⟨isStronglyMinimalizing_of_isStronglyNormalizingAt hsn,
      isPredMinDec_imp_sn_subset_wn hdec x hsn⟩

/-- Classically, strong normalization implies both strong minimalization and weak normalization
(`SN ⊆ SM ∩ WN`). -/
theorem sn_subset_sm_and_wn {r : α → α → Prop} :
    ∀ x, IsStronglyNormalizingAt r x → IsStronglyMinimalizing r x ∧ IsWeaklyNormalizingAt r x :=
  sn_subset_sm_and_wn_of_isPredMinDec (isPredMinDec_of_classical r)

/-- Normal forms coincide with minimal forms that are weakly normalizing (`NF ↔ MF ∧ WN`). -/
@[constructive_zf] theorem isNormalForm_iff_isMinimalForm_and_wn {r : α → α → Prop} {x : α} :
    Relation.IsNormalForm r x ↔ IsMinimalForm r x ∧ IsWeaklyNormalizingAt r x := by
  constructor
  · intro hx; exact ⟨isMinimalForm_of_isNormalForm hx, isWeaklyNormalizingAt_of_isNormalForm hx⟩
  · rintro ⟨hmf, hwn⟩
    obtain ⟨n, hxn, hn⟩ := isWeaklyNormalizingAt_iff.mp hwn
    rw [← isNormalForm_reflTransGen_eq hn (isMinimalForm_iff.mp hmf n hxn)]; exact hn

@[constructive_zf] private theorem not_step_cycle_of_sn {r : α → α → Prop} {a : α}
    (hsn : IsStronglyNormalizingAt r a) : ∀ b, r a b → Relation.ReflTransGen r b a → False := by
  refine @Acc.rec α (flip r)
    (fun x _ ↦ ∀ y, r x y → Relation.ReflTransGen r y x → False)
    (fun _ _ ih y hxy hyx ↦ ?_) a (isStronglyNormalizingAt_iff.mp hsn)
  rcases reflTransGen_cases_head hyx with rfl | ⟨z, hyz, hzx⟩
  · exact ih y hxy y hxy .refl
  · exact ih y hxy z hyz (hzx.tail hxy)

/-- Normal forms coincide with minimal forms that are strongly normalizing (`NF ↔ MF ∧ SN`). -/
@[constructive_zf] theorem isNormalForm_iff_isMinimalForm_and_sn {r : α → α → Prop} {x : α} :
    Relation.IsNormalForm r x ↔ IsMinimalForm r x ∧ IsStronglyNormalizingAt r x :=
  ⟨fun hx ↦ ⟨isMinimalForm_of_isNormalForm hx, isStronglyNormalizingAt_of_isNormalForm hx⟩,
   fun ⟨hmf, hsn⟩ y hxy ↦
     not_step_cycle_of_sn hsn y hxy (isMinimalForm_iff.mp hmf y (.single hxy))⟩

end ConfluenceAndTerminationHierarchy

section GeneralizedNewmansLemmaAndTRS

variable {α : Type u}

/-- **Generalized Newman's Lemma**: under global local confluence, every strongly minimalizing
element is locally confluent (`gWCR ∧ SM → CR`). -/
@[constructive_zf] theorem generalized_newmans_lemma {r : α → α → Prop}
    (hwcr : Relation.IsLocallyConfluent r) :
    ∀ x, IsStronglyMinimalizing r x → IsConfluentAt r x := by
  intro x hsm
  induction hsm with
  | @minimal z hmf =>
    exact isConfluentAt_iff.mpr fun b c hzc hzb ↦
      ⟨b, (isMinimalForm_iff.mp hmf c hzc).trans hzb, .refl⟩
  | @step z _ ih =>
    refine isConfluentAt_iff.mpr fun b c hzc hzb ↦ ?_
    rcases reflTransGen_cases_head hzc with rfl | ⟨c₁, hzc₁, hc₁c⟩
    · exact ⟨b, hzb, .refl⟩
    · rcases reflTransGen_cases_head hzb with rfl | ⟨b₁, hzb₁, hb₁b⟩
      · exact ⟨c, .refl, hzc⟩
      · obtain ⟨d, hc₁d, hb₁d⟩ := hwcr z c₁ b₁ hzc₁ hzb₁
        obtain ⟨e₁, hce₁, hde₁⟩ := isConfluentAt_iff.mp (ih c₁ hzc₁) d c hc₁c hc₁d
        obtain ⟨e, hbe, he₁e⟩ := isConfluentAt_iff.mp (ih b₁ hzb₁) e₁ b hb₁b (hb₁d.trans hde₁)
        exact ⟨e, hce₁.trans he₁e, hbe⟩

/-- Global **Generalized Newman's Lemma**: global local confluence and global strong
minimalization imply global confluence (`gWCR ∧ gSM → gCR`). -/
@[constructive_zf] theorem isConfluent_of_isLocallyConfluent_of_sm {r : α → α → Prop}
    (hwcr : Relation.IsLocallyConfluent r) (hsm : IsStronglyMinimalizingGlobal r) :
    Relation.IsConfluent r :=
  isConfluent_iff_forall_at.mpr fun x ↦
    generalized_newmans_lemma hwcr x (isStronglyMinimalizingGlobal_iff.mp hsm x)

/-- Ground terms over constants `a`, `b`, `k`, unary `p`, and binary `f`. -/
inductive PaperTerm : Type
  /-- Constant `a`. -/ | a : PaperTerm
  /-- Constant `b`. -/ | b : PaperTerm
  /-- Constant `k`. -/ | k : PaperTerm
  /-- Unary `p`. -/ | p : PaperTerm → PaperTerm
  /-- Binary `f`. -/ | f : PaperTerm → PaperTerm → PaperTerm

/-- Contextual one-step rewrite relation (`p(a) ↔ p(b)`, `f(p(a),p(a)) → k`,
`f(p(b),p(b)) → k`). -/
inductive PaperTrsStep : PaperTerm → PaperTerm → Prop
  /-- Rule `p(a) → p(b)`. -/ | pa_pb : PaperTrsStep (.p .a) (.p .b)
  /-- Rule `p(b) → p(a)`. -/ | pb_pa : PaperTrsStep (.p .b) (.p .a)
  /-- Rule `f(p(a), p(a)) → k`. -/ | fpa_k : PaperTrsStep (.f (.p .a) (.p .a)) .k
  /-- Rule `f(p(b), p(b)) → k`. -/ | fpb_k : PaperTrsStep (.f (.p .b) (.p .b)) .k
  /-- Congruence under `p`. -/
  | ctx_p {t t' : PaperTerm} : PaperTrsStep t t' → PaperTrsStep (.p t) (.p t')
  /-- Left congruence under `f`. -/
  | ctx_f_left {t₁ t₁' t₂ : PaperTerm} :
      PaperTrsStep t₁ t₁' → PaperTrsStep (.f t₁ t₂) (.f t₁' t₂)
  /-- Right congruence under `f`. -/
  | ctx_f_right {t₁ t₂ t₂' : PaperTerm} :
      PaperTrsStep t₂ t₂' → PaperTrsStep (.f t₁ t₂) (.f t₁ t₂')

@[constructive_zf] private theorem paper_p_cong {t t' : PaperTerm}
    (h : Relation.ReflTransGen PaperTrsStep t t') :
    Relation.ReflTransGen PaperTrsStep (.p t) (.p t') := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.ctx_p hbc)

@[constructive_zf] private theorem paper_f_cong {t₁ t₁' t₂ t₂' : PaperTerm}
    (h₁ : Relation.ReflTransGen PaperTrsStep t₁ t₁')
    (h₂ : Relation.ReflTransGen PaperTrsStep t₂ t₂') :
    Relation.ReflTransGen PaperTrsStep (.f t₁ t₂) (.f t₁' t₂') := by
  have hl : Relation.ReflTransGen PaperTrsStep (.f t₁ t₂) (.f t₁' t₂) := by
    induction h₁ with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.ctx_f_left hbc)
  have hr : Relation.ReflTransGen PaperTrsStep (.f t₁' t₂) (.f t₁' t₂') := by
    induction h₂ with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.ctx_f_right hbc)
  exact hl.trans hr

private def mkPaperP : PaperTerm → PaperTerm
  | .b => .p .a
  | c => .p c

private def mkPaperF : PaperTerm → PaperTerm → PaperTerm
  | .p .a, .p .a => .k
  | c₁, c₂ => .f c₁ c₂

private def paperCanon : PaperTerm → PaperTerm
  | .a => .a
  | .b => .b
  | .k => .k
  | .p t => mkPaperP (paperCanon t)
  | .f t₁ t₂ => mkPaperF (paperCanon t₁) (paperCanon t₂)

@[constructive_zf] private theorem mkPaperP_step (c : PaperTerm) :
    Relation.ReflTransGen PaperTrsStep (.p c) (mkPaperP c) := by
  cases c <;> first | exact .single .pb_pa | exact .refl

@[constructive_zf] private theorem mkPaperF_step (c₁ c₂ : PaperTerm) :
    Relation.ReflTransGen PaperTrsStep (.f c₁ c₂) (mkPaperF c₁ c₂) := by
  rcases c₁ with _ | _ | _ | u₁ | _ <;> try exact .refl
  rcases u₁ with _ | _ | _ | _ | _ <;> try exact .refl
  rcases c₂ with _ | _ | _ | u₂ | _ <;> try exact .refl
  rcases u₂ with _ | _ | _ | _ | _ <;> first | exact .single .fpa_k | exact .refl

@[constructive_zf] private theorem paperCanon_reflTransGen (t : PaperTerm) :
    Relation.ReflTransGen PaperTrsStep t (paperCanon t) := by
  induction t with
  | a | b | k => exact .refl
  | p t ih => exact (paper_p_cong ih).trans (mkPaperP_step _)
  | f t₁ t₂ ih₁ ih₂ => exact (paper_f_cong ih₁ ih₂).trans (mkPaperF_step _ _)

@[constructive_zf] private theorem paperCanon_eq_of_step {t₁ t₂ : PaperTerm}
    (h : PaperTrsStep t₁ t₂) : paperCanon t₁ = paperCanon t₂ := by
  induction h with
  | pa_pb | pb_pa | fpa_k | fpb_k => rfl
  | ctx_p _ ih | ctx_f_left _ ih | ctx_f_right _ ih => simp only [paperCanon, ih]

@[constructive_zf] private theorem paperCanon_eq_of_reflTransGen {t₁ t₂ : PaperTerm}
    (h : Relation.ReflTransGen PaperTrsStep t₁ t₂) : paperCanon t₁ = paperCanon t₂ := by
  induction h with | refl => rfl | tail _ hbc ih => exact ih.trans (paperCanon_eq_of_step hbc)

/-- `PaperTrsStep` is globally confluent. -/
@[constructive_zf] theorem paperTrs_isConfluent : Relation.IsConfluent PaperTrsStep := by
  intro t₁ t₂ t₃ h₁₂ h₁₃
  exact ⟨paperCanon t₁, (paperCanon_eq_of_reflTransGen h₁₂) ▸ paperCanon_reflTransGen t₂,
    (paperCanon_eq_of_reflTransGen h₁₃) ▸ paperCanon_reflTransGen t₃⟩

/-- `PaperTrsStep` is globally locally confluent. -/
@[constructive_zf] theorem paperTrs_isLocallyConfluent :
    Relation.IsLocallyConfluent PaperTrsStep :=
  paperTrs_isConfluent.isLocallyConfluent

/-- `PaperTrsStep` is not terminating, since `p(a) ↔ p(b)` forms an infinite cycle. -/
@[constructive_zf] theorem paperTrs_not_isTerminating :
    ¬ Relation.IsTerminating PaperTrsStep := fun hterm ↦
  Acc.rec (motive := fun t _ ↦ t = .p .a ∨ t = .p .b → False)
    (fun _ _ ih h ↦ h.elim (fun e ↦ ih _ (e ▸ .pa_pb) (.inr rfl))
      (fun e ↦ ih _ (e ▸ .pb_pa) (.inl rfl))) (hterm.apply (.p .a)) (Or.inl rfl)

/-- Case-1 erratum refutation: `f(p(a), p(a))` is not strongly minimalizing under
`PaperTrsStep`, because `f(p(a), p(a)) ↔ f(p(b), p(a))` while `f(p(a), p(a)) → k ∈ NF`. -/
@[constructive_zf] theorem paperTrs_not_sm :
    ¬ IsStronglyMinimalizing PaperTrsStep (.f (.p .a) (.p .a)) := by
  have hk_nf : Relation.IsNormalForm PaperTrsStep .k := fun _ h ↦ by cases h
  have hno_mf : ∀ t : PaperTerm,
      (t = .f (.p .a) (.p .a) ∨ t = .f (.p .b) (.p .a)) → ¬ IsMinimalForm PaperTrsStep t := by
    rintro t (rfl | rfl) hmf
    · have hk : PaperTerm.k = .f (.p .a) (.p .a) :=
        isNormalForm_reflTransGen_eq hk_nf (isMinimalForm_iff.mp hmf .k (.single .fpa_k))
      cases hk
    · have hk : PaperTerm.k = .f (.p .b) (.p .a) := isNormalForm_reflTransGen_eq hk_nf
        (isMinimalForm_iff.mp hmf .k (.head (.ctx_f_left .pb_pa) (.single .fpa_k)))
      cases hk
  have hno_sm : ∀ t : PaperTerm, IsStronglyMinimalizing PaperTrsStep t →
      (t = .f (.p .a) (.p .a) ∨ t = .f (.p .b) (.p .a)) → False := fun t hsm ↦ by
    induction hsm with
    | @minimal x hmf => exact fun hx ↦ hno_mf x hx hmf
    | @step _ _ ih =>
      rintro (rfl | rfl) <;> [exact ih _ (.ctx_f_left .pa_pb) (Or.inr rfl);
        exact ih _ (.ctx_f_left .pb_pa) (Or.inl rfl)]
  exact fun hsm ↦ hno_sm (.f (.p .a) (.p .a)) hsm (Or.inl rfl)

/-- Global Case-1 erratum refutation: `PaperTrsStep` fails global strong minimalization (`gSM`),
contrary to `Implications.tex:385-386`. -/
@[constructive_zf] theorem paperTrs_not_isStronglyMinimalizingGlobal :
    ¬ IsStronglyMinimalizingGlobal PaperTrsStep :=
  fun h ↦ paperTrs_not_sm (isStronglyMinimalizingGlobal_iff.mp h _)

/-- Ground terms over constants `a`, `b`, `c` and unary `p` for the sharp repaired TRS. -/
inductive RepairedTerm : Type
  /-- Constant `a`. -/ | a : RepairedTerm
  /-- Constant `b`. -/ | b : RepairedTerm
  /-- Constant `c`. -/ | c : RepairedTerm
  /-- Unary `p`. -/ | p : RepairedTerm → RepairedTerm

/-- Contextual one-step rewrite relation (`p(a) ↔ p(b)`, `c → p(a)`, `c → p(b)`). -/
inductive RepairedTrsStep : RepairedTerm → RepairedTerm → Prop
  /-- Rule `p(a) → p(b)`. -/ | pa_pb : RepairedTrsStep (.p .a) (.p .b)
  /-- Rule `p(b) → p(a)`. -/ | pb_pa : RepairedTrsStep (.p .b) (.p .a)
  /-- Rule `c → p(a)`. -/ | c_pa : RepairedTrsStep .c (.p .a)
  /-- Rule `c → p(b)`. -/ | c_pb : RepairedTrsStep .c (.p .b)
  /-- Congruence under `p`. -/
  | ctx_p {t t' : RepairedTerm} : RepairedTrsStep t t' → RepairedTrsStep (.p t) (.p t')

@[constructive_zf] private theorem repaired_p_cong {t t' : RepairedTerm}
    (h : Relation.ReflTransGen RepairedTrsStep t t') :
    Relation.ReflTransGen RepairedTrsStep (.p t) (.p t') := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.ctx_p hbc)

/-- `RepairedTrsStep` is globally locally confluent. -/
@[constructive_zf] theorem repairedTrs_isLocallyConfluent :
    Relation.IsLocallyConfluent RepairedTrsStep := by
  intro t u₁ u₂ h₁ h₂
  induction h₁ generalizing u₂ with
  | pa_pb => cases h₂ with | pa_pb => exact .refl _ _ | ctx_p h => cases h
  | pb_pa => cases h₂ with | pb_pa => exact .refl _ _ | ctx_p h => cases h
  | c_pa =>
    cases h₂ with | c_pa => exact .refl _ _ | c_pb => exact ⟨.p .a, .refl, .single .pb_pa⟩
  | c_pb =>
    cases h₂ with | c_pa => exact ⟨.p .a, .single .pb_pa, .refl⟩ | c_pb => exact .refl _ _
  | ctx_p h₁' ih =>
    cases h₂ with | pa_pb | pb_pa => cases h₁' | ctx_p h₂' =>
      obtain ⟨d, hd₁, hd₂⟩ := ih _ h₂'
      exact ⟨.p d, repaired_p_cong hd₁, repaired_p_cong hd₂⟩

private def repairedHasC : RepairedTerm → Bool
  | .c => true | .p t => repairedHasC t | _ => false

@[constructive_zf] private theorem repairedHasC_false_symm {t u : RepairedTerm}
    (ht : repairedHasC t = false) (h : RepairedTrsStep t u) :
    repairedHasC u = false ∧ RepairedTrsStep u t := by
  induction h with
  | pa_pb => exact ⟨rfl, .pb_pa⟩ | pb_pa => exact ⟨rfl, .pa_pb⟩
  | c_pa | c_pb => cases ht
  | ctx_p _ ih => obtain ⟨hu, hut⟩ := ih ht; exact ⟨hu, .ctx_p hut⟩

@[constructive_zf] private theorem repairedHasC_true_step {t u : RepairedTerm}
    (ht : repairedHasC t = true) (h : RepairedTrsStep t u) : repairedHasC u = false := by
  induction h with | pa_pb | pb_pa => cases ht | c_pa | c_pb => rfl | ctx_p _ ih => exact ih ht

@[constructive_zf] private theorem repaired_isMinimalForm_of_hasC_false {t : RepairedTerm}
    (ht : repairedHasC t = false) : IsMinimalForm RepairedTrsStep t := by
  rw [isMinimalForm_iff]
  have hrev : ∀ t₁ t₂ : RepairedTerm, Relation.ReflTransGen RepairedTrsStep t₁ t₂ →
      repairedHasC t₁ = false → Relation.ReflTransGen RepairedTrsStep t₂ t₁ := by
    intro t₁ t₂ htu
    induction htu using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ ↦ .refl
    | head hxy _ ih =>
      intro htf; obtain ⟨hyf, hyx⟩ := repairedHasC_false_symm htf hxy; exact (ih hyf).tail hyx
  exact fun u htu ↦ hrev t u htu ht

/-- `RepairedTrsStep` is globally strongly minimalizing (`gSM`). -/
@[constructive_zf] theorem repairedTrs_isStronglyMinimalizingGlobal :
    IsStronglyMinimalizingGlobal RepairedTrsStep :=
  isStronglyMinimalizingGlobal_iff.mpr fun t ↦ by
    cases ht : repairedHasC t with
    | false => exact .minimal (repaired_isMinimalForm_of_hasC_false ht)
    | true => exact .step fun _ htu ↦
        .minimal (repaired_isMinimalForm_of_hasC_false (repairedHasC_true_step ht htu))

/-- `RepairedTrsStep` is not terminating, since `p(a) ↔ p(b)` forms an infinite cycle. -/
@[constructive_zf] theorem repairedTrs_not_isTerminating :
    ¬ Relation.IsTerminating RepairedTrsStep := fun hterm ↦
  Acc.rec (motive := fun t _ ↦ t = .p .a ∨ t = .p .b → False)
    (fun _ _ ih h ↦ h.elim (fun e ↦ ih _ (e ▸ .pa_pb) (.inr rfl))
      (fun e ↦ ih _ (e ▸ .pb_pa) (.inl rfl))) (hterm.apply (.p .a)) (Or.inl rfl)

/-- `RepairedTrsStep` is globally confluent by Generalized Newman's Lemma despite failing
termination. -/
@[constructive_zf] theorem repairedTrs_isConfluent : Relation.IsConfluent RepairedTrsStep :=
  isConfluent_of_isLocallyConfluent_of_sm
    repairedTrs_isLocallyConfluent repairedTrs_isStronglyMinimalizingGlobal

end GeneralizedNewmansLemmaAndTRS

section SMWNSNAndSNToWN

open PaperLib (ExcludedMiddleProp excludedMiddleProp_iff)

variable {α : Type u}

/-- Locally, weak normalization, the reduction normal form property, and strong minimalization
imply strong normalization (`WN x → NP^→ x → SM x → SN x`). -/
@[constructive_zf] theorem sn_of_wn_of_np_of_sm {r : α → α → Prop} {x : α}
    (hwn : IsWeaklyNormalizingAt r x) (hnp : HasRedNormalFormPropAt r x)
    (hsm : IsStronglyMinimalizing r x) : IsStronglyNormalizingAt r x := by
  revert hwn hnp
  induction hsm with
  | @minimal z hmf =>
    exact fun hwn _ ↦ isStronglyNormalizingAt_of_isNormalForm
      (isNormalForm_iff_isMinimalForm_and_wn.mpr ⟨hmf, hwn⟩)
  | @step z _ ih =>
    intro hwn hnp; refine isStronglyNormalizingAt_iff_forall.mpr fun y hzy ↦ ?_
    obtain ⟨n, hzn, hn⟩ := isWeaklyNormalizingAt_iff.mp hwn
    exact ih y hzy (isWeaklyNormalizingAt_iff.mpr
      ⟨n, hasRedNormalFormPropAt_iff.mp hnp n y hn (.single hzy) hzn, hn⟩)
      (hasRedNormalFormPropAt_iff.mpr fun b c hnb hyc hyb ↦
        hasRedNormalFormPropAt_iff.mp hnp b c hnb (.head hzy hyc) (.head hzy hyb))

/-- Under global weak normalization, strong minimalization implies strong normalization
(`gWN → ∀ x, SM x → SN x`). -/
@[constructive_zf] theorem sn_of_global_wn_of_sm {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) :
    ∀ x, IsStronglyMinimalizing r x → IsStronglyNormalizingAt r x := fun _ hsm ↦
  IsStronglyMinimalizing.rec
    (fun hmf ↦ isStronglyNormalizingAt_of_isNormalForm
      (isNormalForm_iff_isMinimalForm_and_wn.mpr ⟨hmf, isWeaklyNormalizing_iff.mp hwn _⟩))
    (fun _ ih ↦ isStronglyNormalizingAt_iff_forall.mpr ih) hsm

/-- Global weak normalization and global strong minimalization imply termination
(`gWN → gSM → gSN`). -/
@[constructive_zf] theorem isTerminating_of_isWeaklyNormalizing_of_sm {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hsm : IsStronglyMinimalizingGlobal r) :
    Relation.IsTerminating r :=
  forall_isStronglyNormalizingAt_iff_isTerminating.mp fun x ↦
    sn_of_global_wn_of_sm hwn x (isStronglyMinimalizingGlobal_iff.mp hsm x)

/-- Assuming `gSN → gWN` for all binary relations on `ℕ` constructively yields the law of
excluded middle. -/
@[constructive_zf] theorem excludedMiddleProp_of_sn_imp_wn_nat
    (h : ∀ r : ℕ → ℕ → Prop, Relation.IsTerminating r → IsWeaklyNormalizing r) :
    ExcludedMiddleProp := by
  refine excludedMiddleProp_iff.mpr fun P ↦ ?_
  let r : ℕ → ℕ → Prop := fun x y ↦ x = 0 ∧ y = 1 ∧ P
  have hacc1 : Acc (flip r) 1 := Acc.intro 1 fun _ ⟨h1, _⟩ ↦ Nat.noConfusion h1
  have hterm : Relation.IsTerminating r :=
    WellFounded.intro fun x ↦ Acc.intro x fun _ ⟨_, hy1, _⟩ ↦ hy1 ▸ hacc1
  obtain ⟨b, h0b, hbnf⟩ := isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp (h r hterm) 0)
  cases b with
  | zero => exact Or.inr fun hp ↦ hbnf 1 ⟨rfl, rfl, hp⟩
  | succ _ =>
    rcases reflTransGen_cases_head h0b with h0 | ⟨_, ⟨_, _, hp⟩, _⟩
    · exact Nat.noConfusion h0
    · exact Or.inl hp

@[constructive_zf] private theorem exists_rel_or_normalForm_of_list {r : α → α → Prop}
    (hdec : ∀ x y, r x y ∨ ¬ r x y) {x : α} (xs : List α) (hxs : ∀ b, r x b → b ∈ xs) :
    (∃ b, r x b) ∨ Relation.IsNormalForm r x := by
  induction xs with
  | nil => exact Or.inr fun b hxb ↦ List.not_mem_nil (hxs b hxb)
  | cons a _ ih =>
    rcases hdec x a with hxa | hnxa
    · exact Or.inl ⟨a, hxa⟩
    · exact ih fun b hxb ↦
        (List.mem_cons.mp (hxs b hxb)).elim (fun hba ↦ False.elim (hnxa (hba ▸ hxb))) id

/-- Any `Prop`-decidable finitely branching relation satisfies `IsPredMinDec (flip r)`. -/
@[constructive_zf] theorem isPredMinDec_flip_of_rDec_of_fb {r : α → α → Prop}
    (hdec : ∀ x y, r x y ∨ ¬ r x y) (hfb : IsFinitelyBranching r) : IsPredMinDec (flip r) :=
  isPredMinDec_iff.mpr fun x ↦
    let ⟨xs, hxs⟩ := isFinitelyBranchingAt_iff.mp (isFinitelyBranching_iff.mp hfb x)
    exists_rel_or_normalForm_of_list hdec xs hxs

/-- Constructive `SN ⊆ WN` for `Prop`-decidable, finitely branching relations
(`(∀ x y, r x y ∨ ¬ r x y) → FB → SN ⊆ WN`). -/
@[constructive_zf] theorem wn_of_rDec_of_fb_of_sn {r : α → α → Prop}
    (hdec : ∀ x y, r x y ∨ ¬ r x y) (hfb : IsFinitelyBranching r) :
    ∀ x, IsStronglyNormalizingAt r x → IsWeaklyNormalizingAt r x :=
  isPredMinDec_imp_sn_subset_wn (isPredMinDec_flip_of_rDec_of_fb hdec hfb)

/-- Any `DecidableRel` finitely branching relation satisfies `IsPredMinDec (flip r)`. -/
@[constructive_zf] theorem isPredMinDec_flip_of_decidable_of_fb {r : α → α → Prop}
    (hdec : DecidableRel r) (hfb : IsFinitelyBranching r) : IsPredMinDec (flip r) :=
  isPredMinDec_flip_of_rDec_of_fb (fun x y ↦ match hdec x y with
    | isTrue h => Or.inl h | isFalse h => Or.inr h) hfb

/-- Constructive `SN ⊆ WN` for `DecidableRel`, finitely branching relations
(`DecidableRel → FB → SN ⊆ WN`). -/
@[constructive_zf] theorem wn_of_decidable_of_fb_of_sn {r : α → α → Prop}
    (hdec : DecidableRel r) (hfb : IsFinitelyBranching r) :
    ∀ x, IsStronglyNormalizingAt r x → IsWeaklyNormalizingAt r x :=
  isPredMinDec_imp_sn_subset_wn (isPredMinDec_flip_of_decidable_of_fb hdec hfb)

end SMWNSNAndSNToWN

section ImplicationTables

variable {α : Type u}

/-! ### Local implication table (`tab:localImplications`) -/

/-- Local completeness implication: `UN^→ ∧ SM ∧ gWCR → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_unRed_of_sm_of_wcr {r : α → α → Prop} {x : α}
    (h : HasUniqueNormalFormRedAt r x ∧ IsStronglyMinimalizing r x ∧
      Relation.IsLocallyConfluent r) : IsConfluentAt r x :=
  generalized_newmans_lemma h.2.2 x h.2.1

/-- Local completeness implication: `UN^→ ∧ SM ∧ WN ∧ gWCR → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_unRed_of_sm_of_wn_of_wcr {r : α → α → Prop} {x : α}
    (h : HasUniqueNormalFormRedAt r x ∧ IsStronglyMinimalizing r x ∧
      IsWeaklyNormalizingAt r x ∧ Relation.IsLocallyConfluent r) : IsConfluentAt r x :=
  generalized_newmans_lemma h.2.2.2 x h.2.1

/-- Local completeness implication: `UN^→ ∧ SN ∧ gWCR → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_unRed_of_sn_of_wcr {r : α → α → Prop} {x : α}
    (h : HasUniqueNormalFormRedAt r x ∧ IsStronglyNormalizingAt r x ∧
      Relation.IsLocallyConfluent r) : IsConfluentAt r x :=
  isConfluentAt_of_isStronglyNormalizingAt
    (fun _ _ ↦ isLocallyConfluent_iff_forall_at.mp h.2.2 _) h.2.1

/-- Local completeness implication: `NP^→ ∧ WN → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_np_of_wn {r : α → α → Prop} {x : α}
    (hnp : HasRedNormalFormPropAt r x) (hwn : IsWeaklyNormalizingAt r x) : IsConfluentAt r x :=
  let ⟨n, hxn, hn⟩ := isWeaklyNormalizingAt_iff.mp hwn
  isConfluentAt_iff.mpr fun b c hxc hxb ↦
    ⟨n, hasRedNormalFormPropAt_iff.mp hnp n c hn hxc hxn,
      hasRedNormalFormPropAt_iff.mp hnp n b hn hxb hxn⟩

/-- Local completeness implication: `NP^→ ∧ SM ∧ gWCR → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_np_of_sm_of_wcr {r : α → α → Prop} {x : α}
    (h : HasRedNormalFormPropAt r x ∧ IsStronglyMinimalizing r x ∧
      Relation.IsLocallyConfluent r) : IsConfluentAt r x :=
  generalized_newmans_lemma h.2.2 x h.2.1

/-- Local completeness implication: `NP^→ ∧ SM ∧ WN → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_np_of_sm_of_wn {r : α → α → Prop} {x : α}
    (h : HasRedNormalFormPropAt r x ∧ IsStronglyMinimalizing r x ∧ IsWeaklyNormalizingAt r x) :
    IsConfluentAt r x := isConfluentAt_of_np_of_wn h.1 h.2.2

/-- Local completeness implication: `NP^→ ∧ SN ∧ (gWCR ∨ (∀ y, SN y → WN y)) → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_np_of_sn_of_wcr_or_sn_imp_wn {r : α → α → Prop}
    {x : α} (hnp : HasRedNormalFormPropAt r x) (hsn : IsStronglyNormalizingAt r x)
    (haux : Relation.IsLocallyConfluent r ∨
      (∀ y, IsStronglyNormalizingAt r y → IsWeaklyNormalizingAt r y)) : IsConfluentAt r x :=
  haux.elim (fun hwcr ↦ isConfluentAt_of_isStronglyNormalizingAt
    (fun _ _ ↦ isLocallyConfluent_iff_forall_at.mp hwcr _) hsn)
    (fun hsw ↦ isConfluentAt_of_np_of_wn hnp (hsw x hsn))

/-- Local completeness implication: `MP ∧ WM → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_mp_of_wm {r : α → α → Prop} {x : α}
    (hmp : HasMinimalFormPropAt r x) (hwm : IsWeaklyMinimalizing r x) : IsConfluentAt r x :=
  let ⟨m, hxm, hm⟩ := isWeaklyMinimalizing_iff.mp hwm
  isConfluentAt_iff.mpr fun b c hxc hxb ↦
    ⟨m, hasMinimalFormPropAt_iff.mp hmp c m hm hxc hxm,
      hasMinimalFormPropAt_iff.mp hmp b m hm hxb hxm⟩

/-- Local completeness implication: `MP ∧ WN → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_mp_of_wn {r : α → α → Prop} {x : α}
    (hmp : HasMinimalFormPropAt r x) (hwn : IsWeaklyNormalizingAt r x) : IsConfluentAt r x :=
  isConfluentAt_of_mp_of_wm hmp (isWeaklyMinimalizing_of_isWeaklyNormalizingAt hwn)

/-- Local completeness implication: `MP ∧ SM ∧ (gWCR ∨ (∀ y, SM y → WM y)) → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_mp_of_sm_of_wcr_or_sm_imp_wm {r : α → α → Prop}
    {x : α} (hmp : HasMinimalFormPropAt r x) (hsm : IsStronglyMinimalizing r x)
    (haux : Relation.IsLocallyConfluent r ∨
      (∀ y, IsStronglyMinimalizing r y → IsWeaklyMinimalizing r y)) : IsConfluentAt r x :=
  haux.elim (fun hwcr ↦ generalized_newmans_lemma hwcr x hsm)
    (fun hsw ↦ isConfluentAt_of_mp_of_wm hmp (hsw x hsm))

/-- Local completeness implication: `MP ∧ SM ∧ WN → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_mp_of_sm_of_wn {r : α → α → Prop} {x : α}
    (h : HasMinimalFormPropAt r x ∧ IsStronglyMinimalizing r x ∧ IsWeaklyNormalizingAt r x) :
    IsConfluentAt r x := isConfluentAt_of_mp_of_wn h.1 h.2.2

/-- Local completeness implication: `MP ∧ SM ∧ WN → SN`. -/
@[constructive_zf] theorem sn_of_mp_of_sm_of_wn {r : α → α → Prop} {x : α}
    (hmp : HasMinimalFormPropAt r x) (hsm : IsStronglyMinimalizing r x)
    (hwn : IsWeaklyNormalizingAt r x) : IsStronglyNormalizingAt r x :=
  sn_of_wn_of_np_of_sm hwn (hasMinimalFormPropAt_imp_hasRedNormalFormPropAt hmp) hsm

/-- Local completeness implication: `MP ∧ SN ∧ (gWCR ∨ (∀ y, SN y → WN y)) → CR`. -/
@[constructive_zf] theorem isConfluentAt_of_mp_of_sn_of_wcr_or_sn_imp_wn {r : α → α → Prop}
    {x : α} (hmp : HasMinimalFormPropAt r x) (hsn : IsStronglyNormalizingAt r x)
    (haux : Relation.IsLocallyConfluent r ∨
      (∀ y, IsStronglyNormalizingAt r y → IsWeaklyNormalizingAt r y)) : IsConfluentAt r x :=
  isConfluentAt_of_np_of_sn_of_wcr_or_sn_imp_wn
    (hasMinimalFormPropAt_imp_hasRedNormalFormPropAt hmp) hsn haux

/-- Local completeness implication: `CR ∧ SM ∧ WN → SN`. -/
@[constructive_zf] theorem sn_of_cr_of_sm_of_wn {r : α → α → Prop} {x : α}
    (hcr : IsConfluentAt r x) (hsm : IsStronglyMinimalizing r x)
    (hwn : IsWeaklyNormalizingAt r x) : IsStronglyNormalizingAt r x :=
  sn_of_mp_of_sm_of_wn (isConfluentAt_imp_hasMinimalFormPropAt hcr) hsm hwn

/-! ### Global implication table (`tab:globalImplications`) -/

/-- Global completeness implication: `gUN^→ ∧ gWN → gCR`. -/
@[constructive_zf] theorem isConfluent_of_unRed_of_wn {r : α → α → Prop}
    (hun : HasUniqueNormalFormRed r) (hwn : IsWeaklyNormalizing r) : Relation.IsConfluent r :=
  isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_isConfluent hwn hun

/-- Global completeness implication: `gUN^→ ∧ gSM ∧ gWCR → gCR`. -/
@[constructive_zf] theorem isConfluent_of_unRed_of_sm_of_wcr {r : α → α → Prop}
    (h : HasUniqueNormalFormRed r ∧ IsStronglyMinimalizingGlobal r ∧
      Relation.IsLocallyConfluent r) : Relation.IsConfluent r :=
  isConfluent_of_isLocallyConfluent_of_sm h.2.2 h.2.1

/-- Global completeness implication: `gUN^→ ∧ gSM ∧ gWN → gCR ∧ gSN`. -/
@[constructive_zf] theorem isConfluent_and_isTerminating_of_unRed_of_sm_of_wn {r : α → α → Prop}
    (hun : HasUniqueNormalFormRed r) (hsm : IsStronglyMinimalizingGlobal r)
    (hwn : IsWeaklyNormalizing r) : Relation.IsConfluent r ∧ Relation.IsTerminating r :=
  ⟨isConfluent_of_unRed_of_wn hun hwn, isTerminating_of_isWeaklyNormalizing_of_sm hwn hsm⟩

/-- Global completeness implication: `gUN^→ ∧ gSN ∧ (gWCR ∨ (gSN → gWN)) → gCR`. -/
@[constructive_zf] theorem isConfluent_of_unRed_of_sn_of_wcr_or_sn_imp_wn {r : α → α → Prop}
    (hun : HasUniqueNormalFormRed r) (hterm : Relation.IsTerminating r)
    (haux : Relation.IsLocallyConfluent r ∨ (Relation.IsTerminating r → IsWeaklyNormalizing r)) :
    Relation.IsConfluent r :=
  haux.elim (newmans_lemma hterm) fun hsw ↦ isConfluent_of_unRed_of_wn hun (hsw hterm)

/-- Global completeness implication: `gNP^→ ∧ gWN → gCR`. -/
@[constructive_zf] theorem isConfluent_of_np_of_wn {r : α → α → Prop}
    (hnp : HasRedNormalFormProp r) (hwn : IsWeaklyNormalizing r) : Relation.IsConfluent r :=
  isConfluent_iff_forall_at.mpr fun x ↦ isConfluentAt_of_np_of_wn
    (hasRedNormalFormProp_iff.mp hnp x) (isWeaklyNormalizing_iff.mp hwn x)

/-- Global completeness implication: `gNP^→ ∧ gSM ∧ gWCR → gCR`. -/
@[constructive_zf] theorem isConfluent_of_np_of_sm_of_wcr {r : α → α → Prop}
    (h : HasRedNormalFormProp r ∧ IsStronglyMinimalizingGlobal r ∧
      Relation.IsLocallyConfluent r) : Relation.IsConfluent r :=
  isConfluent_of_isLocallyConfluent_of_sm h.2.2 h.2.1

/-- Global completeness implication: `gNP^→ ∧ gSM ∧ gWN → gCR ∧ gSN`. -/
@[constructive_zf] theorem isConfluent_and_isTerminating_of_np_of_sm_of_wn {r : α → α → Prop}
    (hnp : HasRedNormalFormProp r) (hsm : IsStronglyMinimalizingGlobal r)
    (hwn : IsWeaklyNormalizing r) : Relation.IsConfluent r ∧ Relation.IsTerminating r :=
  ⟨isConfluent_of_np_of_wn hnp hwn, isTerminating_of_isWeaklyNormalizing_of_sm hwn hsm⟩

/-- Global completeness implication: `gNP^→ ∧ gSN ∧ (gWCR ∨ (gSN → gWN)) → gCR`. -/
@[constructive_zf] theorem isConfluent_of_np_of_sn_of_wcr_or_sn_imp_wn {r : α → α → Prop}
    (hnp : HasRedNormalFormProp r) (hterm : Relation.IsTerminating r)
    (haux : Relation.IsLocallyConfluent r ∨ (Relation.IsTerminating r → IsWeaklyNormalizing r)) :
    Relation.IsConfluent r :=
  haux.elim (newmans_lemma hterm) fun hsw ↦ isConfluent_of_np_of_wn hnp (hsw hterm)

/-- Global completeness implication: `gMP ∧ gWM → gCR`. -/
@[constructive_zf] theorem isConfluent_of_mp_of_wm {r : α → α → Prop}
    (hmp : HasMinimalFormProp r) (hwm : IsWeaklyMinimalizingGlobal r) : Relation.IsConfluent r :=
  isConfluent_iff_forall_at.mpr fun x ↦ isConfluentAt_of_mp_of_wm
    (hasMinimalFormProp_iff.mp hmp x) (isWeaklyMinimalizingGlobal_iff.mp hwm x)

/-- Global completeness implication: `gMP ∧ gWN → gCR`. -/
@[constructive_zf] theorem isConfluent_of_mp_of_wn {r : α → α → Prop}
    (hmp : HasMinimalFormProp r) (hwn : IsWeaklyNormalizing r) : Relation.IsConfluent r :=
  isConfluent_of_mp_of_wm hmp (isWeaklyMinimalizingGlobal_of_isWeaklyNormalizing hwn)

/-- Global completeness implication: `gMP ∧ gSM ∧ (gWCR ∨ (gSM → gWM)) → gCR`. -/
@[constructive_zf] theorem isConfluent_of_mp_of_sm_of_wcr_or_sm_imp_wm {r : α → α → Prop}
    (hmp : HasMinimalFormProp r) (hsm : IsStronglyMinimalizingGlobal r)
    (haux : Relation.IsLocallyConfluent r ∨
      (IsStronglyMinimalizingGlobal r → IsWeaklyMinimalizingGlobal r)) : Relation.IsConfluent r :=
  haux.elim (fun hwcr ↦ isConfluent_of_isLocallyConfluent_of_sm hwcr hsm)
    (fun hsw ↦ isConfluent_of_mp_of_wm hmp (hsw hsm))

/-- Global completeness implication: `gMP ∧ gSM ∧ gWN → gCR ∧ gSN`. -/
@[constructive_zf] theorem isConfluent_and_isTerminating_of_mp_of_sm_of_wn {r : α → α → Prop}
    (hmp : HasMinimalFormProp r) (hsm : IsStronglyMinimalizingGlobal r)
    (hwn : IsWeaklyNormalizing r) : Relation.IsConfluent r ∧ Relation.IsTerminating r :=
  ⟨isConfluent_of_mp_of_wn hmp hwn, isTerminating_of_isWeaklyNormalizing_of_sm hwn hsm⟩

/-- Global completeness implication: `gMP ∧ gSN ∧ (gWCR ∨ (gSN → gWN)) → gCR`. -/
@[constructive_zf] theorem isConfluent_of_mp_of_sn_of_wcr_or_sn_imp_wn {r : α → α → Prop}
    (hmp : HasMinimalFormProp r) (hterm : Relation.IsTerminating r)
    (haux : Relation.IsLocallyConfluent r ∨ (Relation.IsTerminating r → IsWeaklyNormalizing r)) :
    Relation.IsConfluent r :=
  haux.elim (newmans_lemma hterm) fun hsw ↦ isConfluent_of_mp_of_wn hmp (hsw hterm)

/-- Global completeness implication: `gCR ∧ gSM ∧ gWN → gSN`. -/
@[constructive_zf] theorem isTerminating_of_cr_of_sm_of_wn {r : α → α → Prop}
    (h : Relation.IsConfluent r ∧ IsStronglyMinimalizingGlobal r ∧ IsWeaklyNormalizing r) :
    Relation.IsTerminating r := isTerminating_of_isWeaklyNormalizing_of_sm h.2.2 h.2.1

end ImplicationTables

end Papers.arxiv_2603_10936
