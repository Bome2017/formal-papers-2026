module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Balbiani, Çigdem Gencer, "Four
   intuitionistic modal connectives", arXiv:2606.07348 (v1), https://arxiv.org/abs/2606.07348.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07348.FiltersIdeals
import Mathlib.Tactic

/-!
# Existence Properties, Canonical Model Construction, and Completeness

This module formalizes Section 9 (Existence Properties) and Section 10 (Canonical Model
Construction) of Philippe Balbiani and Çigdem Gencer, *Four intuitionistic modal connectives*
(`arXiv:2606.07348v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.07348».Clip.le`, `Papers.«arxiv-2606.07348».Clip.rel`: The canonical
  preorder $\le_{\mathbf{c}}$ and canonical accessibility relation $R_{\mathbf{c}}$ on clips,
  together with their syntactic duality laws `Clip.le_tr_iff` and `Clip.rel_tr_iff`.
* `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_imp`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_coimp`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_dia`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_box`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_bdia_pos`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_bdia_neg`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_bbox_pos`,
  `Papers.«arxiv-2606.07348».Clip.IsBalanced.exists_bbox_neg`: The eight existence properties for
  balanced clips (Section 9).
* `Papers.«arxiv-2606.07348».CanonicalWorld`, `Papers.«arxiv-2606.07348».canonicalFrame`,
  `Papers.«arxiv-2606.07348».canonicalValuation`, `Papers.«arxiv-2606.07348».canonicalModel`:
  The canonical frame $(W_{\mathbf{c}}, \le_{\mathbf{c}}, R_{\mathbf{c}})$, canonical valuation
  $V_{\mathbf{c}}$, and canonical model of any consistent intuitionistic modal logic $L$.
* `Papers.«arxiv-2606.07348».satisfies_canonicalModel_iff`,
  `Papers.«arxiv-2606.07348».not_satisfies_canonicalModel_iff`: The Truth Lemma for the canonical
  model.
* `Papers.«arxiv-2606.07348».canonicalFrame_mem_C_ref`,
  `Papers.«arxiv-2606.07348».canonicalFrame_mem_C_ser_of_bdia_top`,
  `Papers.«arxiv-2606.07348».canonicalFrame_mem_C_ser_of_bbox_bot`,
  `Papers.«arxiv-2606.07348».canonicalFrame_mem_C_f`,
  `Papers.«arxiv-2606.07348».canonicalFrame_mem_C_d`: Canonical frame membership in
  $\mathcal{C}_{\mathbf{ref}}$, $\mathcal{C}_{\mathbf{ser}}$, $\mathcal{C}_{\mathbf{f}}$, and
  $\mathcal{C}_{\mathbf{d}}$.
* `Papers.«arxiv-2606.07348».L_min_eq_logicOfClass_C_all`,
  `Papers.«arxiv-2606.07348».extendIML_C_ref_eq_logicOfClass_C_ref`,
  `Papers.«arxiv-2606.07348».extendIMLSingle_pos_bdia_top_eq_logicOfClass_C_ser`,
  `Papers.«arxiv-2606.07348».extendIMLSingle_neg_bbox_bot_eq_logicOfClass_C_ser`,
  `Papers.«arxiv-2606.07348».extendIML_C_ser_eq_logicOfClass_C_ser`,
  `Papers.«arxiv-2606.07348».extendIMLSingle_pos_box_imp_dia_imp_bdia_eq_logicOfClass_C_f`,
  `Papers.«arxiv-2606.07348».extendIMLSingle_pos_dia_imp_bdia_eq_logicOfClass_C_f`,
  `Papers.«arxiv-2606.07348».extendIMLSingle_neg_dia_coimp_box_coimp_bbox_eq_logicOfClass_C_d`,
  `Papers.«arxiv-2606.07348».extendIMLSingle_neg_box_coimp_bbox_eq_logicOfClass_C_d`,
  `Papers.«arxiv-2606.07348».extendIML_C_fd_eq_logicOfClass_C_fd`: Soundness and completeness
  theorems for $\mathcal{C}_{\mathbf{all}}$, $\mathcal{C}_{\mathbf{ref}}$,
  $\mathcal{C}_{\mathbf{ser}}$, $\mathcal{C}_{\mathbf{f}}$, $\mathcal{C}_{\mathbf{d}}$, and
  $\mathcal{C}_{\mathbf{fd}}$.

## Source correspondence

* Section 9 (`\label{section:existence:properties}`, lines 4782–5691 of `IML_Bundles_3.tex`):
  Propositions 57–64 (Existence Properties for $\rightharpoonup$, $\leftharpoondown$, $\lozenge$,
  $\square$, $\blacklozenge$, and $\blacksquare$).
* Section 10 (`\label{section:canonical:model:construction}`, lines 5692–6494 of
  `IML_Bundles_3.tex`, and Section 12 line 6973): Propositions 65–72 (Truth Lemma, canonical frame
  properties, and completeness theorems).
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Helper derivability lemmas in any IML $L$ -/

namespace IsIML

variable {L : Set SignedFormula}

/-- In any IML $L$, $(+, \bot \leftharpoondown \top) \in L$. -/
theorem pos_bot_coimp_top (hL : IsIML L) :
    (.pos, Formula.bot.coimp .top) ∈ L := by
  have h1 : (.pos, (Formula.bot.imp .bot).and .top) ∈ L :=
    hL.r1Pos .top _ hL.f5Pos
      (hL.r1Pos (Formula.bot.imp .bot) _ (hL.f15Pos .bot)
        (hL.f3PosIntro (Formula.bot.imp .bot) .top))
  have h2 : (.pos, (Formula.bot.coimp .top).or .bot) ∈ L :=
    hL.r1Pos _ _ h1 (hL.f6Pos .bot .bot .top)
  have h3 : (.pos, ((Formula.bot.coimp .top).or .bot).imp (Formula.bot.coimp .top)) ∈ L :=
    hL.or_elim_imp (hL.imp_refl (Formula.bot.coimp .top)) (hL.f14Pos (Formula.bot.coimp .top))
  exact hL.r1Pos _ _ h2 h3

/-- In any IML $L$, $(-, \top \rightharpoonup \bot) \in L$. -/
theorem neg_top_imp_bot (hL : IsIML L) :
    (.neg, Formula.top.imp .bot) ∈ L := by
  have h := hL.trSet.pos_bot_coimp_top
  rw [mem_trSet_iff] at h
  exact h

end IsIML

/-! ### Canonical preorder $\le_{\mathbf{c}}$ and canonical accessibility $R_{\mathbf{c}}$ -/

namespace Clip

/-- Canonical preorder $s \le_{\mathbf{c}} t$ on clips:
$\Gamma^+ \subseteq \Delta^+$ and $\Delta^- \subseteq \Gamma^-$. -/
def le (s t : Clip) : Prop := s.pos ⊆ t.pos ∧ t.neg ⊆ s.neg

/-- Canonical accessibility relation $s R_{\mathbf{c}} t$ on clips:
$\square \Gamma^+ \subseteq \Delta^+$, $\lozenge \Gamma^- \subseteq \Delta^-$,
$A^- \leftharpoondown A^+ \in \Delta^+$, and $A^+ \rightharpoonup A^- \in \Delta^-$. -/
def rel (s t : Clip) : Prop :=
  boxPreimage s.pos ⊆ t.pos ∧
  diaPreimage s.neg ⊆ t.neg ∧
  s.fmlNeg.coimp s.fmlPos ∈ t.pos ∧
  s.fmlPos.imp s.fmlNeg ∈ t.neg

theorem le_refl (s : Clip) : s.le s := ⟨Set.Subset.rfl, Set.Subset.rfl⟩

theorem le_trans {s t u : Clip} (hst : s.le t) (htu : t.le u) : s.le u :=
  ⟨hst.1.trans htu.1, htu.2.trans hst.2⟩

/-- For exhaustive clips $s, t$, $s \le_{\mathbf{c}} t \iff s^+ \subseteq t^+$. -/
theorem IsExhaustive.le_iff_pos_subset {L : Set SignedFormula} {s t : Clip}
    (hs : s.IsExhaustive L) (ht : t.IsExhaustive L) :
    s.le t ↔ s.pos ⊆ t.pos :=
  and_iff_left_of_imp (Tip.IsExhaustive.pos_subset_pos_iff_neg_subset_neg hs ht).mp

/-- For exhaustive clips $s, t$, $s \le_{\mathbf{c}} t \iff t^- \subseteq s^-$. -/
theorem IsExhaustive.le_iff_neg_subset {L : Set SignedFormula} {s t : Clip}
    (hs : s.IsExhaustive L) (ht : t.IsExhaustive L) :
    s.le t ↔ t.neg ⊆ s.neg :=
  and_iff_right_of_imp (Tip.IsExhaustive.pos_subset_pos_iff_neg_subset_neg hs ht).mpr

/-- Syntactic duality reverses the canonical preorder:
$\mathtt{tr}(s) \le_{\mathbf{c}} \mathtt{tr}(t) \iff t \le_{\mathbf{c}} s$. -/
@[simp] theorem le_tr_iff {s t : Clip} : s.tr.le t.tr ↔ t.le s := by
  simp only [Clip.le, tr_pos, tr_neg, trFormulaSet_subset_iff, and_comm]

/-- Syntactic duality preserves the canonical accessibility relation:
$\mathtt{tr}(s) R_{\mathbf{c}} \mathtt{tr}(t) \iff s R_{\mathbf{c}} t$. -/
@[simp] theorem rel_tr_iff {s t : Clip} : s.tr.rel t.tr ↔ s.rel t := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← trFormulaSet_subset_iff, trFormulaSet_boxPreimage]; exact h2
  · rw [← trFormulaSet_subset_iff, trFormulaSet_diaPreimage]; exact h1
  · simpa using h4
  · simpa using h3
  · rw [tr_pos, tr_pos, ← trFormulaSet_diaPreimage, trFormulaSet_subset_iff]; exact h2
  · rw [tr_neg, tr_neg, ← trFormulaSet_boxPreimage, trFormulaSet_subset_iff]; exact h1
  · simpa using h4
  · simpa using h3

/-- If $s$ has witness formulas $(\top, \bot)$ and $t$ is an $L$-tip, then the witness conditions
in $s R_{\mathbf{c}} t$ hold automatically. -/
theorem rel_top_bot_iff {L : Set SignedFormula} (hL : IsIML L)
    {Γpos Γneg : Set Formula} {t : Clip} (ht : t.IsFor L) :
    (Clip.mk Γpos Γneg .top .bot).rel t ↔
      boxPreimage Γpos ⊆ t.pos ∧ diaPreimage Γneg ⊆ t.neg :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩,
   fun h ↦ ⟨h.1, h.2, ht.1.mem_of_pos_mem hL.pos_bot_coimp_top,
     ht.2.mem_of_neg_mem hL.neg_top_imp_bot⟩⟩

/-! ### Section 9: Existence Properties for Balanced Clips -/

namespace IsBalanced

variable {L : Set SignedFormula} {s t : Clip}

/-- Existence Property for $\rightharpoonup$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is a
balanced $L$-clip and $C \rightharpoonup D \in \Gamma^-$, then there exists a balanced $L$-clip
$t$ such that $s \le_{\mathbf{c}} t$, $C \in t^+$, and $D \in t^-$. -/
theorem exists_imp (hL : IsIML L) (hs : s.IsBalanced L) {C D : Formula}
    (hCD : C.imp D ∈ s.neg) :
    ∃ t : Clip, t.IsBalanced L ∧ s.le t ∧ C ∈ t.pos ∧ D ∈ t.neg := by
  have hnot : C.imp D ∉ s.pos := hs.mem_neg_iff_notMem_pos.mp hCD
  rcases hs.isFilter_pos.exists_maximal_isPrimeFilter_of_notMem hL hnot with
    ⟨Δ, hprime, hsub, hCDΔ, hmax⟩
  have hC : C ∈ Δ := by
    by_contra hCnot
    have h1 : C.imp (C.imp D) ∈ Δ :=
      hprime.isFilter.imp_mem_of_maximal hL hmax hCnot
    exact hCDΔ (hprime.isFilter.mem_of_pos_imp h1 (hL.pos_imp_self_imp C D))
  have hD : D ∉ Δ := fun hDin ↦ hCDΔ (hprime.isFilter.imp_mem_of_mem hL C hDin)
  refine ⟨⟨Δ, Δᶜ, .top, .bot⟩, hprime.isBalanced_top_bot hL, ⟨hsub, ?_⟩, hC, hD⟩
  rw [hs.neg_eq_compl_pos]
  exact Set.compl_subset_compl.mpr hsub

/-- Existence Property for $\leftharpoondown$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is a
balanced $L$-clip and $C \leftharpoondown D \in \Gamma^+$, then there exists a balanced $L$-clip
$t$ such that $t \le_{\mathbf{c}} s$, $C \in t^-$, and $D \in t^+$. -/
theorem exists_coimp (hL : IsIML L) (hs : s.IsBalanced L) {C D : Formula}
    (hCD : C.coimp D ∈ s.pos) :
    ∃ t : Clip, t.IsBalanced L ∧ t.le s ∧ C ∈ t.neg ∧ D ∈ t.pos := by
  have htr : s.tr.IsBalanced (trSet L) := isBalanced_tr_iff.mpr hs
  have hCDtr : C.tr.imp D.tr ∈ s.tr.neg := by simpa using hCD
  rcases htr.exists_imp hL.trSet hCDtr with ⟨t', ht', hle, hC, hD⟩
  refine ⟨t'.tr, isBalanced_tr_iff.mp (by simpa using ht'), ?_, ?_, ?_⟩
  · simpa using (le_tr_iff (s := s) (t := t'.tr)).mp (by simpa using hle)
  · simpa using hC
  · simpa using hD

/-- Existence Property for $\lozenge$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is a balanced
$L$-clip and $\lozenge D \in \Gamma^+$, then there exist balanced $L$-clips $t$ and $u$ such that
$t \le_{\mathbf{c}} s$, $t R_{\mathbf{c}} u$, and $D \in u^+$. -/
theorem exists_dia (hL : IsIML L) (hs : s.IsBalanced L) {D : Formula}
    (hD : D.dia ∈ s.pos) :
    ∃ t u : Clip, t.IsBalanced L ∧ u.IsBalanced L ∧ t.le s ∧ t.rel u ∧ D ∈ u.pos := by
  have hsPrime : IsPrimeFilter L s.pos := hs.isPrimeFilter_pos hL
  -- Step 1: Construct a maximal filter Λ containing D with Λ ⊆ diaPreimage s.pos
  let S : Set (Set Formula) := {Λ | IsFilter L Λ ∧ D ∈ Λ ∧ ∀ E ∈ Λ, E.dia ∈ s.pos}
  let Λ₀ : Set Formula := addFormula (posPart L) D
  have hΛ₀F : IsFilter L Λ₀ := (isFilter_posPart hL).isFilter_addFormula hL D
  have hΛ₀S : Λ₀ ∈ S := by
    refine ⟨hΛ₀F, (isFilter_posPart hL).self_mem_addFormula hL D, fun E hE ↦ ?_⟩
    have hDE : (.pos, D.imp E) ∈ L := ((isFilter_posPart hL).mem_addFormula_iff hL).mp hE
    exact hs.isFilter_pos.mem_of_pos_imp hD (hL.r3Pos D E hDE)
  have hzornS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ a ∈ c, a ⊆ ub := by
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨isFilter_sUnion_of_isChain hchain hne (fun a ha ↦ (hcS ha).1), ?_, ?_⟩,
      fun a ha ↦ Set.subset_sUnion_of_mem ha⟩
    · rcases hne with ⟨a, ha⟩; exact ⟨a, ha, (hcS ha).2.1⟩
    · rintro E ⟨a, ha, hEa⟩; exact (hcS ha).2.2 E hEa
  rcases zorn_subset_nonempty S hzornS Λ₀ hΛ₀S with ⟨Λ, _, ⟨hΛF, hDΛ, hΛdia⟩, hmaxS⟩
  have hmaxSEq : ∀ H ∉ Λ, ∃ E' : Formula, H.imp E' ∈ Λ ∧ E'.dia ∉ s.pos := by
    intro H hH
    by_contra hno; push Not at hno
    have haddS : addFormula Λ H ∈ S :=
      ⟨hΛF.isFilter_addFormula hL H, hΛF.subset_addFormula hL H hDΛ,
       fun E' hE' ↦ hno E' ((hΛF.mem_addFormula_iff hL).mp hE')⟩
    have hsub : addFormula Λ H ⊆ Λ := hmaxS haddS (hΛF.subset_addFormula hL H)
    exact hH (hsub (hΛF.self_mem_addFormula hL H))
  have hΛPrime : IsPrimeFilter L Λ := by
    have hProper : IsProperFilter L Λ :=
      hΛF.isProperFilter_iff_bot_notMem.mpr fun hbot ↦
        hsPrime.bot_notMem (hs.isFilter_pos.mem_of_pos_imp (hΛdia .bot hbot) hL.f7Pos)
    refine ⟨hProper, fun A B hAB ↦ ?_⟩
    by_contra hnot; push Not at hnot
    rcases hmaxSEq A hnot.1 with ⟨E₁, hAE₁, hE₁not⟩
    rcases hmaxSEq B hnot.2 with ⟨E₂, hBE₂, hE₂not⟩
    have hE₁₂ : E₁.or E₂ ∈ Λ := by
      have hA12 : A.imp (E₁.or E₂) ∈ Λ :=
        hΛF.mp (hΛF.mem_of_pos_mem (hL.f13PosLeft E₁ E₂))
          (hΛF.mem_of_pos_imp hAE₁ (hL.f16Pos A (E₁.or E₂) E₁))
      have hB12 : B.imp (E₁.or E₂) ∈ Λ :=
        hΛF.mp (hΛF.mem_of_pos_mem (hL.f13PosRight E₁ E₂))
          (hΛF.mem_of_pos_imp hBE₂ (hL.f16Pos B (E₁.or E₂) E₂))
      exact hΛF.mp hAB (hΛF.mp hB12 (hΛF.mem_of_pos_imp hA12 (hL.f4Pos A B (E₁.or E₂))))
    have hdiaOr : E₁.dia.or E₂.dia ∈ s.pos :=
      hs.isFilter_pos.mem_of_pos_imp (hΛdia (E₁.or E₂) hE₁₂) (hL.f24Pos E₁ E₂)
    rcases hsPrime.or_mem hdiaOr with h1 | h2
    · exact hE₁not h1
    · exact hE₂not h2
  -- Step 2: Construct a maximal filter Δ in T
  let T : Set (Set Formula) :=
    {Δ | IsFilter L Δ ∧ Formula.dia '' Λ ⊆ Δ ∧
      ∀ G H : Formula, G.or H.box ∈ Δ → G ∈ s.pos ∨ H ∈ Λ}
  let Δ₀ : Set Formula := addSet (posPart L) (Formula.dia '' Λ)
  have hΔ₀F : IsFilter L Δ₀ := (isFilter_posPart hL).isFilter_addSet hL (Formula.dia '' Λ)
  have hΔ₀T : Δ₀ ∈ T := by
    refine ⟨hΔ₀F, (isFilter_posPart hL).subset_addSet_right hL (Formula.dia '' Λ),
      fun G H hGH ↦ ?_⟩
    by_contra hnot; push Not at hnot
    rcases hGH with ⟨l, hl, himp⟩
    have hexL : ∃ l' : List Formula, (∀ E ∈ l', E ∈ Λ) ∧ l = l'.map Formula.dia := by
      clear himp
      induction l with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons X l ih =>
        rcases hl X List.mem_cons_self with ⟨E, hEΛ, rfl⟩
        rcases ih (fun Y hY ↦ hl Y (List.mem_cons_of_mem E.dia hY)) with ⟨l', hl', rfl⟩
        exact ⟨E :: l', List.forall_mem_cons.mpr ⟨hEΛ, hl'⟩, rfl⟩
    rcases hexL with ⟨l', hl', rfl⟩
    rcases hmaxSEq H hnot.2 with ⟨E', hHE', hE'not⟩
    let K : Formula := (Formula.conjList l').and (H.imp E')
    have hKΛ : K ∈ Λ :=
      (hΛF.and_mem_iff hL).mpr ⟨(hΛF.conjList_mem_iff hL).mpr hl', hHE'⟩
    have hKdia : K.dia ∈ s.pos := hΛdia K hKΛ
    have hKimpL : (.pos, K.dia.imp (Formula.conjList (l'.map Formula.dia))) ∈ L :=
      hL.f17Pos l' (H.imp E')
    have hKGH : (.pos, K.dia.imp (G.or H.box)) ∈ L := hL.imp_trans hKimpL himp
    have hKR8 : (.pos, K.dia.imp (G.or (K.and H).dia)) ∈ L := hL.r8Pos K G H hKGH
    have hor : G.or (K.and H).dia ∈ s.pos := hs.isFilter_pos.mem_of_pos_imp hKdia hKR8
    have hKHdia : (K.and H).dia ∈ s.pos := (hsPrime.or_mem hor).resolve_left hnot.1
    have hKHE' : (.pos, (K.and H).imp E') ∈ L := hL.f19Pos l' H E'
    exact hE'not (hs.isFilter_pos.mem_of_pos_imp hKHdia (hL.r3Pos (K.and H) E' hKHE'))
  have hzornT : ∀ c ⊆ T, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ T, ∀ a ∈ c, a ⊆ ub := by
    intro c hcT hchain hne
    refine ⟨⋃₀ c, ⟨isFilter_sUnion_of_isChain hchain hne (fun a ha ↦ (hcT ha).1), ?_, ?_⟩,
      fun a ha ↦ Set.subset_sUnion_of_mem ha⟩
    · rcases hne with ⟨a, ha⟩
      exact (hcT ha).2.1.trans (Set.subset_sUnion_of_mem ha)
    · rintro G H ⟨a, ha, hGH⟩
      exact (hcT ha).2.2 G H hGH
  rcases zorn_subset_nonempty T hzornT Δ₀ hΔ₀T with ⟨Δ, _, ⟨hΔF, hdiaΔ, hΔGH⟩, hmaxT⟩
  have hΔsub : Δ ⊆ s.pos := by
    intro G hG
    have hor : G.or Formula.bot.box ∈ Δ :=
      hΔF.mem_of_pos_imp hG (hL.f13PosLeft G Formula.bot.box)
    exact (hΔGH G .bot hor).resolve_right hΛPrime.bot_notMem
  have hboxΔ : boxPreimage Δ ⊆ Λ := by
    intro H hH
    have hor : Formula.bot.or H.box ∈ Δ :=
      hΔF.mem_of_pos_imp hH (hL.f13PosRight .bot H.box)
    exact (hΔGH .bot H hor).resolve_left hsPrime.bot_notMem
  have hdiaΔc : diaPreimage Δᶜ ⊆ Λᶜ :=
    fun I hI hIΛ ↦ hI (hdiaΔ ⟨I, hIΛ, rfl⟩)
  have hΔPrime : IsPrimeFilter L Δ := by
    have hProper : IsProperFilter L Δ :=
      hΔF.isProperFilter_iff_bot_notMem.mpr fun hbot ↦ hsPrime.bot_notMem (hΔsub hbot)
    refine ⟨hProper, fun A B hAB ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hexT : ∀ X ∉ Δ, ∃ G H : Formula,
        X.imp (G.or H.box) ∈ Δ ∧ G ∉ s.pos ∧ H ∉ Λ := by
      intro X hX
      by_contra hno; push Not at hno
      have haddT : addFormula Δ X ∈ T :=
        ⟨hΔF.isFilter_addFormula hL X, hdiaΔ.trans (hΔF.subset_addFormula hL X),
         fun G H hGH ↦ by
           by_contra hGHnot; push Not at hGHnot
           exact hGHnot.2 (hno G H ((hΔF.mem_addFormula_iff hL).mp hGH) hGHnot.1)⟩
      have hsub : addFormula Δ X ⊆ Δ := hmaxT haddT (hΔF.subset_addFormula hL X)
      exact hX (hsub (hΔF.self_mem_addFormula hL X))
    rcases hexT A hnot.1 with ⟨G₁, H₁, hAG₁, hG₁not, hH₁not⟩
    rcases hexT B hnot.2 with ⟨G₂, H₂, hBG₂, hG₂not, hH₂not⟩
    let G := G₁.or G₂
    let H := H₁.or H₂
    have h1 : (.pos, (G₁.or H₁.box).imp (G.or H.box)) ∈ L :=
      hL.or_imp_or (hL.f13PosLeft G₁ G₂)
        (hL.pos_box_imp_box_of_pos_imp (hL.f13PosLeft H₁ H₂))
    have h2 : (.pos, (G₂.or H₂.box).imp (G.or H.box)) ∈ L :=
      hL.or_imp_or (hL.f13PosRight G₁ G₂)
        (hL.pos_box_imp_box_of_pos_imp (hL.f13PosRight H₁ H₂))
    have hAG : A.imp (G.or H.box) ∈ Δ :=
      hΔF.mp (hΔF.mem_of_pos_mem h1) (hΔF.mem_of_pos_imp hAG₁ (hL.f16Pos A (G.or H.box) _))
    have hBG : B.imp (G.or H.box) ∈ Δ :=
      hΔF.mp (hΔF.mem_of_pos_mem h2) (hΔF.mem_of_pos_imp hBG₂ (hL.f16Pos B (G.or H.box) _))
    have hGHΔ : G.or H.box ∈ Δ :=
      hΔF.mp hAB (hΔF.mp hBG (hΔF.mem_of_pos_imp hAG (hL.f4Pos A B (G.or H.box))))
    rcases hΔGH G H hGHΔ with hGs | hHΛ
    · rcases hsPrime.or_mem hGs with hG₁ | hG₂
      · exact hG₁not hG₁
      · exact hG₂not hG₂
    · rcases hΛPrime.or_mem hHΛ with hH₁ | hH₂
      · exact hH₁not hH₁
      · exact hH₂not hH₂
  let t : Clip := ⟨Δ, Δᶜ, .top, .bot⟩
  let u : Clip := ⟨Λ, Λᶜ, .top, .bot⟩
  have htB : t.IsBalanced L := hΔPrime.isBalanced_top_bot hL
  have huB : u.IsBalanced L := hΛPrime.isBalanced_top_bot hL
  refine ⟨t, u, htB, huB, ?_, ?_, hDΛ⟩
  · exact (htB.isExhaustive.le_iff_pos_subset hs.isExhaustive).mpr hΔsub
  · exact (rel_top_bot_iff hL huB.isFor).mpr ⟨hboxΔ, hdiaΔc⟩

/-- Existence Property for $\square$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is a balanced
$L$-clip and $\square D \in \Gamma^-$, then there exist balanced $L$-clips $t$ and $u$ such that
$s \le_{\mathbf{c}} t$, $t R_{\mathbf{c}} u$, and $D \in u^-$. -/
theorem exists_box (hL : IsIML L) (hs : s.IsBalanced L) {D : Formula}
    (hD : D.box ∈ s.neg) :
    ∃ t u : Clip, t.IsBalanced L ∧ u.IsBalanced L ∧ s.le t ∧ t.rel u ∧ D ∈ u.neg := by
  have htr : s.tr.IsBalanced (trSet L) := isBalanced_tr_iff.mpr hs
  have hDtr : D.tr.dia ∈ s.tr.pos := by simpa using hD
  rcases htr.exists_dia hL.trSet hDtr with ⟨t', u', ht', hu', hle, hrel, hDu'⟩
  refine ⟨t'.tr, u'.tr,
    isBalanced_tr_iff.mp (by simpa using ht'),
    isBalanced_tr_iff.mp (by simpa using hu'), ?_, ?_, ?_⟩
  · simpa using (le_tr_iff (s := t'.tr) (t := s)).mp (by simpa using hle)
  · simpa using (rel_tr_iff (s := t'.tr) (t := u'.tr)).mp (by simpa using hrel)
  · simpa using hDu'

/-- General filter-extension lemma for constructing an $R_{\mathbf{c}}$-successor of a balanced
$L$-clip $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$: if $\Theta_0$ is an $L$-filter containing
$\square \Gamma^+$ and $A^- \leftharpoondown A^+$ such that $(A^+ \rightharpoonup A^-) \vee E \in
\Theta_0$ implies $\lozenge E \in \Gamma^+$, then there exists a balanced $L$-clip $u$ with
$s R_{\mathbf{c}} u$ and $\Theta_0 \subseteq u^+$. -/
theorem exists_rel_of_filter (hL : IsIML L) (hs : s.IsBalanced L)
    {Θ₀ : Set Formula} (hΘ₀ : IsFilter L Θ₀)
    (hbox : boxPreimage s.pos ⊆ Θ₀) (hcoimp : s.fmlNeg.coimp s.fmlPos ∈ Θ₀)
    (hdia : ∀ E : Formula, (s.fmlPos.imp s.fmlNeg).or E ∈ Θ₀ → E.dia ∈ s.pos) :
    ∃ u : Clip, u.IsBalanced L ∧ s.rel u ∧ Θ₀ ⊆ u.pos := by
  have hsPrime : IsPrimeFilter L s.pos := hs.isPrimeFilter_pos hL
  let S : Set (Set Formula) :=
    {Θ | IsFilter L Θ ∧ Θ₀ ⊆ Θ ∧
      ∀ E : Formula, (s.fmlPos.imp s.fmlNeg).or E ∈ Θ → E.dia ∈ s.pos}
  have hΘ₀S : Θ₀ ∈ S := ⟨hΘ₀, Set.Subset.rfl, hdia⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ a ∈ c, a ⊆ ub := by
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨isFilter_sUnion_of_isChain hchain hne (fun a ha ↦ (hcS ha).1), ?_, ?_⟩,
      fun a ha ↦ Set.subset_sUnion_of_mem ha⟩
    · rcases hne with ⟨a, ha⟩
      exact (hcS ha).2.1.trans (Set.subset_sUnion_of_mem ha)
    · rintro E ⟨a, ha, hEa⟩
      exact (hcS ha).2.2 E hEa
  rcases zorn_subset_nonempty S hzorn Θ₀ hΘ₀S with ⟨Θ, _, ⟨hΘF, hΘ₀Θ, hΘdia⟩, hmax⟩
  have himpNotMem : s.fmlPos.imp s.fmlNeg ∉ Θ := by
    intro himp
    have hor : (s.fmlPos.imp s.fmlNeg).or .bot ∈ Θ :=
      hΘF.mem_of_pos_imp himp (hL.f13PosLeft (s.fmlPos.imp s.fmlNeg) .bot)
    exact hsPrime.bot_notMem (hs.isFilter_pos.mem_of_pos_imp (hΘdia .bot hor) hL.f7Pos)
  have hdiaSub : diaPreimage s.neg ⊆ Θᶜ := by
    intro E hE hEΘ
    have hor : (s.fmlPos.imp s.fmlNeg).or E ∈ Θ :=
      hΘF.mem_of_pos_imp hEΘ (hL.f13PosRight (s.fmlPos.imp s.fmlNeg) E)
    exact hs.mem_neg_iff_notMem_pos.mp hE (hΘdia E hor)
  have hΘPrime : IsPrimeFilter L Θ := by
    refine ⟨⟨hΘF, fun hbot ↦ himpNotMem (hΘF.mem_of_pos_imp hbot (hL.f14Pos _))⟩, fun A B hAB ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hex : ∀ X ∉ Θ, ∃ E : Formula,
        X.imp ((s.fmlPos.imp s.fmlNeg).or E) ∈ Θ ∧ E.dia ∉ s.pos := by
      intro X hX
      by_contra hno; push Not at hno
      have haddS : addFormula Θ X ∈ S :=
        ⟨hΘF.isFilter_addFormula hL X, hΘ₀Θ.trans (hΘF.subset_addFormula hL X),
         fun E hE ↦ hno E ((hΘF.mem_addFormula_iff hL).mp hE)⟩
      have hsub : addFormula Θ X ⊆ Θ := hmax haddS (hΘF.subset_addFormula hL X)
      exact hX (hsub (hΘF.self_mem_addFormula hL X))
    rcases hex A hnot.1 with ⟨E₁, hAE₁, hE₁not⟩
    rcases hex B hnot.2 with ⟨E₂, hBE₂, hE₂not⟩
    let I := s.fmlPos.imp s.fmlNeg
    have h1 : (.pos, (I.or E₁).imp (I.or (E₁.or E₂))) ∈ L :=
      hL.or_imp_or (hL.imp_refl I) (hL.f13PosLeft E₁ E₂)
    have h2 : (.pos, (I.or E₂).imp (I.or (E₁.or E₂))) ∈ L :=
      hL.or_imp_or (hL.imp_refl I) (hL.f13PosRight E₁ E₂)
    have hA12 : A.imp (I.or (E₁.or E₂)) ∈ Θ :=
      hΘF.mp (hΘF.mem_of_pos_mem h1) (hΘF.mem_of_pos_imp hAE₁ (hL.f16Pos A _ _))
    have hB12 : B.imp (I.or (E₁.or E₂)) ∈ Θ :=
      hΘF.mp (hΘF.mem_of_pos_mem h2) (hΘF.mem_of_pos_imp hBE₂ (hL.f16Pos B _ _))
    have hI12 : I.or (E₁.or E₂) ∈ Θ :=
      hΘF.mp hAB (hΘF.mp hB12 (hΘF.mem_of_pos_imp hA12 (hL.f4Pos A B _)))
    have hdiaOr : E₁.dia.or E₂.dia ∈ s.pos :=
      hs.isFilter_pos.mem_of_pos_imp (hΘdia (E₁.or E₂) hI12) (hL.f24Pos E₁ E₂)
    rcases hsPrime.or_mem hdiaOr with hE₁ | hE₂
    · exact hE₁not hE₁
    · exact hE₂not hE₂
  refine ⟨⟨Θ, Θᶜ, .top, .bot⟩, hΘPrime.isBalanced_top_bot hL,
    ⟨hbox.trans hΘ₀Θ, hdiaSub, hΘ₀Θ hcoimp, himpNotMem⟩, hΘ₀Θ⟩

/-- Positive Existence Property for $\blacklozenge$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is
a balanced $L$-clip and $\blacklozenge D \in \Gamma^+$, then for every balanced $L$-clip $t$ with
$s \le_{\mathbf{c}} t$, there exists a balanced $L$-clip $u$ such that $t R_{\mathbf{c}} u$ and
$D \in u^+$. -/
theorem exists_bdia_pos (hL : IsIML L) (hs : s.IsBalanced L) {D : Formula}
    (hD : D.bdia ∈ s.pos) (ht : t.IsBalanced L) (hle : s.le t) :
    ∃ u : Clip, u.IsBalanced L ∧ t.rel u ∧ D ∈ u.pos := by
  have hDt : D.bdia ∈ t.pos := (hs.isExhaustive.le_iff_pos_subset ht.isExhaustive).mp hle hD
  let F₀ : Set Formula := addFormula (boxPreimage t.pos) D
  let Θ₀ : Set Formula := addFormula F₀ (t.fmlNeg.coimp t.fmlPos)
  have hboxF : IsFilter L (boxPreimage t.pos) := ht.isFilter_pos.isFilter_boxPreimage hL
  have hF₀ : IsFilter L F₀ := hboxF.isFilter_addFormula hL D
  have hΘ₀ : IsFilter L Θ₀ := hF₀.isFilter_addFormula hL (t.fmlNeg.coimp t.fmlPos)
  have hboxSub : boxPreimage t.pos ⊆ Θ₀ :=
    (hboxF.subset_addFormula hL D).trans (hF₀.subset_addFormula hL _)
  have hDΘ₀ : D ∈ Θ₀ :=
    hF₀.subset_addFormula hL _ (hboxF.self_mem_addFormula hL D)
  have hcoimpΘ₀ : t.fmlNeg.coimp t.fmlPos ∈ Θ₀ :=
    hF₀.self_mem_addFormula hL (t.fmlNeg.coimp t.fmlPos)
  have hdia : ∀ E : Formula, (t.fmlPos.imp t.fmlNeg).or E ∈ Θ₀ → E.dia ∈ t.pos := by
    intro E hE
    have h1 : (t.fmlNeg.coimp t.fmlPos).imp ((t.fmlPos.imp t.fmlNeg).or E) ∈ F₀ :=
      (hF₀.mem_addFormula_iff hL).mp hE
    have h2 :
        (D.imp ((t.fmlNeg.coimp t.fmlPos).imp ((t.fmlPos.imp t.fmlNeg).or E))).box ∈ t.pos :=
      (hboxF.mem_addFormula_iff hL).mp h1
    have h3 : ((t.fmlNeg.coimp t.fmlPos).imp ((t.fmlPos.imp t.fmlNeg).or E)).bdia ∈ t.pos :=
      ht.isFilter_pos.mp hDt (ht.isFilter_pos.mem_of_pos_imp h2 (hL.f10Pos D _))
    exact ht.dia_mem_pos h3
  rcases ht.exists_rel_of_filter hL hΘ₀ hboxSub hcoimpΘ₀ hdia with ⟨u, huB, hrel, hsub⟩
  exact ⟨u, huB, hrel, hsub hDΘ₀⟩

/-- Negative Existence Property for $\blacklozenge$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is
a balanced $L$-clip and $\blacklozenge D \in \Gamma^-$, then there exists a balanced $L$-clip $t$
such that $s \le_{\mathbf{c}} t$ and for every balanced $L$-clip $u$ with $t R_{\mathbf{c}} u$,
$D \in u^-$. -/
theorem exists_bdia_neg (hL : IsIML L) (hs : s.IsBalanced L) {D : Formula}
    (hD : D.bdia ∈ s.neg) :
    ∃ t : Clip, t.IsBalanced L ∧ s.le t ∧
      ∀ u : Clip, u.IsBalanced L → t.rel u → D ∈ u.neg := by
  have hnot : D.bdia ∉ s.pos := hs.mem_neg_iff_notMem_pos.mp hD
  rcases hs.isFilter_pos.exists_maximal_isPrimeFilter_of_notMem hL hnot with
    ⟨Δ, hprime, hsub, hDΔ, hmax⟩
  let t : Clip := ⟨Δ, Δᶜ, .top, D⟩
  have htB : t.IsBalanced L := by
    refine ⟨hprime.isExhaustive_tip_compl hL, fun C hC ↦ ?_, fun C hC ↦ ?_⟩
    · by_contra hCnot
      have hCDbdia : (C.or D).bdia ∈ Δ :=
        hprime.isFilter.mem_of_pos_imp hC (hL.f21PosTopImpSwap D C)
      have hcur : (C.dia.imp D.bdia).imp D.bdia ∈ Δ :=
        hprime.isFilter.mem_of_pos_imp hCDbdia (hL.f11Pos C D)
      have himp : C.dia.imp D.bdia ∈ Δ :=
        hprime.isFilter.imp_mem_of_maximal hL hmax hCnot
      exact hDΔ (hprime.isFilter.mp himp hcur)
    · intro hCbox
      have hIdeal : IsIdeal L Δᶜ := (hprime.isPrimeIdeal_compl hL).isIdeal
      have hbboxNot : (D.coimp C).bbox ∉ Δ :=
        hIdeal.mem_of_neg_coimp hC (hL.f22Neg D C)
      have himp : (D.coimp C).bbox.imp D.bdia ∈ Δ :=
        hprime.isFilter.imp_mem_of_maximal hL hmax hbboxNot
      have hcur : ((D.coimp C).bbox.imp D.bdia).imp D.bdia ∈ Δ :=
        hprime.isFilter.mem_of_pos_imp hCbox (hL.f12Pos C D)
      exact hDΔ (hprime.isFilter.mp himp hcur)
  refine ⟨t, htB, (hs.isExhaustive.le_iff_pos_subset htB.isExhaustive).mpr hsub,
    fun u hu hrel ↦ ?_⟩
  rw [hu.mem_neg_iff_notMem_pos]
  intro hDu
  have htopD : Formula.top.imp D ∈ u.pos := hu.isFilter_pos.imp_mem_of_mem hL .top hDu
  exact hu.isCoherent.notMem_neg_of_mem_pos htopD hrel.2.2.2

/-- Positive Existence Property for $\blacksquare$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is a
balanced $L$-clip and $\blacksquare D \in \Gamma^+$, then there exists a balanced $L$-clip $t$ such
that $t \le_{\mathbf{c}} s$ and for every balanced $L$-clip $u$ with $t R_{\mathbf{c}} u$,
$D \in u^+$. -/
theorem exists_bbox_pos (hL : IsIML L) (hs : s.IsBalanced L) {D : Formula}
    (hD : D.bbox ∈ s.pos) :
    ∃ t : Clip, t.IsBalanced L ∧ t.le s ∧
      ∀ u : Clip, u.IsBalanced L → t.rel u → D ∈ u.pos := by
  have htr : s.tr.IsBalanced (trSet L) := isBalanced_tr_iff.mpr hs
  have hDtr : D.tr.bdia ∈ s.tr.neg := by simpa using hD
  rcases htr.exists_bdia_neg hL.trSet hDtr with ⟨t', ht', hle, hforall⟩
  refine ⟨t'.tr, isBalanced_tr_iff.mp (by simpa using ht'), ?_, fun u hu hrel ↦ ?_⟩
  · simpa using (le_tr_iff (s := s) (t := t'.tr)).mp (by simpa using hle)
  · have hutr : u.tr.IsBalanced (trSet L) := isBalanced_tr_iff.mpr hu
    have hrel' : t'.rel u.tr := by simpa using (rel_tr_iff (s := t'.tr) (t := u)).mpr hrel
    have hmem := hforall u.tr hutr hrel'
    simpa using hmem

/-- Negative Existence Property for $\blacksquare$: if $s = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is a
balanced $L$-clip and $\blacksquare D \in \Gamma^-$, then for every balanced $L$-clip $t$ with
$t \le_{\mathbf{c}} s$, there exists a balanced $L$-clip $u$ such that $t R_{\mathbf{c}} u$ and
$D \in u^-$. -/
theorem exists_bbox_neg (hL : IsIML L) (hs : s.IsBalanced L) {D : Formula}
    (hD : D.bbox ∈ s.neg) (ht : t.IsBalanced L) (hle : t.le s) :
    ∃ u : Clip, u.IsBalanced L ∧ t.rel u ∧ D ∈ u.neg := by
  have htr : s.tr.IsBalanced (trSet L) := isBalanced_tr_iff.mpr hs
  have httr : t.tr.IsBalanced (trSet L) := isBalanced_tr_iff.mpr ht
  have hDtr : D.tr.bdia ∈ s.tr.pos := by simpa using hD
  have hle' : s.tr.le t.tr := le_tr_iff.mpr hle
  rcases htr.exists_bdia_pos hL.trSet hDtr httr hle' with ⟨u', hu', hrel, hDu'⟩
  refine ⟨u'.tr, isBalanced_tr_iff.mp (by simpa using hu'), ?_, ?_⟩
  · exact (rel_tr_iff (s := t) (t := u'.tr)).mp (by simpa using hrel)
  · simpa using hDu'

end IsBalanced

end Clip

/-! ### Section 10: Canonical Frame, Canonical Model, Truth Lemma, and Completeness -/

/-- The carrier type $W_{\mathbf{c}}$ of worlds of the canonical frame of an IML $L$, consisting of
all balanced $L$-clips. -/
abbrev CanonicalWorld (L : Set SignedFormula) : Type := {s : Clip // s.IsBalanced L}

/-- For any consistent IML $L$, the canonical world carrier $W_{\mathbf{c}}$ is nonempty. -/
theorem canonicalWorld_nonempty {L : Set SignedFormula} (hL : IsIML L) (hCons : IsConsistent L) :
    Nonempty (CanonicalWorld L) := by
  rcases exists_isBalanced_clip_of_isConsistent hL hCons with ⟨s, hs⟩
  exact ⟨⟨s, hs⟩⟩

/-- Canonical preorder $\le_{\mathbf{c}}$ on `CanonicalWorld L`. -/
def canonicalLe {L : Set SignedFormula} (s t : CanonicalWorld L) : Prop := s.1.le t.1

/-- Canonical accessibility relation $R_{\mathbf{c}}$ on `CanonicalWorld L`. -/
def canonicalRel {L : Set SignedFormula} (s t : CanonicalWorld L) : Prop := s.1.rel t.1

/-- The canonical frame $(W_{\mathbf{c}}, \le_{\mathbf{c}}, R_{\mathbf{c}})$ of a consistent IML
$L$. -/
@[reducible] def canonicalFrame {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) : Frame where
  World := CanonicalWorld L
  nonempty := canonicalWorld_nonempty hL hCons
  le := canonicalLe
  rel := canonicalRel
  le_refl s := s.1.le_refl
  le_trans h1 h2 := Clip.le_trans h1 h2

/-- The canonical valuation $V_{\mathbf{c}}$ on `canonicalFrame hL hCons`, defined by
$V_{\mathbf{c}}(p) := \{s \in W_{\mathbf{c}} : p \in s^+\}$. -/
@[reducible] def canonicalValuation {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) :
    Valuation (canonicalFrame hL hCons) where
  val p := {s : CanonicalWorld L | Formula.var p ∈ s.1.pos}
  isLeClosed _ _ _ hs hle := hle.1 hs

/-- The canonical model $(W_{\mathbf{c}}, \le_{\mathbf{c}}, R_{\mathbf{c}}, V_{\mathbf{c}})$ of a
consistent IML $L$. -/
@[reducible] def canonicalModel {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) : Model where
  toFrame := canonicalFrame hL hCons
  valuation := canonicalValuation hL hCons

/-- Truth Lemma (two-clause form): for every formula $E$ and every balanced clip
$s = ((\Gamma^+, \Gamma^-), A^+, A^-) \in W_{\mathbf{c}}$:
1) if $E \in \Gamma^+$ then $s \models E$ in the canonical model;
2) if $E \in \Gamma^-$ then $s \not\models E$ in the canonical model. -/
theorem canonicalModel_truth_pos_and_neg {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) (E : Formula) (s : CanonicalWorld L) :
    (E ∈ s.1.pos → Satisfies (canonicalModel hL hCons) s E) ∧
    (E ∈ s.1.neg → ¬ Satisfies (canonicalModel hL hCons) s E) := by
  induction E generalizing s with
  | var p =>
    exact ⟨fun h ↦ h, fun hneg hpos ↦ s.2.isCoherent.notMem_neg_of_mem_pos hpos hneg⟩
  | top =>
    exact ⟨fun _ ↦ trivial,
      fun hneg _ ↦ (s.2.isPrimeIdeal_neg hL).top_notMem hneg⟩
  | bot =>
    exact ⟨fun hpos ↦ False.elim ((s.2.isPrimeFilter_pos hL).bot_notMem hpos),
      fun _ h ↦ h⟩
  | or A B ihA ihB =>
    refine ⟨fun hpos ↦ ?_, fun hneg hsat ↦ ?_⟩
    · rcases (s.2.isPrimeFilter_pos hL).or_mem hpos with hA | hB
      · exact Or.inl ((ihA s).1 hA)
      · exact Or.inr ((ihB s).1 hB)
    · rcases (s.2.isIdeal_neg.or_mem_iff hL).mp hneg with ⟨hA, hB⟩
      rcases hsat with hsatA | hsatB
      · exact (ihA s).2 hA hsatA
      · exact (ihB s).2 hB hsatB
  | and A B ihA ihB =>
    refine ⟨fun hpos ↦ ?_, fun hneg hsat ↦ ?_⟩
    · rcases (s.2.isFilter_pos.and_mem_iff hL).mp hpos with ⟨hA, hB⟩
      exact ⟨(ihA s).1 hA, (ihB s).1 hB⟩
    · rcases (s.2.isPrimeIdeal_neg hL).and_mem hneg with hA | hB
      · exact (ihA s).2 hA hsat.1
      · exact (ihB s).2 hB hsat.2
  | imp A B ihA ihB =>
    refine ⟨fun hpos ↦ ?_, fun hneg hsat ↦ ?_⟩
    · rw [satisfies_imp_iff]
      intro t hst hsatA
      have hAt : A ∈ t.1.pos := by
        by_contra hAnot
        exact (ihA t).2 (t.2.mem_neg_iff_notMem_pos.mpr hAnot) hsatA
      exact (ihB t).1 (t.2.isFilter_pos.mp hAt (hst.1 hpos))
    · rw [satisfies_imp_iff] at hsat
      rcases s.2.exists_imp hL hneg with ⟨t, htB, hle, hAt, hBt⟩
      exact (ihB ⟨t, htB⟩).2 hBt (hsat ⟨t, htB⟩ hle ((ihA ⟨t, htB⟩).1 hAt))
  | coimp A B ihA ihB =>
    refine ⟨fun hpos ↦ ?_, fun hneg ⟨t, hts, hnA, hB⟩ ↦ ?_⟩
    · rcases s.2.exists_coimp hL hpos with ⟨t, htB, hle, hAt, hBt⟩
      exact ⟨⟨t, htB⟩, hle, (ihA ⟨t, htB⟩).2 hAt, (ihB ⟨t, htB⟩).1 hBt⟩
    · have hAt : A ∈ t.1.neg := by
        rw [t.2.mem_neg_iff_notMem_pos]
        exact fun hAin ↦ hnA ((ihA t).1 hAin)
      have hBt : B ∈ t.1.neg := t.2.isIdeal_neg.mp hAt (hts.2 hneg)
      exact (ihB t).2 hBt hB
  | dia A ihA =>
    refine ⟨fun hpos ↦ ?_, fun hneg ⟨t, hts, u, htu, hAu⟩ ↦ ?_⟩
    · rcases s.2.exists_dia hL hpos with ⟨t, u, htB, huB, hle, hrel, hAu⟩
      exact ⟨⟨t, htB⟩, hle, ⟨u, huB⟩, hrel, (ihA ⟨u, huB⟩).1 hAu⟩
    · have hAt : A.dia ∈ t.1.neg := hts.2 hneg
      have hAu' : A ∈ u.1.neg := htu.2.1 hAt
      exact (ihA u).2 hAu' hAu
  | box A ihA =>
    refine ⟨fun hpos t hst u htu ↦ (ihA u).1 (htu.1 (hst.1 hpos)), fun hneg hsat ↦ ?_⟩
    rcases s.2.exists_box hL hneg with ⟨t, u, htB, huB, hle, hrel, hAu⟩
    exact (ihA ⟨u, huB⟩).2 hAu (hsat ⟨t, htB⟩ hle ⟨u, huB⟩ hrel)
  | bdia A ihA =>
    refine ⟨fun hpos t hst ↦ ?_, fun hneg hsat ↦ ?_⟩
    · rcases s.2.exists_bdia_pos hL hpos t.2 hst with ⟨u, huB, hrel, hAu⟩
      exact ⟨⟨u, huB⟩, hrel, (ihA ⟨u, huB⟩).1 hAu⟩
    · rcases s.2.exists_bdia_neg hL hneg with ⟨t, htB, hle, hforall⟩
      rcases hsat ⟨t, htB⟩ hle with ⟨u, htu, hAu⟩
      exact (ihA u).2 (hforall u.1 u.2 htu) hAu
  | bbox A ihA =>
    refine ⟨fun hpos ↦ ?_, fun hneg ⟨t, hts, hforall⟩ ↦ ?_⟩
    · rcases s.2.exists_bbox_pos hL hpos with ⟨t, htB, hle, hforall⟩
      exact ⟨⟨t, htB⟩, hle, fun u htu ↦ (ihA u).1 (hforall u.1 u.2 htu)⟩
    · rcases s.2.exists_bbox_neg hL hneg t.2 hts with ⟨u, huB, hrel, hAu⟩
      exact (ihA ⟨u, huB⟩).2 hAu (hforall ⟨u, huB⟩ hrel)

/-- Truth Lemma (equivalence form for $s^+$): in the canonical model of a consistent IML $L$,
$s \models E \iff E \in s^+$. -/
@[simp] theorem satisfies_canonicalModel_iff {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) (s : CanonicalWorld L) (E : Formula) :
    Satisfies (canonicalModel hL hCons) s E ↔ E ∈ s.1.pos := by
  have ⟨h1, h2⟩ := canonicalModel_truth_pos_and_neg hL hCons E s
  refine ⟨fun hsat ↦ ?_, h1⟩
  by_contra hnot
  exact h2 (s.2.mem_neg_iff_notMem_pos.mpr hnot) hsat

/-- Truth Lemma (equivalence form for $s^-$): in the canonical model of a consistent IML $L$,
$s \not\models E \iff E \in s^-$. -/
theorem not_satisfies_canonicalModel_iff {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) (s : CanonicalWorld L) (E : Formula) :
    ¬ Satisfies (canonicalModel hL hCons) s E ↔ E ∈ s.1.neg := by
  rw [satisfies_canonicalModel_iff, s.2.mem_neg_iff_notMem_pos]

/-- If a signed formula $\varphi$ does not belong to an IML $L$, then there exists a world $s$ in
the canonical model of $L$ that refutes $\varphi$. -/
theorem exists_world_not_satisfiesSigned_of_notMem {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) {φ : SignedFormula} (hφ : φ ∉ L) :
    ∃ s : CanonicalWorld L, ¬ SatisfiesSigned (canonicalModel hL hCons) s φ := by
  rcases φ with ⟨α, A⟩
  cases α with
  | pos =>
    rcases exists_isBalanced_clip_of_notMem_posPart hL hφ with ⟨c, hcB, hAneg⟩
    refine ⟨⟨c, hcB⟩, ?_⟩
    change ¬ Satisfies (canonicalModel hL hCons) ⟨c, hcB⟩ A
    rwa [not_satisfies_canonicalModel_iff]
  | neg =>
    rcases exists_isBalanced_clip_of_notMem_negPart hL hφ with ⟨c, hcB, hApos⟩
    refine ⟨⟨c, hcB⟩, ?_⟩
    change ¬ ¬ Satisfies (canonicalModel hL hCons) ⟨c, hcB⟩ A
    rw [Classical.not_not, satisfies_canonicalModel_iff]
    exact hApos

/-- General Canonical Completeness Criterion: if an IML $L$ is sound with respect to a frame class
$\mathcal{C}$ and its canonical frame belongs to $\mathcal{C}$ whenever $L$ is consistent, then
$L = \mathtt{Log}(\mathcal{C})$. -/
theorem eq_logicOfClass_of_canonicalFrame_mem {L : Set SignedFormula} {C : Set Frame}
    (hL : IsIML L) (hsound : L ⊆ logicOfClass C)
    (hcanon : ∀ hCons : IsConsistent L, canonicalFrame hL hCons ∈ C) :
    L = logicOfClass C := by
  refine Set.Subset.antisymm hsound (fun φ hφ ↦ ?_)
  by_contra hnot
  have hCons : IsConsistent L :=
    hL.isConsistent_iff_ne_univ.mpr fun huniv ↦ hnot (huniv ▸ Set.mem_univ _)
  rcases exists_world_not_satisfiesSigned_of_notMem hL hCons hnot with ⟨s, hnsat⟩
  exact hnsat (hφ (canonicalFrame hL hCons) (hcanon hCons) (canonicalValuation hL hCons) s)

/-! ### Canonical Frame Properties -/

/-- If $(+, \blacksquare p \rightharpoonup p) \in L$ and
$(-, \blacklozenge p \leftharpoondown p) \in L$, then the canonical frame of $L$ is reflexive. -/
theorem canonicalFrame_mem_C_ref {L : Set SignedFormula} (hL : IsIML L) (hCons : IsConsistent L)
    (hpos : (.pos, (Formula.var 0).bbox.imp (.var 0)) ∈ L)
    (hneg : (.neg, (Formula.var 0).bdia.coimp (.var 0)) ∈ L) :
    canonicalFrame hL hCons ∈ C_ref := by
  intro ⟨s, hs⟩
  have hposSchema : ∀ A : Formula, (.pos, A.bbox.imp A) ∈ L := fun A ↦ by
    simpa using hL.isSubstClosed _ hpos (fun _ ↦ A)
  have hnegSchema : ∀ A : Formula, (.neg, A.bdia.coimp A) ∈ L := fun A ↦ by
    simpa using hL.isSubstClosed _ hneg (fun _ ↦ A)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    have hbbox : A.bbox ∈ s.pos := hs.isFilter_pos.mem_of_pos_imp hA (hL.f9Pos A)
    exact hs.isFilter_pos.mem_of_pos_imp hbbox (hposSchema A)
  · intro A hA
    have hbdia : A.bdia ∈ s.neg := hs.isIdeal_neg.mem_of_neg_coimp hA (hL.f9Neg A)
    exact hs.isIdeal_neg.mem_of_neg_coimp hbdia (hnegSchema A)
  · by_contra hnot
    have h1 : s.fmlNeg.coimp s.fmlPos ∈ s.neg := hs.mem_neg_iff_notMem_pos.mpr hnot
    have h2 : (s.fmlNeg.coimp s.fmlPos).and .top ∈ s.neg :=
      hs.isIdeal_neg.mem_of_neg_coimp h1 (hL.f13NegLeft (s.fmlNeg.coimp s.fmlPos) .top)
    let X : Formula := (s.fmlPos.imp s.fmlNeg).coimp ((s.fmlNeg.coimp s.fmlPos).and .top)
    have h3 : X ∈ s.neg :=
      hs.isIdeal_neg.mem_of_neg_coimp h2 (hL.f2Neg _ (s.fmlPos.imp s.fmlNeg))
    have h4 : X.bbox ∈ s.neg :=
      hs.isIdeal_neg.mem_of_neg_coimp h3 (hL.r2Neg _ _ (hposSchema X))
    have h5 : Formula.top.box ∈ s.neg := hs.box_mem_neg h4
    have h6 : Formula.top ∈ s.neg := hs.isIdeal_neg.mem_of_neg_coimp h5 hL.f7Neg
    exact (hs.isPrimeIdeal_neg hL).top_notMem h6
  · by_contra hnot
    have h1 : s.fmlPos.imp s.fmlNeg ∈ s.pos := hs.mem_pos_iff_notMem_neg.mpr hnot
    have h2 : (s.fmlPos.imp s.fmlNeg).or .bot ∈ s.pos :=
      hs.isFilter_pos.mem_of_pos_imp h1 (hL.f13PosLeft (s.fmlPos.imp s.fmlNeg) .bot)
    let Y : Formula := (s.fmlNeg.coimp s.fmlPos).imp ((s.fmlPos.imp s.fmlNeg).or .bot)
    have h3 : Y ∈ s.pos :=
      hs.isFilter_pos.mem_of_pos_imp h2 (hL.f2Pos _ (s.fmlNeg.coimp s.fmlPos))
    have h4 : Y.bdia ∈ s.pos :=
      hs.isFilter_pos.mem_of_pos_imp h3 (hL.r2Pos _ _ (hnegSchema Y))
    have h5 : Formula.bot.dia ∈ s.pos := hs.dia_mem_pos h4
    have h6 : Formula.bot ∈ s.pos := hs.isFilter_pos.mem_of_pos_imp h5 hL.f7Pos
    exact (hs.isPrimeFilter_pos hL).bot_notMem h6

/-- If $(+, \blacklozenge \top) \in L$, then the canonical frame of $L$ is serial. -/
theorem canonicalFrame_mem_C_ser_of_bdia_top {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) (h : (.pos, Formula.top.bdia) ∈ L) :
    canonicalFrame hL hCons ∈ C_ser := by
  intro ⟨s, hs⟩
  rcases hs.exists_bdia_pos hL (hs.isFilter_pos.mem_of_pos_mem h) hs s.le_refl with
    ⟨u, huB, hrel, _⟩
  exact ⟨⟨u, huB⟩, hrel⟩

/-- If $(-, \blacksquare \bot) \in L$, then the canonical frame of $L$ is serial. -/
theorem canonicalFrame_mem_C_ser_of_bbox_bot {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L) (h : (.neg, Formula.bot.bbox) ∈ L) :
    canonicalFrame hL hCons ∈ C_ser := by
  intro ⟨s, hs⟩
  rcases hs.exists_bbox_neg hL (hs.isIdeal_neg.mem_of_neg_mem h) hs s.le_refl with
    ⟨u, huB, hrel, _⟩
  exact ⟨⟨u, huB⟩, hrel⟩

/-- In any IML $L$, $(+, \square(p \rightharpoonup q) \rightharpoonup (\lozenge p \rightharpoonup
\blacklozenge q)) \in L$ iff $(+, \lozenge p \rightharpoonup \blacklozenge p) \in L$. -/
theorem IsIML.pos_box_imp_dia_imp_bdia_iff_pos_dia_imp_bdia {L : Set SignedFormula}
    (hL : IsIML L) :
    (.pos, ((Formula.var 0).imp (.var 1)).box.imp
      ((Formula.var 0).dia.imp (Formula.var 1).bdia)) ∈ L ↔
    (.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia) ∈ L := by
  constructor
  · intro h
    have hinst : (.pos, ((Formula.var 0).imp (.var 0)).box.imp
        ((Formula.var 0).dia.imp (Formula.var 0).bdia)) ∈ L := by
      simpa using hL.isSubstClosed _ h (fun _ ↦ .var 0)
    exact hL.r1Pos _ _ (hL.r4Pos _ (hL.f15Pos (.var 0))) hinst
  · intro h
    have hA : (.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia) ∈ L := h
    have hcomp := hL.imp_comp_right (Formula.var 1).bdia hA
    exact hL.imp_trans (hL.f10Pos (.var 0) (.var 1)) hcomp

/-- In any IML $L$, $(-, \lozenge(p \leftharpoondown q) \leftharpoondown (\square p \leftharpoondown
\blacksquare q)) \in L$ iff $(-, \square p \leftharpoondown \blacksquare p) \in L$. -/
theorem IsIML.neg_dia_coimp_box_coimp_bbox_iff_neg_box_coimp_bbox {L : Set SignedFormula}
    (hL : IsIML L) :
    (.neg, ((Formula.var 0).coimp (.var 1)).dia.coimp
      ((Formula.var 0).box.coimp (Formula.var 1).bbox)) ∈ L ↔
    (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox) ∈ L := by
  have h := hL.trSet.pos_box_imp_dia_imp_bdia_iff_pos_dia_imp_bdia
  rwa [mem_trSet_iff, mem_trSet_iff] at h

/-- If $(+, \lozenge p \rightharpoonup \blacklozenge p) \in L$, then the canonical frame of $L$ is
forward confluent. -/
theorem canonicalFrame_mem_C_f_of_dia_imp_bdia {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L)
    (h : (.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia) ∈ L) :
    canonicalFrame hL hCons ∈ C_f := by
  intro ⟨s, hs⟩ ⟨u, hu⟩ ⟨⟨t, ht⟩, hts, htu⟩
  have hschema : ∀ A : Formula, (.pos, A.dia.imp A.bdia) ∈ L := fun A ↦ by
    simpa using hL.isSubstClosed _ h (fun _ ↦ A)
  let F₀ : Set Formula := addSet (boxPreimage s.pos) u.pos
  let Θ₀ : Set Formula := addFormula F₀ (s.fmlNeg.coimp s.fmlPos)
  have hboxF : IsFilter L (boxPreimage s.pos) := hs.isFilter_pos.isFilter_boxPreimage hL
  have hF₀ : IsFilter L F₀ := hboxF.isFilter_addSet hL u.pos
  have hΘ₀ : IsFilter L Θ₀ := hF₀.isFilter_addFormula hL (s.fmlNeg.coimp s.fmlPos)
  have hboxSub : boxPreimage s.pos ⊆ Θ₀ :=
    (hboxF.subset_addSet_left hL u.pos).trans (hF₀.subset_addFormula hL _)
  have huSub : u.pos ⊆ Θ₀ :=
    (hboxF.subset_addSet_right hL u.pos).trans (hF₀.subset_addFormula hL _)
  have hcoimpΘ₀ : s.fmlNeg.coimp s.fmlPos ∈ Θ₀ :=
    hF₀.self_mem_addFormula hL (s.fmlNeg.coimp s.fmlPos)
  have hdia : ∀ E : Formula, (s.fmlPos.imp s.fmlNeg).or E ∈ Θ₀ → E.dia ∈ s.pos := by
    intro E hE
    have h1 : (s.fmlNeg.coimp s.fmlPos).imp ((s.fmlPos.imp s.fmlNeg).or E) ∈ F₀ :=
      (hF₀.mem_addFormula_iff hL).mp hE
    rcases h1 with ⟨l, hl, hboxImp⟩
    let K := Formula.conjList l
    have hKu : K ∈ u.pos := (hu.isFilter_pos.conjList_mem_iff hL).mpr hl
    have hKdia : K.dia ∈ s.pos := by
      have hKnotNeg : K ∉ u.neg := hu.isCoherent.notMem_neg_of_mem_pos hKu
      have hKnotDiaNeg : K.dia ∉ t.neg := fun hK ↦ hKnotNeg (htu.2.1 hK)
      exact hts.1 (ht.mem_pos_iff_notMem_neg.mpr hKnotDiaNeg)
    have hKbdia : K.bdia ∈ s.pos := hs.isFilter_pos.mem_of_pos_imp hKdia (hschema K)
    have hbdiaImp :
        ((s.fmlNeg.coimp s.fmlPos).imp ((s.fmlPos.imp s.fmlNeg).or E)).bdia ∈ s.pos :=
      hs.isFilter_pos.mp hKbdia (hs.isFilter_pos.mem_of_pos_imp hboxImp (hL.f10Pos K _))
    exact hs.dia_mem_pos hbdiaImp
  rcases hs.exists_rel_of_filter hL hΘ₀ hboxSub hcoimpΘ₀ hdia with ⟨v, hvB, hrel, hsub⟩
  exact ⟨⟨v, hvB⟩, hrel,
    (hu.isExhaustive.le_iff_pos_subset hvB.isExhaustive).mpr (huSub.trans hsub)⟩

/-- If $(+, \square(p \rightharpoonup q) \rightharpoonup (\lozenge p \rightharpoonup
\blacklozenge q)) \in L$, then the canonical frame of $L$ is forward confluent. -/
theorem canonicalFrame_mem_C_f {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L)
    (h : (.pos, ((Formula.var 0).imp (.var 1)).box.imp
      ((Formula.var 0).dia.imp (Formula.var 1).bdia)) ∈ L) :
    canonicalFrame hL hCons ∈ C_f :=
  canonicalFrame_mem_C_f_of_dia_imp_bdia hL hCons
    (hL.pos_box_imp_dia_imp_bdia_iff_pos_dia_imp_bdia.mp h)

/-- If $(-, \square p \leftharpoondown \blacksquare p) \in L$, then the canonical frame of $L$ is
downward confluent. -/
theorem canonicalFrame_mem_C_d_of_box_coimp_bbox {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L)
    (h : (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox) ∈ L) :
    canonicalFrame hL hCons ∈ C_d := by
  intro ⟨s, hs⟩ ⟨u, hu⟩ ⟨⟨t, ht⟩, hst, htu⟩
  have hConsTr : IsConsistent (trSet L) := hCons.trSet
  have htr : (.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia) ∈ trSet L := by
    simpa using h
  have hCf := canonicalFrame_mem_C_f_of_dia_imp_bdia hL.trSet hConsTr htr
  have hstr : s.tr.IsBalanced (trSet L) := Clip.isBalanced_tr_iff.mpr hs
  have httr : t.tr.IsBalanced (trSet L) := Clip.isBalanced_tr_iff.mpr ht
  have hutr : u.tr.IsBalanced (trSet L) := Clip.isBalanced_tr_iff.mpr hu
  have hts' : t.tr.le s.tr := Clip.le_tr_iff.mpr hst
  have htu' : t.tr.rel u.tr := Clip.rel_tr_iff.mpr htu
  rcases @hCf ⟨s.tr, hstr⟩ ⟨u.tr, hutr⟩ ⟨⟨t.tr, httr⟩, hts', htu'⟩ with
    ⟨⟨v', hv'⟩, hrel', hle'⟩
  have hrel'' : s.tr.rel v' := hrel'
  have hle'' : u.tr.le v' := hle'
  refine ⟨⟨v'.tr, Clip.isBalanced_tr_iff.mp (by simpa using hv')⟩, ?_, ?_⟩
  · exact (Clip.rel_tr_iff (s := s) (t := v'.tr)).mp (by simpa using hrel'')
  · exact (Clip.le_tr_iff (s := u) (t := v'.tr)).mp (by simpa using hle'')

/-- If $(-, \lozenge(p \leftharpoondown q) \leftharpoondown (\square p \leftharpoondown
\blacksquare q)) \in L$, then the canonical frame of $L$ is downward confluent. -/
theorem canonicalFrame_mem_C_d {L : Set SignedFormula}
    (hL : IsIML L) (hCons : IsConsistent L)
    (h : (.neg, ((Formula.var 0).coimp (.var 1)).dia.coimp
      ((Formula.var 0).box.coimp (Formula.var 1).bbox)) ∈ L) :
    canonicalFrame hL hCons ∈ C_d :=
  canonicalFrame_mem_C_d_of_box_coimp_bbox hL hCons
    (hL.neg_dia_coimp_box_coimp_bbox_iff_neg_box_coimp_bbox.mp h)

/-! ### Soundness and Completeness Theorems -/

/-- Soundness and completeness of $\mathbf{L}_{\min}$ with respect to the class
$\mathcal{C}_{\mathbf{all}}$ of all relational frames:
$\mathbf{L}_{\min} = \mathtt{Log}(\mathcal{C}_{\mathbf{all}})$. -/
theorem L_min_eq_logicOfClass_C_all : L_min = logicOfClass C_all :=
  eq_logicOfClass_of_canonicalFrame_mem isIML_L_min (L_min_subset_logicOfClass C_all)
    (fun _ ↦ Set.mem_univ _)

/-- Symmetry alias: $\mathtt{Log}(\mathcal{C}_{\mathbf{all}}) = \mathbf{L}_{\min}$. -/
theorem logicOfClass_C_all_eq_L_min : logicOfClass C_all = L_min :=
  L_min_eq_logicOfClass_C_all.symm

/-- Membership form of completeness for $\mathbf{L}_{\min}$:
$\varphi \in \mathbf{L}_{\min} \iff \mathcal{C}_{\mathbf{all}} \models \varphi$. -/
theorem mem_L_min_iff_classValid_C_all {φ : SignedFormula} :
    φ ∈ L_min ↔ ClassValid C_all φ :=
  Set.ext_iff.mp L_min_eq_logicOfClass_C_all φ

private theorem frameValid_C_ref_pos_bbox_imp :
    (.pos, (Formula.var 0).bbox.imp (.var 0)) ∈ logicOfClass C_ref := by
  intro F hF V
  rw [modelValid_pos_imp_iff]
  rintro s ⟨t, hts, ht⟩
  exact (ht t (hF t)).mono hts

private theorem frameValid_C_ref_neg_bdia_coimp :
    (.neg, (Formula.var 0).bdia.coimp (.var 0)) ∈ logicOfClass C_ref := by
  intro F hF V
  rw [modelValid_neg_coimp_iff_pos_imp, modelValid_pos_imp_iff]
  intro s hs t hst
  exact ⟨t, hF t, hs.mono hst⟩

/-- Soundness and completeness for the class $\mathcal{C}_{\mathbf{ref}}$ of reflexive frames:
$\mathbf{L}_{\min} \odot \{(+, \blacksquare p \rightharpoonup p),
(-, \blacklozenge p \leftharpoondown p)\} = \mathtt{Log}(\mathcal{C}_{\mathbf{ref}})$. -/
theorem extendIML_C_ref_eq_logicOfClass_C_ref :
    extendIML L_min
      {(.pos, (Formula.var 0).bbox.imp (.var 0)),
       (.neg, (Formula.var 0).bdia.coimp (.var 0))} =
    logicOfClass C_ref := by
  let G : Set SignedFormula :=
    {(.pos, (Formula.var 0).bbox.imp (.var 0)),
     (.neg, (Formula.var 0).bdia.coimp (.var 0))}
  have hL : IsIML (extendIML L_min G) := isIML_extendIML L_min G
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_ref) (L_min_subset_logicOfClass C_ref) ?_
    rintro φ (rfl | rfl)
    · exact frameValid_C_ref_pos_bbox_imp
    · exact frameValid_C_ref_neg_bdia_coimp
  · exact canonicalFrame_mem_C_ref hL hCons
      (subset_extendIML_right L_min G (Or.inl rfl))
      (subset_extendIML_right L_min G (Or.inr rfl))

/-- Positive-generator variant of completeness for $\mathcal{C}_{\mathbf{ref}}$:
$\mathbf{L}_{\min} \odot \{(+, \blacksquare p \rightharpoonup p),
(+, p \rightharpoonup \blacklozenge p)\} = \mathtt{Log}(\mathcal{C}_{\mathbf{ref}})$. -/
theorem extendIML_C_ref_pos_eq_logicOfClass_C_ref :
    extendIML L_min
      {(.pos, (Formula.var 0).bbox.imp (.var 0)),
       (.pos, (Formula.var 0).imp (Formula.var 0).bdia)} =
    logicOfClass C_ref := by
  rw [← extendIML_C_ref_eq_logicOfClass_C_ref]
  let G₁ : Set SignedFormula :=
    {(.pos, (Formula.var 0).bbox.imp (.var 0)),
     (.pos, (Formula.var 0).imp (Formula.var 0).bdia)}
  let G₂ : Set SignedFormula :=
    {(.pos, (Formula.var 0).bbox.imp (.var 0)),
     (.neg, (Formula.var 0).bdia.coimp (.var 0))}
  refine Set.Subset.antisymm
    (extendIML_minimal (isIML_extendIML L_min G₂) (subset_extendIML_left L_min G₂) ?_)
    (extendIML_minimal (isIML_extendIML L_min G₁) (subset_extendIML_left L_min G₁) ?_)
  · rintro φ (rfl | rfl)
    · exact subset_extendIML_right L_min G₂ (Or.inl rfl)
    · exact (isIML_extendIML L_min G₂).r2Pos _ _ (subset_extendIML_right L_min G₂ (Or.inr rfl))
  · rintro φ (rfl | rfl)
    · exact subset_extendIML_right L_min G₁ (Or.inl rfl)
    · exact (isIML_extendIML L_min G₁).r2Neg _ _ (subset_extendIML_right L_min G₁ (Or.inr rfl))

private theorem frameValid_C_ser_pos_bdia_top :
    (.pos, Formula.top.bdia) ∈ logicOfClass C_ser :=
  fun _ hF _ _ t _ ↦ let ⟨u, htu⟩ := hF t; ⟨u, htu, trivial⟩

private theorem frameValid_C_ser_neg_bbox_bot :
    (.neg, Formula.bot.bbox) ∈ logicOfClass C_ser :=
  fun F hF ↦ (frameValid_iff_tr F _).mpr (frameValid_C_ser_pos_bdia_top F.tr hF)

private theorem frameValid_C_f_pos_dia_imp_bdia :
    (.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia) ∈ logicOfClass C_f := by
  intro F hF V
  rw [modelValid_pos_imp_iff]
  rintro s ⟨w, hws, t, hwt, hVt⟩ z hsz
  rcases hF ⟨w, F.le_trans hws hsz, hwt⟩ with ⟨u, hzu, htu⟩
  exact ⟨u, hzu, hVt.mono htu⟩

private theorem frameValid_C_d_neg_box_coimp_bbox :
    (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox) ∈ logicOfClass C_d :=
  fun F hF ↦ (frameValid_iff_tr F _).mpr (frameValid_C_f_pos_dia_imp_bdia F.tr hF)

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{ser}}$ via $(+, \blacklozenge \top)$:
$\mathbf{L}_{\min} \odot (+, \blacklozenge \top) = \mathtt{Log}(\mathcal{C}_{\mathbf{ser}})$. -/
theorem extendIMLSingle_pos_bdia_top_eq_logicOfClass_C_ser :
    extendIMLSingle L_min (.pos, Formula.top.bdia) = logicOfClass C_ser := by
  have hL := isIML_extendIML L_min {(.pos, Formula.top.bdia)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_ser) (L_min_subset_logicOfClass C_ser) ?_
    rintro φ rfl
    exact frameValid_C_ser_pos_bdia_top
  · exact canonicalFrame_mem_C_ser_of_bdia_top hL hCons
      (subset_extendIML_right L_min _ (Set.mem_singleton _))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{ser}}$ via $(-, \blacksquare \bot)$:
$\mathbf{L}_{\min} \odot (-, \blacksquare \bot) = \mathtt{Log}(\mathcal{C}_{\mathbf{ser}})$. -/
theorem extendIMLSingle_neg_bbox_bot_eq_logicOfClass_C_ser :
    extendIMLSingle L_min (.neg, Formula.bot.bbox) = logicOfClass C_ser := by
  have hL := isIML_extendIML L_min {(.neg, Formula.bot.bbox)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_ser) (L_min_subset_logicOfClass C_ser) ?_
    rintro φ rfl
    exact frameValid_C_ser_neg_bbox_bot
  · exact canonicalFrame_mem_C_ser_of_bbox_bot hL hCons
      (subset_extendIML_right L_min _ (Set.mem_singleton _))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{ser}}$ via
$\{(+, \blacklozenge \top), (-, \blacksquare \bot)\}$:
$\mathbf{L}_{\min} \odot \{(+, \blacklozenge \top), (-, \blacksquare \bot)\} =
\mathtt{Log}(\mathcal{C}_{\mathbf{ser}})$. -/
theorem extendIML_C_ser_eq_logicOfClass_C_ser :
    extendIML L_min {(.pos, Formula.top.bdia), (.neg, Formula.bot.bbox)} =
    logicOfClass C_ser := by
  have hL := isIML_extendIML L_min {(.pos, Formula.top.bdia), (.neg, Formula.bot.bbox)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_ser) (L_min_subset_logicOfClass C_ser) ?_
    rintro φ (rfl | rfl)
    · exact frameValid_C_ser_pos_bdia_top
    · exact frameValid_C_ser_neg_bbox_bot
  · exact canonicalFrame_mem_C_ser_of_bdia_top hL hCons
      (subset_extendIML_right L_min _ (Or.inl rfl))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{f}}$ via
$(+, \square(p \rightharpoonup q) \rightharpoonup (\lozenge p \rightharpoonup \blacklozenge q))$:
$\mathbf{L}_{\min} \odot (+, \square(p \rightharpoonup q) \rightharpoonup
(\lozenge p \rightharpoonup \blacklozenge q)) = \mathtt{Log}(\mathcal{C}_{\mathbf{f}})$. -/
theorem extendIMLSingle_pos_box_imp_dia_imp_bdia_eq_logicOfClass_C_f :
    extendIMLSingle L_min
      (.pos, ((Formula.var 0).imp (.var 1)).box.imp
        ((Formula.var 0).dia.imp (Formula.var 1).bdia)) =
    logicOfClass C_f := by
  have hL := isIML_extendIML L_min
    {(.pos, ((Formula.var 0).imp (.var 1)).box.imp
      ((Formula.var 0).dia.imp (Formula.var 1).bdia))}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_f) (L_min_subset_logicOfClass C_f) ?_
    rintro φ rfl
    exact (isIML_logicOfClass C_f).pos_box_imp_dia_imp_bdia_iff_pos_dia_imp_bdia.mpr
      frameValid_C_f_pos_dia_imp_bdia
  · exact canonicalFrame_mem_C_f hL hCons
      (subset_extendIML_right L_min _ (Set.mem_singleton _))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{f}}$ via
$(+, \lozenge p \rightharpoonup \blacklozenge p)$:
$\mathbf{L}_{\min} \odot (+, \lozenge p \rightharpoonup \blacklozenge p) =
\mathtt{Log}(\mathcal{C}_{\mathbf{f}})$. -/
theorem extendIMLSingle_pos_dia_imp_bdia_eq_logicOfClass_C_f :
    extendIMLSingle L_min (.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia) =
    logicOfClass C_f := by
  have hL := isIML_extendIML L_min {(.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_f) (L_min_subset_logicOfClass C_f) ?_
    rintro φ rfl
    exact frameValid_C_f_pos_dia_imp_bdia
  · exact canonicalFrame_mem_C_f_of_dia_imp_bdia hL hCons
      (subset_extendIML_right L_min _ (Set.mem_singleton _))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{f}}$ via
$(-, \blacklozenge p \leftharpoondown \lozenge p)$:
$\mathbf{L}_{\min} \odot (-, \blacklozenge p \leftharpoondown \lozenge p) =
\mathtt{Log}(\mathcal{C}_{\mathbf{f}})$. -/
theorem extendIMLSingle_neg_bdia_coimp_dia_eq_logicOfClass_C_f :
    extendIMLSingle L_min (.neg, (Formula.var 0).bdia.coimp (Formula.var 0).dia) =
    logicOfClass C_f := by
  have hL := isIML_extendIML L_min {(.neg, (Formula.var 0).bdia.coimp (Formula.var 0).dia)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_f) (L_min_subset_logicOfClass C_f) ?_
    rintro φ rfl
    exact (isIML_logicOfClass C_f).r2Neg _ _ frameValid_C_f_pos_dia_imp_bdia
  · exact canonicalFrame_mem_C_f_of_dia_imp_bdia hL hCons
      (hL.r2Pos _ _ (subset_extendIML_right L_min _ (Set.mem_singleton _)))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{f}}$ via
$(-, (\lozenge p \rightharpoonup \blacklozenge p) \leftharpoondown \top)$:
$\mathbf{L}_{\min} \odot (-, (\lozenge p \rightharpoonup \blacklozenge p) \leftharpoondown \top) =
\mathtt{Log}(\mathcal{C}_{\mathbf{f}})$. -/
theorem extendIMLSingle_neg_dia_imp_bdia_lneg_eq_logicOfClass_C_f :
    extendIMLSingle L_min (.neg, ((Formula.var 0).dia.imp (Formula.var 0).bdia).coimp .top) =
    logicOfClass C_f := by
  let φ₀ : SignedFormula := (.neg, ((Formula.var 0).dia.imp (Formula.var 0).bdia).coimp .top)
  have hL := isIML_extendIML L_min {φ₀}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_f) (L_min_subset_logicOfClass C_f) ?_
    rintro φ rfl
    exact ((isIML_logicOfClass C_f).pos_mem_iff_neg_lneg_mem _).mp
      frameValid_C_f_pos_dia_imp_bdia
  · have hmem := subset_extendIML_right L_min {φ₀} (Set.mem_singleton φ₀)
    exact canonicalFrame_mem_C_f_of_dia_imp_bdia hL hCons
      ((hL.pos_mem_iff_neg_lneg_mem _).mpr hmem)

/-- Two-generator completeness for $\mathcal{C}_{\mathbf{f}}$:
$\mathbf{L}_{\min} \odot \{(+, \lozenge p \rightharpoonup \blacklozenge p),
(-, (\lozenge p \rightharpoonup \blacklozenge p) \leftharpoondown \top)\} =
\mathtt{Log}(\mathcal{C}_{\mathbf{f}})$. -/
theorem extendIML_C_f_eq_logicOfClass_C_f :
    extendIML L_min
      {(.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia),
       (.neg, ((Formula.var 0).dia.imp (Formula.var 0).bdia).coimp .top)} =
    logicOfClass C_f := by
  have hL := isIML_extendIML L_min
    {(.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia),
     (.neg, ((Formula.var 0).dia.imp (Formula.var 0).bdia).coimp .top)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_f) (L_min_subset_logicOfClass C_f) ?_
    rintro φ (rfl | rfl)
    · exact frameValid_C_f_pos_dia_imp_bdia
    · exact ((isIML_logicOfClass C_f).pos_mem_iff_neg_lneg_mem _).mp
        frameValid_C_f_pos_dia_imp_bdia
  · exact canonicalFrame_mem_C_f_of_dia_imp_bdia hL hCons
      (subset_extendIML_right L_min _ (Or.inl rfl))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{d}}$ via
$(-, \lozenge(p \leftharpoondown q) \leftharpoondown (\square p \leftharpoondown \blacksquare q))$:
$\mathbf{L}_{\min} \odot (-, \lozenge(p \leftharpoondown q) \leftharpoondown
(\square p \leftharpoondown \blacksquare q)) = \mathtt{Log}(\mathcal{C}_{\mathbf{d}})$. -/
theorem extendIMLSingle_neg_dia_coimp_box_coimp_bbox_eq_logicOfClass_C_d :
    extendIMLSingle L_min
      (.neg, ((Formula.var 0).coimp (.var 1)).dia.coimp
        ((Formula.var 0).box.coimp (Formula.var 1).bbox)) =
    logicOfClass C_d := by
  have hL := isIML_extendIML L_min
    {(.neg, ((Formula.var 0).coimp (.var 1)).dia.coimp
      ((Formula.var 0).box.coimp (Formula.var 1).bbox))}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_d) (L_min_subset_logicOfClass C_d) ?_
    rintro φ rfl
    exact (isIML_logicOfClass C_d).neg_dia_coimp_box_coimp_bbox_iff_neg_box_coimp_bbox.mpr
      frameValid_C_d_neg_box_coimp_bbox
  · exact canonicalFrame_mem_C_d hL hCons
      (subset_extendIML_right L_min _ (Set.mem_singleton _))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{d}}$ via
$(-, \square p \leftharpoondown \blacksquare p)$:
$\mathbf{L}_{\min} \odot (-, \square p \leftharpoondown \blacksquare p) =
\mathtt{Log}(\mathcal{C}_{\mathbf{d}})$. -/
theorem extendIMLSingle_neg_box_coimp_bbox_eq_logicOfClass_C_d :
    extendIMLSingle L_min (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox) =
    logicOfClass C_d := by
  have hL := isIML_extendIML L_min {(.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_d) (L_min_subset_logicOfClass C_d) ?_
    rintro φ rfl
    exact frameValid_C_d_neg_box_coimp_bbox
  · exact canonicalFrame_mem_C_d_of_box_coimp_bbox hL hCons
      (subset_extendIML_right L_min _ (Set.mem_singleton _))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{d}}$ via
$(+, \blacksquare p \rightharpoonup \square p)$:
$\mathbf{L}_{\min} \odot (+, \blacksquare p \rightharpoonup \square p) =
\mathtt{Log}(\mathcal{C}_{\mathbf{d}})$. -/
theorem extendIMLSingle_pos_bbox_imp_box_eq_logicOfClass_C_d :
    extendIMLSingle L_min (.pos, (Formula.var 0).bbox.imp (Formula.var 0).box) =
    logicOfClass C_d := by
  have hL := isIML_extendIML L_min {(.pos, (Formula.var 0).bbox.imp (Formula.var 0).box)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_d) (L_min_subset_logicOfClass C_d) ?_
    rintro φ rfl
    exact (isIML_logicOfClass C_d).r2Pos _ _ frameValid_C_d_neg_box_coimp_bbox
  · exact canonicalFrame_mem_C_d_of_box_coimp_bbox hL hCons
      (hL.r2Neg _ _ (subset_extendIML_right L_min _ (Set.mem_singleton _)))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{d}}$ via
$(+, {\rceil}(\square p \leftharpoondown \blacksquare p))$:
$\mathbf{L}_{\min} \odot (+, (\square p \leftharpoondown \blacksquare p) \rightharpoonup \bot) =
\mathtt{Log}(\mathcal{C}_{\mathbf{d}})$. -/
theorem extendIMLSingle_pos_box_coimp_bbox_rneg_eq_logicOfClass_C_d :
    extendIMLSingle L_min
      (.pos, ((Formula.var 0).box.coimp (Formula.var 0).bbox).imp .bot) =
    logicOfClass C_d := by
  let φ₀ : SignedFormula := (.pos, ((Formula.var 0).box.coimp (Formula.var 0).bbox).imp .bot)
  have hL := isIML_extendIML L_min {φ₀}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_d) (L_min_subset_logicOfClass C_d) ?_
    rintro φ rfl
    exact ((isIML_logicOfClass C_d).neg_mem_iff_pos_rneg_mem _).mp
      frameValid_C_d_neg_box_coimp_bbox
  · have hmem := subset_extendIML_right L_min {φ₀} (Set.mem_singleton φ₀)
    exact canonicalFrame_mem_C_d_of_box_coimp_bbox hL hCons
      ((hL.neg_mem_iff_pos_rneg_mem _).mpr hmem)

/-- Two-generator completeness for $\mathcal{C}_{\mathbf{d}}$:
$\mathbf{L}_{\min} \odot \{(+, (\square p \leftharpoondown \blacksquare p) \rightharpoonup \bot),
(-, \square p \leftharpoondown \blacksquare p)\} = \mathtt{Log}(\mathcal{C}_{\mathbf{d}})$. -/
theorem extendIML_C_d_eq_logicOfClass_C_d :
    extendIML L_min
      {(.pos, ((Formula.var 0).box.coimp (Formula.var 0).bbox).imp .bot),
       (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox)} =
    logicOfClass C_d := by
  have hL := isIML_extendIML L_min
    {(.pos, ((Formula.var 0).box.coimp (Formula.var 0).bbox).imp .bot),
     (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox)}
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_d) (L_min_subset_logicOfClass C_d) ?_
    rintro φ (rfl | rfl)
    · exact ((isIML_logicOfClass C_d).neg_mem_iff_pos_rneg_mem _).mp
        frameValid_C_d_neg_box_coimp_bbox
    · exact frameValid_C_d_neg_box_coimp_bbox
  · exact canonicalFrame_mem_C_d_of_box_coimp_bbox hL hCons
      (subset_extendIML_right L_min _ (Or.inr rfl))

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{fd}} = \mathcal{C}_{\mathbf{f}} \cap
\mathcal{C}_{\mathbf{d}}$ via the two-variable confluence schemas:
$\mathbf{L}_{\min} \odot \{(+, \square(p \rightharpoonup q) \rightharpoonup
(\lozenge p \rightharpoonup \blacklozenge q)),
(-, \lozenge(p \leftharpoondown q) \leftharpoondown (\square p \leftharpoondown \blacksquare q))\}
= \mathtt{Log}(\mathcal{C}_{\mathbf{fd}})$. -/
theorem extendIML_C_fd_box_dia_eq_logicOfClass_C_fd :
    extendIML L_min
      {(.pos, ((Formula.var 0).imp (.var 1)).box.imp
         ((Formula.var 0).dia.imp (Formula.var 1).bdia)),
       (.neg, ((Formula.var 0).coimp (.var 1)).dia.coimp
         ((Formula.var 0).box.coimp (Formula.var 1).bbox))} =
    logicOfClass C_fd := by
  let G : Set SignedFormula :=
    {(.pos, ((Formula.var 0).imp (.var 1)).box.imp
       ((Formula.var 0).dia.imp (Formula.var 1).bdia)),
     (.neg, ((Formula.var 0).coimp (.var 1)).dia.coimp
       ((Formula.var 0).box.coimp (Formula.var 1).bbox))}
  have hL := isIML_extendIML L_min G
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_fd) (L_min_subset_logicOfClass C_fd) ?_
    rintro φ (rfl | rfl) F ⟨hFf, hFd⟩
    · exact (isIML_logicOfClass C_f).pos_box_imp_dia_imp_bdia_iff_pos_dia_imp_bdia.mpr
        frameValid_C_f_pos_dia_imp_bdia F hFf
    · exact (isIML_logicOfClass C_d).neg_dia_coimp_box_coimp_bbox_iff_neg_box_coimp_bbox.mpr
        frameValid_C_d_neg_box_coimp_bbox F hFd
  · exact ⟨canonicalFrame_mem_C_f hL hCons (subset_extendIML_right L_min G (Or.inl rfl)),
      canonicalFrame_mem_C_d hL hCons (subset_extendIML_right L_min G (Or.inr rfl))⟩

/-- Soundness and completeness for $\mathcal{C}_{\mathbf{fd}}$ via the one-variable confluence
schemas:
$\mathbf{L}_{\min} \odot \{(+, \lozenge p \rightharpoonup \blacklozenge p),
(-, \square p \leftharpoondown \blacksquare p)\} = \mathtt{Log}(\mathcal{C}_{\mathbf{fd}})$. -/
theorem extendIML_C_fd_eq_logicOfClass_C_fd :
    extendIML L_min
      {(.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia),
       (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox)} =
    logicOfClass C_fd := by
  let G : Set SignedFormula :=
    {(.pos, (Formula.var 0).dia.imp (Formula.var 0).bdia),
     (.neg, (Formula.var 0).box.coimp (Formula.var 0).bbox)}
  have hL := isIML_extendIML L_min G
  refine eq_logicOfClass_of_canonicalFrame_mem hL ?_ (fun hCons ↦ ?_)
  · refine extendIML_minimal (isIML_logicOfClass C_fd) (L_min_subset_logicOfClass C_fd) ?_
    rintro φ (rfl | rfl) F ⟨hFf, hFd⟩
    · exact frameValid_C_f_pos_dia_imp_bdia F hFf
    · exact frameValid_C_d_neg_box_coimp_bbox F hFd
  · exact ⟨canonicalFrame_mem_C_f_of_dia_imp_bdia hL hCons
        (subset_extendIML_right L_min G (Or.inl rfl)),
      canonicalFrame_mem_C_d_of_box_coimp_bbox hL hCons
        (subset_extendIML_right L_min G (Or.inr rfl))⟩

end Papers.arxiv_2606_07348
