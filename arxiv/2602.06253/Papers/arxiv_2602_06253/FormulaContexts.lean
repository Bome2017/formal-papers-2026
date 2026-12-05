module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.FormulaInterpretation

/-!
# Formula Contexts, Polytree Decompositions, and Technical Context Lemmas

Formalizes Sections 7.2–7.3 of `arXiv:2602.06253v1`:
- paired conjunction/implication formula contexts (`FormulaCtx`, `conjPlug`, `impPlug`);
- technical modal/quantifier context lemmas: `ikt2_impCtx_nec` (`lem:GenBoxNec`),
  `ikt2_impCtx_kBox` (`lem:GenKBOX`), `ikt2_ctx_kDia` (`lem:GenKDIA`),
  `ikt2_ctx_fsDiaBox` (`lem:GenFSDiaBox`), `ikt2_ctx_interDiaBox` (`lem:GenInterDiaBox`),
  and `ikt2_impCtx_gen` (`lem:GenGen`);
- context representation lemmas `fm_ctx` (`lem:fm-ctx`) and `fm_ctx_two` (`lem:fm-ctx-2`);
- polytree edge-crossing (`ifm_cross_fwd`, `ifm_cross_bwd`), edge-collapse
  (`ifm_collapse_fwd`, `ifm_collapse_bwd`), and root-cons (`ifm_root_cons`) lemmas used in
  local rule soundness.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Formula Contexts (Section 7.2) -/

/-- A one-hole formula context representing both a conjunction context `F^∧{·}` and its paired
implication context `F^→{·}` (`labelled-proofs-axiomat.tex` L188–215). -/
inductive FormulaCtx where
  | hole
  | branch (C : Formula) (F : FormulaCtx)
  | fwd (F : FormulaCtx)
  | bwd (F : FormulaCtx)

/-- Plug formula `A` into the conjunction context `F^∧{A}`. -/
@[expose] public def FormulaCtx.conjPlug : FormulaCtx → Formula → Formula
  | .hole, A => A
  | .branch C F, A => C.and (F.conjPlug A)
  | .fwd F, A => (F.conjPlug A).dia
  | .bwd F, A => (F.conjPlug A).bdia

/-- Plug formula `A` into the implication context `F^→{A}`. -/
@[expose] public def FormulaCtx.impPlug : FormulaCtx → Formula → Formula
  | .hole, A => A
  | .branch C F, A => C.imp (F.impPlug A)
  | .fwd F, A => (F.impPlug A).box
  | .bwd F, A => (F.impPlug A).bbox

/-- Every side formula stored in `F` is closed. -/
@[expose] public def FormulaCtx.IsClosed : FormulaCtx → Prop
  | .hole => True
  | .branch C F => C.IsClosed ∧ F.IsClosed
  | .fwd F => F.IsClosed
  | .bwd F => F.IsClosed

/-- Propositional symbols occurring in the side formulas of `F`. -/
@[expose] public def FormulaCtx.propSyms : FormulaCtx → Finset ℕ
  | .hole => ∅
  | .branch C F => C.propSyms ∪ F.propSyms
  | .fwd F => F.propSyms
  | .bwd F => F.propSyms

@[simp] theorem FormulaCtx.conjPlug_hole (A : Formula) :
    FormulaCtx.hole.conjPlug A = A := rfl
@[simp] theorem FormulaCtx.conjPlug_branch (C : Formula) (F : FormulaCtx) (A : Formula) :
    (FormulaCtx.branch C F).conjPlug A = C.and (F.conjPlug A) := rfl
@[simp] theorem FormulaCtx.conjPlug_fwd (F : FormulaCtx) (A : Formula) :
    (FormulaCtx.fwd F).conjPlug A = (F.conjPlug A).dia := rfl
@[simp] theorem FormulaCtx.conjPlug_bwd (F : FormulaCtx) (A : Formula) :
    (FormulaCtx.bwd F).conjPlug A = (F.conjPlug A).bdia := rfl

@[simp] theorem FormulaCtx.impPlug_hole (A : Formula) :
    FormulaCtx.hole.impPlug A = A := rfl
@[simp] theorem FormulaCtx.impPlug_branch (C : Formula) (F : FormulaCtx) (A : Formula) :
    (FormulaCtx.branch C F).impPlug A = C.imp (F.impPlug A) := rfl
@[simp] theorem FormulaCtx.impPlug_fwd (F : FormulaCtx) (A : Formula) :
    (FormulaCtx.fwd F).impPlug A = (F.impPlug A).box := rfl
@[simp] theorem FormulaCtx.impPlug_bwd (F : FormulaCtx) (A : Formula) :
    (FormulaCtx.bwd F).impPlug A = (F.impPlug A).bbox := rfl

theorem FormulaCtx.closedAt_conjPlug {k : ℕ} {F : FormulaCtx} {A : Formula}
    (hF : F.IsClosed) (hA : A.ClosedAt k) : (F.conjPlug A).ClosedAt k := by
  induction F with
  | hole => exact hA
  | branch C F ih => exact Formula.closedAt_and (hF.1.mono (Nat.zero_le k)) (ih hF.2)
  | fwd F ih => exact Formula.closedAt_dia (ih hF)
  | bwd F ih => exact Formula.closedAt_bdia (ih hF)

theorem FormulaCtx.isClosed_conjPlug {F : FormulaCtx} {A : Formula}
    (hF : F.IsClosed) (hA : A.IsClosed) : (F.conjPlug A).IsClosed :=
  F.closedAt_conjPlug hF hA

theorem FormulaCtx.closedAt_impPlug {k : ℕ} {F : FormulaCtx} {A : Formula}
    (hF : F.IsClosed) (hA : A.ClosedAt k) : (F.impPlug A).ClosedAt k := by
  induction F with
  | hole => exact hA
  | branch C F ih => exact ⟨hF.1.mono (Nat.zero_le k), ih hF.2⟩
  | fwd F ih => exact ih hF
  | bwd F ih => exact ih hF

theorem FormulaCtx.isClosed_impPlug {F : FormulaCtx} {A : Formula}
    (hF : F.IsClosed) (hA : A.IsClosed) : (F.impPlug A).IsClosed :=
  F.closedAt_impPlug hF hA

theorem FormulaCtx.propSyms_impPlug (F : FormulaCtx) (A : Formula) :
    (F.impPlug A).propSyms = F.propSyms ∪ A.propSyms := by
  induction F with
  | hole => simp [FormulaCtx.propSyms]
  | branch C F ih =>
    simp [FormulaCtx.propSyms, Formula.propSyms_imp, ih, Finset.union_assoc]
  | fwd F ih => simp [FormulaCtx.propSyms, Formula.propSyms_box, ih]
  | bwd F ih => simp [FormulaCtx.propSyms, Formula.propSyms_bbox, ih]

theorem FormulaCtx.impPlug_subst0 {F : FormulaCtx} (hF : F.IsClosed) (A C : Formula) :
    (F.impPlug A).subst0 C = F.impPlug (A.subst0 C) := by
  induction F with
  | hole => rfl
  | branch D F ih =>
    simp [FormulaCtx.impPlug, Formula.subst0_closed hF.1, ih hF.2]
  | fwd F ih => simp [FormulaCtx.impPlug, ih hF]
  | bwd F ih => simp [FormulaCtx.impPlug, ih hF]

/-! ### Technical Context Lemmas (Section 7.3) -/

/-- Lemma `lem:GenBoxNec` (`labelled-proofs-axiomat.tex` L555): generalized necessitation
for implication contexts. -/
theorem ikt2_impCtx_nec {F : FormulaCtx} (hF : F.IsClosed) {A : Formula}
    (hA : IKt2Provable A) : IKt2Provable (F.impPlug A) := by
  induction F with
  | hole => exact hA
  | branch C F ih =>
    have h1 := ih hF.2
    exact .mp (.axK (ikt2_isClosed h1) hF.1) h1
  | fwd F ih => exact .necBox (ih hF)
  | bwd F ih => exact .necBBox (ih hF)

/-- Lemma `lem:GenKBOX` (`labelled-proofs-axiomat.tex` L581): K-distribution for implication
contexts. -/
theorem ikt2_impCtx_kBox {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((F.impPlug (A.imp B)).imp ((F.impPlug A).imp (F.impPlug B))) := by
  induction F with
  | hole => exact ikt2_imp_refl (Formula.isClosed_imp hA hB)
  | branch C F ih =>
    have hAB := F.isClosed_impPlug hF.2 (Formula.isClosed_imp hA hB)
    have hFA := F.isClosed_impPlug hF.2 hA
    have hFB := F.isClosed_impPlug hF.2 hB
    have h1 := ikt2_imp_right hF.1 (ih hF.2)
    exact ikt2_imp_trans h1 (.axS hF.1 hFA hFB)
  | fwd F ih =>
    have hAB := F.isClosed_impPlug hF (Formula.isClosed_imp hA hB)
    have hFA := F.isClosed_impPlug hF hA
    have hFB := F.isClosed_impPlug hF hB
    have h1 := IKt2Provable.mp (.axDBox hAB (Formula.isClosed_imp hFA hFB)) (.necBox (ih hF))
    exact ikt2_imp_trans h1 (.axDBox hFA hFB)
  | bwd F ih =>
    have hAB := F.isClosed_impPlug hF (Formula.isClosed_imp hA hB)
    have hFA := F.isClosed_impPlug hF hA
    have hFB := F.isClosed_impPlug hF hB
    have h1 := IKt2Provable.mp (.axDBBox hAB (Formula.isClosed_imp hFA hFB)) (.necBBox (ih hF))
    exact ikt2_imp_trans h1 (.axDBBox hFA hFB)

/-- Functoriality of implication contexts under provable implications. -/
theorem ikt2_impCtx_map {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (h : IKt2Provable (A.imp B)) : IKt2Provable ((F.impPlug A).imp (F.impPlug B)) :=
  have hcl := ikt2_isClosed h
  .mp (ikt2_impCtx_kBox hF hcl.1 hcl.2) (ikt2_impCtx_nec hF h)

/-- Congruence of implication contexts under provable equivalence. -/
theorem ikt2_impCtx_iff_congr {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (h : IKt2Provable (A.iff B)) : IKt2Provable ((F.impPlug A).iff (F.impPlug B)) :=
  ikt2_iff_intro (ikt2_impCtx_map hF (ikt2_iff_mp h)) (ikt2_impCtx_map hF (ikt2_iff_mpr h))

private theorem ikt2_prop_branch_kDia {C P Q : Formula}
    (hC : C.IsClosed) (hP : P.IsClosed) (hQ : Q.IsClosed) :
    IKt2Provable ((C.imp (P.imp Q)).imp ((C.and P).imp (C.and Q))) := by
  have hCA : (C.and P).IsClosed := Formula.isClosed_and hC hP
  have hCQ : (C.and Q).IsClosed := Formula.isClosed_and hC hQ
  have h1 := ikt2_and_uncurry hC hP hQ
  have h2 : IKt2Provable ((C.and P).imp (Q.imp (C.and Q))) :=
    ikt2_imp_trans (ikt2_and_elim_l hC hP) (ikt2_and_intro hC hQ)
  have h3 := IKt2Provable.mp (IKt2Provable.axS hCA hQ hCQ) h2
  exact ikt2_imp_trans h1 h3

/-- Lemma `lem:GenKDIA` (`labelled-proofs-axiomat.tex` L622): distribution of implication contexts
over paired conjunction contexts. -/
theorem ikt2_ctx_kDia {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((F.impPlug (A.imp B)).imp ((F.conjPlug A).imp (F.conjPlug B))) := by
  induction F with
  | hole => exact ikt2_imp_refl (Formula.isClosed_imp hA hB)
  | branch C F ih =>
    have hFA := F.isClosed_conjPlug hF.2 hA
    have hFB := F.isClosed_conjPlug hF.2 hB
    exact ikt2_imp_trans (ikt2_imp_right hF.1 (ih hF.2)) (ikt2_prop_branch_kDia hF.1 hFA hFB)
  | fwd F ih =>
    have hAB := F.isClosed_impPlug hF (Formula.isClosed_imp hA hB)
    have hFA := F.isClosed_conjPlug hF hA
    have hFB := F.isClosed_conjPlug hF hB
    have h1 := IKt2Provable.mp (.axDBox hAB (Formula.isClosed_imp hFA hFB)) (.necBox (ih hF))
    exact ikt2_imp_trans h1 (.axDDia hFA hFB)
  | bwd F ih =>
    have hAB := F.isClosed_impPlug hF (Formula.isClosed_imp hA hB)
    have hFA := F.isClosed_conjPlug hF hA
    have hFB := F.isClosed_conjPlug hF hB
    have h1 := IKt2Provable.mp (.axDBBox hAB (Formula.isClosed_imp hFA hFB)) (.necBBox (ih hF))
    exact ikt2_imp_trans h1 (.axDBDia hFA hFB)

/-- Functoriality of conjunction contexts under provable implications. -/
theorem ikt2_conjCtx_map {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (h : IKt2Provable (A.imp B)) : IKt2Provable ((F.conjPlug A).imp (F.conjPlug B)) :=
  have hcl := ikt2_isClosed h
  .mp (ikt2_ctx_kDia hF hcl.1 hcl.2) (ikt2_impCtx_nec hF h)

/-- Congruence of conjunction contexts under provable equivalence. -/
theorem ikt2_conjCtx_iff_congr {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (h : IKt2Provable (A.iff B)) : IKt2Provable ((F.conjPlug A).iff (F.conjPlug B)) :=
  ikt2_iff_intro (ikt2_conjCtx_map hF (ikt2_iff_mp h)) (ikt2_conjCtx_map hF (ikt2_iff_mpr h))

/-- Lemma `lem:GenFSDiaBox` (`labelled-proofs-axiomat.tex` L665): Fischer-Servi distribution
`F^∧{A → B} → F^→{A} → F^∧{B}`. -/
theorem ikt2_ctx_fsDiaBox {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((F.conjPlug (A.imp B)).imp ((F.impPlug A).imp (F.conjPlug B))) := by
  induction F with
  | hole => exact ikt2_imp_refl (Formula.isClosed_imp hA hB)
  | branch C F ih =>
    have hC := hF.1
    have h1c := F.isClosed_conjPlug hF.2 (Formula.isClosed_imp hA hB)
    have h2c := F.isClosed_impPlug hF.2 hA
    have h3c := F.isClosed_conjPlug hF.2 hB
    have hM := Formula.isClosed_and hC h1c
    have hN := Formula.isClosed_imp hC h2c
    have htoC : IKt2Provable ((Formula.and (C.and (F.conjPlug (A.imp B)))
        (C.imp (F.impPlug A))).imp C) :=
      ikt2_imp_trans (ikt2_and_elim_l hM hN) (ikt2_and_elim_l hC h1c)
    have hto1 : IKt2Provable ((Formula.and (C.and (F.conjPlug (A.imp B)))
        (C.imp (F.impPlug A))).imp (F.conjPlug (A.imp B))) :=
      ikt2_imp_trans (ikt2_and_elim_l hM hN) (ikt2_and_elim_r hC h1c)
    have htoN : IKt2Provable ((Formula.and (C.and (F.conjPlug (A.imp B)))
        (C.imp (F.impPlug A))).imp (C.imp (F.impPlug A))) :=
      ikt2_and_elim_r hM hN
    have hto2 : IKt2Provable ((Formula.and (C.and (F.conjPlug (A.imp B)))
        (C.imp (F.impPlug A))).imp (F.impPlug A)) :=
      ikt2_imp_s htoN htoC
    have hto3 : IKt2Provable ((Formula.and (C.and (F.conjPlug (A.imp B)))
        (C.imp (F.impPlug A))).imp (F.conjPlug B)) :=
      ikt2_imp_s (ikt2_imp_trans hto1 (ih hF.2)) hto2
    exact .mp (ikt2_and_curry hM hN (Formula.isClosed_and hC h3c))
      (ikt2_and_intro_imp htoC hto3)
  | fwd F ih =>
    have hFA := F.isClosed_impPlug hF hA
    have hFB := F.isClosed_conjPlug hF hB
    exact ikt2_imp_trans (ikt2_dia_map (ih hF)) (ikt2_dia_imp_repaired hFA hFB)
  | bwd F ih =>
    have hFA := F.isClosed_impPlug hF hA
    have hFB := F.isClosed_conjPlug hF hB
    exact ikt2_imp_trans (ikt2_bdia_map (ih hF)) (ikt2_bdia_imp_repaired hFA hFB)

/-- Lemma `lem:GenInterDiaBox` (`labelled-proofs-axiomat.tex` L716): interaction between paired
conjunction and implication contexts `(F^∧{A} → F^→{B}) → F^→{A → B}`. -/
theorem ikt2_ctx_interDiaBox {F : FormulaCtx} (hF : F.IsClosed) {A B : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable (((F.conjPlug A).imp (F.impPlug B)).imp (F.impPlug (A.imp B))) := by
  induction F with
  | hole => exact ikt2_imp_refl (Formula.isClosed_imp hA hB)
  | branch C F ih =>
    have hC := hF.1
    have hFA := F.isClosed_conjPlug hF.2 hA
    have hFB := F.isClosed_impPlug hF.2 hB
    have hstep : IKt2Provable (((C.and (F.conjPlug A)).imp (C.imp (F.impPlug B))).imp
        (C.imp ((F.conjPlug A).imp (F.impPlug B)))) := by
      have h1 := ikt2_and_curry hC hFA (Formula.isClosed_imp hC hFB)
      have hcontr : IKt2Provable ((C.imp ((F.conjPlug A).imp (C.imp (F.impPlug B)))).imp
          (C.imp ((F.conjPlug A).imp (F.impPlug B)))) := by
        have hP := Formula.isClosed_imp hC (Formula.isClosed_imp hFA (Formula.isClosed_imp hC hFB))
        have hPC := Formula.isClosed_and hP hC
        have htoP : IKt2Provable ((Formula.and (Formula.and (C.imp ((F.conjPlug A).imp
            (C.imp (F.impPlug B)))) C) (F.conjPlug A)).imp
            (C.imp ((F.conjPlug A).imp (C.imp (F.impPlug B))))) :=
          ikt2_imp_trans (ikt2_and_elim_l hPC hFA) (ikt2_and_elim_l hP hC)
        have htoC : IKt2Provable ((Formula.and (Formula.and (C.imp ((F.conjPlug A).imp
            (C.imp (F.impPlug B)))) C) (F.conjPlug A)).imp C) :=
          ikt2_imp_trans (ikt2_and_elim_l hPC hFA) (ikt2_and_elim_r hP hC)
        have htoA : IKt2Provable ((Formula.and (Formula.and (C.imp ((F.conjPlug A).imp
            (C.imp (F.impPlug B)))) C) (F.conjPlug A)).imp (F.conjPlug A)) :=
          ikt2_and_elim_r hPC hFA
        have htoB : IKt2Provable ((Formula.and (Formula.and (C.imp ((F.conjPlug A).imp
            (C.imp (F.impPlug B)))) C) (F.conjPlug A)).imp (F.impPlug B)) :=
          ikt2_imp_s (ikt2_imp_s (ikt2_imp_s htoP htoC) htoA) htoC
        exact .mp (ikt2_and_curry hP hC (Formula.isClosed_imp hFA hFB))
          (.mp (ikt2_and_curry hPC hFA hFB) htoB)
      exact ikt2_imp_trans h1 hcontr
    exact ikt2_imp_trans hstep (ikt2_imp_right hC (ih hF.2))
  | fwd F ih =>
    have hFA := F.isClosed_conjPlug hF hA
    have hFB := F.isClosed_impPlug hF hB
    exact ikt2_imp_trans (ikt2_dia_imp_box hFA hFB) (ikt2_box_map (ih hF))
  | bwd F ih =>
    have hFA := F.isClosed_conjPlug hF hA
    have hFB := F.isClosed_impPlug hF hB
    exact ikt2_imp_trans (ikt2_bdia_imp_bbox hFA hFB) (ikt2_bbox_map (ih hF))

/-- Lemma `lem:GenGen` (`labelled-proofs-axiomat.tex` L773): Barcan-style quantifier distribution
`∀ X F^→{A} → F^→{∀ X A}` for closed contexts `F`. -/
theorem ikt2_impCtx_gen {F : FormulaCtx} (hF : F.IsClosed) {A : Formula}
    (hA : A.ClosedAt 1) :
    IKt2Provable ((F.impPlug A).all.imp (F.impPlug A.all)) := by
  induction F with
  | hole => exact ikt2_imp_refl (Formula.isClosed_all hA)
  | branch C F ih =>
    have hC1 : C.ClosedAt 1 := hF.1.mono (Nat.zero_le 1)
    have hFA1 : (F.impPlug A).ClosedAt 1 := F.closedAt_impPlug hF.2 hA
    have h1 := IKt2Provable.axFunAll hC1 hFA1
    have h2 := IKt2Provable.axVac hF.1
    exact ikt2_imp_swap (ikt2_imp_trans h2
      (ikt2_imp_swap (ikt2_imp_trans h1
        (ikt2_imp_right (Formula.isClosed_all hC1) (ih hF.2)))))
  | fwd F ih =>
    exact ikt2_imp_trans (ikt2_forall_dist_box (F.closedAt_impPlug hF hA))
      (ikt2_box_map (ih hF))
  | bwd F ih =>
    exact ikt2_imp_trans (ikt2_forall_dist_bbox (F.closedAt_impPlug hF hA))
      (ikt2_bbox_map (ih hF))

/-! ### Auxiliary Formula-Interpretation Equivalence Lemmas -/

/-- Replacing the target formula of `ifm` by an equivalent formula yields an equivalent
interpretation on any polytree sequent. -/
theorem ifm_iff_congr {u w : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (huw : Connected R u w)
    {A B : Formula} (h : IKt2Provable (A.iff B)) :
    IKt2Provable ((ifm u R Γ w A).iff (ifm u R Γ w B)) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → Connected S u w →
      IKt2Provable ((ifm u S Γ w A).iff (ifm u S Γ w B)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS huwS => by
      by_cases heq : u = w
      · subst heq; rw [ifm_self, ifm_self]
        exact ikt2_iff_imp_congr (ikt2_iff_refl (isClosed_lfm _ _ hΓ)) h
      · rcases exists_unique_step_of_connected hS huwS heq with ⟨x, ⟨hux, hxw⟩, _⟩
        have hih := ih _ (hcard ▸ card_relComponent_lt hux) _ x rfl
          (isPolytreeRel_relComponent hS) hxw
        rcases hux with hf | hb
        · rw [ifm_fwd hS heq hf hxw, ifm_fwd hS heq hf hxw]
          exact ikt2_iff_imp_congr (ikt2_iff_refl (isClosed_lfm _ _ hΓ)) (ikt2_iff_box_congr hih)
        · rw [ifm_bwd hS heq hb hxw, ifm_bwd hS heq hb hxw]
          exact ikt2_iff_imp_congr (ikt2_iff_refl (isClosed_lfm _ _ hΓ)) (ikt2_iff_bbox_congr hih)
  exact aux R.card R u rfl hR huw

/-- Adding `v : ⊤` to the LHS cedent preserves `lfm` up to `IKt2` equivalence. -/
theorem lfm_cons_top_any {u v : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) :
    IKt2Provable ((lfm u R (⟨v, .top⟩ ::ₘ Γ)).iff (lfm u R Γ)) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S →
      IKt2Provable ((lfm u S (⟨v, .top⟩ ::ₘ Γ)).iff (lfm u S Γ)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS => by
      by_cases huv : v = u
      · subst huv; exact lfm_cons_top hS hΓ
      · by_cases hvS : v ∈ worldSymsRel S
        · rw [lfm_eq u S (⟨v, .top⟩ ::ₘ Γ), lfm_eq u S Γ, localFormulas_cons_ne huv]
          have hloc : (bigAnd (localFormulas u Γ)).IsClosed :=
            isClosed_bigAnd fun _ h => hΓ _ (mem_localFormulas.mp h)
          have hΓ' : IsClosedCedent (⟨v, .top⟩ ::ₘ Γ) :=
            (@isClosedCedent_cons ⟨v, .top⟩ Γ).mpr ⟨Formula.isClosed_top, hΓ⟩
          refine ikt2_iff_and_congr (ikt2_iff_refl hloc) (ikt2_iff_and_congr ?_ ?_)
          · exact ikt2_bigAnd_map_iff fun x hx =>
              ⟨Formula.isClosed_dia (isClosed_lfm _ _ hΓ'),
               Formula.isClosed_dia (isClosed_lfm _ _ hΓ),
               ikt2_iff_dia_congr (ih _ (hcard ▸ card_relComponent_lt
                 (Or.inl (mem_fwdNeighbors.mp hx))) _ x rfl (isPolytreeRel_relComponent hS))⟩
          · exact ikt2_bigAnd_map_iff fun x hx =>
              ⟨Formula.isClosed_bdia (isClosed_lfm _ _ hΓ'),
               Formula.isClosed_bdia (isClosed_lfm _ _ hΓ),
               ikt2_iff_bdia_congr (ih _ (hcard ▸ card_relComponent_lt
                 (Or.inr (mem_bwdNeighbors.mp hx))) _ x rfl (isPolytreeRel_relComponent hS))⟩
        · rw [lfm_cons_not_mem huv hvS]; exact ikt2_iff_refl (isClosed_lfm u S hΓ)
  exact aux R.card R u rfl hR

/-- Adding `v : ⊤` to the LHS cedent preserves `ifm` up to `IKt2` equivalence. -/
theorem ifm_cons_top_any {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (huw : Connected R u w) :
    IKt2Provable ((ifm u R (⟨v, .top⟩ ::ₘ Γ) w A).iff (ifm u R Γ w A)) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → Connected S u w →
      IKt2Provable ((ifm u S (⟨v, .top⟩ ::ₘ Γ) w A).iff (ifm u S Γ w A)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS huwS => by
      by_cases heq : u = w
      · subst heq; rw [ifm_self, ifm_self]
        exact ikt2_iff_imp_congr (lfm_cons_top_any hS hΓ) (ikt2_iff_refl hA)
      · rcases exists_unique_step_of_connected hS huwS heq with ⟨x, ⟨hux, hxw⟩, _⟩
        have hih := ih _ (hcard ▸ card_relComponent_lt hux) _ x rfl
          (isPolytreeRel_relComponent hS) hxw
        rcases hux with hf | hb
        · rw [ifm_fwd hS heq hf hxw, ifm_fwd hS heq hf hxw]
          exact ikt2_iff_imp_congr (lfm_cons_top_any (isPolytreeRel_relComponent hS) hΓ)
            (ikt2_iff_box_congr hih)
        · rw [ifm_bwd hS heq hb hxw, ifm_bwd hS heq hb hxw]
          exact ikt2_iff_imp_congr (lfm_cons_top_any (isPolytreeRel_relComponent hS) hΓ)
            (ikt2_iff_bbox_congr hih)
  exact aux R.card R u rfl hR huw

/-- Replacing two occurrences `v : A, v : B` by `v : A ∧ B` preserves `lfm` up to `IKt2`
equivalence. -/
theorem lfm_cons_and_any {u v : WorldSym} {R : RelCtx} {Γ : Cedent} {A B : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((lfm u R (⟨v, A.and B⟩ ::ₘ Γ)).iff (lfm u R (⟨v, A⟩ ::ₘ ⟨v, B⟩ ::ₘ Γ))) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S →
      IKt2Provable ((lfm u S (⟨v, A.and B⟩ ::ₘ Γ)).iff (lfm u S (⟨v, A⟩ ::ₘ ⟨v, B⟩ ::ₘ Γ))) :=
    fun n => Nat.strongRecOn n fun n ih S u hcard hS => by
      by_cases huv : v = u
      · subst huv; exact lfm_cons_and hS hΓ hA hB
      · by_cases hvS : v ∈ worldSymsRel S
        · rw [lfm_eq u S (⟨v, A.and B⟩ ::ₘ Γ), lfm_eq u S (⟨v, A⟩ ::ₘ ⟨v, B⟩ ::ₘ Γ),
            localFormulas_cons_ne huv, localFormulas_cons_ne huv, localFormulas_cons_ne huv]
          have hloc : (bigAnd (localFormulas u Γ)).IsClosed :=
            isClosed_bigAnd fun _ h => hΓ _ (mem_localFormulas.mp h)
          have hΓ1 : IsClosedCedent (⟨v, A.and B⟩ ::ₘ Γ) :=
            (@isClosedCedent_cons ⟨v, A.and B⟩ Γ).mpr ⟨Formula.isClosed_and hA hB, hΓ⟩
          have hΓ2 : IsClosedCedent (⟨v, A⟩ ::ₘ ⟨v, B⟩ ::ₘ Γ) :=
            (@isClosedCedent_cons ⟨v, A⟩ _).mpr ⟨hA, (@isClosedCedent_cons ⟨v, B⟩ Γ).mpr ⟨hB, hΓ⟩⟩
          refine ikt2_iff_and_congr (ikt2_iff_refl hloc) (ikt2_iff_and_congr ?_ ?_)
          · exact ikt2_bigAnd_map_iff fun x hx =>
              ⟨Formula.isClosed_dia (isClosed_lfm _ _ hΓ1),
               Formula.isClosed_dia (isClosed_lfm _ _ hΓ2),
               ikt2_iff_dia_congr (ih _ (hcard ▸ card_relComponent_lt
                 (Or.inl (mem_fwdNeighbors.mp hx))) _ x rfl (isPolytreeRel_relComponent hS))⟩
          · exact ikt2_bigAnd_map_iff fun x hx =>
              ⟨Formula.isClosed_bdia (isClosed_lfm _ _ hΓ1),
               Formula.isClosed_bdia (isClosed_lfm _ _ hΓ2),
               ikt2_iff_bdia_congr (ih _ (hcard ▸ card_relComponent_lt
                 (Or.inr (mem_bwdNeighbors.mp hx))) _ x rfl (isPolytreeRel_relComponent hS))⟩
        · rw [lfm_cons_not_mem huv hvS, lfm_cons_not_mem huv hvS, lfm_cons_not_mem huv hvS]
          exact ikt2_iff_refl (isClosed_lfm u S hΓ)
  exact aux R.card R u rfl hR

/-- Replacing two occurrences `v : A, v : B` by `v : A ∧ B` preserves `ifm` up to `IKt2`
equivalence. -/
theorem ifm_cons_and_any {u v w : WorldSym} {R : RelCtx} {Γ : Cedent} {A B C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hA : A.IsClosed) (hB : B.IsClosed)
    (hC : C.IsClosed) (huw : Connected R u w) :
    IKt2Provable ((ifm u R (⟨v, A.and B⟩ ::ₘ Γ) w C).iff
      (ifm u R (⟨v, A⟩ ::ₘ ⟨v, B⟩ ::ₘ Γ) w C)) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → Connected S u w →
      IKt2Provable ((ifm u S (⟨v, A.and B⟩ ::ₘ Γ) w C).iff
        (ifm u S (⟨v, A⟩ ::ₘ ⟨v, B⟩ ::ₘ Γ) w C)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS huwS => by
      by_cases heq : u = w
      · subst heq; rw [ifm_self, ifm_self]
        exact ikt2_iff_imp_congr (lfm_cons_and_any hS hΓ hA hB) (ikt2_iff_refl hC)
      · rcases exists_unique_step_of_connected hS huwS heq with ⟨x, ⟨hux, hxw⟩, _⟩
        have hih := ih _ (hcard ▸ card_relComponent_lt hux) _ x rfl
          (isPolytreeRel_relComponent hS) hxw
        rcases hux with hf | hb
        · rw [ifm_fwd hS heq hf hxw, ifm_fwd hS heq hf hxw]
          exact ikt2_iff_imp_congr (lfm_cons_and_any (isPolytreeRel_relComponent hS) hΓ hA hB)
            (ikt2_iff_box_congr hih)
        · rw [ifm_bwd hS heq hb hxw, ifm_bwd hS heq hb hxw]
          exact ikt2_iff_imp_congr (lfm_cons_and_any (isPolytreeRel_relComponent hS) hΓ hA hB)
            (ikt2_iff_bbox_congr hih)
  exact aux R.card R u rfl hR huw

/-! ### Context Representation Lemmas (`lem:fm-ctx` and `lem:fm-ctx-2`) -/

/-- Lemma `lem:fm-ctx` (`labelled-proofs-axiomat.tex` L227): for any polytree `R` with
`Connected R u v`, there is a single closed context `F` (with `F.propSyms ⊆ propSymsCedent Γ`)
uniformly representing `lfm u R (v : A, Γ)` as `F^∧{A}`, `ifm u R Γ v A` as `F^→{A}`, and
`ifm u R (v : Y, Γ) v A` as `F^→{Y → A}`. -/
theorem fm_ctx {u v : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (huv : Connected R u v) :
    ∃ F : FormulaCtx, F.IsClosed ∧ F.propSyms ⊆ propSymsCedent Γ ∧
      (∀ A, A.IsClosed → IKt2Provable ((lfm u R (⟨v, A⟩ ::ₘ Γ)).iff (F.conjPlug A))) ∧
      (∀ A, A.IsClosed → IKt2Provable ((ifm u R Γ v A).iff (F.impPlug A))) ∧
      (∀ Y A, Y.IsClosed → A.IsClosed →
        IKt2Provable ((ifm u R (⟨v, Y⟩ ::ₘ Γ) v A).iff (F.impPlug (Y.imp A)))) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → Connected S u v →
      ∃ F : FormulaCtx, F.IsClosed ∧ F.propSyms ⊆ propSymsCedent Γ ∧
        (∀ A, A.IsClosed → IKt2Provable ((lfm u S (⟨v, A⟩ ::ₘ Γ)).iff (F.conjPlug A))) ∧
        (∀ A, A.IsClosed → IKt2Provable ((ifm u S Γ v A).iff (F.impPlug A))) ∧
        (∀ Y A, Y.IsClosed → A.IsClosed →
          IKt2Provable ((ifm u S (⟨v, Y⟩ ::ₘ Γ) v A).iff (F.impPlug (Y.imp A)))) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS huvS => by
      by_cases heq : u = v
      · subst heq
        refine ⟨.branch (lfm u S Γ) .hole, ⟨isClosed_lfm u S hΓ, trivial⟩, ?_, ?_, ?_, ?_⟩
        · simpa [FormulaCtx.propSyms] using propSyms_lfm_subset u S Γ
        · intro A hA; exact lfm_cons_here hS hΓ hA
        · intro A hA; rw [ifm_self]
          exact ikt2_iff_refl (Formula.isClosed_imp (isClosed_lfm u S hΓ) hA)
        · intro Y A hY hA
          rw [ifm_self]
          have hL := isClosed_lfm u S hΓ
          exact ikt2_iff_trans
            (ikt2_iff_imp_congr (lfm_cons_here hS hΓ hY) (ikt2_iff_refl hA))
            (ikt2_iff_intro (ikt2_and_curry hL hY hA) (ikt2_and_uncurry hL hY hA))
      · rcases exists_unique_step_of_connected hS huvS heq with ⟨x, ⟨hux, hxv⟩, _⟩
        have hlt := card_relComponent_lt hux
        rcases ih _ (hcard ▸ hlt) _ x rfl (isPolytreeRel_relComponent hS) hxv with
          ⟨F₁, hF₁cl, hF₁ps, hF₁lfm, hF₁ifm, hF₁imp⟩
        have hvnot := not_mem_relComponent_other hS hux
          (relWithout_comm S u x ▸ (hxv.mono (relComponent_subset S x u)).symm)
        have hDcl : (lfm u (relComponent S u x) Γ).IsClosed := isClosed_lfm _ _ hΓ
        have hDps : (lfm u (relComponent S u x) Γ).propSyms ⊆ propSymsCedent Γ :=
          propSyms_lfm_subset _ _ _
        rcases hux with hfwd | hbwd
        · refine ⟨.branch (lfm u (relComponent S u x) Γ) (.fwd F₁), ⟨hDcl, hF₁cl⟩,
            Finset.union_subset hDps hF₁ps, ?_, ?_, ?_⟩
          · intro A hA
            have hΓA : IsClosedCedent (⟨v, A⟩ ::ₘ Γ) :=
              (@isClosedCedent_cons ⟨v, A⟩ Γ).mpr ⟨hA, hΓ⟩
            have hsp := lfm_split_fwd hS hΓA hfwd
            rw [lfm_cons_not_mem hvnot.2 hvnot.1] at hsp
            exact ikt2_iff_trans hsp (ikt2_iff_and_congr (ikt2_iff_refl hDcl)
              (ikt2_iff_dia_congr (hF₁lfm A hA)))
          · intro A hA
            rw [ifm_fwd hS heq hfwd hxv]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr (hF₁ifm A hA))
          · intro Y A hY hA
            rw [ifm_fwd hS heq hfwd hxv, lfm_cons_not_mem hvnot.2 hvnot.1]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr (hF₁imp Y A hY hA))
        · refine ⟨.branch (lfm u (relComponent S u x) Γ) (.bwd F₁), ⟨hDcl, hF₁cl⟩,
            Finset.union_subset hDps hF₁ps, ?_, ?_, ?_⟩
          · intro A hA
            have hΓA : IsClosedCedent (⟨v, A⟩ ::ₘ Γ) :=
              (@isClosedCedent_cons ⟨v, A⟩ Γ).mpr ⟨hA, hΓ⟩
            have hsp := lfm_split_bwd hS hΓA hbwd
            rw [lfm_cons_not_mem hvnot.2 hvnot.1] at hsp
            exact ikt2_iff_trans hsp (ikt2_iff_and_congr (ikt2_iff_refl hDcl)
              (ikt2_iff_bdia_congr (hF₁lfm A hA)))
          · intro A hA
            rw [ifm_bwd hS heq hbwd hxv]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr (hF₁ifm A hA))
          · intro Y A hY hA
            rw [ifm_bwd hS heq hbwd hxv, lfm_cons_not_mem hvnot.2 hvnot.1]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr (hF₁imp Y A hY hA))
  exact aux R.card R u rfl hR huv

private theorem ikt2_imp_swap_and {D P Q : Formula}
    (hD : D.IsClosed) (hP : P.IsClosed) (hQ : Q.IsClosed) :
    IKt2Provable (((D.and P).imp Q).iff (P.imp (D.imp Q))) := by
  have h1 := ikt2_iff_imp_congr (ikt2_and_comm hD hP) (ikt2_iff_refl hQ)
  exact ikt2_iff_trans h1 (ikt2_iff_intro (ikt2_and_curry hP hD hQ) (ikt2_and_uncurry hP hD hQ))

private theorem fm_ctx_two_split_branch {S : RelCtx} {Γ : Cedent} {u v w x : WorldSym}
    (hS : IsPolytreeRel S) (hΓ : IsClosedCedent Γ)
    (hux : ⟨u, x⟩ ∈ S ∨ ⟨x, u⟩ ∈ S)
    (huv_c : Connected (relComponent S u x) u v)
    (hxw : Connected (relComponent S x u) x w)
    {F₂ F₃' : FormulaCtx} (hF₃'cl : F₃'.IsClosed)
    (hF₂ifm : ∀ A, A.IsClosed →
      IKt2Provable ((ifm u (relComponent S u x) Γ v A).iff (F₂.impPlug A)))
    (hF₃'lfm : ∀ B, B.IsClosed →
      IKt2Provable ((lfm x (relComponent S x u) (⟨w, B⟩ ::ₘ Γ)).iff (F₃'.conjPlug B)))
    {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2Provable ((ifm u S (⟨w, B⟩ ::ₘ Γ) v A).iff
      (((if (⟨u, x⟩ ∈ S) then FormulaCtx.fwd F₃' else FormulaCtx.bwd F₃').conjPlug B).imp
        (F₂.impPlug A))) := by
  classical
  have hSux : IsPolytreeRel (relComponent S u x) := isPolytreeRel_relComponent hS
  have hwnot := not_mem_relComponent_other hS hux
    (relWithout_comm S u x ▸ (hxw.mono (relComponent_subset S x u)).symm)
  have hΓB : IsClosedCedent (⟨w, B⟩ ::ₘ Γ) := (@isClosedCedent_cons ⟨w, B⟩ Γ).mpr ⟨hB, hΓ⟩
  let F₃ : FormulaCtx := if ⟨u, x⟩ ∈ S then .fwd F₃' else .bwd F₃'
  have hF₃cl : (F₃.conjPlug B).IsClosed := by
    by_cases h : ⟨u, x⟩ ∈ S <;> simp only [F₃, h, ↓reduceIte]
    · exact Formula.isClosed_dia (F₃'.isClosed_conjPlug hF₃'cl hB)
    · exact Formula.isClosed_bdia (F₃'.isClosed_conjPlug hF₃'cl hB)
  have hsplit_at : ∀ (T : RelCtx), IsPolytreeRel T → T ⊆ S →
      (⟨u, x⟩ ∈ T ∨ ⟨x, u⟩ ∈ T) →
      relComponent T x u = relComponent S x u →
      w ∉ worldSymsRel (relComponent T u x) →
      IKt2Provable ((lfm u T (⟨w, B⟩ ::ₘ Γ)).iff
        ((lfm u (relComponent T u x) Γ).and (F₃.conjPlug B))) := fun T hT hTS huxT hTxu hwnT => by
    have hDTcl : (lfm u (relComponent T u x) Γ).IsClosed := isClosed_lfm _ _ hΓ
    by_cases hxf : ⟨u, x⟩ ∈ S
    · have hxfT : ⟨u, x⟩ ∈ T := huxT.elim id fun hb => absurd (hTS hb) (hS.2.1 _ hxf)
      have hsp := lfm_split_fwd hT hΓB hxfT
      rw [hTxu, lfm_cons_not_mem hwnot.2 hwnT] at hsp
      simpa [F₃, hxf] using ikt2_iff_trans hsp (ikt2_iff_and_congr (ikt2_iff_refl hDTcl)
        (ikt2_iff_dia_congr (hF₃'lfm B hB)))
    · have hxbT : ⟨x, u⟩ ∈ T := huxT.elim (fun hf => absurd (hTS hf) hxf) id
      have hsp := lfm_split_bwd hT hΓB hxbT
      rw [hTxu, lfm_cons_not_mem hwnot.2 hwnT] at hsp
      simpa [F₃, hxf] using ikt2_iff_trans hsp (ikt2_iff_and_congr (ikt2_iff_refl hDTcl)
        (ikt2_iff_bdia_congr (hF₃'lfm B hB)))
  by_cases huv_eq : u = v
  · subst huv_eq
    rw [ifm_self]
    have h1 := ikt2_iff_imp_congr (hsplit_at S hS Finset.Subset.rfl hux rfl hwnot.1)
      (ikt2_iff_refl hA)
    have h2 := ikt2_imp_swap_and (isClosed_lfm u (relComponent S u x) hΓ) hF₃cl hA
    have h3 := ikt2_iff_imp_congr (ikt2_iff_refl hF₃cl) (by simpa [ifm_self] using hF₂ifm A hA)
    exact ikt2_iff_trans h1 (ikt2_iff_trans h2 h3)
  · rcases exists_unique_step_of_connected hSux huv_c huv_eq with ⟨y, ⟨huy_c, hyv_c⟩, _⟩
    have huy : ⟨u, y⟩ ∈ S ∨ ⟨y, u⟩ ∈ S :=
      huy_c.elim (fun h => Or.inl (relComponent_subset_rel S u x h))
        (fun h => Or.inr (relComponent_subset_rel S u x h))
    have hdist : relComponent (relComponent S u x) y u = relComponent S y u :=
      relComponent_nested_distal hS hux huy_c
    have hyv : Connected (relComponent S y u) y v := hdist ▸ hyv_c
    have hwnot_y : w ∉ worldSymsRel (relComponent S y u) ∧ w ≠ y := by
      have hsub := relComponent_subset_rel (relComponent S u x) y u
      rw [hdist] at hsub
      refine ⟨fun hm => hwnot.1 (worldSymsRel_mono hsub hm), fun heq => ?_⟩
      have hy_in : y ∈ worldSymsRel (relComponent S u x) :=
        huy_c.elim (fun h => dst_mem_worldSymsRel h) (fun h => src_mem_worldSymsRel h)
      exact hwnot.1 (heq ▸ hy_in)
    have hux_in_uy : ⟨u, x⟩ ∈ relComponent S u y ∨ ⟨x, u⟩ ∈ relComponent S u y := by
      have hne_xy : x ≠ y := by
        intro heq; subst heq
        exact huy_c.elim (fun h => (mem_relWithout.mp (relComponent_subset S u x h)).2.1 rfl)
          fun h => (mem_relWithout.mp (relComponent_subset S u x h)).2.2 rfl
      have hux_ne : u ≠ x := hux.elim (hS.1 _) fun h => (hS.1 _ h).symm
      rcases hux with hf | hb
      · exact Or.inl (mem_relComponent.mpr ⟨mem_relWithout.mpr ⟨hf,
          fun h => hne_xy (congrArg RelAtom.dst h),
          fun h => hux_ne (congrArg RelAtom.dst h).symm⟩, Connected.refl _ u⟩)
      · exact Or.inr (mem_relComponent.mpr ⟨mem_relWithout.mpr ⟨hb,
          fun h => hux_ne (congrArg RelAtom.src h).symm,
          fun h => hne_xy (congrArg RelAtom.src h)⟩, Connected.rel (mem_relWithout.mpr
          ⟨hb, fun h => hux_ne (congrArg RelAtom.src h).symm,
            fun h => hne_xy (congrArg RelAtom.src h)⟩)⟩)
    have hdist_x : relComponent (relComponent S u y) x u = relComponent S x u :=
      relComponent_nested_distal hS huy hux_in_uy
    have hcomm : relComponent (relComponent S u y) u x =
        relComponent (relComponent S u x) u y := relComponent_comm_self
    have hwn_c : w ∉ worldSymsRel (relComponent (relComponent S u y) u x) := by
      rw [hcomm]; exact fun hm => hwnot.1 (worldSymsRel_mono (relComponent_subset_rel _ _ _) hm)
    have hlfm_uy := hsplit_at (relComponent S u y) (isPolytreeRel_relComponent hS)
      (relComponent_subset_rel S u y) hux_in_uy hdist_x hwn_c
    rw [hcomm] at hlfm_uy
    have hD2cl : (lfm u (relComponent (relComponent S u x) u y) Γ).IsClosed := isClosed_lfm _ _ hΓ
    rcases huy_c with hyf_c | hyb_c
    · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S u x hyf_c
      have hbox_cl : (ifm y (relComponent S y u) Γ v A).box.IsClosed :=
        Formula.isClosed_box (isClosed_ifm hΓ hA)
      rw [ifm_fwd hS huv_eq hyf hyv, ifm_cons_not_mem hwnot_y.2 hwnot_y.1]
      have h1 := ikt2_iff_imp_congr hlfm_uy (ikt2_iff_refl hbox_cl)
      have h2 := ikt2_imp_swap_and hD2cl hF₃cl hbox_cl
      have h3 := ikt2_iff_imp_congr (ikt2_iff_refl hF₃cl)
        (by have hf := hF₂ifm A hA; rw [ifm_fwd hSux huv_eq hyf_c hyv_c, hdist] at hf; exact hf)
      exact ikt2_iff_trans h1 (ikt2_iff_trans h2 h3)
    · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S u x hyb_c
      have hbbox_cl : (ifm y (relComponent S y u) Γ v A).bbox.IsClosed :=
        Formula.isClosed_bbox (isClosed_ifm hΓ hA)
      rw [ifm_bwd hS huv_eq hyb hyv, ifm_cons_not_mem hwnot_y.2 hwnot_y.1]
      have h1 := ikt2_iff_imp_congr hlfm_uy (ikt2_iff_refl hbbox_cl)
      have h2 := ikt2_imp_swap_and hD2cl hF₃cl hbbox_cl
      have h3 := ikt2_iff_imp_congr (ikt2_iff_refl hF₃cl)
        (by have hf := hF₂ifm A hA; rw [ifm_bwd hSux huv_eq hyb_c hyv_c, hdist] at hf; exact hf)
      exact ikt2_iff_trans h1 (ikt2_iff_trans h2 h3)

/-- Lemma `lem:fm-ctx-2` (`labelled-proofs-axiomat.tex` L282): given `Connected R u v` and
`Connected R u w` in a polytree `R`, there exist closed contexts `F₁, F₂, F₃` (uniform in `A, B`)
such that:
1. `ifm u R (v : A, Γ) w B ↔ F₁^→{ F₂^∧{A} → F₃^→{B} }`;
2. `ifm u R (w : B, Γ) v A ↔ F₁^→{ F₃^∧{B} → F₂^→{A} }`. -/
theorem fm_ctx_two {u v w : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ)
    (huv : Connected R u v) (huw : Connected R u w) :
    ∃ F₁ F₂ F₃ : FormulaCtx, F₁.IsClosed ∧ F₂.IsClosed ∧ F₃.IsClosed ∧
      (∀ A B, A.IsClosed → B.IsClosed →
        IKt2Provable ((ifm u R (⟨v, A⟩ ::ₘ Γ) w B).iff
          (F₁.impPlug ((F₂.conjPlug A).imp (F₃.impPlug B))))) ∧
      (∀ A B, A.IsClosed → B.IsClosed →
        IKt2Provable ((ifm u R (⟨w, B⟩ ::ₘ Γ) v A).iff
          (F₁.impPlug ((F₃.conjPlug B).imp (F₂.impPlug A))))) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → Connected S u v → Connected S u w →
      ∃ F₁ F₂ F₃ : FormulaCtx, F₁.IsClosed ∧ F₂.IsClosed ∧ F₃.IsClosed ∧
        (∀ A B, A.IsClosed → B.IsClosed →
          IKt2Provable ((ifm u S (⟨v, A⟩ ::ₘ Γ) w B).iff
            (F₁.impPlug ((F₂.conjPlug A).imp (F₃.impPlug B))))) ∧
        (∀ A B, A.IsClosed → B.IsClosed →
          IKt2Provable ((ifm u S (⟨w, B⟩ ::ₘ Γ) v A).iff
            (F₁.impPlug ((F₃.conjPlug B).imp (F₂.impPlug A))))) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS huvS huwS => by
      by_cases huw_eq : u = w
      · subst huw_eq
        rcases fm_ctx hS hΓ huvS with ⟨F₂, hF₂cl, _, hF₂lfm, hF₂ifm, _⟩
        refine ⟨.hole, F₂, .hole, trivial, hF₂cl, trivial, ?_, ?_⟩
        · intro A B hA hB
          rw [ifm_self]
          exact ikt2_iff_imp_congr (hF₂lfm A hA) (ikt2_iff_refl hB)
        · intro A B hA hB
          by_cases huv_eq : u = v
          · subst huv_eq
            rw [ifm_self]
            have hL := isClosed_lfm u S hΓ
            have h1 := ikt2_iff_imp_congr (lfm_cons_here (u := u) hS hΓ hB) (ikt2_iff_refl hA)
            have h2 := ikt2_imp_swap_and hL hB hA
            have h3 := ikt2_iff_imp_congr (ikt2_iff_refl hB)
              (by simpa [ifm_self] using hF₂ifm A hA)
            exact ikt2_iff_trans h1 (ikt2_iff_trans h2 h3)
          · rcases exists_unique_step_of_connected hS huvS huv_eq with ⟨y, ⟨huy, hyv⟩, _⟩
            have hDcl : (lfm u (relComponent S u y) Γ).IsClosed := isClosed_lfm _ _ hΓ
            have hunot := not_mem_relComponent_other hS (Or.symm huy) (Connected.refl _ u)
            rcases huy with hfwd | hbwd
            · rw [ifm_fwd hS huv_eq hfwd hyv, ifm_cons_not_mem hunot.2 hunot.1]
              have hbox : (ifm y (relComponent S y u) Γ v A).box.IsClosed :=
                Formula.isClosed_box (isClosed_ifm hΓ hA)
              have h1 := ikt2_iff_imp_congr
                (lfm_cons_here (u := u) (R := relComponent S u y)
                  (isPolytreeRel_relComponent hS) hΓ hB)
                (ikt2_iff_refl hbox)
              have h2 := ikt2_imp_swap_and hDcl hB hbox
              have h3 := ikt2_iff_imp_congr (ikt2_iff_refl hB)
                (by have hf := hF₂ifm A hA; rw [ifm_fwd hS huv_eq hfwd hyv] at hf; exact hf)
              exact ikt2_iff_trans h1 (ikt2_iff_trans h2 h3)
            · rw [ifm_bwd hS huv_eq hbwd hyv, ifm_cons_not_mem hunot.2 hunot.1]
              have hbbox : (ifm y (relComponent S y u) Γ v A).bbox.IsClosed :=
                Formula.isClosed_bbox (isClosed_ifm hΓ hA)
              have h1 := ikt2_iff_imp_congr
                (lfm_cons_here (u := u) (R := relComponent S u y)
                  (isPolytreeRel_relComponent hS) hΓ hB)
                (ikt2_iff_refl hbbox)
              have h2 := ikt2_imp_swap_and hDcl hB hbbox
              have h3 := ikt2_iff_imp_congr (ikt2_iff_refl hB)
                (by have hf := hF₂ifm A hA; rw [ifm_bwd hS huv_eq hbwd hyv] at hf; exact hf)
              exact ikt2_iff_trans h1 (ikt2_iff_trans h2 h3)
      · rcases exists_unique_step_of_connected hS huwS huw_eq with ⟨x, ⟨hux, hxw⟩, _⟩
        have hlt := card_relComponent_lt hux
        have hwnot := not_mem_relComponent_other hS hux
          (relWithout_comm S u x ▸ (hxw.mono (relComponent_subset S x u)).symm)
        have hSux : IsPolytreeRel (relComponent S u x) := isPolytreeRel_relComponent hS
        have hSxu : IsPolytreeRel (relComponent S x u) := isPolytreeRel_relComponent hS
        rcases connected_relWithout_cases hS hux huvS with huvW | ⟨_, hxvW⟩ | ⟨huxW, _⟩
        · have huv_c : Connected (relComponent S u x) u v :=
            connected_relComponent_of_connected_relWithout huvW (Connected.refl _ u)
          have hvnot := not_mem_relComponent_other hS (Or.symm hux)
            (relWithout_comm S u x ▸ huvW.symm)
          rcases fm_ctx hSux hΓ huv_c with ⟨F₂, hF₂cl, _, hF₂lfm, hF₂ifm, _⟩
          rcases fm_ctx hSxu hΓ hxw with ⟨F₃', hF₃'cl, _, hF₃'lfm, hF₃'ifm, _⟩
          rcases hux with hfwd | hbwd
          · refine ⟨.hole, F₂, .fwd F₃', trivial, hF₂cl, hF₃'cl, ?_, ?_⟩
            · intro A B hA hB
              rw [ifm_fwd hS huw_eq hfwd hxw, ifm_cons_not_mem hvnot.2 hvnot.1]
              exact ikt2_iff_imp_congr (hF₂lfm A hA) (ikt2_iff_box_congr (hF₃'ifm B hB))
            · intro A B hA hB
              simpa [hfwd] using fm_ctx_two_split_branch hS hΓ (Or.inl hfwd) huv_c hxw
                hF₃'cl hF₂ifm hF₃'lfm hA hB
          · have hnotf : ⟨u, x⟩ ∉ S := fun hf => hS.2.1 _ hbwd hf
            refine ⟨.hole, F₂, .bwd F₃', trivial, hF₂cl, hF₃'cl, ?_, ?_⟩
            · intro A B hA hB
              rw [ifm_bwd hS huw_eq hbwd hxw, ifm_cons_not_mem hvnot.2 hvnot.1]
              exact ikt2_iff_imp_congr (hF₂lfm A hA) (ikt2_iff_bbox_congr (hF₃'ifm B hB))
            · intro A B hA hB
              simpa [hnotf] using fm_ctx_two_split_branch hS hΓ (Or.inr hbwd) huv_c hxw
                hF₃'cl hF₂ifm hF₃'lfm hA hB
        · have hxv : Connected (relComponent S x u) x v :=
            connected_relComponent_of_connected_relWithout
              (relWithout_comm S u x ▸ hxvW) (Connected.refl _ x)
          have hvnot := not_mem_relComponent_other hS hux hxvW.symm
          rcases ih _ (hcard ▸ hlt) _ x rfl hSxu hxv hxw with
            ⟨F₁', F₂, F₃, hF₁'cl, hF₂cl, hF₃cl, h1, h2⟩
          have hDcl : (lfm u (relComponent S u x) Γ).IsClosed := isClosed_lfm _ _ hΓ
          rcases hux with hfwd | hbwd
          · refine ⟨.branch (lfm u (relComponent S u x) Γ) (.fwd F₁'), F₂, F₃,
              ⟨hDcl, hF₁'cl⟩, hF₂cl, hF₃cl, ?_, ?_⟩
            · intro A B hA hB
              rw [ifm_fwd hS huw_eq hfwd hxw, lfm_cons_not_mem hvnot.2 hvnot.1]
              exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr (h1 A B hA hB))
            · intro A B hA hB
              have huv_ne : u ≠ v := hvnot.2.symm
              rw [ifm_fwd hS huv_ne hfwd hxv, lfm_cons_not_mem hwnot.2 hwnot.1]
              exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr (h2 A B hA hB))
          · refine ⟨.branch (lfm u (relComponent S u x) Γ) (.bwd F₁'), F₂, F₃,
              ⟨hDcl, hF₁'cl⟩, hF₂cl, hF₃cl, ?_, ?_⟩
            · intro A B hA hB
              rw [ifm_bwd hS huw_eq hbwd hxw, lfm_cons_not_mem hvnot.2 hvnot.1]
              exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr (h1 A B hA hB))
            · intro A B hA hB
              have huv_ne : u ≠ v := hvnot.2.symm
              rw [ifm_bwd hS huv_ne hbwd hxv, lfm_cons_not_mem hwnot.2 hwnot.1]
              exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr (h2 A B hA hB))
        · exact absurd huxW (not_connected_relWithout hS hux)
  exact aux R.card R u rfl hR huv huw

/-! ### Polytree Edge-Crossing, Edge-Collapse, and Root-Cons Lemmas -/

/-- Root-cons decomposition for `ifm`: when the evaluation root equals the labelled formula's
world `w`, there exist a closed formula `D` and a closed context `F₂` (uniform in `A, C`) such
that `ifm w R (w : A, Γ) x C ↔ (D ∧ A) → F₂^→{C}` and `ifm w R Γ x C ↔ D → F₂^→{C}`. -/
theorem ifm_root_cons {w x : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hwx : Connected R w x) :
    ∃ (D : Formula) (F₂ : FormulaCtx), D.IsClosed ∧ F₂.IsClosed ∧
      (∀ A C, A.IsClosed → C.IsClosed →
        IKt2Provable ((ifm w R (⟨w, A⟩ ::ₘ Γ) x C).iff ((D.and A).imp (F₂.impPlug C)))) ∧
      (∀ C, C.IsClosed →
        IKt2Provable ((ifm w R Γ x C).iff (D.imp (F₂.impPlug C)))) := by
  by_cases hwx_eq : w = x
  · subst hwx_eq
    refine ⟨lfm w R Γ, .hole, isClosed_lfm w R hΓ, trivial, ?_, ?_⟩
    · intro A C hA hC
      rw [ifm_self]; exact ikt2_iff_imp_congr (lfm_cons_here hR hΓ hA) (ikt2_iff_refl hC)
    · intro C hC
      rw [ifm_self]; exact ikt2_iff_refl (Formula.isClosed_imp (isClosed_lfm w R hΓ) hC)
  · rcases exists_unique_step_of_connected hR hwx hwx_eq with ⟨y, ⟨hwy, hyx⟩, _⟩
    have hDcl : (lfm w (relComponent R w y) Γ).IsClosed := isClosed_lfm _ _ hΓ
    have hwnot := not_mem_relComponent_other hR (Or.symm hwy) (Connected.refl _ w)
    rcases fm_ctx (isPolytreeRel_relComponent hR) hΓ hyx with ⟨F_y, hFy_cl, _, _, hFy_ifm, _⟩
    rcases hwy with hfwd | hbwd
    · refine ⟨lfm w (relComponent R w y) Γ, .fwd F_y, hDcl, hFy_cl, ?_, ?_⟩
      · intro A C hA hC
        rw [ifm_fwd hR hwx_eq hfwd hyx, ifm_cons_not_mem hwnot.2 hwnot.1]
        exact ikt2_iff_imp_congr (lfm_cons_here (isPolytreeRel_relComponent hR) hΓ hA)
          (ikt2_iff_box_congr (hFy_ifm C hC))
      · intro C hC
        rw [ifm_fwd hR hwx_eq hfwd hyx]
        exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr (hFy_ifm C hC))
    · refine ⟨lfm w (relComponent R w y) Γ, .bwd F_y, hDcl, hFy_cl, ?_, ?_⟩
      · intro A C hA hC
        rw [ifm_bwd hR hwx_eq hbwd hyx, ifm_cons_not_mem hwnot.2 hwnot.1]
        exact ikt2_iff_imp_congr (lfm_cons_here (isPolytreeRel_relComponent hR) hΓ hA)
          (ikt2_iff_bbox_congr (hFy_ifm C hC))
      · intro C hC
        rw [ifm_bwd hR hwx_eq hbwd hyx]
        exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr (hFy_ifm C hC))

private theorem relComponent_far_eq {R : RelCtx} {v w z y : WorldSym} (hR : IsPolytreeRel R)
    (hvw : ⟨v, w⟩ ∈ R ∨ ⟨w, v⟩ ∈ R)
    (hzy_c : ⟨z, y⟩ ∈ relComponent R v w ∨ ⟨y, z⟩ ∈ relComponent R v w)
    (hyv : Connected (relComponent (relComponent R v w) y z) y v) :
    relComponent (relComponent R v w) z y = relComponent R z y ∧
    (∀ e : RelAtom, (e = ⟨v, w⟩ ∨ e = ⟨w, v⟩) → e ∈ R → e ∈ relComponent R y z) ∧
    relComponent (relComponent R y z) v w = relComponent (relComponent R v w) y z ∧
    relComponent (relComponent R y z) w v = relComponent R w v := by
  have hzy : ⟨z, y⟩ ∈ R ∨ ⟨y, z⟩ ∈ R :=
    hzy_c.elim (fun h => Or.inl (relComponent_subset_rel R v w h))
      (fun h => Or.inr (relComponent_subset_rel R v w h))
  have hyv_w : Connected (relWithout R z y) y v :=
    relWithout_comm R y z ▸ (hyv.mono (relComponent_subset _ _ _)).mono
      (relWithout_mono (relComponent_subset_rel R v w) y z)
  have hvy_vw : Connected (relWithout R v w) v y := by
    rcases hzy_c with h | h
    · exact ((Connected.rel (relComponent_subset R v w h)).symm.trans
        (mem_relComponent.mp h).2).symm
    · exact (mem_relComponent.mp h).2.symm
  have h_not_zw : ¬ Connected (relWithout R z y) z v := fun hzv =>
    not_connected_relWithout hR hzy (hzv.trans hyv_w.symm)
  have h_e_ne : ∀ e : RelAtom, (e = ⟨v, w⟩ ∨ e = ⟨w, v⟩) → e ∈ R →
      e ≠ ⟨z, y⟩ ∧ e ≠ ⟨y, z⟩ := fun e he _ => by
    constructor <;> rintro rfl
    · rcases hzy_c with h | h
      · have hw := mem_relWithout.mp (relComponent_subset R v w h)
        rcases he with h1 | h1
        · exact hw.2.1 h1
        · exact hw.2.2 h1
      · have hw := mem_relWithout.mp (relComponent_subset R v w h)
        rcases he with h1 | h1
        · exact hw.2.2 (by cases h1; rfl)
        · exact hw.2.1 (by cases h1; rfl)
    · rcases hzy_c with h | h
      · have hw := mem_relWithout.mp (relComponent_subset R v w h)
        rcases he with h1 | h1
        · exact hw.2.2 (by cases h1; rfl)
        · exact hw.2.1 (by cases h1; rfl)
      · have hw := mem_relWithout.mp (relComponent_subset R v w h)
        rcases he with h1 | h1
        · exact hw.2.1 h1
        · exact hw.2.2 h1
  have h_zside : ∀ {a : RelAtom}, a ∈ relWithout R z y → Connected (relWithout R z y) a.src z →
      a ∈ relComponent R v w := fun {a} haW haC => by
    have hane : a ≠ ⟨v, w⟩ ∧ a ≠ ⟨w, v⟩ := by
      constructor <;> rintro rfl
      · exact h_not_zw haC.symm
      · exact h_not_zw ((Connected.rel haW).symm.trans haC).symm
    have ha_vw : a ∈ relWithout R v w :=
      mem_relWithout.mpr ⟨(mem_relWithout.mp haW).1, hane.1, hane.2⟩
    have hconn_av : Connected (relWithout R v w) a.src v := by
      have h_no_vw : ∀ {p q}, Connected (relWithout R z y) p q →
          Connected (relWithout R z y) q z → Connected (relWithout R v w) p q := by
        intro p q hpq
        induction hpq with
        | rel r s hrs =>
          intro hsz
          refine Connected.rel (mem_relWithout.mpr ⟨(mem_relWithout.mp hrs).1, ?_, ?_⟩)
          · rintro h; cases h; exact h_not_zw (Connected.trans (Connected.rel hrs) hsz).symm
          · rintro h; cases h; exact h_not_zw hsz.symm
        | refl x => intro _; exact Connected.refl _ x
        | symm r s hrs ih => intro hrz; exact (ih (Connected.trans (Connected.symm hrs) hrz)).symm
        | trans r s t _ hst ih1 ih2 =>
          intro htz; exact (ih1 (Connected.trans hst htz)).trans (ih2 htz)
      have hz_vw : Connected (relWithout R v w) z v := by
        rcases hzy_c with h | h
        · exact (mem_relComponent.mp h).2
        · exact (Connected.rel (relComponent_subset R v w h)).symm.trans (mem_relComponent.mp h).2
      exact (h_no_vw haC (Connected.refl _ z)).trans hz_vw
    exact mem_relComponent.mpr ⟨ha_vw, hconn_av⟩
  have h1 : relComponent (relComponent R v w) z y = relComponent R z y := by
    ext a; constructor <;> intro ha
    · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
      rcases mem_relWithout.mp haW with ⟨haCvw, h1', h2'⟩
      exact mem_relComponent.mpr
        ⟨mem_relWithout.mpr ⟨relComponent_subset_rel R v w haCvw, h1', h2'⟩,
          haC.mono (relWithout_mono (relComponent_subset_rel R v w) z y)⟩
    · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
      have hlift : ∀ {p q}, Connected (relWithout R z y) p q → Connected (relWithout R z y) q z →
          Connected (relWithout (relComponent R v w) z y) p q := by
        intro p q hpq
        induction hpq with
        | rel r s hrs =>
          intro hsz
          have hrs_vw := h_zside hrs (Connected.trans (Connected.rel hrs) hsz)
          exact Connected.rel (mem_relWithout.mpr
            ⟨hrs_vw, (mem_relWithout.mp hrs).2.1, (mem_relWithout.mp hrs).2.2⟩)
        | refl x => intro _; exact Connected.refl _ x
        | symm r s hrs ih => intro hrz; exact (ih (Connected.trans (Connected.symm hrs) hrz)).symm
        | trans r s t _ hst ih1 ih2 =>
          intro htz; exact (ih1 (Connected.trans hst htz)).trans (ih2 htz)
      exact mem_relComponent.mpr ⟨mem_relWithout.mpr
        ⟨h_zside haW haC, (mem_relWithout.mp haW).2.1, (mem_relWithout.mp haW).2.2⟩,
        hlift haC (Connected.refl _ z)⟩
  have h2 : ∀ e : RelAtom, (e = ⟨v, w⟩ ∨ e = ⟨w, v⟩) → e ∈ R → e ∈ relComponent R y z := by
    intro e he heR
    have hne := h_e_ne e he heR
    have heW : e ∈ relWithout R y z := mem_relWithout.mpr ⟨heR, hne.2, hne.1⟩
    refine mem_relComponent.mpr ⟨heW, ?_⟩
    rcases he with rfl | rfl
    · exact (relWithout_comm R z y ▸ hyv_w).symm
    · exact (Connected.rel heW).trans (relWithout_comm R z y ▸ hyv_w).symm
  have h_middle :
      relComponent (relComponent R y z) v w = relComponent (relComponent R v w) y z := by
    ext a; constructor <;> intro ha
    · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
      rcases mem_relWithout.mp haW with ⟨haCyz, hne1, hne2⟩
      rcases mem_relComponent.mp haCyz with ⟨haWyz, _⟩
      have ha_vw : a ∈ relComponent R v w := mem_relComponent.mpr
        ⟨mem_relWithout.mpr ⟨(mem_relWithout.mp haWyz).1, hne1, hne2⟩,
         haC.mono (relWithout_mono (relComponent_subset_rel R y z) v w)⟩
      have hlift : ∀ {p q}, Connected (relWithout (relComponent R y z) v w) p q →
          Connected (relWithout (relComponent R y z) v w) q v →
          Connected (relWithout (relComponent R v w) y z) p q := by
        intro p q hpq
        induction hpq with
        | rel r s hrs =>
          intro hsv
          rcases mem_relWithout.mp hrs with ⟨hrs_yz, h1', h2'⟩
          rcases mem_relComponent.mp hrs_yz with ⟨hrsWyz, _⟩
          have hrs_vw : ⟨r, s⟩ ∈ relComponent R v w := mem_relComponent.mpr
            ⟨mem_relWithout.mpr ⟨(mem_relWithout.mp hrsWyz).1, h1', h2'⟩,
             (Connected.trans (Connected.rel hrs) hsv).mono
               (relWithout_mono (relComponent_subset_rel R y z) v w)⟩
          exact Connected.rel (mem_relWithout.mpr
            ⟨hrs_vw, (mem_relWithout.mp hrsWyz).2.1, (mem_relWithout.mp hrsWyz).2.2⟩)
        | refl x => intro _; exact Connected.refl _ x
        | symm r s hrs ih => intro hrv; exact (ih (Connected.trans (Connected.symm hrs) hrv)).symm
        | trans r s t _ hst ih1 ih2 =>
          intro htv; exact (ih1 (Connected.trans hst htv)).trans (ih2 htv)
      exact mem_relComponent.mpr ⟨mem_relWithout.mpr
        ⟨ha_vw, (mem_relWithout.mp haWyz).2.1, (mem_relWithout.mp haWyz).2.2⟩,
        (hlift haC (Connected.refl _ v)).trans (hyv.mono (relComponent_subset _ _ _)).symm⟩
    · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
      rcases mem_relWithout.mp haW with ⟨haCvw, hne1, hne2⟩
      rcases mem_relComponent.mp haCvw with ⟨haWvw, _⟩
      have ha_yz : a ∈ relComponent R y z := mem_relComponent.mpr
        ⟨mem_relWithout.mpr ⟨(mem_relWithout.mp haWvw).1, hne1, hne2⟩,
         haC.mono (relWithout_mono (relComponent_subset_rel R v w) y z)⟩
      have hlift2 : ∀ {p q}, Connected (relWithout (relComponent R v w) y z) p q →
          Connected (relWithout (relComponent R v w) y z) q y →
          Connected (relWithout (relComponent R y z) v w) p q := by
        intro p q hpq
        induction hpq with
        | rel r s hrs =>
          intro hsy
          rcases mem_relWithout.mp hrs with ⟨hrs_vw, h1', h2'⟩
          rcases mem_relComponent.mp hrs_vw with ⟨hrsWvw, _⟩
          have hrs_yz : ⟨r, s⟩ ∈ relComponent R y z := mem_relComponent.mpr
            ⟨mem_relWithout.mpr ⟨(mem_relWithout.mp hrsWvw).1, h1', h2'⟩,
             (Connected.trans (Connected.rel hrs) hsy).mono
               (relWithout_mono (relComponent_subset_rel R v w) y z)⟩
          exact Connected.rel (mem_relWithout.mpr
            ⟨hrs_yz, (mem_relWithout.mp hrsWvw).2.1, (mem_relWithout.mp hrsWvw).2.2⟩)
        | refl x => intro _; exact Connected.refl _ x
        | symm r s hrs ih => intro hry; exact (ih (Connected.trans (Connected.symm hrs) hry)).symm
        | trans r s t _ hst ih1 ih2 =>
          intro hty; exact (ih1 (Connected.trans hst hty)).trans (ih2 hty)
      have hyv_rw : Connected (relWithout (relComponent R v w) y z) y v :=
        hyv.mono (relComponent_subset _ _ _)
      exact mem_relComponent.mpr ⟨mem_relWithout.mpr
        ⟨ha_yz, (mem_relWithout.mp haWvw).2.1, (mem_relWithout.mp haWvw).2.2⟩,
        (hlift2 haC (Connected.refl _ y)).trans
          (hlift2 hyv_rw.symm (Connected.refl _ y)).symm⟩
  have h4 : relComponent (relComponent R y z) w v = relComponent R w v := by
    have h_not_wz : ¬ Connected (relWithout R v w) w y := fun hwy =>
      not_connected_relWithout hR hvw (hvy_vw.trans hwy.symm)
    have h_wside : ∀ {a : RelAtom}, a ∈ relWithout R w v → Connected (relWithout R w v) a.src w →
        a ∈ relComponent R y z := fun {a} haW haC => by
      have haW' : a ∈ relWithout R v w := relWithout_comm R w v ▸ haW
      have haC' : Connected (relWithout R v w) a.src w := relWithout_comm R w v ▸ haC
      have hane : a ≠ ⟨y, z⟩ ∧ a ≠ ⟨z, y⟩ := by
        constructor <;> rintro rfl
        · exact h_not_wz haC'.symm
        · exact h_not_wz ((Connected.rel haW').symm.trans haC').symm
      have ha_yz : a ∈ relWithout R y z :=
        mem_relWithout.mpr ⟨(mem_relWithout.mp haW).1, hane.1, hane.2⟩
      have h_no_yz : ∀ {p q}, Connected (relWithout R v w) p q →
          Connected (relWithout R v w) q w → Connected (relWithout R y z) p q := by
        intro p q hpq
        induction hpq with
        | rel r s hrs =>
          intro hsw
          refine Connected.rel (mem_relWithout.mpr ⟨(mem_relWithout.mp hrs).1, ?_, ?_⟩)
          · rintro h; cases h; exact h_not_wz (Connected.trans (Connected.rel hrs) hsw).symm
          · rintro h; cases h; exact h_not_wz hsw.symm
        | refl x => intro _; exact Connected.refl _ x
        | symm r s hrs ih => intro hrw; exact (ih (Connected.trans (Connected.symm hrs) hrw)).symm
        | trans r s t _ hst ih1 ih2 =>
          intro htw; exact (ih1 (Connected.trans hst htw)).trans (ih2 htw)
      have hw_yz : Connected (relWithout R y z) w y := by
        rcases hvw with h | h
        · have he := h2 ⟨v, w⟩ (Or.inl rfl) h
          exact (Connected.rel (relComponent_subset R y z he)).symm.trans (mem_relComponent.mp he).2
        · have he := h2 ⟨w, v⟩ (Or.inr rfl) h
          exact (mem_relComponent.mp he).2
      exact mem_relComponent.mpr ⟨ha_yz, (h_no_yz haC' (Connected.refl _ w)).trans hw_yz⟩
    ext a; constructor <;> intro ha
    · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
      rcases mem_relWithout.mp haW with ⟨haCyz, h1', h2'⟩
      exact mem_relComponent.mpr
        ⟨mem_relWithout.mpr ⟨relComponent_subset_rel R y z haCyz, h1', h2'⟩,
          haC.mono (relWithout_mono (relComponent_subset_rel R y z) w v)⟩
    · rcases mem_relComponent.mp ha with ⟨haW, haC⟩
      have hlift : ∀ {p q}, Connected (relWithout R w v) p q → Connected (relWithout R w v) q w →
          Connected (relWithout (relComponent R y z) w v) p q := by
        intro p q hpq
        induction hpq with
        | rel r s hrs =>
          intro hsw
          have hrs_yz := h_wside hrs (Connected.trans (Connected.rel hrs) hsw)
          exact Connected.rel (mem_relWithout.mpr
            ⟨hrs_yz, (mem_relWithout.mp hrs).2.1, (mem_relWithout.mp hrs).2.2⟩)
        | refl x => intro _; exact Connected.refl _ x
        | symm r s hrs ih => intro hrw; exact (ih (Connected.trans (Connected.symm hrs) hrw)).symm
        | trans r s t _ hst ih1 ih2 =>
          intro htw; exact (ih1 (Connected.trans hst htw)).trans (ih2 htw)
      exact mem_relComponent.mpr ⟨mem_relWithout.mpr
        ⟨h_wside haW haC, (mem_relWithout.mp haW).2.1, (mem_relWithout.mp haW).2.2⟩,
        hlift haC (Connected.refl _ w)⟩
  exact ⟨h1, h2, h_middle, h4⟩

/-- Crossing a forward edge `⟨v, w⟩ ∈ R` splits `ifm u R Γ x C` cleanly at `v` and `w`. -/
theorem ifm_cross_fwd {u v w x : WorldSym} {R : RelCtx} {Γ : Cedent} {C : Formula}
    (hR : IsPolytreeRel R) (hvw : ⟨v, w⟩ ∈ R)
    (huv : Connected (relComponent R v w) u v)
    (hwx : Connected (relComponent R w v) w x) :
    ifm u R Γ x C = ifm u (relComponent R v w) Γ v (ifm w (relComponent R w v) Γ x C).box := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → ⟨v, w⟩ ∈ S →
      Connected (relComponent S v w) u v → Connected (relComponent S w v) w x →
      ifm u S Γ x C =
        ifm u (relComponent S v w) Γ v (ifm w (relComponent S w v) Γ x C).box := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS hvwS huvS hwxS => by
      have hux_ne : u ≠ x := fun heq => by
        subst heq
        have hnc := not_connected_relWithout hS (Or.inl hvwS)
        exact hnc ((huvS.mono (relComponent_subset S v w)).symm.trans
          (relWithout_comm S v w ▸ (hwxS.mono (relComponent_subset S w v)).symm))
      by_cases huv_eq : u = v
      · subst huv_eq
        rw [ifm_fwd hS hux_ne hvwS hwxS, ifm_self]
      · have hSvw : IsPolytreeRel (relComponent S v w) := isPolytreeRel_relComponent hS
        rcases exists_unique_step_of_connected hSvw huvS huv_eq with ⟨y, ⟨huy_c, hyv_c⟩, _⟩
        have hfar := relComponent_far_eq hS (Or.inl hvwS) huy_c hyv_c
        have hvw_yu : ⟨v, w⟩ ∈ relComponent S y u := hfar.2.1 ⟨v, w⟩ (Or.inl rfl) hvwS
        have hyv_yu : Connected (relComponent (relComponent S y u) v w) y v := hfar.2.2.1 ▸ hyv_c
        have hwx_yu : Connected (relComponent (relComponent S y u) w v) w x := hfar.2.2.2 ▸ hwxS
        have hyx_yu : Connected (relComponent S y u) y x :=
          (hyv_yu.mono (relComponent_subset_rel _ _ _)).trans
            ((Connected.rel hvw_yu).trans (hwx_yu.mono (relComponent_subset_rel _ _ _)))
        have huy : ⟨u, y⟩ ∈ S ∨ ⟨y, u⟩ ∈ S :=
          huy_c.elim (fun h => Or.inl (relComponent_subset_rel S v w h))
            (fun h => Or.inr (relComponent_subset_rel S v w h))
        have hih := ih _ (hcard ▸ card_relComponent_lt huy) _ y rfl
          (isPolytreeRel_relComponent hS) hvw_yu hyv_yu hwx_yu
        rw [hfar.2.2.1, hfar.2.2.2] at hih
        rcases huy_c with hyf_c | hyb_c
        · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S v w hyf_c
          rw [ifm_fwd hS hux_ne hyf hyx_yu, ifm_fwd hSvw huv_eq hyf_c hyv_c, hfar.1, hih]
        · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S v w hyb_c
          rw [ifm_bwd hS hux_ne hyb hyx_yu, ifm_bwd hSvw huv_eq hyb_c hyv_c, hfar.1, hih]
  exact aux R.card R u rfl hR hvw huv hwx

/-- Crossing a backward edge `⟨v, w⟩ ∈ R` (from `w`-side to `v`-side) splits `ifm u R Γ x C`
cleanly at `w` and `v`. -/
theorem ifm_cross_bwd {u v w x : WorldSym} {R : RelCtx} {Γ : Cedent} {C : Formula}
    (hR : IsPolytreeRel R) (hvw : ⟨v, w⟩ ∈ R)
    (huw : Connected (relComponent R w v) u w)
    (hvx : Connected (relComponent R v w) v x) :
    ifm u R Γ x C = ifm u (relComponent R w v) Γ w (ifm v (relComponent R v w) Γ x C).bbox := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → ⟨v, w⟩ ∈ S →
      Connected (relComponent S w v) u w → Connected (relComponent S v w) v x →
      ifm u S Γ x C =
        ifm u (relComponent S w v) Γ w (ifm v (relComponent S v w) Γ x C).bbox := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS hvwS huwS hvxS => by
      have hux_ne : u ≠ x := fun heq => by
        subst heq
        have hnc := not_connected_relWithout hS (Or.inl hvwS)
        exact hnc ((hvxS.mono (relComponent_subset S v w)).trans
          (relWithout_comm S v w ▸ huwS.mono (relComponent_subset S w v)))
      by_cases huw_eq : u = w
      · subst huw_eq
        rw [ifm_bwd hS hux_ne hvwS hvxS, ifm_self]
      · have hSwv : IsPolytreeRel (relComponent S w v) := isPolytreeRel_relComponent hS
        rcases exists_unique_step_of_connected hSwv huwS huw_eq with ⟨y, ⟨huy_c, hyw_c⟩, _⟩
        have hfar := relComponent_far_eq hS (Or.inr hvwS) huy_c hyw_c
        have hvw_yu : ⟨v, w⟩ ∈ relComponent S y u := hfar.2.1 ⟨v, w⟩ (Or.inr rfl) hvwS
        have hyw_yu : Connected (relComponent (relComponent S y u) w v) y w := hfar.2.2.1 ▸ hyw_c
        have hvx_yu : Connected (relComponent (relComponent S y u) v w) v x := hfar.2.2.2 ▸ hvxS
        have hyx_yu : Connected (relComponent S y u) y x :=
          (hyw_yu.mono (relComponent_subset_rel _ _ _)).trans
            ((Connected.rel hvw_yu).symm.trans (hvx_yu.mono (relComponent_subset_rel _ _ _)))
        have huy : ⟨u, y⟩ ∈ S ∨ ⟨y, u⟩ ∈ S :=
          huy_c.elim (fun h => Or.inl (relComponent_subset_rel S w v h))
            (fun h => Or.inr (relComponent_subset_rel S w v h))
        have hih := ih _ (hcard ▸ card_relComponent_lt huy) _ y rfl
          (isPolytreeRel_relComponent hS) hvw_yu hyw_yu hvx_yu
        rw [hfar.2.2.1, hfar.2.2.2] at hih
        rcases huy_c with hyf_c | hyb_c
        · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S w v hyf_c
          rw [ifm_fwd hS hux_ne hyf hyx_yu, ifm_fwd hSwv huw_eq hyf_c hyw_c, hfar.1, hih]
        · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S w v hyb_c
          rw [ifm_bwd hS hux_ne hyb hyx_yu, ifm_bwd hSwv huw_eq hyb_c hyw_c, hfar.1, hih]
  exact aux R.card R u rfl hR hvw huw hvx

/-- Collapsing the `w`-subtree of a forward edge `⟨v, w⟩ ∈ R` into `v : ◇(lfm w R_w Γ)`
preserves `lfm z` for any `z` on the `v`-side of `⟨v, w⟩`. -/
theorem lfm_collapse_fwd {z v w : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hvw : ⟨v, w⟩ ∈ R)
    (hzv : Connected (relComponent R v w) z v) :
    IKt2Provable ((lfm z R Γ).iff
      (lfm z (relComponent R v w) (⟨v, (lfm w (relComponent R w v) Γ).dia⟩ ::ₘ Γ))) := by
  have aux : ∀ n S z, S.card = n → IsPolytreeRel S → ⟨v, w⟩ ∈ S →
      Connected (relComponent S v w) z v →
      IKt2Provable ((lfm z S Γ).iff
        (lfm z (relComponent S v w) (⟨v, (lfm w (relComponent S w v) Γ).dia⟩ ::ₘ Γ))) := fun n =>
    Nat.strongRecOn n fun n ih S z hcard hS hvwS hzvS => by
      by_cases hzv_eq : z = v
      · subst hzv_eq
        exact ikt2_iff_trans (lfm_split_fwd hS hΓ hvwS)
          (ikt2_iff_symm (lfm_cons_here (isPolytreeRel_relComponent hS) hΓ
            (Formula.isClosed_dia (isClosed_lfm _ _ hΓ))))
      · have hSvw : IsPolytreeRel (relComponent S v w) := isPolytreeRel_relComponent hS
        rcases exists_unique_step_of_connected hSvw hzvS hzv_eq with ⟨y, ⟨hzy_c, hyv_c⟩, _⟩
        have hfar := relComponent_far_eq hS (Or.inl hvwS) hzy_c hyv_c
        have hvw_yz : ⟨v, w⟩ ∈ relComponent S y z := hfar.2.1 ⟨v, w⟩ (Or.inl rfl) hvwS
        have hyv_yz : Connected (relComponent (relComponent S y z) v w) y v := hfar.2.2.1 ▸ hyv_c
        have hzy : ⟨z, y⟩ ∈ S ∨ ⟨y, z⟩ ∈ S :=
          hzy_c.elim (fun h => Or.inl (relComponent_subset_rel S v w h))
            (fun h => Or.inr (relComponent_subset_rel S v w h))
        have hvnot := not_mem_relComponent_other hSvw hzy_c
          (relWithout_comm _ _ _ ▸ (hyv_c.mono (relComponent_subset _ _ _)).symm)
        have hih := ih _ (hcard ▸ card_relComponent_lt hzy) _ y rfl
          (isPolytreeRel_relComponent hS) hvw_yz hyv_yz
        rw [hfar.2.2.1, hfar.2.2.2] at hih
        have hΓ' : IsClosedCedent (⟨v, (lfm w (relComponent S w v) Γ).dia⟩ ::ₘ Γ) :=
          (@isClosedCedent_cons ⟨v, _⟩ Γ).mpr ⟨Formula.isClosed_dia (isClosed_lfm _ _ hΓ), hΓ⟩
        have hDcl : (lfm z (relComponent (relComponent S v w) z y) Γ).IsClosed :=
          isClosed_lfm _ _ hΓ
        rcases hzy_c with hzf_c | hzb_c
        · have hzf : ⟨z, y⟩ ∈ S := relComponent_subset_rel S v w hzf_c
          have h1 := lfm_split_fwd hS hΓ hzf
          have h2 := lfm_split_fwd hSvw hΓ' hzf_c
          rw [← hfar.1] at h1
          rw [lfm_cons_not_mem hvnot.2 hvnot.1] at h2
          exact ikt2_iff_trans h1
            (ikt2_iff_trans (ikt2_iff_and_congr (ikt2_iff_refl hDcl) (ikt2_iff_dia_congr hih))
              (ikt2_iff_symm h2))
        · have hzb : ⟨y, z⟩ ∈ S := relComponent_subset_rel S v w hzb_c
          have h1 := lfm_split_bwd hS hΓ hzb
          have h2 := lfm_split_bwd hSvw hΓ' hzb_c
          rw [← hfar.1] at h1
          rw [lfm_cons_not_mem hvnot.2 hvnot.1] at h2
          exact ikt2_iff_trans h1
            (ikt2_iff_trans (ikt2_iff_and_congr (ikt2_iff_refl hDcl) (ikt2_iff_bdia_congr hih))
              (ikt2_iff_symm h2))
  exact aux R.card R z rfl hR hvw hzv

/-- Collapsing the `v`-subtree of a forward edge `⟨v, w⟩ ∈ R` into `w : ◆(lfm v R_v Γ)`
preserves `lfm z` for any `z` on the `w`-side of `⟨v, w⟩`. -/
theorem lfm_collapse_bwd {z v w : WorldSym} {R : RelCtx} {Γ : Cedent}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hvw : ⟨v, w⟩ ∈ R)
    (hzw : Connected (relComponent R w v) z w) :
    IKt2Provable ((lfm z R Γ).iff
      (lfm z (relComponent R w v) (⟨w, (lfm v (relComponent R v w) Γ).bdia⟩ ::ₘ Γ))) := by
  have aux : ∀ n S z, S.card = n → IsPolytreeRel S → ⟨v, w⟩ ∈ S →
      Connected (relComponent S w v) z w →
      IKt2Provable ((lfm z S Γ).iff
        (lfm z (relComponent S w v) (⟨w, (lfm v (relComponent S v w) Γ).bdia⟩ ::ₘ Γ))) := fun n =>
    Nat.strongRecOn n fun n ih S z hcard hS hvwS hzwS => by
      by_cases hzw_eq : z = w
      · subst hzw_eq
        exact ikt2_iff_trans (lfm_split_bwd hS hΓ hvwS)
          (ikt2_iff_symm (lfm_cons_here (isPolytreeRel_relComponent hS) hΓ
            (Formula.isClosed_bdia (isClosed_lfm _ _ hΓ))))
      · have hSwv : IsPolytreeRel (relComponent S w v) := isPolytreeRel_relComponent hS
        rcases exists_unique_step_of_connected hSwv hzwS hzw_eq with ⟨y, ⟨hzy_c, hyw_c⟩, _⟩
        have hfar := relComponent_far_eq hS (Or.inr hvwS) hzy_c hyw_c
        have hvw_yz : ⟨v, w⟩ ∈ relComponent S y z := hfar.2.1 ⟨v, w⟩ (Or.inr rfl) hvwS
        have hyw_yz : Connected (relComponent (relComponent S y z) w v) y w := hfar.2.2.1 ▸ hyw_c
        have hzy : ⟨z, y⟩ ∈ S ∨ ⟨y, z⟩ ∈ S :=
          hzy_c.elim (fun h => Or.inl (relComponent_subset_rel S w v h))
            (fun h => Or.inr (relComponent_subset_rel S w v h))
        have hwnot := not_mem_relComponent_other hSwv hzy_c
          (relWithout_comm _ _ _ ▸ (hyw_c.mono (relComponent_subset _ _ _)).symm)
        have hih := ih _ (hcard ▸ card_relComponent_lt hzy) _ y rfl
          (isPolytreeRel_relComponent hS) hvw_yz hyw_yz
        rw [hfar.2.2.1, hfar.2.2.2] at hih
        have hΓ' : IsClosedCedent (⟨w, (lfm v (relComponent S v w) Γ).bdia⟩ ::ₘ Γ) :=
          (@isClosedCedent_cons ⟨w, _⟩ Γ).mpr ⟨Formula.isClosed_bdia (isClosed_lfm _ _ hΓ), hΓ⟩
        have hDcl : (lfm z (relComponent (relComponent S w v) z y) Γ).IsClosed :=
          isClosed_lfm _ _ hΓ
        rcases hzy_c with hzf_c | hzb_c
        · have hzf : ⟨z, y⟩ ∈ S := relComponent_subset_rel S w v hzf_c
          have h1 := lfm_split_fwd hS hΓ hzf
          have h2 := lfm_split_fwd hSwv hΓ' hzf_c
          rw [← hfar.1] at h1
          rw [lfm_cons_not_mem hwnot.2 hwnot.1] at h2
          exact ikt2_iff_trans h1
            (ikt2_iff_trans (ikt2_iff_and_congr (ikt2_iff_refl hDcl) (ikt2_iff_dia_congr hih))
              (ikt2_iff_symm h2))
        · have hzb : ⟨y, z⟩ ∈ S := relComponent_subset_rel S w v hzb_c
          have h1 := lfm_split_bwd hS hΓ hzb
          have h2 := lfm_split_bwd hSwv hΓ' hzb_c
          rw [← hfar.1] at h1
          rw [lfm_cons_not_mem hwnot.2 hwnot.1] at h2
          exact ikt2_iff_trans h1
            (ikt2_iff_trans (ikt2_iff_and_congr (ikt2_iff_refl hDcl) (ikt2_iff_bdia_congr hih))
              (ikt2_iff_symm h2))
  exact aux R.card R z rfl hR hvw hzw

/-- When both `u` and `x` lie on the `v`-side of a forward edge `⟨v, w⟩ ∈ R`, `ifm u R Γ x C`
is equivalent to collapsing the `w`-subtree into `v : ◇(lfm w R_w Γ)` inside
`relComponent R v w`. -/
theorem ifm_collapse_fwd {u v w x : WorldSym} {R : RelCtx} {Γ : Cedent} {C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hC : C.IsClosed) (hvw : ⟨v, w⟩ ∈ R)
    (huv : Connected (relComponent R v w) u v) (hvx : Connected (relComponent R v w) v x) :
    IKt2Provable ((ifm u R Γ x C).iff
      (ifm u (relComponent R v w) (⟨v, (lfm w (relComponent R w v) Γ).dia⟩ ::ₘ Γ) x C)) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → ⟨v, w⟩ ∈ S →
      Connected (relComponent S v w) u v → Connected (relComponent S v w) v x →
      IKt2Provable ((ifm u S Γ x C).iff
        (ifm u (relComponent S v w)
          (⟨v, (lfm w (relComponent S w v) Γ).dia⟩ ::ₘ Γ) x C)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS hvwS huvS hvxS => by
      by_cases hux_eq : u = x
      · subst hux_eq
        rw [ifm_self, ifm_self]
        exact ikt2_iff_imp_congr (lfm_collapse_fwd hS hΓ hvwS huvS) (ikt2_iff_refl hC)
      · have hSvw : IsPolytreeRel (relComponent S v w) := isPolytreeRel_relComponent hS
        have hux_vw : Connected (relComponent S v w) u x := huvS.trans hvxS
        rcases exists_unique_step_of_connected hSvw hux_vw hux_eq with ⟨y, ⟨huy_c, hyx_c⟩, _⟩
        have huy : ⟨u, y⟩ ∈ S ∨ ⟨y, u⟩ ∈ S :=
          huy_c.elim (fun h => Or.inl (relComponent_subset_rel S v w h))
            (fun h => Or.inr (relComponent_subset_rel S v w h))
        rcases connected_relWithout_cases hSvw huy_c huvS with huvW | ⟨_, hyvW⟩ | ⟨huyW, _⟩
        · have huv_c : Connected (relComponent (relComponent S v w) u y) u v :=
            connected_relComponent_of_connected_relWithout huvW (Connected.refl _ u)
          have hfar := relComponent_far_eq hS (Or.inl hvwS) (Or.symm huy_c) huv_c
          have hvw_uy : ⟨v, w⟩ ∈ relComponent S u y := hfar.2.1 ⟨v, w⟩ (Or.inl rfl) hvwS
          have huv_uy : Connected (relComponent (relComponent S u y) v w) u v := hfar.2.2.1 ▸ huv_c
          have hyx : Connected (relComponent S y u) y x := hfar.1 ▸ hyx_c
          have hvnot := not_mem_relComponent_other hSvw (Or.symm huy_c)
            (relWithout_comm _ _ _ ▸ huvW.symm)
          have hlfm_c := lfm_collapse_fwd (isPolytreeRel_relComponent hS) hΓ hvw_uy huv_uy
          rw [hfar.2.2.1, hfar.2.2.2] at hlfm_c
          rcases huy_c with hyf_c | hyb_c
          · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S v w hyf_c
            rw [ifm_fwd hS hux_eq hyf hyx, ifm_fwd hSvw hux_eq hyf_c hyx_c, hfar.1,
              ifm_cons_not_mem hvnot.2 (hfar.1 ▸ hvnot.1)]
            exact ikt2_iff_imp_congr hlfm_c
              (ikt2_iff_refl (Formula.isClosed_box (isClosed_ifm hΓ hC)))
          · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S v w hyb_c
            rw [ifm_bwd hS hux_eq hyb hyx, ifm_bwd hSvw hux_eq hyb_c hyx_c, hfar.1,
              ifm_cons_not_mem hvnot.2 (hfar.1 ▸ hvnot.1)]
            exact ikt2_iff_imp_congr hlfm_c
              (ikt2_iff_refl (Formula.isClosed_bbox (isClosed_ifm hΓ hC)))
        · have hyv_c : Connected (relComponent (relComponent S v w) y u) y v :=
            connected_relComponent_of_connected_relWithout
              (relWithout_comm _ _ _ ▸ hyvW) (Connected.refl _ y)
          have hfar := relComponent_far_eq hS (Or.inl hvwS) huy_c hyv_c
          have hvw_yu : ⟨v, w⟩ ∈ relComponent S y u := hfar.2.1 ⟨v, w⟩ (Or.inl rfl) hvwS
          have hyv_yu : Connected (relComponent (relComponent S y u) v w) y v := hfar.2.2.1 ▸ hyv_c
          have hvx_yu : Connected (relComponent (relComponent S y u) v w) v x :=
            hfar.2.2.1 ▸ (hyv_c.symm.trans hyx_c)
          have hyx : Connected (relComponent S y u) y x :=
            hyx_c.mono (hfar.2.2.1 ▸ relComponent_subset_rel _ _ _)
          have hvnot := not_mem_relComponent_other hSvw huy_c hyvW.symm
          have hih := ih _ (hcard ▸ card_relComponent_lt huy) _ y rfl
            (isPolytreeRel_relComponent hS) hvw_yu hyv_yu hvx_yu
          rw [hfar.2.2.1, hfar.2.2.2] at hih
          have hDcl : (lfm u (relComponent S u y) Γ).IsClosed :=
            isClosed_lfm _ _ hΓ
          rcases huy_c with hyf_c | hyb_c
          · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S v w hyf_c
            rw [ifm_fwd hS hux_eq hyf hyx, ifm_fwd hSvw hux_eq hyf_c hyx_c, hfar.1,
              lfm_cons_not_mem hvnot.2 (hfar.1 ▸ hvnot.1)]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr hih)
          · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S v w hyb_c
            rw [ifm_bwd hS hux_eq hyb hyx, ifm_bwd hSvw hux_eq hyb_c hyx_c, hfar.1,
              lfm_cons_not_mem hvnot.2 (hfar.1 ▸ hvnot.1)]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr hih)
        · exact absurd huyW (not_connected_relWithout hSvw huy_c)
  exact aux R.card R u rfl hR hvw huv hvx

/-- When both `u` and `x` lie on the `w`-side of a forward edge `⟨v, w⟩ ∈ R`, `ifm u R Γ x C`
is equivalent to collapsing the `v`-subtree into `w : ◆(lfm v R_v Γ)` inside
`relComponent R w v`. -/
theorem ifm_collapse_bwd {u v w x : WorldSym} {R : RelCtx} {Γ : Cedent} {C : Formula}
    (hR : IsPolytreeRel R) (hΓ : IsClosedCedent Γ) (hC : C.IsClosed) (hvw : ⟨v, w⟩ ∈ R)
    (huw : Connected (relComponent R w v) u w) (hwx : Connected (relComponent R w v) w x) :
    IKt2Provable ((ifm u R Γ x C).iff
      (ifm u (relComponent R w v) (⟨w, (lfm v (relComponent R v w) Γ).bdia⟩ ::ₘ Γ) x C)) := by
  have aux : ∀ n S u, S.card = n → IsPolytreeRel S → ⟨v, w⟩ ∈ S →
      Connected (relComponent S w v) u w → Connected (relComponent S w v) w x →
      IKt2Provable ((ifm u S Γ x C).iff
        (ifm u (relComponent S w v)
          (⟨w, (lfm v (relComponent S v w) Γ).bdia⟩ ::ₘ Γ) x C)) := fun n =>
    Nat.strongRecOn n fun n ih S u hcard hS hvwS huwS hwxS => by
      by_cases hux_eq : u = x
      · subst hux_eq
        rw [ifm_self, ifm_self]
        exact ikt2_iff_imp_congr (lfm_collapse_bwd hS hΓ hvwS huwS) (ikt2_iff_refl hC)
      · have hSwv : IsPolytreeRel (relComponent S w v) := isPolytreeRel_relComponent hS
        have hux_wv : Connected (relComponent S w v) u x := huwS.trans hwxS
        rcases exists_unique_step_of_connected hSwv hux_wv hux_eq with ⟨y, ⟨huy_c, hyx_c⟩, _⟩
        have huy : ⟨u, y⟩ ∈ S ∨ ⟨y, u⟩ ∈ S :=
          huy_c.elim (fun h => Or.inl (relComponent_subset_rel S w v h))
            (fun h => Or.inr (relComponent_subset_rel S w v h))
        rcases connected_relWithout_cases hSwv huy_c huwS with huwW | ⟨_, hywW⟩ | ⟨huyW, _⟩
        · have huw_c : Connected (relComponent (relComponent S w v) u y) u w :=
            connected_relComponent_of_connected_relWithout huwW (Connected.refl _ u)
          have hfar := relComponent_far_eq hS (Or.inr hvwS) (Or.symm huy_c) huw_c
          have hvw_uy : ⟨v, w⟩ ∈ relComponent S u y := hfar.2.1 ⟨v, w⟩ (Or.inr rfl) hvwS
          have huw_uy : Connected (relComponent (relComponent S u y) w v) u w := hfar.2.2.1 ▸ huw_c
          have hyx : Connected (relComponent S y u) y x := hfar.1 ▸ hyx_c
          have hwnot := not_mem_relComponent_other hSwv (Or.symm huy_c)
            (relWithout_comm _ _ _ ▸ huwW.symm)
          have hlfm_c := lfm_collapse_bwd (isPolytreeRel_relComponent hS) hΓ hvw_uy huw_uy
          rw [hfar.2.2.1, hfar.2.2.2] at hlfm_c
          rcases huy_c with hyf_c | hyb_c
          · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S w v hyf_c
            rw [ifm_fwd hS hux_eq hyf hyx, ifm_fwd hSwv hux_eq hyf_c hyx_c, hfar.1,
              ifm_cons_not_mem hwnot.2 (hfar.1 ▸ hwnot.1)]
            exact ikt2_iff_imp_congr hlfm_c
              (ikt2_iff_refl (Formula.isClosed_box (isClosed_ifm hΓ hC)))
          · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S w v hyb_c
            rw [ifm_bwd hS hux_eq hyb hyx, ifm_bwd hSwv hux_eq hyb_c hyx_c, hfar.1,
              ifm_cons_not_mem hwnot.2 (hfar.1 ▸ hwnot.1)]
            exact ikt2_iff_imp_congr hlfm_c
              (ikt2_iff_refl (Formula.isClosed_bbox (isClosed_ifm hΓ hC)))
        · have hyw_c : Connected (relComponent (relComponent S w v) y u) y w :=
            connected_relComponent_of_connected_relWithout
              (relWithout_comm _ _ _ ▸ hywW) (Connected.refl _ y)
          have hfar := relComponent_far_eq hS (Or.inr hvwS) huy_c hyw_c
          have hvw_yu : ⟨v, w⟩ ∈ relComponent S y u := hfar.2.1 ⟨v, w⟩ (Or.inr rfl) hvwS
          have hyw_yu : Connected (relComponent (relComponent S y u) w v) y w := hfar.2.2.1 ▸ hyw_c
          have hwx_yu : Connected (relComponent (relComponent S y u) w v) w x :=
            hfar.2.2.1 ▸ (hyw_c.symm.trans hyx_c)
          have hyx : Connected (relComponent S y u) y x :=
            hyx_c.mono (hfar.2.2.1 ▸ relComponent_subset_rel _ _ _)
          have hwnot := not_mem_relComponent_other hSwv huy_c hywW.symm
          have hih := ih _ (hcard ▸ card_relComponent_lt huy) _ y rfl
            (isPolytreeRel_relComponent hS) hvw_yu hyw_yu hwx_yu
          rw [hfar.2.2.1, hfar.2.2.2] at hih
          have hDcl : (lfm u (relComponent S u y) Γ).IsClosed :=
            isClosed_lfm _ _ hΓ
          rcases huy_c with hyf_c | hyb_c
          · have hyf : ⟨u, y⟩ ∈ S := relComponent_subset_rel S w v hyf_c
            rw [ifm_fwd hS hux_eq hyf hyx, ifm_fwd hSwv hux_eq hyf_c hyx_c, hfar.1,
              lfm_cons_not_mem hwnot.2 (hfar.1 ▸ hwnot.1)]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_box_congr hih)
          · have hyb : ⟨y, u⟩ ∈ S := relComponent_subset_rel S w v hyb_c
            rw [ifm_bwd hS hux_eq hyb hyx, ifm_bwd hSwv hux_eq hyb_c hyx_c, hfar.1,
              lfm_cons_not_mem hwnot.2 (hfar.1 ▸ hwnot.1)]
            exact ikt2_iff_imp_congr (ikt2_iff_refl hDcl) (ikt2_iff_bbox_congr hih)
        · exact absurd huyW (not_connected_relWithout hSwv huy_c)
  exact aux R.card R u rfl hR hvw huw hwx

end

end Papers.arxiv_2602_06253
