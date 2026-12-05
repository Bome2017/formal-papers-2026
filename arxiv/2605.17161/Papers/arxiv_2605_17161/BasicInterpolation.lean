module

/- Source paper attribution (adapted work):
Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano, Apostolos Tzimoulis,
"Modular constructive Lyndon interpolation for nondistributive logics",
arXiv:2605.17161v1 (https://arxiv.org/abs/2605.17161).
Copyright © 2026 Andrea De Domenico, Giuseppe Greco, Alessandra Palmigiano,
Apostolos Tzimoulis.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided as-is without warranty (CC BY 4.0 §5).
Adapted into Lean 4 formalization and documentation via AI-assisted authoring;
no endorsement by the authors is implied. -/

public import Papers.arxiv_2605_17161.LocalInterpolation

import PaperLib.Logic.ProofTheory.DisplayCalculus.CutElimination

/-!
# Basic-Rule Maehara Interpolation for $\mathbf{D.LE}$

Formalization of Theorem 3.7 and Corollary 3.8 of De Domenico–Greco–Palmigiano–Tzimoulis:
constructive `MaeharaWitness` preservation for every basic axiom, display step, weakening rule,
and logical introduction rule of the proper display calculus $\mathbf{D.LE}$, general constructive
recursion `computeMaehara_of_rules` over arbitrary analytic extensions `D.LE + RSet`, and local
Maehara–Lyndon interpolation for basic normal LE-logics.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`.

## Main declarations

- `maehara_idAtom`, `maehara_topR`, `maehara_botL`, `maehara_topHatW`, `maehara_botCheckW`,
  `maehara_topL`, `maehara_botR`, `maehara_andL₁`, `maehara_andL₂`, `maehara_andR`,
  `maehara_orL`, `maehara_orR₁`, `maehara_orR₂`, `maehara_fL`, `maehara_fR`, `maehara_gL`,
  `maehara_gR`, `maehara_display_fwd`, `maehara_display_bwd`, `maehara_display`.
- `maeharaWitness_of_hasMaehara`, `hasMaehara_of_displayEquiv`,
  `forall_displayEquiv_lyndon_of_hasMaehara`, `lemma_3_4_display_lyndon_iff_maehara`.
- `computeMaehara_of_rules`, `local_maehara_lyndon_of_constructive_rules`,
  `theorem_3_7_local_maehara_lyndon_DLE`, `corollary_3_8_local_interpolation_constructive`,
  `corollary_3_8_local_interpolation`, `corollary_3_8_local_interpolation_provable`.

## Source correspondence

- `main.tex` (Section 3.1, Lemma 3.4, `lem:displaycraigtomaehara`):
  `hasMaehara_of_displayEquiv`, `forall_displayEquiv_lyndon_of_hasMaehara`,
  `lemma_3_4_display_lyndon_iff_maehara` (proved unconditionally for every LE-signature).
- `main.tex` (Section 3.2, Theorem 3.7, `thm:interpolation_LE`):
  `maehara_idAtom` through `maehara_display`, `computeMaehara_of_rules`,
  `local_maehara_lyndon_of_constructive_rules`, `theorem_3_7_local_maehara_lyndon_DLE`.
- `main.tex` (Section 3.2, Corollary 3.8):
  `corollary_3_8_local_interpolation_constructive`, `corollary_3_8_local_interpolation`,
  `corollary_3_8_local_interpolation_provable`.
-/

public section

universe u w

namespace Papers.arxiv_2605_17161

open DisplayCalculus

/-! ### Theorem 3.7: Constructive Maehara Witness Preservation for Every Basic Rule of `D.LE` -/

section BasicRulePreservation

variable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}

private def castCtx {h s₁ s₂ : SortTag} (hs : s₁ = s₂) (c : Ctx sig α h s₁) : Ctx sig α h s₂ :=
  hs ▸ c

private theorem plug_castCtx {h s₁ s₂ : SortTag} (hs : s₁ = s₂) (c : Ctx sig α h s₁)
    (X : Struct sig α h) :
    (castCtx hs c).plug X = cast (congrArg (Struct sig α) hs) (c.plug X) := by
  cases hs; rfl

private theorem plug_castCtx_heq {h s₁ s₂ : SortTag} (hs : s₁ = s₂) (c : Ctx sig α h s₁)
    (X : Struct sig α h) : HEq ((castCtx hs c).plug X) (c.plug X) := by
  cases hs; rfl

private theorem mkFormulaSeq_eq {h : SortTag} (X : Struct sig α h) (A : Formula sig α) :
    mkFormulaSeq X A = mkOrientedSeq X (.form h.flip A) := rfl

private theorem eq_op_of_plug_op {h s : SortTag} {o o' : StructOp sig s} {j : Fin o'.arity}
    {rest : (i : Fin o'.arity) → i ≠ j → Struct sig α (s.act (o'.ot i))}
    {sub : Ctx sig α h (s.act (o'.ot j))} {X : Struct sig α h}
    {args : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))}
    (hc : (Ctx.op o' j rest sub).plug X = .op o args) : o' = o := by
  rw [Ctx.plug_op] at hc; cases hc; rfl

private theorem plug_op_prim_at_k {h s : SortTag} {f : sig.Op s}
    {k : Fin (sig.arity f)}
    {rest : (i : Fin (sig.arity f)) → i ≠ k → Struct sig α (s.act (sig.ot f i))}
    {sub : Ctx sig α h (s.act (sig.ot f k))} {X : Struct sig α h}
    {Ξ : (i : Fin (sig.arity f)) → Struct sig α (s.act (sig.ot f i))}
    (hc : (Ctx.op (.prim f) k rest sub).plug X = .op (.prim f) Ξ) :
    sub.plug X = Ξ k := by
  have hfun : (fun i : Fin (sig.arity f) => if hi : i = k then hi ▸ sub.plug X else rest i hi) =
      Ξ := eq_of_heq (Struct.op.inj ((Ctx.plug_op (.prim f) k rest sub X).symm.trans hc)).2
  have hk := congrFun hfun k
  rw [dite_eq_left_iff.mpr (fun h => absurd rfl h)] at hk
  exact hk

private theorem plug_op_prim_replace {h s : SortTag} {f : sig.Op s}
    {k : Fin (sig.arity f)}
    {rest : (i : Fin (sig.arity f)) → i ≠ k → Struct sig α (s.act (sig.ot f i))}
    {sub : Ctx sig α h (s.act (sig.ot f k))} {X : Struct sig α h}
    {Ξ : (i : Fin (sig.arity f)) → Struct sig α (s.act (sig.ot f i))}
    (hc : (Ctx.op (.prim f) k rest sub).plug X = .op (.prim f) Ξ)
    (Z : Struct sig α h) :
    (Ctx.op (.prim f) k rest sub).plug Z =
      .op (.prim f) (fun (i : Fin (sig.arity f)) =>
        if hi : i = k then hi ▸ sub.plug Z else Ξ i) := by
  have hfun : (fun i : Fin (sig.arity f) => if hi : i = k then hi ▸ sub.plug X else rest i hi) =
      Ξ := eq_of_heq (Struct.op.inj ((Ctx.plug_op (.prim f) k rest sub X).symm.trans hc)).2
  refine (Ctx.plug_op (.prim f) k rest sub Z).trans ?_
  refine congrArg (Struct.op (.prim f)) (funext fun (i : Fin (sig.arity f)) => ?_)
  by_cases hik : i = k
  · subst hik; simp
  · have hi := congrFun hfun i
    simpa [hik] using hi

private theorem op_prim_update_eq_self {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (V : Struct sig α (s.act (sig.ot o k))) (hV : V = args k) :
    Struct.op (.prim o) (fun (i : Fin (sig.arity o)) => if hi : i = k then hi ▸ V else args i) =
      Struct.op (.prim o) args := by
  refine congrArg (Struct.op (.prim o)) (funext fun (i : Fin (sig.arity o)) => ?_)
  by_cases hik : i = k
  · subst hik; simpa using hV
  · simp [hik]

private def mkPrimOpCtx {h s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (c : Ctx sig α h (s.act (sig.ot o k))) : Ctx sig α h s :=
  .op (.prim o) k (fun i _ => args i) c

private theorem plug_mkPrimOpCtx {h s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (c : Ctx sig α h (s.act (sig.ot o k))) (X : Struct sig α h) :
    (mkPrimOpCtx o k args c).plug X =
      .op (.prim o) (fun (i : Fin (sig.arity o)) =>
        if hi : i = k then hi ▸ c.plug X else args i) :=
  Ctx.plug_op (.prim o) k (fun i _ => args i) c X

private theorem plug_op_res_inj {h s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    {args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i))}
    {Y : Struct sig α s.flip} {j : Fin (sig.resStructOp o k).arity}
    {rest : (i : Fin (sig.resStructOp o k).arity) → i ≠ j →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i))}
    {sub : Ctx sig α h ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j))}
    {X : Struct sig α h}
    (hc : (Ctx.op (sig.resStructOp o k) j rest sub).plug X =
      .op (sig.resStructOp o k) (resArgs o k args Y)) :
    (fun (i : Fin (sig.resStructOp o k).arity) => if hi : i = j then hi ▸ sub.plug X else rest i hi)
      = resArgs o k args Y :=
  eq_of_heq (Struct.op.inj ((Ctx.plug_op (sig.resStructOp o k) j rest sub X).symm.trans hc)).2

private theorem mkOrientedCtxRight_plug_res {h s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (A : Struct sig α (s.act (sig.ot o k)))
    (j : Fin (sig.resStructOp o k).arity)
    (rest : (i : Fin (sig.resStructOp o k).arity) → i ≠ j →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i)))
    (sub : Ctx sig α h ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j)))
    (X : Struct sig α h) :
    (mkOrientedCtxRight A (Ctx.op (sig.resStructOp o k) j rest sub)).plug X =
      mkOrientedSeq A (.op (sig.resStructOp o k)
        (fun (i : Fin (sig.resStructOp o k).arity) =>
          if hi : i = j then hi ▸ sub.plug X else rest i hi)) :=
  (mkOrientedCtxRight_plug A _ X).trans
    (congrArg (mkOrientedSeq A) (Ctx.plug_op (sig.resStructOp o k) j rest sub X))

private noncomputable def maeharaInterpData_swap_flip
    {t : SortTag} {C₁ : SeqCtx sig α t} {C₂ : SeqCtx sig α t.flip}
    {Y : Struct sig α t} {X : Struct sig α t.flip}
    (hdisp₁ : ∀ Z : Struct sig α t,
      DisplayEquiv sig α (C₁.plug Z) (mkOrientedSeq (h := t) Z X))
    (hdisp₂ : ∀ Z : Struct sig α t.flip,
      DisplayEquiv sig α (mkOrientedSeq (h := t) Y Z) (C₂.plug Z))
    (d : MaeharaInterpData sig RSet C₁ Y) :
    MaeharaInterpData sig RSet C₂ X := by
  cases t with
  | fSort => exact maeharaInterpData_swap_of_displayEquiv (h := .gSort) hdisp₁ hdisp₂ d
  | gSort => exact maeharaInterpData_swap_of_displayEquiv (h := .fSort) hdisp₁ hdisp₂ d

private def maehara_left_intro {Γ₁ : Struct sig α .fSort} {A₂ : Formula sig α}
    {Δ : Struct sig α .gSort}
    (hlift : ∀ {Δ' : Struct sig α .gSort},
      CutFreeDeriv sig RSet α (Γ₁, Δ') → CutFreeDeriv sig RSet α (.form .fSort A₂, Δ'))
    (hvars : ∀ pol, Γ₁.vars pol ⊆ A₂.vars pol)
    (w : MaeharaWitness sig RSet (Γ₁, Δ)) :
    MaeharaWitness sig RSet (.form .fSort A₂, Δ) := fun h C X hplug =>
  match h, C, X, hplug with
  | _, .left .hole Δ', X, hplug => by
    simp only [SeqCtx.plug_left, Ctx.plug_hole] at hplug
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    let d := w .fSort (.left .hole Δ') Γ₁ (by simp)
    exact MaeharaInterpData.mkOfVars d.formula (hlift d.derivLeft) d.derivCtx fun pol a ha =>
      let ⟨h1, h2⟩ := d.vars_sub pol ha
      ⟨by simpa [Struct.vars_form] using hvars pol h1, h2⟩
  | _, .left (.op _ _ _ _) _, _, hplug => by simp [SeqCtx.plug_left, Ctx.plug_op] at hplug
  | h, .right Γ' c, X, hplug => by
    simp only [SeqCtx.plug_right] at hplug
    obtain ⟨rfl, hc⟩ := Prod.mk.inj hplug
    let d := w h (.right Γ₁ c) X (by simp [hc])
    exact MaeharaInterpData.mkOfVars d.formula d.derivLeft
      (by rw [SeqCtx.plug_right]; exact hlift (by simpa [SeqCtx.plug_right] using d.derivCtx))
      fun pol a ha =>
        let ⟨h1, h2⟩ := d.vars_sub pol ha
        ⟨h1, by
          cases h with
          | fSort =>
            simp only [SeqCtx.vars_right_fSort, Struct.vars_form, Set.mem_union] at h2 ⊢
            exact h2.elim (fun hm => Or.inl (hvars pol.opp hm)) Or.inr
          | gSort =>
            simp only [SeqCtx.vars_right_gSort, Struct.vars_form, Set.mem_union] at h2 ⊢
            exact h2.elim (fun hm => Or.inl (hvars pol hm)) Or.inr⟩

private def maehara_right_intro {Γ : Struct sig α .fSort} {Δ₁ : Struct sig α .gSort}
    {A₂ : Formula sig α}
    (hlift : ∀ {Γ' : Struct sig α .fSort},
      CutFreeDeriv sig RSet α (Γ', Δ₁) → CutFreeDeriv sig RSet α (Γ', .form .gSort A₂))
    (hvars : ∀ pol, Δ₁.vars pol ⊆ A₂.vars pol)
    (w : MaeharaWitness sig RSet (Γ, Δ₁)) :
    MaeharaWitness sig RSet (Γ, .form .gSort A₂) := fun h C X hplug =>
  match h, C, X, hplug with
  | h, .left c Δ', X, hplug => by
    simp only [SeqCtx.plug_left] at hplug
    obtain ⟨hc, rfl⟩ := Prod.mk.inj hplug
    let d := w h (.left c Δ₁) X (by simp [hc])
    exact MaeharaInterpData.mkOfVars d.formula d.derivLeft
      (by rw [SeqCtx.plug_left]; exact hlift (by simpa [SeqCtx.plug_left] using d.derivCtx))
      fun pol a ha =>
        let ⟨h1, h2⟩ := d.vars_sub pol ha
        ⟨h1, by
          cases h with
          | fSort =>
            simp only [SeqCtx.vars_left_fSort, Struct.vars_form, Set.mem_union] at h2 ⊢
            exact h2.elim Or.inl (fun hm => Or.inr (hvars pol hm))
          | gSort =>
            simp only [SeqCtx.vars_left_gSort, Struct.vars_form, Set.mem_union] at h2 ⊢
            exact h2.elim Or.inl (fun hm => Or.inr (hvars pol.opp hm))⟩
  | _, .right Γ' .hole, X, hplug => by
    simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    let d := w .gSort (.right Γ' .hole) Δ₁ (by simp)
    exact MaeharaInterpData.mkOfVars d.formula (hlift d.derivLeft) d.derivCtx fun pol a ha =>
      let ⟨h1, h2⟩ := d.vars_sub pol ha
      ⟨by simpa [Struct.vars_form] using hvars pol h1, h2⟩
  | _, .right _ (.op _ _ _ _), _, hplug => by simp [SeqCtx.plug_right, Ctx.plug_op] at hplug

/-- Constructive Maehara witness for the atomic identity axiom `idAtom`. -/
def maehara_idAtom (a : α) :
    MaeharaWitness sig RSet (.form .fSort (.atom a), .form .gSort (.atom a)) := fun h C X hplug =>
  match h, C, X, hplug with
  | _, .left .hole Δ', X, hplug => by
    simp only [SeqCtx.plug_left, Ctx.plug_hole] at hplug
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (.atom a) (.idAtom a)
      (by simp only [SeqCtx.plug_left, Ctx.plug_hole]; exact .idAtom a)
      fun pol => by simp [SeqCtx.vars_left_fSort]
  | _, .left (.op _ _ _ _) _, _, hplug => by simp [SeqCtx.plug_left, Ctx.plug_op] at hplug
  | _, .right Γ' .hole, X, hplug => by
    simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (.atom a) (.idAtom a)
      (by simp only [SeqCtx.plug_right, Ctx.plug_hole]; exact .idAtom a)
      fun pol => by simp [SeqCtx.vars_right_gSort]
  | _, .right _ (.op _ _ _ _), _, hplug => by simp [SeqCtx.plug_right, Ctx.plug_op] at hplug

/-- Constructive Maehara witness for the right top axiom `topR`. -/
def maehara_topR (Γ : Struct sig α .fSort) :
    MaeharaWitness sig RSet (Γ, .form .gSort .top) := fun h C X hplug =>
  match h, C, X, hplug with
  | h, .left c Δ', X, hplug => by
    simp only [SeqCtx.plug_left] at hplug; obtain ⟨_, rfl⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (sortUnit h) (cutFree_sortUnit X)
      (by rw [SeqCtx.plug_left]; exact .topR _) fun _ => by simp
  | _, .right Γ' .hole, X, hplug => by
    simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars .top (.topR _)
      (by simp only [SeqCtx.plug_right, Ctx.plug_hole]; exact .topR Γ') fun _ => by simp
  | _, .right _ (.op _ _ _ _), _, hplug => by simp [SeqCtx.plug_right, Ctx.plug_op] at hplug

/-- Constructive Maehara witness for the left bottom axiom `botL`. -/
def maehara_botL (Δ : Struct sig α .gSort) :
    MaeharaWitness sig RSet (.form .fSort .bot, Δ) := fun h C X hplug =>
  match h, C, X, hplug with
  | _, .left .hole Δ', X, hplug => by
    simp only [SeqCtx.plug_left, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars .bot (.botL _)
      (by simp only [SeqCtx.plug_left, Ctx.plug_hole]; exact .botL Δ') fun _ => by simp
  | _, .left (.op _ _ _ _) _, _, hplug => by simp [SeqCtx.plug_left, Ctx.plug_op] at hplug
  | h, .right Γ' c, X, hplug => by
    simp only [SeqCtx.plug_right] at hplug; obtain ⟨rfl, _⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (sortUnit h) (cutFree_sortUnit X)
      (by rw [SeqCtx.plug_right]; exact .botL _) fun _ => by simp

/-- Constructive Maehara witness preservation for structural left weakening `topHatW`. -/
def maehara_topHatW (Γ : Struct sig α .fSort) {Δ : Struct sig α .gSort}
    (dPrem : CutFreeDeriv sig RSet α (.topHat, Δ))
    (w : MaeharaWitness sig RSet (.topHat, Δ)) :
    MaeharaWitness sig RSet (Γ, Δ) := fun h C X hplug =>
  match h, C, X, hplug with
  | h, .left c Δ', X, hplug => by
    simp only [SeqCtx.plug_left] at hplug; obtain ⟨_, rfl⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (sortUnit h) (cutFree_sortUnit X)
      (by rw [SeqCtx.plug_left]; exact .topHatW _ dPrem) fun _ => by simp
  | h, .right Γ' c, X, hplug => by
    simp only [SeqCtx.plug_right] at hplug; obtain ⟨hΓ, hc⟩ := Prod.mk.inj hplug; subst hΓ
    let d := w h (.right .topHat c) X (by simp [hc])
    exact MaeharaInterpData.mkOfVars d.formula d.derivLeft
      (by rw [SeqCtx.plug_right]; exact .topHatW Γ' (by simpa [SeqCtx.plug_right] using d.derivCtx))
      fun pol a ha =>
        let ⟨h1, h2⟩ := d.vars_sub pol ha
        ⟨h1, by
          cases h with
          | fSort =>
            simp only [SeqCtx.vars_right_fSort, Struct.vars_topHat, Set.empty_union,
              Set.mem_union] at h2 ⊢
            exact Or.inr h2
          | gSort =>
            simp only [SeqCtx.vars_right_gSort, Struct.vars_topHat, Set.empty_union,
              Set.mem_union] at h2 ⊢
            exact Or.inr h2⟩

/-- Constructive Maehara witness preservation for structural right weakening `botCheckW`. -/
def maehara_botCheckW {Γ : Struct sig α .fSort} (Δ : Struct sig α .gSort)
    (dPrem : CutFreeDeriv sig RSet α (Γ, .botCheck))
    (w : MaeharaWitness sig RSet (Γ, .botCheck)) :
    MaeharaWitness sig RSet (Γ, Δ) := fun h C X hplug =>
  match h, C, X, hplug with
  | h, .left c Δ', X, hplug => by
    simp only [SeqCtx.plug_left] at hplug; obtain ⟨hc, hΔ⟩ := Prod.mk.inj hplug; subst hΔ
    let d := w h (.left c .botCheck) X (by simp [hc])
    exact MaeharaInterpData.mkOfVars d.formula d.derivLeft
      (by rw [SeqCtx.plug_left]; exact .botCheckW Δ' (by simpa [SeqCtx.plug_left] using d.derivCtx))
      fun pol a ha =>
        let ⟨h1, h2⟩ := d.vars_sub pol ha
        ⟨h1, by
          cases h with
          | fSort =>
            simp only [SeqCtx.vars_left_fSort, Struct.vars_botCheck, Set.union_empty,
              Set.mem_union] at h2 ⊢
            exact Or.inl h2
          | gSort =>
            simp only [SeqCtx.vars_left_gSort, Struct.vars_botCheck, Set.union_empty,
              Set.mem_union] at h2 ⊢
            exact Or.inl h2⟩
  | h, .right Γ' c, X, hplug => by
    simp only [SeqCtx.plug_right] at hplug; obtain ⟨rfl, _⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (sortUnit h) (cutFree_sortUnit X)
      (by rw [SeqCtx.plug_right]; exact .botCheckW _ dPrem) fun _ => by simp

/-- Constructive Maehara witness preservation for `topL`. -/
def maehara_topL {Δ : Struct sig α .gSort} (w : MaeharaWitness sig RSet (.topHat, Δ)) :
    MaeharaWitness sig RSet (.form .fSort .top, Δ) :=
  maehara_left_intro (fun d => .topL d) (fun _ => by simp) w

/-- Constructive Maehara witness preservation for `botR`. -/
def maehara_botR {Γ : Struct sig α .fSort} (w : MaeharaWitness sig RSet (Γ, .botCheck)) :
    MaeharaWitness sig RSet (Γ, .form .gSort .bot) :=
  maehara_right_intro (fun d => .botR d) (fun _ => by simp) w

/-- Constructive Maehara witness preservation for `andL₁`. -/
def maehara_andL₁ {A : Formula sig α} (B : Formula sig α) {Δ : Struct sig α .gSort}
    (w : MaeharaWitness sig RSet (.form .fSort A, Δ)) :
    MaeharaWitness sig RSet (.form .fSort (.and A B), Δ) :=
  maehara_left_intro (fun d => .andL₁ B d) (fun _ _ ha => by
    simp only [Struct.vars_form, Formula.vars_and, Set.mem_union] at ha ⊢; exact Or.inl ha) w

/-- Constructive Maehara witness preservation for `andL₂`. -/
def maehara_andL₂ (A : Formula sig α) {B : Formula sig α} {Δ : Struct sig α .gSort}
    (w : MaeharaWitness sig RSet (.form .fSort B, Δ)) :
    MaeharaWitness sig RSet (.form .fSort (.and A B), Δ) :=
  maehara_left_intro (fun d => .andL₂ A d) (fun _ _ ha => by
    simp only [Struct.vars_form, Formula.vars_and, Set.mem_union] at ha ⊢; exact Or.inr ha) w

/-- Constructive Maehara witness preservation for `orR₁`. -/
def maehara_orR₁ {Γ : Struct sig α .fSort} {A : Formula sig α} (B : Formula sig α)
    (w : MaeharaWitness sig RSet (Γ, .form .gSort A)) :
    MaeharaWitness sig RSet (Γ, .form .gSort (.or A B)) :=
  maehara_right_intro (fun d => .orR₁ B d) (fun _ _ ha => by
    simp only [Struct.vars_form, Formula.vars_or, Set.mem_union] at ha ⊢; exact Or.inl ha) w

/-- Constructive Maehara witness preservation for `orR₂`. -/
def maehara_orR₂ {Γ : Struct sig α .fSort} (A : Formula sig α) {B : Formula sig α}
    (w : MaeharaWitness sig RSet (Γ, .form .gSort B)) :
    MaeharaWitness sig RSet (Γ, .form .gSort (.or A B)) :=
  maehara_right_intro (fun d => .orR₂ A d) (fun _ _ ha => by
    simp only [Struct.vars_form, Formula.vars_or, Set.mem_union] at ha ⊢; exact Or.inr ha) w

/-- Constructive Maehara witness preservation for `fL`. -/
def maehara_fL (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
    {Δ : Struct sig α .gSort}
    (w : MaeharaWitness sig RSet
      (.op (.prim f) (fun i => .form (SortTag.fSort.act (sig.ot f i)) (A i)), Δ)) :
    MaeharaWitness sig RSet (.form .fSort (.app f A), Δ) :=
  maehara_left_intro (fun d => .fL f A d) (fun pol =>
    le_of_eq ((Struct.vars_op pol (.prim f) (fun i => .form _ (A i))).trans (by
      simp [Struct.vars_form, Formula.vars_app]))) w

/-- Constructive Maehara witness preservation for `gR`. -/
def maehara_gR (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
    {Γ : Struct sig α .fSort}
    (w : MaeharaWitness sig RSet
      (Γ, .op (.prim g) (fun i => .form (SortTag.gSort.act (sig.ot g i)) (A i)))) :
    MaeharaWitness sig RSet (Γ, .form .gSort (.app g A)) :=
  maehara_right_intro (fun d => .gR g A d) (fun pol =>
    le_of_eq ((Struct.vars_op pol (.prim g) (fun i => .form _ (A i))).trans (by
      simp [Struct.vars_form, Formula.vars_app]))) w

/-- Constructive Maehara witness preservation for `andR`. -/
noncomputable def maehara_andR {Γ : Struct sig α .fSort} {A B : Formula sig α}
    (w₁ : MaeharaWitness sig RSet (Γ, .form .gSort A))
    (w₂ : MaeharaWitness sig RSet (Γ, .form .gSort B)) :
    MaeharaWitness sig RSet (Γ, .form .gSort (.and A B)) := fun h C X hplug =>
  match h, C, X, hplug with
  | h, .left c Δ', X, hplug => by
    simp only [SeqCtx.plug_left] at hplug; obtain ⟨hc, rfl⟩ := Prod.mk.inj hplug
    let d₁ := w₁ h (.left c (.form .gSort A)) X (by simp [hc])
    let d₂ := w₂ h (.left c (.form .gSort B)) X (by simp [hc])
    exact MaeharaInterpData.mkOfVars (sortJoin h d₁.formula d₂.formula)
      (cutFree_sortJoin_left d₁.derivLeft d₂.derivLeft)
      (by
        rw [SeqCtx.plug_left]
        exact .andR
          (by simpa [SeqCtx.plug_left] using
            cutFree_sortJoin_ctx₁ (.left c (.form .gSort A)) d₂.formula d₁.derivCtx)
          (by simpa [SeqCtx.plug_left] using
            cutFree_sortJoin_ctx₂ (.left c (.form .gSort B)) d₁.formula d₂.derivCtx))
      fun pol a ha => by
        simp only [sortJoin_vars, Set.mem_union] at ha
        rcases ha with ha | ha
        · have ⟨h1, h2⟩ := d₁.vars_sub pol ha
          exact ⟨h1, by
            cases h <;> simp [SeqCtx.vars_left_fSort, SeqCtx.vars_left_gSort] at h2 ⊢ <;> tauto⟩
        · have ⟨h1, h2⟩ := d₂.vars_sub pol ha
          exact ⟨h1, by
            cases h <;> simp [SeqCtx.vars_left_fSort, SeqCtx.vars_left_gSort] at h2 ⊢ <;> tauto⟩
  | _, .right Γ' .hole, X, hplug => by
    simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    let d₁ := w₁ .gSort (.right Γ' .hole) (.form .gSort A) (by simp)
    let d₂ := w₂ .gSort (.right Γ' .hole) (.form .gSort B) (by simp)
    exact MaeharaInterpData.mkOfVars (.and d₁.formula d₂.formula)
      (.andR (.andL₁ d₂.formula d₁.derivLeft) (.andL₂ d₁.formula d₂.derivLeft))
      (by simp only [SeqCtx.plug_right, Ctx.plug_hole]
          exact .andR (by simpa using d₁.derivCtx) (by simpa using d₂.derivCtx))
      fun pol a ha => by
        simp only [Formula.vars_and, Set.mem_union] at ha
        rcases ha with ha | ha
        · have ⟨h1, h2⟩ := d₁.vars_sub pol ha
          exact ⟨by
            simp only [Struct.vars_form, Formula.vars_and, Set.mem_union] at h1 ⊢
            exact Or.inl h1, h2⟩
        · have ⟨h1, h2⟩ := d₂.vars_sub pol ha
          exact ⟨by
            simp only [Struct.vars_form, Formula.vars_and, Set.mem_union] at h1 ⊢
            exact Or.inr h1, h2⟩
  | _, .right _ (.op _ _ _ _), _, hplug => by simp [SeqCtx.plug_right, Ctx.plug_op] at hplug

/-- Constructive Maehara witness preservation for `orL`. -/
noncomputable def maehara_orL {A B : Formula sig α} {Δ : Struct sig α .gSort}
    (w₁ : MaeharaWitness sig RSet (.form .fSort A, Δ))
    (w₂ : MaeharaWitness sig RSet (.form .fSort B, Δ)) :
    MaeharaWitness sig RSet (.form .fSort (.or A B), Δ) := fun h C X hplug =>
  match h, C, X, hplug with
  | _, .left .hole Δ', X, hplug => by
    simp only [SeqCtx.plug_left, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    let d₁ := w₁ .fSort (.left .hole Δ') (.form .fSort A) (by simp)
    let d₂ := w₂ .fSort (.left .hole Δ') (.form .fSort B) (by simp)
    exact MaeharaInterpData.mkOfVars (.or d₁.formula d₂.formula)
      (.orL (.orR₁ d₂.formula d₁.derivLeft) (.orR₂ d₁.formula d₂.derivLeft))
      (by simp only [SeqCtx.plug_left, Ctx.plug_hole]
          exact .orL (by simpa using d₁.derivCtx) (by simpa using d₂.derivCtx))
      fun pol a ha => by
        simp only [Formula.vars_or, Set.mem_union] at ha
        rcases ha with ha | ha
        · have ⟨h1, h2⟩ := d₁.vars_sub pol ha
          exact ⟨by
            simp only [Struct.vars_form, Formula.vars_or, Set.mem_union] at h1 ⊢
            exact Or.inl h1, h2⟩
        · have ⟨h1, h2⟩ := d₂.vars_sub pol ha
          exact ⟨by
            simp only [Struct.vars_form, Formula.vars_or, Set.mem_union] at h1 ⊢
            exact Or.inr h1, h2⟩
  | _, .left (.op _ _ _ _) _, _, hplug => by simp [SeqCtx.plug_left, Ctx.plug_op] at hplug
  | h, .right Γ' c, X, hplug => by
    simp only [SeqCtx.plug_right] at hplug; obtain ⟨rfl, hc⟩ := Prod.mk.inj hplug
    let d₁ := w₁ h (.right (.form .fSort A) c) X (by simp [hc])
    let d₂ := w₂ h (.right (.form .fSort B) c) X (by simp [hc])
    exact MaeharaInterpData.mkOfVars (sortJoin h d₁.formula d₂.formula)
      (cutFree_sortJoin_left d₁.derivLeft d₂.derivLeft)
      (by
        rw [SeqCtx.plug_right]
        exact .orL
          (by simpa [SeqCtx.plug_right] using
            cutFree_sortJoin_ctx₁ (.right (.form .fSort A) c) d₂.formula d₁.derivCtx)
          (by simpa [SeqCtx.plug_right] using
            cutFree_sortJoin_ctx₂ (.right (.form .fSort B) c) d₁.formula d₂.derivCtx))
      fun pol a ha => by
        simp only [sortJoin_vars, Set.mem_union] at ha
        rcases ha with ha | ha
        · have ⟨h1, h2⟩ := d₁.vars_sub pol ha
          exact ⟨h1, by
            cases h <;> simp [SeqCtx.vars_right_fSort, SeqCtx.vars_right_gSort] at h2 ⊢ <;> tauto⟩
        · have ⟨h1, h2⟩ := d₂.vars_sub pol ha
          exact ⟨h1, by
            cases h <;> simp [SeqCtx.vars_right_fSort, SeqCtx.vars_right_gSort] at h2 ⊢ <;> tauto⟩

/-- Constructive Maehara witness preservation for `fR`. -/
noncomputable def maehara_fR (f : sig.Op .fSort) (A : Fin (sig.arity f) → Formula sig α)
    (Ξ : (i : Fin (sig.arity f)) → Struct sig α (SortTag.fSort.act (sig.ot f i)))
    (ds : (i : Fin (sig.arity f)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i)))
    (ws : (i : Fin (sig.arity f)) → MaeharaWitness sig RSet (mkFormulaSeq (Ξ i) (A i))) :
    MaeharaWitness sig RSet (.op (.prim f) Ξ, .form .gSort (.app f A)) :=
  let σData : (i : Fin (sig.arity f)) →
      MaeharaInterpData sig RSet
        (mkHoleCtx (.form (SortTag.fSort.act (sig.ot f i)).flip (A i))) (Ξ i) :=
    fun i => ws i _ (mkHoleCtx (.form _ (A i))) (Ξ i) (by rw [mkHoleCtx_plug, mkFormulaSeq_eq])
  let σ : Fin (sig.arity f) → Formula sig α := fun i => (σData i).formula
  let dAppLeft : CutFreeDeriv sig RSet α (.op (.prim f) Ξ, .form .gSort (.app f σ)) :=
    .fR f σ Ξ fun i => (σData i).derivLeft
  let dAppRight : CutFreeDeriv sig RSet α (.form .fSort (.app f σ), .form .gSort (.app f A)) :=
    .fL f σ (.fR f A (fun i => .form _ (σ i)) fun i => by
      simpa only [mkHoleCtx_plug, mkFormulaSeq_eq] using (σData i).derivCtx)
  have hAppVars : ∀ pol,
      (Formula.app f σ).vars pol ⊆
        (Struct.op (.prim f) Ξ).vars pol ∩ (Formula.app f A).vars pol := fun pol a ha => by
    rw [Struct.vars_op pol (.prim f) Ξ]
    simp only [Formula.vars_app, Set.mem_inter_iff, Set.mem_iUnion] at ha ⊢
    rcases ha with ⟨i, hi⟩
    have ⟨h1, h2⟩ := (σData i).vars_sub (pol.mul (sig.ot f i)) hi
    simp only [mkHoleCtx_vars, Struct.vars_form] at h2
    exact ⟨⟨i, h1⟩, ⟨i, h2⟩⟩
  fun h C X hplug =>
    match h, C, X, hplug with
    | _, .left .hole Δ', X, hplug => by
      simp only [SeqCtx.plug_left, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
      exact MaeharaInterpData.mkOfVars (.app f σ) dAppLeft
        (by simp only [SeqCtx.plug_left, Ctx.plug_hole]; exact dAppRight)
        fun pol => by simpa [SeqCtx.vars_left_fSort] using hAppVars pol
    | h, .left (.op o k rest sub) Δ', X, hplug => by
      simp only [SeqCtx.plug_left] at hplug
      obtain ⟨hc, rfl⟩ := Prod.mk.inj hplug
      obtain rfl := eq_op_of_plug_op hc
      let k' : Fin (sig.arity f) := k
      let sub' : Ctx sig α h (SortTag.fSort.act (sig.ot f k')) := sub
      let Ck := seqCtxComp (mkHoleCtx (.form (SortTag.fSort.act (sig.ot f k')).flip (A k'))) sub'
      have hsub'_X : sub'.plug X = Ξ k' := plug_op_prim_at_k (k := k') (sub := sub') hc
      let d := ws k' h Ck X (by
        dsimp only [Ck]; rw [seqCtxComp_plug, mkHoleCtx_plug, hsub'_X, mkFormulaSeq_eq])
      refine MaeharaInterpData.mkOfVars d.formula d.derivLeft ?_ fun pol a ha => ?_
      · rw [SeqCtx.plug_left, plug_op_prim_replace (k := k') (sub := sub') hc (.form h d.formula)]
        refine .fR f A _ fun i => ?_
        change CutFreeDeriv sig RSet α
          (mkFormulaSeq (if hi : i = k' then hi ▸ sub'.plug (.form h d.formula) else Ξ i) (A i))
        split_ifs
        · rename_i hik; cases hik
          have hd := d.derivCtx
          dsimp only [Ck] at hd
          rw [seqCtxComp_plug, mkHoleCtx_plug] at hd
          exact hd
        · exact ds i
      · have ⟨h1, h2⟩ := d.vars_sub pol ha
        refine ⟨h1, ?_⟩
        dsimp only [Ck] at h2
        rw [seqCtxComp_vars, mkHoleCtx_vars, Struct.vars_form] at h2
        have hsub_m : ∀ {p}, a ∈ sub'.vars (p.mul (sig.ot f k')) →
            a ∈ (Ctx.op (.prim f) k rest sub).vars p := fun hm => by
          rw [Ctx.vars_op]; exact Or.inr hm
        have happ_m : ∀ {p}, a ∈ (A k').vars (p.mul (sig.ot f k')) →
            a ∈ (Formula.app f A).vars p := fun hm => by
          rw [Formula.vars_app]; exact Set.mem_iUnion.mpr ⟨k', hm⟩
        cases h <;> cases h_ot : sig.ot f k' <;>
          simp only [SeqCtx.vars_left_fSort, SeqCtx.vars_left_gSort,
            Struct.vars_form, Set.mem_union] at h2 ⊢ <;>
          exact h2.elim (fun hm => Or.inr (happ_m (by simpa [h_ot] using hm)))
            (fun hm => Or.inl (hsub_m (by simpa [h_ot] using hm)))
    | _, .right Γ' .hole, X, hplug => by
      simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
      exact MaeharaInterpData.mkOfVars (.app f σ) dAppRight
        (by simp only [SeqCtx.plug_right, Ctx.plug_hole]; exact dAppLeft)
        fun pol => by simpa [SeqCtx.vars_right_gSort, Set.inter_comm] using hAppVars pol
    | _, .right _ (.op _ _ _ _), _, hplug => by simp [SeqCtx.plug_right, Ctx.plug_op] at hplug

/-- Constructive Maehara witness preservation for `gL`. -/
noncomputable def maehara_gL (g : sig.Op .gSort) (A : Fin (sig.arity g) → Formula sig α)
    (Ξ : (i : Fin (sig.arity g)) → Struct sig α (SortTag.gSort.act (sig.ot g i)))
    (ds : (i : Fin (sig.arity g)) → CutFreeDeriv sig RSet α (mkFormulaSeq (Ξ i) (A i)))
    (ws : (i : Fin (sig.arity g)) → MaeharaWitness sig RSet (mkFormulaSeq (Ξ i) (A i))) :
    MaeharaWitness sig RSet (.form .fSort (.app g A), .op (.prim g) Ξ) :=
  let σData : (i : Fin (sig.arity g)) →
      MaeharaInterpData sig RSet
        (mkHoleCtx (.form (SortTag.gSort.act (sig.ot g i)).flip (A i))) (Ξ i) :=
    fun i => ws i _ (mkHoleCtx (.form _ (A i))) (Ξ i) (by rw [mkHoleCtx_plug, mkFormulaSeq_eq])
  let σ : Fin (sig.arity g) → Formula sig α := fun i => (σData i).formula
  let dAppRight : CutFreeDeriv sig RSet α (.form .fSort (.app g σ), .op (.prim g) Ξ) :=
    .gL g σ Ξ fun i => (σData i).derivLeft
  let dAppLeft : CutFreeDeriv sig RSet α (.form .fSort (.app g A), .form .gSort (.app g σ)) :=
    .gR g σ (.gL g A (fun i => .form _ (σ i)) fun i => by
      simpa only [mkHoleCtx_plug, mkFormulaSeq_eq] using (σData i).derivCtx)
  have hAppVars : ∀ pol,
      (Formula.app g σ).vars pol ⊆
        (Formula.app g A).vars pol ∩ (Struct.op (.prim g) Ξ).vars pol := fun pol a ha => by
    rw [Struct.vars_op pol (.prim g) Ξ]
    simp only [Formula.vars_app, Set.mem_inter_iff, Set.mem_iUnion] at ha ⊢
    rcases ha with ⟨i, hi⟩
    have ⟨h1, h2⟩ := (σData i).vars_sub (pol.mul (sig.ot g i)) hi
    simp only [mkHoleCtx_vars, Struct.vars_form] at h2
    exact ⟨⟨i, h2⟩, ⟨i, h1⟩⟩
  fun h C X hplug =>
    match h, C, X, hplug with
    | _, .left .hole Δ', X, hplug => by
      simp only [SeqCtx.plug_left, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
      exact MaeharaInterpData.mkOfVars (.app g σ) dAppLeft
        (by simp only [SeqCtx.plug_left, Ctx.plug_hole]; exact dAppRight)
        fun pol => by simpa [SeqCtx.vars_left_fSort] using hAppVars pol
    | _, .left (.op _ _ _ _) _, _, hplug => by simp [SeqCtx.plug_left, Ctx.plug_op] at hplug
    | _, .right Γ' .hole, X, hplug => by
      simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
      exact MaeharaInterpData.mkOfVars (.app g σ) dAppRight
        (by simp only [SeqCtx.plug_right, Ctx.plug_hole]; exact dAppLeft)
        fun pol => by simpa [SeqCtx.vars_right_gSort, Set.inter_comm] using hAppVars pol
    | h, .right Γ' (.op o k rest sub), X, hplug => by
      simp only [SeqCtx.plug_right] at hplug
      obtain ⟨rfl, hc⟩ := Prod.mk.inj hplug
      obtain rfl := eq_op_of_plug_op hc
      let k' : Fin (sig.arity g) := k
      let sub' : Ctx sig α h (SortTag.gSort.act (sig.ot g k')) := sub
      let Ck := seqCtxComp (mkHoleCtx (.form (SortTag.gSort.act (sig.ot g k')).flip (A k'))) sub'
      have hsub'_X : sub'.plug X = Ξ k' := plug_op_prim_at_k (k := k') (sub := sub') hc
      let d := ws k' h Ck X (by
        dsimp only [Ck]; rw [seqCtxComp_plug, mkHoleCtx_plug, hsub'_X, mkFormulaSeq_eq])
      refine MaeharaInterpData.mkOfVars d.formula d.derivLeft ?_ fun pol a ha => ?_
      · rw [SeqCtx.plug_right, plug_op_prim_replace (k := k') (sub := sub') hc (.form h d.formula)]
        refine .gL g A _ fun i => ?_
        change CutFreeDeriv sig RSet α
          (mkFormulaSeq (if hi : i = k' then hi ▸ sub'.plug (.form h d.formula) else Ξ i) (A i))
        split_ifs
        · rename_i hik; cases hik
          have hd := d.derivCtx
          dsimp only [Ck] at hd
          rw [seqCtxComp_plug, mkHoleCtx_plug] at hd
          exact hd
        · exact ds i
      · have ⟨h1, h2⟩ := d.vars_sub pol ha
        refine ⟨h1, ?_⟩
        dsimp only [Ck] at h2
        rw [seqCtxComp_vars, mkHoleCtx_vars, Struct.vars_form] at h2
        have hsub_m : ∀ {p}, a ∈ sub'.vars (p.mul (sig.ot g k')) →
            a ∈ (Ctx.op (.prim g) k rest sub).vars p := fun hm => by
          rw [Ctx.vars_op]; exact Or.inr hm
        have happ_m : ∀ {p}, a ∈ (A k').vars (p.mul (sig.ot g k')) →
            a ∈ (Formula.app g A).vars p := fun hm => by
          rw [Formula.vars_app]; exact Set.mem_iUnion.mpr ⟨k', hm⟩
        cases h <;> cases h_ot : sig.ot g k' <;>
          simp only [SeqCtx.vars_right_fSort, SeqCtx.vars_right_gSort,
            Struct.vars_form, Set.mem_union] at h2 ⊢ <;>
          exact h2.elim (fun hm => Or.inl (happ_m (by simpa [h_ot] using hm)))
            (fun hm => Or.inr (hsub_m (by simpa [h_ot] using hm)))

private def orientedSeq_ctx_split {h t : SortTag} (C : SeqCtx sig α h) (X : Struct sig α h)
    (A : Struct sig α t) (B : Struct sig α t.flip)
    (hplug : C.plug X = mkOrientedSeq A B) :
    PSum { c : Ctx sig α h t // C = mkOrientedCtxLeft c B ∧ c.plug X = A }
         { c : Ctx sig α h t.flip // C = mkOrientedCtxRight A c ∧ c.plug X = B } :=
  match t, C, A, B, hplug with
  | .fSort, .left c Δ', A, B, hplug =>
    .inl ⟨c, by
      simp only [SeqCtx.plug_left] at hplug
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hplug; exact ⟨(mkOrientedCtxLeft_fSort c Δ').symm, h1⟩⟩
  | .fSort, .right Γ' c, A, B, hplug =>
    .inr ⟨c, by
      simp only [SeqCtx.plug_right] at hplug
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hplug; exact ⟨(mkOrientedCtxRight_fSort Γ' c).symm, h2⟩⟩
  | .gSort, .left c Δ', A, B, hplug =>
    .inr ⟨c, by
      simp only [SeqCtx.plug_left] at hplug
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hplug; exact ⟨(mkOrientedCtxRight_gSort Δ' c).symm, h1⟩⟩
  | .gSort, .right Γ' c, A, B, hplug =>
    .inl ⟨c, by
      simp only [SeqCtx.plug_right] at hplug
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hplug; exact ⟨(mkOrientedCtxLeft_gSort c Γ').symm, h2⟩⟩

private theorem resStructOp_act_ot_self {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (j : Fin (sig.resStructOp o k).arity) (hjk : j.cast (sig.resStructOp_arity o k) = k) :
    (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j) = s.flip := by
  have hot := sig.resStructOp_ot o k (j.cast (sig.resStructOp_arity o k))
  rw [Fin.cast_cast, Fin.cast_eq_self] at hot
  rw [hot, hjk, OrderType.act_resOT_self]

private theorem resStructOp_act_ot_ne {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (j : Fin (sig.resStructOp o k).arity) (hjk : j.cast (sig.resStructOp_arity o k) ≠ k) :
    (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j) =
      s.act (sig.ot o (j.cast (sig.resStructOp_arity o k))) := by
  have hot := sig.resStructOp_ot o k (j.cast (sig.resStructOp_arity o k))
  rw [Fin.cast_cast, Fin.cast_eq_self] at hot
  rw [hot, OrderType.act_resOT_ne s (sig.ot o) hjk]

private theorem op_resArgs_update_self {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y Y' : Struct sig α s.flip)
    (j : Fin (sig.resStructOp o k).arity) (hjk : j.cast (sig.resStructOp_arity o k) = k)
    (rest : (i : Fin (sig.resStructOp o k).arity) → i ≠ j →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i)))
    (hrest : ∀ i (hi : i ≠ j), rest i hi = resArgs o k args Y i)
    (W : Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j)))
    (hW : HEq W Y') :
    Struct.op (sig.resStructOp o k) (resArgs o k args Y') =
      Struct.op (sig.resStructOp o k) (fun i => if hi : i = j then hi ▸ W else rest i hi) := by
  refine Struct.op_congr rfl fun i l hil => ?_
  obtain rfl : i = l := Fin.ext hil
  split_ifs with hij
  · subst hij; exact (resArgs_heq_self o k args Y' i (congrArg Fin.val hjk)).trans hW.symm
  · have hne : i.val ≠ k.val := fun hv => hij (Fin.ext (hv.trans (congrArg Fin.val hjk).symm))
    rw [hrest i hij]
    exact (resArgs_heq_ne o k args Y' i hne).trans (resArgs_heq_ne o k args Y i hne).symm

private theorem op_resArgs_update_ne {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip)
    (j : Fin (sig.resStructOp o k).arity) (hjk : j.cast (sig.resStructOp_arity o k) ≠ k)
    (rest : (i : Fin (sig.resStructOp o k).arity) → i ≠ j →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i)))
    (hrest : ∀ i (hi : i ≠ j), rest i hi = resArgs o k args Y i)
    (W : Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j)))
    (V : Struct sig α (s.act (sig.ot o (j.cast (sig.resStructOp_arity o k)))))
    (hWV : HEq W V) :
    Struct.op (sig.resStructOp o k)
        (resArgs o k (fun i => if hi : i = j.cast (sig.resStructOp_arity o k) then
          hi ▸ V else args i) Y) =
      Struct.op (sig.resStructOp o k) (fun i => if hi : i = j then hi ▸ W else rest i hi) := by
  let j' := j.cast (sig.resStructOp_arity o k)
  let args' : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
    fun i => if hi : i = j' then hi ▸ V else args i
  refine Struct.op_congr rfl fun i l hil => ?_
  obtain rfl : i = l := Fin.ext hil
  split_ifs with hij
  · subst hij
    have h1 := resArgs_heq_ne o k args' Y i fun hv => hjk (Fin.ext hv)
    have h2 : args' (i.cast (sig.resStructOp_arity o k)) = V := by simp [args', j']
    rw [h2] at h1; exact h1.trans hWV.symm
  · rw [hrest i hij]
    by_cases hik : i.val = k.val
    · exact (resArgs_heq_self o k args' Y i hik).trans (resArgs_heq_self o k args Y i hik).symm
    · have hij' : i.cast (sig.resStructOp_arity o k) ≠ j' := fun h =>
        hij (Fin.ext (by simpa [j'] using congrArg Fin.val h))
      have h1 := resArgs_heq_ne o k args' Y i hik
      have h2 : args' (i.cast (sig.resStructOp_arity o k)) =
          args (i.cast (sig.resStructOp_arity o k)) := by simp [args', hij']
      rw [h2] at h1; exact h1.trans (resArgs_heq_ne o k args Y i hik).symm

/-- Constructive Maehara witness preservation for a forward display step `DisplayStep.fwd`. -/
noncomputable def maehara_display_fwd {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip)
    (w : MaeharaWitness sig RSet (mkOrientedSeq (.op (.prim o) args) Y)) :
    MaeharaWitness sig RSet
      (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y))) :=
  fun h C₂ X hplug =>
    match orientedSeq_ctx_split C₂ X (args k)
        (.op (sig.resStructOp o k) (resArgs o k args Y)) hplug with
    | .inl ⟨c, hC, hc⟩ => by
      subst hC
      let C₁ := mkOrientedCtxLeft (mkPrimOpCtx o k args c) Y
      have hplug₁ : C₁.plug X = mkOrientedSeq (.op (.prim o) args) Y := by
        simp only [C₁, mkOrientedCtxLeft_plug, plug_mkPrimOpCtx]
        exact congrArg (fun S => mkOrientedSeq S Y) (op_prim_update_eq_self o k args (c.plug X) hc)
      refine maeharaInterpData_of_ctx_displayEquiv (C₁ := C₁) (fun Z => ?_) (w h C₁ X hplug₁)
      let argsZ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
        fun i => if hi : i = k then hi ▸ c.plug Z else args i
      have hstepZ := DisplayStep.fwd o k argsZ Y
      rw [resArgs_congr o k (args₂ := args) (fun i hi => by simp [argsZ, hi]) Y,
        show argsZ k = c.plug Z by simp [argsZ]] at hstepZ
      have heq₁ : C₁.plug Z = mkOrientedSeq (.op (.prim o) argsZ) Y := by
        simp only [C₁, mkOrientedCtxLeft_plug, plug_mkPrimOpCtx, argsZ]; rfl
      rw [heq₁, mkOrientedCtxLeft_plug]
      exact DisplayEquiv.single hstepZ
    | .inr ⟨c, hC, hc⟩ => by
      subst hC
      cases c with
      | hole =>
        rw [Ctx.plug_hole] at hc; subst hc
        let C₁ := mkOrientedCtxLeft (mkPrimOpCtx o k args .hole) Y
        have hplug₁ : C₁.plug (args k) = mkOrientedSeq (.op (.prim o) args) Y := by
          simp only [C₁, mkOrientedCtxLeft_plug, plug_mkPrimOpCtx, Ctx.plug_hole]
          exact congrArg (fun S => mkOrientedSeq S Y) (op_prim_update_eq_self o k args (args k) rfl)
        have hdisp₁ : ∀ Z : Struct sig α (s.act (sig.ot o k)),
            DisplayEquiv sig α (C₁.plug Z)
              (mkOrientedSeq (h := s.act (sig.ot o k)) Z
                (.op (sig.resStructOp o k) (resArgs o k args Y))) := fun Z => by
          let argsZ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
            fun i => if hi : i = k then hi ▸ Z else args i
          have hstepZ := DisplayStep.fwd o k argsZ Y
          rw [resArgs_congr o k (args₂ := args) (fun i hi => by simp [argsZ, hi]) Y,
            show argsZ k = Z by simp [argsZ]] at hstepZ
          have heq₁ : C₁.plug Z = mkOrientedSeq (.op (.prim o) argsZ) Y := by
            simp only [C₁, mkOrientedCtxLeft_plug, plug_mkPrimOpCtx, Ctx.plug_hole, argsZ]; rfl
          rw [heq₁]; exact DisplayEquiv.single hstepZ
        have hdisp₂ : ∀ Z : Struct sig α (s.act (sig.ot o k)).flip,
            DisplayEquiv sig α (mkOrientedSeq (h := s.act (sig.ot o k)) (args k) Z)
              ((mkOrientedCtxRight (args k) .hole).plug Z) := fun Z => by
          rw [mkOrientedCtxRight_plug, Ctx.plug_hole]; exact DisplayEquiv.refl _
        exact maeharaInterpData_swap_flip (t := s.act (sig.ot o k))
          (C₁ := C₁) (C₂ := mkOrientedCtxRight (args k) .hole) hdisp₁ hdisp₂
          (w _ C₁ (args k) hplug₁)
      | op o' j rest sub =>
        obtain rfl := eq_op_of_plug_op hc
        have rest_eq : (fun i => if hi : i = j then hi ▸ sub.plug X else rest i hi) =
            resArgs o k args Y := plug_op_res_inj o k hc
        have hrest : ∀ i (hi : i ≠ j), rest i hi = resArgs o k args Y i := fun i hi => by
          simpa [hi] using congrFun rest_eq i
        have hsubX : sub.plug X = resArgs o k args Y j := by simpa using congrFun rest_eq j
        by_cases hjk : j.cast (sig.resStructOp_arity o k) = k
        · let sub' : Ctx sig α h s.flip := castCtx (resStructOp_act_ot_self o k j hjk) sub
          let C₁ := mkOrientedCtxRight (.op (.prim o) args) sub'
          have hsub'X : sub'.plug X = Y := eq_of_heq
            ((plug_castCtx_heq _ sub X).trans ((heq_of_eq hsubX).trans
              (resArgs_heq_self o k args Y j (congrArg Fin.val hjk))))
          refine maeharaInterpData_of_ctx_displayEquiv (C₁ := C₁) (fun Z => ?_)
            (w h C₁ X (by simp [C₁, hsub'X]))
          have hstepZ := DisplayStep.fwd o k args (sub'.plug Z)
          have heq₂ : (mkOrientedCtxRight (args k) (.op (sig.resStructOp o k) j rest sub)).plug Z =
              mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args (sub'.plug Z))) :=
            (mkOrientedCtxRight_plug_res o k (args k) j rest sub Z).trans
              (congrArg (mkOrientedSeq (args k))
                (op_resArgs_update_self o k args Y (sub'.plug Z) j hjk rest hrest (sub.plug Z)
                  (plug_castCtx_heq _ sub Z).symm).symm)
          rw [heq₂, show C₁.plug Z = mkOrientedSeq (.op (.prim o) args) (sub'.plug Z) by
            simp only [C₁, mkOrientedCtxRight_plug]]
          exact DisplayEquiv.single hstepZ
        · let j' := j.cast (sig.resStructOp_arity o k)
          let sub' : Ctx sig α h (s.act (sig.ot o j')) :=
            castCtx (resStructOp_act_ot_ne o k j hjk) sub
          let C₁ := mkOrientedCtxLeft (mkPrimOpCtx o j' args sub') Y
          have hsub'X : sub'.plug X = args j' := eq_of_heq
            ((plug_castCtx_heq _ sub X).trans ((heq_of_eq hsubX).trans
              (resArgs_heq_ne o k args Y j fun hv => hjk (Fin.ext hv))))
          have hplug₁ : C₁.plug X = mkOrientedSeq (.op (.prim o) args) Y := by
            simp only [C₁, mkOrientedCtxLeft_plug, plug_mkPrimOpCtx]
            exact congrArg (fun S => mkOrientedSeq S Y)
              (op_prim_update_eq_self o j' args (sub'.plug X) hsub'X)
          refine maeharaInterpData_of_ctx_displayEquiv (C₁ := C₁) (fun Z => ?_) (w h C₁ X hplug₁)
          let argsZ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
            fun i => if hi : i = j' then hi ▸ sub'.plug Z else args i
          have hstepZ := DisplayStep.fwd o k argsZ Y
          rw [show argsZ k = args k by simp [argsZ, show k ≠ j' from Ne.symm hjk]] at hstepZ
          have heq₁ : C₁.plug Z = mkOrientedSeq (.op (.prim o) argsZ) Y := by
            simp only [C₁, mkOrientedCtxLeft_plug, plug_mkPrimOpCtx, argsZ]; rfl
          have heq₂ : (mkOrientedCtxRight (args k) (.op (sig.resStructOp o k) j rest sub)).plug Z =
              mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k argsZ Y)) :=
            (mkOrientedCtxRight_plug_res o k (args k) j rest sub Z).trans
              (congrArg (mkOrientedSeq (args k))
                (op_resArgs_update_ne o k args Y j hjk rest hrest (sub.plug Z) (sub'.plug Z)
                  (plug_castCtx_heq _ sub Z).symm).symm)
          rw [heq₁, heq₂]; exact DisplayEquiv.single hstepZ

/-- Constructive Maehara witness preservation for a backward display step `DisplayStep.bwd`. -/
noncomputable def maehara_display_bwd {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip)
    (w : MaeharaWitness sig RSet
      (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)))) :
    MaeharaWitness sig RSet (mkOrientedSeq (.op (.prim o) args) Y) :=
  fun h C₂ X hplug =>
    match orientedSeq_ctx_split C₂ X (.op (.prim o) args) Y hplug with
    | .inl ⟨c, hC, hc⟩ => by
      subst hC
      cases c with
      | hole =>
        rw [Ctx.plug_hole] at hc; subst hc
        let k' : Fin (sig.resStructOp o k).arity := k.cast (sig.resStructOp_arity o k).symm
        have hk' : k'.cast (sig.resStructOp_arity o k) = k := by simp [k']
        let holeCast := castCtx (resStructOp_act_ot_self o k k' hk').symm
          (.hole : Ctx sig α s.flip s.flip)
        let C₁ := mkOrientedCtxRight (args k)
          (.op (sig.resStructOp o k) k' (fun i _ => resArgs o k args Y i) holeCast)
        have hplug₁ : C₁.plug Y =
            mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)) :=
          (mkOrientedCtxRight_plug_res o k (args k) k' (fun i _ => resArgs o k args Y i)
            holeCast Y).trans
            (congrArg (mkOrientedSeq (args k))
              (op_resArgs_update_self o k args Y Y k' hk' (fun i _ => resArgs o k args Y i)
                (fun _ _ => rfl) (holeCast.plug Y)
                (by rw [plug_castCtx, Ctx.plug_hole]; exact cast_heq _ _)).symm)
        have hdisp₁ : ∀ Z : Struct sig α s.flip,
            DisplayEquiv sig α (C₁.plug Z) (mkOrientedSeq (.op (.prim o) args) Z) := fun Z => by
          have heq₁ : C₁.plug Z =
              mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Z)) :=
            (mkOrientedCtxRight_plug_res o k (args k) k' (fun i _ => resArgs o k args Y i)
              holeCast Z).trans
              (congrArg (mkOrientedSeq (args k))
                (op_resArgs_update_self o k args Y Z k' hk' (fun i _ => resArgs o k args Y i)
                  (fun _ _ => rfl) (holeCast.plug Z)
                  (by rw [plug_castCtx, Ctx.plug_hole]; exact cast_heq _ _)).symm)
          rw [heq₁]; exact DisplayEquiv.single (DisplayStep.bwd o k args Z)
        exact maeharaInterpData_swap_of_displayEquiv (h := s) (C₁ := C₁)
          (C₂ := mkOrientedCtxLeft .hole Y) hdisp₁
          (fun Z => by
            simp only [mkOrientedCtxLeft_plug, Ctx.plug_hole]
            exact DisplayEquiv.refl _)
          (w _ C₁ Y hplug₁)
      | op o' j rest sub =>
        obtain rfl := eq_op_of_plug_op hc
        let j₀ : Fin (sig.arity o) := j
        let sub₀ : Ctx sig α h (s.act (sig.ot o j₀)) := sub
        have hsub₀X : sub₀.plug X = args j₀ := plug_op_prim_at_k (k := j₀) (sub := sub₀) hc
        by_cases hjk : j₀ = k
        · subst hjk
          let C₁ := mkOrientedCtxLeft sub₀ (.op (sig.resStructOp o j₀) (resArgs o j₀ args Y))
          refine maeharaInterpData_of_ctx_displayEquiv (C₁ := C₁) (fun Z => ?_)
            (w h C₁ X (by simp [C₁, hsub₀X]))
          let argsZ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
            fun i => if hi : i = j₀ then hi ▸ sub₀.plug Z else args i
          have hstepZ := DisplayStep.bwd o j₀ argsZ Y
          rw [resArgs_congr o j₀ (args₂ := args) (fun i hi => by simp [argsZ, hi]) Y,
            show argsZ j₀ = sub₀.plug Z by simp [argsZ]] at hstepZ
          have heq₂ : (mkOrientedCtxLeft (.op (.prim o) j rest sub) Y).plug Z =
              mkOrientedSeq (.op (.prim o) argsZ) Y := by
            rw [mkOrientedCtxLeft_plug, plug_op_prim_replace (k := j₀) (sub := sub₀) hc Z]; rfl
          rw [heq₂, show C₁.plug Z =
              mkOrientedSeq (sub₀.plug Z) (.op (sig.resStructOp o j₀) (resArgs o j₀ args Y)) by
            simp only [C₁, mkOrientedCtxLeft_plug]]
          exact DisplayEquiv.single hstepZ
        · let j' : Fin (sig.resStructOp o k).arity := j₀.cast (sig.resStructOp_arity o k).symm
          have hj'k : j'.cast (sig.resStructOp_arity o k) ≠ k := by simpa [j'] using hjk
          have hj'eq : j'.cast (sig.resStructOp_arity o k) = j₀ := by simp [j']
          have hs : (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot j') =
              s.act (sig.ot o j₀) := by
            rw [resStructOp_act_ot_ne o k j' hj'k, hj'eq]
          let sub' := castCtx hs.symm sub₀
          let C₁ := mkOrientedCtxRight (args k)
            (.op (sig.resStructOp o k) j' (fun i _ => resArgs o k args Y i) sub')
          have hplug₁ : C₁.plug X =
              mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)) := by
            refine (mkOrientedCtxRight_plug_res o k (args k) j'
              (fun i _ => resArgs o k args Y i) sub' X).trans ?_
            congr 1
            have hheq : HEq (sub'.plug X) (args (j'.cast (sig.resStructOp_arity o k))) := by
              rw [plug_castCtx, hsub₀X, hj'eq]; exact cast_heq _ _
            refine (op_resArgs_update_ne o k args Y j' hj'k (fun i _ => resArgs o k args Y i)
              (fun _ _ => rfl) (sub'.plug X) (args (j'.cast (sig.resStructOp_arity o k)))
              hheq).symm.trans ?_
            congr 1; refine resArgs_congr o k (args₂ := args) (fun i _ => ?_) Y
            split_ifs with hi; · subst hi; rfl
            · rfl
          refine maeharaInterpData_of_ctx_displayEquiv (C₁ := C₁) (fun Z => ?_) (w h C₁ X hplug₁)
          let argsZ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
            fun i => if hi : i = j'.cast (sig.resStructOp_arity o k) then
              hi ▸ (hj'eq ▸ sub₀.plug Z)
            else args i
          have hstepZ := DisplayStep.bwd o k argsZ Y
          rw [show argsZ k = args k by simp [argsZ, Ne.symm hj'k]] at hstepZ
          have hheqZ : HEq (sub'.plug Z) (hj'eq ▸ sub₀.plug Z) := by
            rw [plug_castCtx]
            exact (cast_heq _ _).trans (by cases hj'eq; rfl)
          have heq₁ : C₁.plug Z =
              mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k argsZ Y)) :=
            (mkOrientedCtxRight_plug_res o k (args k) j'
              (fun i _ => resArgs o k args Y i) sub' Z).trans
              (congrArg (mkOrientedSeq (args k))
                (op_resArgs_update_ne o k args Y j' hj'k (fun i _ => resArgs o k args Y i)
                  (fun _ _ => rfl) (sub'.plug Z) (hj'eq ▸ sub₀.plug Z) hheqZ).symm)
          have heq₂ : (mkOrientedCtxLeft (.op (.prim o) j rest sub) Y).plug Z =
              mkOrientedSeq (.op (.prim o) argsZ) Y := by
            rw [mkOrientedCtxLeft_plug, plug_op_prim_replace (k := j₀) (sub := sub₀) hc Z]
            congr 2
          rw [heq₁, heq₂]; exact DisplayEquiv.single hstepZ
    | .inr ⟨c, hC, hc⟩ => by
      subst hC
      let k' : Fin (sig.resStructOp o k).arity := k.cast (sig.resStructOp_arity o k).symm
      have hk' : k'.cast (sig.resStructOp_arity o k) = k := by simp [k']
      let c' := castCtx (resStructOp_act_ot_self o k k' hk').symm c
      let C₁ := mkOrientedCtxRight (args k)
        (.op (sig.resStructOp o k) k' (fun i _ => resArgs o k args Y i) c')
      have hplug₁ : C₁.plug X =
          mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)) :=
        (mkOrientedCtxRight_plug_res o k (args k) k' (fun i _ => resArgs o k args Y i) c' X).trans
          (congrArg (mkOrientedSeq (args k))
            (op_resArgs_update_self o k args Y Y k' hk' (fun i _ => resArgs o k args Y i)
              (fun _ _ => rfl) (c'.plug X) (by rw [plug_castCtx, hc]; exact cast_heq _ _)).symm)
      refine maeharaInterpData_of_ctx_displayEquiv (C₁ := C₁) (fun Z => ?_) (w h C₁ X hplug₁)
      have heq₁ : C₁.plug Z =
          mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args (c.plug Z))) :=
        (mkOrientedCtxRight_plug_res o k (args k) k' (fun i _ => resArgs o k args Y i) c' Z).trans
          (congrArg (mkOrientedSeq (args k))
            (op_resArgs_update_self o k args Y (c.plug Z) k' hk' (fun i _ => resArgs o k args Y i)
              (fun _ _ => rfl) (c'.plug Z) (by rw [plug_castCtx]; exact cast_heq _ _)).symm)
      rw [heq₁, mkOrientedCtxRight_plug]
      exact DisplayEquiv.single (DisplayStep.bwd o k args (c.plug Z))

/-- Maehara witness preservation for any single display step `DisplayStep`. -/
noncomputable def maehara_display {S₁ S₂ : Sequent sig α} (hstep : DisplayStep sig α S₁ S₂)
    (w : MaeharaWitness sig RSet S₁) : MaeharaWitness sig RSet S₂ :=
  Classical.choice (by
    cases hstep with
    | fwd o k args Y => exact ⟨maehara_display_fwd o k args Y w⟩
    | bwd o k args Y => exact ⟨maehara_display_bwd o k args Y w⟩)

end BasicRulePreservation

/-! ### Lemma 3.4: Unconditional Equivalence of Maehara and Display-Closed Lyndon Interpolation -/

/-- Any sequent satisfying `HasMaeharaInterpolant` admits a constructive cut-free `MaeharaWitness`
via cut elimination. -/
noncomputable def maeharaWitness_of_hasMaehara {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (hM : HasMaeharaInterpolant sig RSet S) : MaeharaWitness sig RSet S :=
  fun h C X hplug =>
    Classical.choice (by
      obtain ⟨γ, hγ⟩ := (hasMaeharaInterpolant_iff sig RSet S).mp hM h C X hplug
      obtain ⟨h₁, h₂, hp, hn⟩ := (isMaeharaInterpolantAt_iff sig RSet C X γ).mp hγ
      obtain ⟨d₁⟩ := provable_iff_cutFreeProvable.mp h₁
      obtain ⟨d₂⟩ := provable_iff_cutFreeProvable.mp h₂
      exact ⟨⟨γ, d₁, d₂, hp, hn⟩⟩)

/-- `HasMaeharaInterpolant` is preserved under display equivalence (unconditionally for every
LE-signature). -/
theorem hasMaehara_of_displayEquiv {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S₁ S₂ : Sequent sig α}
    (h : DisplayEquiv sig α S₁ S₂) (hM : HasMaeharaInterpolant sig RSet S₁) :
    HasMaeharaInterpolant sig RSet S₂ := by
  rw [displayEquiv_def] at h
  induction h with
  | refl => exact hM
  | tail _ hstep ih =>
    exact (maehara_display hstep (maeharaWitness_of_hasMaehara ih)).hasMaeharaInterpolant

/-- If `S` has Maehara interpolation, then every sequent display-equivalent to `S` has a Lyndon
interpolant (unconditionally for every LE-signature). -/
theorem forall_displayEquiv_lyndon_of_hasMaehara {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} {S : Sequent sig α}
    (hM : HasMaeharaInterpolant sig RSet S) :
    ∀ S', DisplayEquiv sig α S S' → HasLyndonInterpolant sig RSet S' :=
  fun _ heq => (hasMaehara_of_displayEquiv heq hM).hasLyndonInterpolant

/-- Lemma 3.4: a `D.LE` sequent `S` has the Maehara interpolation property iff every sequent
display-equivalent to `S` has a Lyndon interpolant (unconditionally for every LE-signature). -/
theorem lemma_3_4_display_lyndon_iff_maehara {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w} (S : Sequent sig α) :
    HasMaeharaInterpolant sig RSet S ↔
      ∀ S', DisplayEquiv sig α S S' → HasLyndonInterpolant sig RSet S' :=
  ⟨forall_displayEquiv_lyndon_of_hasMaehara, hasMaehara_of_forall_displayEquiv_lyndon⟩

/-! ### Theorem 3.7 and Corollary 3.8: Constructive Local Interpolation for `D.LE` -/

/-- General constructive Maehara interpolation recursion over any cut-free derivation in
`D.LE + RSet`, given a preservation handler for every analytic structural rule `r ∈ RSet`. -/
noncomputable def computeMaehara_of_rules {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ (r : AnalyticStructuralRule sig) (_ : r ∈ RSet)
        (ρ : (s : SortTag) → ℕ → Struct sig α s),
      ((i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ)) →
      ((i : Fin r.numPrem) → MaeharaWitness sig RSet ((r.premises i).inst ρ)) →
      MaeharaWitness sig RSet (r.concl.inst ρ)) :
    {S : Sequent sig α} → CutFreeDeriv sig RSet α S → MaeharaWitness sig RSet S
  | _, .idAtom a => maehara_idAtom a
  | _, .display h d => maehara_display h (computeMaehara_of_rules hR d)
  | _, .topHatW Γ d => maehara_topHatW Γ d (computeMaehara_of_rules hR d)
  | _, .botCheckW Δ d => maehara_botCheckW Δ d (computeMaehara_of_rules hR d)
  | _, .topL d => maehara_topL (computeMaehara_of_rules hR d)
  | _, .topR Γ => maehara_topR Γ
  | _, .botL Δ => maehara_botL Δ
  | _, .botR d => maehara_botR (computeMaehara_of_rules hR d)
  | _, .andL₁ B d => maehara_andL₁ B (computeMaehara_of_rules hR d)
  | _, .andL₂ A d => maehara_andL₂ A (computeMaehara_of_rules hR d)
  | _, .andR d₁ d₂ =>
    maehara_andR (computeMaehara_of_rules hR d₁) (computeMaehara_of_rules hR d₂)
  | _, .orL d₁ d₂ =>
    maehara_orL (computeMaehara_of_rules hR d₁) (computeMaehara_of_rules hR d₂)
  | _, .orR₁ B d => maehara_orR₁ B (computeMaehara_of_rules hR d)
  | _, .orR₂ A d => maehara_orR₂ A (computeMaehara_of_rules hR d)
  | _, .fL f A d => maehara_fL f A (computeMaehara_of_rules hR d)
  | _, .fR f A Ξ ds => maehara_fR f A Ξ ds fun i => computeMaehara_of_rules hR (ds i)
  | _, .gL g A Ξ ds => maehara_gL g A Ξ ds fun i => computeMaehara_of_rules hR (ds i)
  | _, .gR g A d => maehara_gR g A (computeMaehara_of_rules hR d)
  | _, .rule r hr ρ ds => hR r hr ρ ds fun i => computeMaehara_of_rules hR (ds i)

/-- Constructive local interpolation (Corollary 3.8): every cut-free derivation in basic `D.LE`
effectively yields a `MaeharaWitness`. -/
noncomputable def corollary_3_8_local_interpolation_constructive {sig : LESig.{u}} {α : Type w}
    {S : Sequent sig α} (d : CutFreeDeriv sig ∅ α S) : MaeharaWitness sig ∅ S :=
  computeMaehara_of_rules (fun _ hr => False.elim hr) d

/-- Propositional local interpolation (Corollary 3.8): every cut-free derivable sequent in basic
`D.LE` satisfies the Maehara interpolation property. -/
theorem corollary_3_8_local_interpolation {sig : LESig.{u}} {α : Type w}
    {S : Sequent sig α} (h : CutFreeProvable sig ∅ α S) : HasMaeharaInterpolant sig ∅ S :=
  let ⟨d⟩ := h
  (corollary_3_8_local_interpolation_constructive d).hasMaeharaInterpolant

/-- Every `D.LE`-provable sequent (with or without cut) satisfies Maehara interpolation. -/
theorem corollary_3_8_local_interpolation_provable {sig : LESig.{u}} {α : Type w}
    {S : Sequent sig α} (h : Provable sig ∅ α S) : HasMaeharaInterpolant sig ∅ S :=
  corollary_3_8_local_interpolation (provable_iff_cutFreeProvable.mp h)

/-- Any extension `D.LE + RSet` whose analytic rules preserve `MaeharaWitness` constructively
satisfies both the local Maehara and local Lyndon interpolation properties. -/
theorem local_maehara_lyndon_of_constructive_rules {sig : LESig.{u}}
    {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}
    (hR : ∀ (r : AnalyticStructuralRule sig) (_ : r ∈ RSet)
        (ρ : (s : SortTag) → ℕ → Struct sig α s),
      ((i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ)) →
      ((i : Fin r.numPrem) → MaeharaWitness sig RSet ((r.premises i).inst ρ)) →
      MaeharaWitness sig RSet (r.concl.inst ρ)) :
    HasLocalMaeharaProp sig RSet α ∧ HasLocalLyndonProp sig RSet α := by
  have hM : HasLocalMaeharaProp sig RSet α :=
    (hasLocalMaeharaProp_iff sig RSet α).mpr
      (preservesRules_of_forall_provable HasMaeharaInterpolant.provable fun hp => by
        rcases provable_iff_cutFreeProvable.mp hp with ⟨d⟩
        exact (computeMaehara_of_rules hR d).hasMaeharaInterpolant)
  exact ⟨hM, (lemma_3_5_local_lyndon_iff_local_maehara sig RSet α).mpr hM⟩

/-- Theorem 3.7: the basic proper display calculus `D.LE` over any LE-signature satisfies both the
local Maehara and local Lyndon interpolation properties. -/
theorem theorem_3_7_local_maehara_lyndon_DLE (sig : LESig.{u}) (α : Type w) :
    HasLocalMaeharaProp sig ∅ α ∧ HasLocalLyndonProp sig ∅ α :=
  local_maehara_lyndon_of_constructive_rules (fun _ hr => False.elim hr)

end Papers.arxiv_2605_17161

end
