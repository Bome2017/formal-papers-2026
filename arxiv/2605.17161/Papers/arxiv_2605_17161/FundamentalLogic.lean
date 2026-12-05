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

public import Papers.arxiv_2605_17161.FundamentalCanonicity
public import Papers.arxiv_2605_17161.BasicInterpolation

/-!
# Fundamental Logic, Proposition 4.4, and Corollary 4.5

Formalization of Proposition 4.4 (constructive Maehara-interpolation preservation for the
fundamental negation rule `ruleFundNeg` in both primitive and residuated-expansion languages),
constructive Maehara preservation for the fundamental modal rule `ruleFundModal`, and
Corollary 4.5 (constructive Lyndon interpolation for Fundamental Logic, Tense Fundamental Modal
Logic, and general unary tense modal expansions of Fundamental Logic).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `StructAllPrim`, `structToFormula`, `unaryDisplayPartner`, `cutFree_struct_toFormula_replace`,
  `maeharaInterpData_ruleFundNeg_of_allPrim`, `proposition_4_4_ruleFundNeg_prim`,
  `proposition_4_4_ruleFundNeg_star`, `maehara_ruleFundModal`.
- `HasLogicLyndonInterpolation`, `corollary_4_5_lyndon_interpolation_of_unary_tense_rules`,
  `corollary_4_5_lyndon_interpolation_fundamentalLogic`,
  `corollary_4_5_lyndon_interpolation_tenseFundamentalModalLogic`.

## Source correspondence

- `main.tex` (Section 4.1):
  `maehara_ruleFundModal`.
- `main.tex` (Section 4.2, Proposition 4.4):
  `maeharaInterpData_ruleFundNeg_of_allPrim`, `proposition_4_4_ruleFundNeg_prim`,
  `proposition_4_4_ruleFundNeg_star`.
- `main.tex` (Section 4.2, Corollary 4.5):
  `HasLogicLyndonInterpolation`, `corollary_4_5_lyndon_interpolation_of_unary_tense_rules`,
  `corollary_4_5_lyndon_interpolation_fundamentalLogic`,
  `corollary_4_5_lyndon_interpolation_tenseFundamentalModalLogic`.

## Formalization notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2605_17161

open DisplayCalculus

/-! ### Proposition 4.4: Constructive Maehara Preservation for `ruleFundNeg` -/

section Proposition44

variable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}

private theorem unary_fin_eq {n : ℕ} (hn : n ≤ 1) (i j : Fin n) : i = j :=
  Fin.ext (by omega)

private theorem isUnarySig_arity (hU : IsUnarySig sig) {s : SortTag} (o : sig.Op s) :
    sig.arity o ≤ 1 :=
  (isUnarySig_iff sig).mp hU o

/-- Predicate holding when every structural connective in a structure `S` is a primitive proxy
from `sig`. -/
def StructAllPrim : {s : SortTag} → Struct sig α s → Prop
  | _, .form _ _ | _, .topHat | _, .botCheck => True
  | _, .op so args => so.isPrim ∧ ∀ i, StructAllPrim (args i)

@[simp] theorem structAllPrim_form (s : SortTag) (A : Formula sig α) :
    StructAllPrim (Struct.form (sig := sig) s A) := by trivial

@[simp] theorem structAllPrim_topHat :
    StructAllPrim (Struct.topHat (sig := sig) (α := α)) := by trivial

@[simp] theorem structAllPrim_botCheck :
    StructAllPrim (Struct.botCheck (sig := sig) (α := α)) := by trivial

@[simp] theorem structAllPrim_op {s : SortTag} (so : StructOp sig s)
    (args : (i : Fin so.arity) → Struct sig α (s.act (so.ot i))) :
    StructAllPrim (Struct.op so args) ↔ so.isPrim ∧ ∀ i, StructAllPrim (args i) := by rfl

theorem structAllPrim_cast {s₁ s₂ : SortTag} (hs : s₁ = s₂) (S : Struct sig α s₁) :
    StructAllPrim (cast (congrArg (Struct sig α) hs) S) ↔ StructAllPrim S := by
  subst hs; rfl

/-- Over a fully residuated signature, every structure uses only primitive connectives. -/
theorem structAllPrim_of_isFullyResiduated (hfull : sig.IsFullyResiduated) :
    ∀ {s : SortTag} (S : Struct sig α s), StructAllPrim S
  | _, .form _ _ | _, .topHat | _, .botCheck => trivial
  | _, .op so args =>
    ⟨StructOp.isPrim_of_isFullyResiduated hfull so,
     fun i => structAllPrim_of_isFullyResiduated hfull (args i)⟩

/-- Translate a primitive-only structure into its corresponding `sig`-formula. -/
def structToFormula : {s : SortTag} → (S : Struct sig α s) → StructAllPrim S → Formula sig α
  | _, .form _ A, _ => A
  | _, .topHat, _ => .top
  | _, .botCheck, _ => .bot
  | _, .op (.prim o) args, h =>
    .app o (fun i => structToFormula (args i) (((structAllPrim_op (.prim o) args).mp h).2 i))
  | _, .op (.res o k hnone) args, h =>
    False.elim (StructOp.isPrim_res o k hnone ((structAllPrim_op (.res o k hnone) args).mp h).1)

@[simp] theorem structToFormula_form (s : SortTag) (A : Formula sig α)
    (h : StructAllPrim (.form s A)) : structToFormula (.form s A) h = A := by rfl

@[simp] theorem structToFormula_topHat (h : StructAllPrim (.topHat : Struct sig α .fSort)) :
    structToFormula .topHat h = .top := by rfl

@[simp] theorem structToFormula_botCheck (h : StructAllPrim (.botCheck : Struct sig α .gSort)) :
    structToFormula .botCheck h = .bot := by rfl

@[simp] theorem structToFormula_op_prim {s : SortTag} (o : sig.Op s)
    (args : (i : Fin (StructOp.prim o).arity) → Struct sig α (s.act ((StructOp.prim o).ot i)))
    (h : StructAllPrim (.op (.prim o) args)) :
    structToFormula (.op (.prim o) args) h =
      .app o (fun i => structToFormula (args i) (((structAllPrim_op (.prim o) args).mp h).2 i)) :=
  by rfl

theorem structToFormula_cast {s₁ s₂ : SortTag} (hs : s₁ = s₂) (S : Struct sig α s₁)
    (h : StructAllPrim (cast (congrArg (Struct sig α) hs) S)) :
    structToFormula (cast (congrArg (Struct sig α) hs) S) h =
      structToFormula S ((structAllPrim_cast hs S).mp h) := by
  subst hs; rfl

/-- `structToFormula` preserves polarized propositional variables identically. -/
theorem structToFormula_vars (pol : OrderType) :
    ∀ {s : SortTag} (S : Struct sig α s) (hS : StructAllPrim S),
      (structToFormula S hS).vars pol = S.vars pol
  | _, .form _ _, _ | _, .topHat, _ | _, .botCheck, _ => by simp
  | _, .op (.prim o) args, h => by
    rw [structToFormula_op_prim, Formula.vars_app, Struct.vars_op]
    exact Set.iUnion_congr fun i => structToFormula_vars (pol.mul (sig.ot o i)) (args i) _
  | _, .op (.res o k hnone) args, h =>
    False.elim (StructOp.isPrim_res o k hnone ((structAllPrim_op (.res o k hnone) args).mp h).1)

/-- Cut-free translation of any primitive-only structure `S` in a unary signature into its
formula `structToFormula S` inside any sequent `mkOrientedSeq S W`. -/
def cutFree_struct_toFormula_replace (hU : IsUnarySig sig) :
    ∀ {s : SortTag} (S : Struct sig α s) (hS : StructAllPrim S) (W : Struct sig α s.flip),
      CutFreeDeriv sig RSet α (mkOrientedSeq S W) →
      CutFreeDeriv sig RSet α (mkOrientedSeq (.form s (structToFormula S hS)) W)
  | _, .form _ _, _, _, d => d
  | _, .topHat, _, _, d => .topL d
  | _, .botCheck, _, _, d => .botR d
  | s, .op (.prim o) args, hS, W, d => by
    let fArgs : Fin (sig.arity o) → Formula sig α :=
      fun i => structToFormula (args i) (((structAllPrim_op (.prim o) args).mp hS).2 i)
    let args₂ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)) :=
      fun i => .form (s.act (sig.ot o i)) (fArgs i)
    have dAll : CutFreeDeriv sig RSet α (mkOrientedSeq (.op (.prim o) args₂) W) := by
      have har : sig.arity o ≤ 1 := isUnarySig_arity hU o
      by_cases h0 : sig.arity o = 0
      · have heq : args = args₂ :=
          funext fun i => absurd (show i.val < sig.arity o from i.isLt) (by omega)
        exact heq ▸ d
      · let k : Fin (sig.arity o) := ⟨0, by omega⟩
        have d1 := CutFreeDeriv.display (DisplayStep.fwd o k args W) d
        have d2 := cutFree_struct_toFormula_replace hU (args k)
          (((structAllPrim_op (.prim o) args).mp hS).2 k) _ d1
        have hres : resArgs o k args₂ W = resArgs o k args W :=
          resArgs_congr o k (fun i hi => absurd (unary_fin_eq har i k) hi) W
        rw [← hres] at d2
        exact CutFreeDeriv.display (DisplayStep.bwd o k args₂ W) d2
    cases s with
    | fSort => exact .fL o fArgs dAll
    | gSort => exact .gR o fArgs dAll
  | _, .op (.res o k hnone) args, hS, _, _ =>
    False.elim (StructOp.isPrim_res o k hnone ((structAllPrim_op (.res o k hnone) args).mp hS).1)

private theorem unaryPeelPrim_argSort (hU : IsUnarySig sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (i : Fin (sig.resStructOp o k).arity) :
    (OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i) = s.flip := by
  have hik : i = k.cast (sig.resStructOp_arity o k).symm :=
    Fin.ext (by
      have := isUnarySig_arity hU o; have := i.isLt; have := k.isLt
      have := sig.resStructOp_arity o k; omega)
  rw [hik, sig.resStructOp_ot o k k, OrderType.act_resOT_self]

private theorem unaryPeelRes_argSort (hU : IsUnarySig sig) {s₀ : SortTag} (o : sig.Op s₀)
    (j : Fin (sig.arity o)) (i : Fin (StructOp.prim o).arity) :
    (OrderType.resSort s₀ (sig.ot o j)).flip = s₀.act ((StructOp.prim o).ot i) := by
  have hi : (StructOp.prim o).ot i = sig.ot o i := StructOp.ot_prim o i
  rw [hi, unary_fin_eq (isUnarySig_arity hU o) i j, OrderType.resSort_flip]

private theorem unaryPeelRes_outSort (hU : IsUnarySig sig) {s₀ : SortTag} (o : sig.Op s₀)
    (j : Fin (sig.arity o)) (hnone : sig.primRes o j = none)
    (k : Fin (StructOp.res o j hnone).arity) :
    s₀ = ((OrderType.resSort s₀ (sig.ot o j)).act ((StructOp.res o j hnone).ot k)).flip := by
  have hkj : (k : Fin (sig.arity o)) = j := unary_fin_eq (isUnarySig_arity hU o) k j
  rw [show (StructOp.res o j hnone).ot k = OrderType.resOT (sig.ot o) j k from rfl,
    hkj, OrderType.act_resOT_self, SortTag.flip_flip]

private def unaryPeelPrim (hU : IsUnarySig sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (Y : Struct sig α s.flip) :
    Struct sig α (OrderType.resSort s (sig.ot o k)) :=
  .op (sig.resStructOp o k) (fun i =>
    cast (congrArg (Struct sig α) (unaryPeelPrim_argSort hU o k i).symm) Y)

private def unaryPeelOp (hU : IsUnarySig sig) :
    {s : SortTag} → (so : StructOp sig s) → (k : Fin so.arity) →
      Struct sig α s.flip → Struct sig α (s.act (so.ot k)).flip
  | _, .prim o, k, Y => unaryPeelPrim hU o k Y
  | _, .res (s := s₀) o j hnone, k, Y =>
    cast (congrArg (Struct sig α) (unaryPeelRes_outSort hU o j hnone k))
      (.op (.prim o) (fun i =>
        cast (congrArg (Struct sig α) (unaryPeelRes_argSort hU o j i)) Y))

private theorem mkOrientedSeq_swap_cast {s₁ t : SortTag} (ht : t = s₁.flip)
    (B : Struct sig α s₁) (Y : Struct sig α s₁.flip) (B' : Struct sig α t.flip)
    (hB : HEq B' B) :
    mkOrientedSeq (cast (congrArg (Struct sig α) ht.symm) Y) B' = mkOrientedSeq B Y := by
  subst ht; cases s₁ <;> cases hB <;> rfl

private theorem unaryPeelOp_display (hU : IsUnarySig sig) {s : SortTag} (so : StructOp sig s)
    (k : Fin so.arity)
    (rest : (i : Fin so.arity) → i ≠ k → Struct sig α (s.act (so.ot i)))
    (Y : Struct sig α s.flip) (Z : Struct sig α (s.act (so.ot k))) :
    DisplayEquiv sig α
      (mkOrientedSeq (.op so (fun i => if hi : i = k then hi ▸ Z else rest i hi)) Y)
      (mkOrientedSeq Z (unaryPeelOp hU so k Y)) := by
  cases so with
  | prim o =>
    let args : (i : Fin (StructOp.prim o).arity) →
        Struct sig α (s.act ((StructOp.prim o).ot i)) :=
      fun i => if hi : i = k then hi ▸ Z else rest i hi
    change DisplayEquiv sig α (mkOrientedSeq (.op (.prim o) args) Y)
      (mkOrientedSeq Z (unaryPeelPrim hU o k Y))
    have hstep := DisplayStep.fwd o k args Y
    have hk : args k = Z := by simp only [args, ↓reduceDIte]
    have hres : Struct.op (sig.resStructOp o k) (resArgs o k args Y) = unaryPeelPrim hU o k Y := by
      refine Struct.op_congr rfl fun i j hij => ?_
      obtain rfl : i = j := Fin.ext hij
      have hval : i.val = k.val := by
        have := isUnarySig_arity hU o; have := i.isLt
        have : k.val < sig.arity o := k.isLt
        have := sig.resStructOp_arity o k; omega
      exact (resArgs_heq_self o k args Y i hval).trans (cast_heq _ Y).symm
    have heqR : mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)) =
        mkOrientedSeq Z (unaryPeelPrim hU o k Y) := congrArg₂ mkOrientedSeq hk hres
    exact heqR ▸ DisplayEquiv.single hstep
  | res o j hnone =>
    rename_i s₀
    have har : sig.arity o ≤ 1 := isUnarySig_arity hU o
    have hkj : (k : Fin (sig.arity o)) = j := unary_fin_eq har k j
    let args : (i : Fin (sig.arity o)) → Struct sig α (s₀.act (sig.ot o i)) :=
      fun i => cast (congrArg (Struct sig α) (by
        rw [unary_fin_eq har i j, OrderType.resSort_flip])) Y
    have hhs' : (OrderType.resSort s₀ (sig.ot o j)).act
        ((StructOp.res o j hnone).ot k) = s₀.flip := by
      rw [show (StructOp.res o j hnone).ot k = OrderType.resOT (sig.ot o) j k from rfl,
        hkj, OrderType.act_resOT_self]
    let Z₀ : Struct sig α s₀.flip := cast (congrArg (Struct sig α) hhs') Z
    have hstep := DisplayStep.bwd o j args Z₀
    have hop : HEq (Struct.op (sig.resStructOp o j) (resArgs o j args Z₀))
        (Struct.op (.res o j hnone) (fun i => if hi : i = k then hi ▸ Z else rest i hi)) := by
      refine heq_of_eq (Struct.op_congr (sig.resStructOp_of_none o j hnone) fun i₁ i₂ hij => ?_)
      have hi₁ : i₁.val = j.val := by
        have := i₁.isLt; have := j.isLt; have := sig.resStructOp_arity o j; omega
      have hi₂ : i₂ = k := unary_fin_eq har i₂ k
      subst hi₂; simp only [dite_true]
      exact (resArgs_heq_self o j args Z₀ i₁ hi₁).trans (cast_heq _ Z)
    have hlhs : mkOrientedSeq (args j) (.op (sig.resStructOp o j) (resArgs o j args Z₀)) =
        mkOrientedSeq (.op (.res o j hnone)
          (fun i => if hi : i = k then hi ▸ Z else rest i hi)) Y :=
      mkOrientedSeq_swap_cast (OrderType.resSort_flip s₀ (sig.ot o j)).symm _ Y _ hop
    have hrhs : mkOrientedSeq (.op (.prim o) args) Z₀ =
        mkOrientedSeq Z (unaryPeelOp hU (.res o j hnone) k Y) := by
      have aux : ∀ (t : SortTag) (ht : t = s₀.flip) (ht' : t.flip = s₀) (A : Struct sig α s₀)
          (W : Struct sig α t),
          mkOrientedSeq A (cast (congrArg (Struct sig α) ht) W) =
            mkOrientedSeq W (cast (congrArg (Struct sig α) ht'.symm) A) := by
        intro t ht ht' A W; subst ht; cases s₀ <;> rfl
      exact aux _ hhs' (unaryPeelRes_outSort hU o j hnone k).symm (.op (.prim o) args) Z
    rw [hlhs, hrhs] at hstep
    exact DisplayEquiv.single hstep

/-- Explicit unary display partner for a structural context `c` in a unary signature `sig`. -/
def unaryDisplayPartner (hU : IsUnarySig sig) {h : SortTag} :
    {s : SortTag} → Ctx sig α h s → Struct sig α s.flip → Struct sig α h.flip
  | _, .hole, Y => Y
  | _, .op so k _ sub, Y => unaryDisplayPartner hU sub (unaryPeelOp hU so k Y)

/-- `unaryDisplayPartner` satisfies the contextual display property uniformly in `X`. -/
theorem unaryDisplayPartner_displayEquiv (hU : IsUnarySig sig) {h s : SortTag}
    (c : Ctx sig α h s) (Y : Struct sig α s.flip) (X : Struct sig α h) :
    DisplayEquiv sig α (mkOrientedSeq (c.plug X) Y)
      (mkOrientedSeq X (unaryDisplayPartner hU c Y)) := by
  induction c with
  | hole => rw [Ctx.plug_hole]; exact DisplayEquiv.refl _
  | op so k rest sub ih =>
    rw [Ctx.plug_op]
    exact (unaryPeelOp_display hU so k rest Y (sub.plug X)).trans (ih (unaryPeelOp hU so k Y))

private theorem unaryPeelPrim_vars (hU : IsUnarySig sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (Y : Struct sig α s.flip) (pol : OrderType) :
    (unaryPeelPrim hU o k Y).vars pol = Y.vars (pol.mul (sig.ot o k)) := by
  have har : sig.arity o ≤ 1 := isUnarySig_arity hU o
  dsimp only [unaryPeelPrim]; rw [Struct.vars_op]; ext a; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => by
    have hik : i = k.cast (sig.resStructOp_arity o k).symm :=
      Fin.ext (by have := i.isLt; have := k.isLt; have := sig.resStructOp_arity o k; omega)
    rw [Struct.vars_cast _ (unaryPeelPrim_argSort hU o k i).symm, hik,
      sig.resStructOp_ot o k k, OrderType.resOT_self] at hi
    exact hi,
    fun ha => ⟨k.cast (sig.resStructOp_arity o k).symm, by
      rwa [Struct.vars_cast _ (unaryPeelPrim_argSort hU o k _).symm,
        sig.resStructOp_ot o k k, OrderType.resOT_self]⟩⟩

private theorem unaryPeelOp_vars (hU : IsUnarySig sig) {s : SortTag} (so : StructOp sig s)
    (k : Fin so.arity) (Y : Struct sig α s.flip) (pol : OrderType) :
    (unaryPeelOp hU so k Y).vars pol = Y.vars (pol.mul (so.ot k)) := by
  cases so with
  | prim o => exact unaryPeelPrim_vars hU o k Y pol
  | res o j hnone =>
    rename_i s₀
    have har : sig.arity o ≤ 1 := isUnarySig_arity hU o
    have hkj : (k : Fin (sig.arity o)) = j := unary_fin_eq har k j
    have hotk : (StructOp.res o j hnone).ot k = sig.ot o j := by
      rw [show (StructOp.res o j hnone).ot k = OrderType.resOT (sig.ot o) j k from rfl,
        hkj, OrderType.resOT_self]
    rw [show pol.mul ((StructOp.res o j hnone).ot k) = pol.mul (sig.ot o j) from
      congrArg (pol.mul ·) hotk]
    dsimp only [unaryPeelOp]
    rw [Struct.vars_cast _ (unaryPeelRes_outSort hU o j hnone k), Struct.vars_op]
    ext a; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => by
      have hij : (i : Fin (sig.arity o)) = j := unary_fin_eq har i j
      have hoti : (StructOp.prim o).ot i = sig.ot o j := (StructOp.ot_prim o i).trans (by rw [hij])
      rw [Struct.vars_cast _ (unaryPeelRes_argSort hU o j i), hoti] at hi; exact hi,
      fun ha => ⟨j, by
        have hotj : (StructOp.prim o).ot j = sig.ot o j := StructOp.ot_prim o j
        rwa [Struct.vars_cast _ (unaryPeelRes_argSort hU o j j), hotj]⟩⟩

/-- In a unary signature, `unaryDisplayPartner hU c B` is variable-free whenever `B` is. -/
theorem unaryDisplayPartner_vars_empty (hU : IsUnarySig sig) {h s : SortTag}
    (c : Ctx sig α h s) (B : Struct sig α s.flip) (hB : ∀ pol, B.vars pol = ∅)
    (pol : OrderType) : (unaryDisplayPartner hU c B).vars pol = ∅ := by
  induction c generalizing pol with
  | hole => exact hB pol
  | op so k _ sub ih =>
    exact ih (unaryPeelOp hU so k B) (fun p => by rw [unaryPeelOp_vars]; exact hB _) pol

private def peelOpIsPrim : {s : SortTag} → (so : StructOp sig s) → Fin so.arity → Prop
  | _, .prim o, k => (sig.resStructOp o k).isPrim
  | _, .res _ _ _, _ => True

private theorem structAllPrim_unaryPeelPrim_iff (hU : IsUnarySig sig) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (Y : Struct sig α s.flip) :
    StructAllPrim (unaryPeelPrim hU o k Y) ↔ (sig.resStructOp o k).isPrim ∧ StructAllPrim Y := by
  dsimp only [unaryPeelPrim]; rw [structAllPrim_op]
  exact ⟨fun ⟨hp, ha⟩ =>
      ⟨hp, (structAllPrim_cast (unaryPeelPrim_argSort hU o k _).symm Y).mp
        (ha (k.cast (sig.resStructOp_arity o k).symm))⟩,
    fun ⟨hp, hY⟩ =>
      ⟨hp, fun i => (structAllPrim_cast (unaryPeelPrim_argSort hU o k i).symm Y).mpr hY⟩⟩

private theorem structAllPrim_unaryPeelOp_iff (hU : IsUnarySig sig) {s : SortTag}
    (so : StructOp sig s) (k : Fin so.arity) (Y : Struct sig α s.flip) :
    StructAllPrim (unaryPeelOp hU so k Y) ↔ peelOpIsPrim so k ∧ StructAllPrim Y := by
  cases so with
  | prim o => exact structAllPrim_unaryPeelPrim_iff hU o k Y
  | res o j hnone =>
    dsimp only [unaryPeelOp, peelOpIsPrim]
    rw [structAllPrim_cast (unaryPeelRes_outSort hU o j hnone k), structAllPrim_op]
    exact ⟨fun ⟨_, ha⟩ =>
        ⟨trivial, (structAllPrim_cast (unaryPeelRes_argSort hU o j j) Y).mp (ha j)⟩,
      fun ⟨_, hY⟩ =>
        ⟨StructOp.isPrim_prim o,
          fun i => (structAllPrim_cast (unaryPeelRes_argSort hU o j i) Y).mpr hY⟩⟩

private theorem structAllPrim_base_of_unaryDisplayPartner (hU : IsUnarySig sig) {h s : SortTag}
    (c : Ctx sig α h s) (Y : Struct sig α s.flip)
    (hY : StructAllPrim (unaryDisplayPartner hU c Y)) : StructAllPrim Y := by
  induction c with
  | hole => exact hY
  | op so k _ sub ih => exact ((structAllPrim_unaryPeelOp_iff hU so k Y).mp (ih _ hY)).2

/-- If `unaryDisplayPartner hU c Y` uses only primitive structural connectives, then so does
`unaryDisplayPartner hU c B` for any primitive-only `B`. -/
theorem structAllPrim_unaryDisplayPartner_bot_of_allPrim (hU : IsUnarySig sig) {h s : SortTag}
    (c : Ctx sig α h s) (B Y : Struct sig α s.flip) (hB : StructAllPrim B)
    (hY : StructAllPrim (unaryDisplayPartner hU c Y)) :
    StructAllPrim (unaryDisplayPartner hU c B) := by
  induction c with
  | hole => exact hB
  | op so k _ sub ih =>
    have hY_all := structAllPrim_base_of_unaryDisplayPartner hU sub (unaryPeelOp hU so k Y) hY
    have hso := ((structAllPrim_unaryPeelOp_iff hU so k Y).mp hY_all).1
    exact ih (unaryPeelOp hU so k B) (unaryPeelOp hU so k Y)
      ((structAllPrim_unaryPeelOp_iff hU so k B).mpr ⟨hso, hB⟩) hY

private def cutFree_unaryPeelPrim_step_aux {s rS : SortTag} (o' : sig.Op rS)
    (so' : StructOp sig rS) (hso' : so' = .prim o') (B Y : Struct sig α s.flip)
    (hargs : ∀ i : Fin so'.arity, rS.act (so'.ot i) = s.flip)
    (hA : StructAllPrim (.op so' (fun i => cast (congrArg (Struct sig α) (hargs i).symm) B)))
    (hB : StructAllPrim B)
    (d : CutFreeDeriv sig RSet α (mkFormulaSeq Y (structToFormula B hB))) :
    CutFreeDeriv sig RSet α
      (mkFormulaSeq (.op so' (fun i => cast (congrArg (Struct sig α) (hargs i).symm) Y))
        (structToFormula (.op so' (fun i => cast (congrArg (Struct sig α) (hargs i).symm) B))
          hA)) := by
  subst hso'
  have hstep : ∀ i : Fin (sig.arity o'),
      CutFreeDeriv sig RSet α
        (mkFormulaSeq (cast (congrArg (Struct sig α) (hargs i).symm) Y)
          (structToFormula (cast (congrArg (Struct sig α) (hargs i).symm) B)
            (((structAllPrim_op (.prim o') _).mp hA).2 i))) := fun i => by
    rw [structToFormula_cast (hargs i).symm B]
    exact cutFree_mkFormulaSeq_cast (hargs i).symm Y _ d
  cases rS with
  | fSort => exact .fR o' _ _ hstep
  | gSort => exact .gL o' _ _ hstep

private def cutFree_unaryPeelOp_step (hU : IsUnarySig sig) {s : SortTag} (so : StructOp sig s)
    (k : Fin so.arity) (B Y : Struct sig α s.flip)
    (hPB : StructAllPrim (unaryPeelOp hU so k B))
    (d : CutFreeDeriv sig RSet α
      (mkFormulaSeq Y (structToFormula B ((structAllPrim_unaryPeelOp_iff hU so k B).mp hPB).2))) :
    CutFreeDeriv sig RSet α
      (mkFormulaSeq (unaryPeelOp hU so k Y) (structToFormula (unaryPeelOp hU so k B) hPB)) := by
  cases so with
  | prim o =>
    have hPB' := (structAllPrim_unaryPeelOp_iff hU (.prim o) k B).mp hPB
    cases hres : sig.primRes o k with
    | none =>
      have hc : (sig.resStructOp o k).isPrim := hPB'.1
      rw [sig.resStructOp_of_none o k hres] at hc
      exact False.elim (StructOp.isPrim_res o k hres hc)
    | some o' =>
      exact cutFree_unaryPeelPrim_step_aux o' (sig.resStructOp o k)
        (sig.resStructOp_of_some o k hres) B Y (unaryPeelPrim_argSort hU o k) hPB hPB'.2 d
  | res o j hnone =>
    rename_i s₀
    dsimp only [unaryPeelOp] at hPB ⊢
    rw [structToFormula_cast (unaryPeelRes_outSort hU o j hnone k)]
    refine cutFree_mkFormulaSeq_cast (unaryPeelRes_outSort hU o j hnone k) _ _ ?_
    have hstep : ∀ i : Fin (sig.arity o),
        CutFreeDeriv sig RSet α
          (mkFormulaSeq (cast (congrArg (Struct sig α) (unaryPeelRes_argSort hU o j i)) Y)
            (structToFormula (cast (congrArg (Struct sig α) (unaryPeelRes_argSort hU o j i)) B)
              (((structAllPrim_op (.prim o) _).mp
                ((structAllPrim_cast (unaryPeelRes_outSort hU o j hnone k) _).mp hPB)).2 i))) :=
      fun i => by
        rw [structToFormula_cast (unaryPeelRes_argSort hU o j i) B]
        exact cutFree_mkFormulaSeq_cast (unaryPeelRes_argSort hU o j i) Y _ d
    cases s₀ with
    | fSort => exact .fR o _ _ hstep
    | gSort => exact .gL o _ _ hstep

private def cutFree_unaryDisplayPartner_lift (hU : IsUnarySig sig) {h : SortTag} :
    {s : SortTag} → (c : Ctx sig α h s) → (B Y : Struct sig α s.flip) →
      (hB : StructAllPrim B) → (hPB : StructAllPrim (unaryDisplayPartner hU c B)) →
      CutFreeDeriv sig RSet α (mkFormulaSeq Y (structToFormula B hB)) →
      CutFreeDeriv sig RSet α
        (mkFormulaSeq (unaryDisplayPartner hU c Y)
          (structToFormula (unaryDisplayPartner hU c B) hPB))
  | _, .hole, _, _, _, _, d => d
  | _, .op so k _ sub, B, Y, _, hPB, d =>
    have hB1 := structAllPrim_base_of_unaryDisplayPartner hU sub (unaryPeelOp hU so k B) hPB
    cutFree_unaryDisplayPartner_lift hU sub (unaryPeelOp hU so k B) (unaryPeelOp hU so k Y)
      hB1 hPB (cutFree_unaryPeelOp_step hU so k B Y hB1 d)

/-- Proposition 4.4 (per-context "Furthermore" clause): in any unary signature `sig`, for any
instance `Γ ⊢ Δ` of `ruleFundNeg`, every substructure `X` in `Δ` gets `⊤`/`⊥`, and every
substructure `X` in `Γ = c[X]` whose unary display partner uses only primitive connectives gets
the variable-free `sig`-formula `π'[⊥]`. -/
noncomputable def maeharaInterpData_ruleFundNeg_of_allPrim (hU : IsUnarySig sig)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (hmem : ruleFundNeg negOp har hot ∈ RSet)
    {Γ : Struct sig α .fSort} {Δ : Struct sig α .gSort}
    (dPrem : CutFreeDeriv sig RSet α
      (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hot) Γ))
    {h : SortTag} (C : SeqCtx sig α h) (X : Struct sig α h) (hplug : C.plug X = (Γ, Δ))
    (hPrim : match C with
      | .left c _ => StructAllPrim (unaryDisplayPartner hU c (.form .gSort .bot))
      | .right _ _ => True) :
    MaeharaInterpData sig RSet C X :=
  match C, X, hplug, hPrim with
  | .right Γ' c, X, hplug, _ => by
    simp only [SeqCtx.plug_right] at hplug; obtain ⟨rfl, _⟩ := Prod.mk.inj hplug
    exact MaeharaInterpData.mkOfVars (sortUnit h) (cutFree_sortUnit X)
      (by rw [SeqCtx.plug_right]; exact cutFree_ruleFundNeg_apply negOp har hot hmem _ dPrem)
      fun _ => by simp
  | .left c Δ', X, hplug, hPrim => by
    simp only [SeqCtx.plug_left] at hplug; obtain ⟨hΓ, rfl⟩ := Prod.mk.inj hplug; subst hΓ
    let P : Struct sig α h.flip := unaryDisplayPartner hU c (.form .gSort .bot)
    let γ : Formula sig α := structToFormula P hPrim
    have dBot : CutFreeDeriv sig RSet α (c.plug X, .form .gSort .bot) :=
      .botR (cutFree_ruleFundNeg_apply negOp har hot hmem .botCheck dPrem)
    have dDisp : CutFreeDeriv sig RSet α (mkOrientedSeq X P) :=
      dBot.ofDisplayEquiv (unaryDisplayPartner_displayEquiv hU c (.form .gSort .bot) X)
    have dDispSymm : CutFreeDeriv sig RSet α
        (mkOrientedSeq P (cast (congrArg (Struct sig α) (SortTag.flip_flip h).symm) X)) := by
      rwa [mkOrientedSeq_symm]
    have dLeft' := cutFree_struct_toFormula_replace hU P hPrim _ dDispSymm
    have dLeft : CutFreeDeriv sig RSet α (mkFormulaSeq X γ) := by
      change CutFreeDeriv sig RSet α (mkOrientedSeq X (.form h.flip γ))
      rwa [mkOrientedSeq_symm] at dLeft'
    have dLift : CutFreeDeriv sig RSet α (mkFormulaSeq (unaryDisplayPartner hU c Δ') γ) :=
      cutFree_unaryDisplayPartner_lift hU c (.form .gSort .bot) Δ' trivial hPrim (.botL Δ')
    have dLift' : CutFreeDeriv sig RSet α
        (mkOrientedSeq (.form h γ) (unaryDisplayPartner hU c Δ')) := by cases h <;> exact dLift
    have dCtx : CutFreeDeriv sig RSet α ((SeqCtx.left c Δ').plug (.form h γ)) := by
      rw [SeqCtx.plug_left]
      exact dLift'.ofDisplayEquiv (unaryDisplayPartner_displayEquiv hU c Δ' (.form h γ)).symm
    refine MaeharaInterpData.mkOfVars γ dLeft dCtx fun pol => ?_
    rw [structToFormula_vars pol P hPrim,
      unaryDisplayPartner_vars_empty hU c (.form .gSort .bot) (fun _ => by simp) pol]
    exact Set.empty_subset _

/-- Proposition 4.4 (primitive language version): in any unary fully residuated signature `sig`,
`ruleFundNeg` constructively preserves `MaeharaWitness sig RSet` with interpolants in `L`. -/
noncomputable def proposition_4_4_ruleFundNeg_prim (hU : IsUnarySig sig)
    (hfull : sig.IsFullyResiduated)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (hmem : ruleFundNeg negOp har hot ∈ RSet)
    (ρ : (s : SortTag) → ℕ → Struct sig α s)
    (dPrems : (i : Fin (ruleFundNeg negOp har hot).numPrem) →
      CutFreeDeriv sig RSet α (((ruleFundNeg negOp har hot).premises i).inst ρ)) :
    MaeharaWitness sig RSet ((ruleFundNeg negOp har hot).concl.inst ρ) := by
  intro h C X hplug
  have hconcl : (ruleFundNeg negOp har hot).concl.inst ρ = (ρ .fSort 0, ρ .gSort 0) := by
    simp only [ruleFundNeg_concl, MSequent.inst_mk, MStruct.inst_mvar]
  rw [hconcl] at hplug
  have dPrem : CutFreeDeriv sig RSet α
      (ρ .fSort 0, sUnary (.prim negOp) .fSort (negArgSort negOp hot) (ρ .fSort 0)) := by
    have d0 := dPrems ⟨0, by rw [ruleFundNeg_numPrem]; exact Nat.zero_lt_one⟩
    simp only [ruleFundNeg_premises, MSequent.inst_mk, MStruct.inst_mvar,
      mUnary_inst (.prim negOp) .fSort (negArgSort negOp hot)] at d0
    exact d0
  refine maeharaInterpData_ruleFundNeg_of_allPrim hU negOp har hot hmem dPrem C X hplug ?_
  cases C with | left _ _ => exact structAllPrim_of_isFullyResiduated hfull _ | right _ _ => trivial

/-- Proposition 4.4 (`sig.star` version): in ANY unary signature `sig`, the lifted rule
`ruleToStar (ruleFundNeg ...)` constructively preserves `MaeharaWitness sig.star RSetStar`
with interpolants in the residuated expansion `L*`. -/
noncomputable def proposition_4_4_ruleFundNeg_star (hU : IsUnarySig sig)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    {RSetStar : Set (AnalyticStructuralRule sig.star)}
    (hmem : ruleToStar (ruleFundNeg negOp har hot) ∈ RSetStar)
    (ρ : (s : SortTag) → ℕ → Struct sig.star α s)
    (dPrems : (i : Fin (ruleToStar (ruleFundNeg negOp har hot)).numPrem) →
      CutFreeDeriv sig.star RSetStar α
        (((ruleToStar (ruleFundNeg negOp har hot)).premises i).inst ρ)) :
    MaeharaWitness sig.star RSetStar
      ((ruleToStar (ruleFundNeg negOp har hot)).concl.inst ρ) := by
  rw [ruleFundNeg_toStar negOp har hot] at hmem dPrems ⊢
  exact proposition_4_4_ruleFundNeg_prim (isUnarySig_star hU)
    (isFullyResiduated_star_of_unary hU) (.prim negOp) har hot hmem ρ dPrems

end Proposition44

/-! ### Constructive Maehara Preservation for `ruleFundModal` -/

section MaeharaRuleFundModal

variable {sig : LESig.{u}} {RSet : Set (AnalyticStructuralRule sig)} {α : Type w}

private theorem plug_op_sUnary_arg {h s t : SortTag} (so : StructOp sig s)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) {so' : StructOp sig s} {j : Fin so'.arity}
    {rest : (i : Fin so'.arity) → i ≠ j → Struct sig α (s.act (so'.ot i))}
    {sub : Ctx sig α h (s.act (so'.ot j))} {X : Struct sig α h} {Y : Struct sig α t}
    (hc : (Ctx.op so' j rest sub).plug X = sUnary so t ht Y) : so' = so :=
  (Struct.op.inj ((Ctx.plug_op so' j rest sub X).symm.trans hc)).1

private theorem plug_op_sUnary_sub {h s t : SortTag} (so : StructOp sig s)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) {j : Fin so.arity}
    {rest : (i : Fin so.arity) → i ≠ j → Struct sig α (s.act (so.ot i))}
    {sub : Ctx sig α h (s.act (so.ot j))} {X : Struct sig α h} {Y : Struct sig α t}
    (hc : (Ctx.op so j rest sub).plug X = sUnary so t ht Y) :
    cast (congrArg (Struct sig α) (ht j)) (sub.plug X) = Y := by
  have hfun := eq_of_heq (Struct.op.inj ((Ctx.plug_op so j rest sub X).symm.trans hc)).2
  have hj := congrFun hfun j; simp only [dite_true] at hj; rw [hj]
  generalize ht j = heq; cases heq; rfl

private theorem plug_op_sUnary_replace {h s t : SortTag} (so : StructOp sig s)
    (har : so.arity = 1) (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) {j : Fin so.arity}
    {rest : (i : Fin so.arity) → i ≠ j → Struct sig α (s.act (so.ot i))}
    {sub : Ctx sig α h (s.act (so.ot j))} {Z : Struct sig α h} :
    (Ctx.op so j rest sub).plug Z =
      sUnary so t ht (cast (congrArg (Struct sig α) (ht j)) (sub.plug Z)) := by
  rw [Ctx.plug_op, sUnary_def]; congr 1; funext i
  obtain rfl : i = j := Fin.ext (by omega); simp only [dite_true]
  generalize ht i = heq; cases heq; rfl

private theorem vars_ctx_op_unary {h s : SortTag} (so : StructOp sig s)
    (har : so.arity = 1) (ε : OrderType) (hot : ∀ i, so.ot i = ε) (j : Fin so.arity)
    (rest : (i : Fin so.arity) → i ≠ j → Struct sig α (s.act (so.ot i)))
    (sub : Ctx sig α h (s.act (so.ot j))) (pol : OrderType) :
    (Ctx.op so j rest sub).vars pol = sub.vars (pol.mul ε) := by
  rw [Ctx.vars_op]
  have hempty : (⋃ i, ⋃ (hi : i ≠ j), (rest i hi).vars (pol.mul (so.ot i))) = ∅ := by
    ext a; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i hi; exact False.elim (hi (Fin.ext (by omega)))
  rw [hempty, Set.empty_union]; exact congrArg (fun x => sub.vars (pol.mul x)) (hot j)

private def mkUnaryCtx {h s t : SortTag} (so : StructOp sig s) (har : so.arity = 1)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) (sub : Ctx sig α h t) : Ctx sig α h s :=
  .op so ⟨0, by omega⟩ (fun i hi => False.elim (hi (Fin.ext (by omega))))
    ((ht ⟨0, by omega⟩).symm ▸ sub)

private theorem mkUnaryCtx_plug {h s t : SortTag} (so : StructOp sig s) (har : so.arity = 1)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) (sub : Ctx sig α h t) (X : Struct sig α h) :
    (mkUnaryCtx so har ht sub).plug X = sUnary so t ht (sub.plug X) := by
  rw [mkUnaryCtx, plug_op_sUnary_replace so har ht]
  generalize ht ⟨0, by omega⟩ = heq; cases heq; rfl

private theorem mkUnaryCtx_vars {h s t : SortTag} (so : StructOp sig s) (har : so.arity = 1)
    (ε : OrderType) (hot : ∀ i, so.ot i = ε)
    (ht : ∀ i : Fin so.arity, s.act (so.ot i) = t) (sub : Ctx sig α h t) (pol : OrderType) :
    (mkUnaryCtx so har ht sub).vars pol = sub.vars (pol.mul ε) := by
  rw [mkUnaryCtx, vars_ctx_op_unary so har ε hot]
  generalize ht ⟨0, by omega⟩ = heq; cases heq; rfl

private theorem ctx_cast_plug {h s₁ s₂ : SortTag} (hs : s₁ = s₂) (c : Ctx sig α h s₁)
    (X : Struct sig α h) :
    (cast (congrArg (Ctx sig α h) hs) c).plug X =
      cast (congrArg (Struct sig α) hs) (c.plug X) := by
  subst hs; rfl

private theorem ctx_cast_vars {h s₁ s₂ : SortTag} (hs : s₁ = s₂) (c : Ctx sig α h s₁)
    (pol : OrderType) :
    (cast (congrArg (Ctx sig α h) hs) c).vars pol = c.vars pol := by
  subst hs; rfl

/-- Constructive Maehara witness preservation for the interpolation-safe modal rule
`ruleFundModal = (X ⊢ ¬̌ ♦̂ Y) / (X ⊢ ■̌ ¬̌ Y)`. -/
def maehara_ruleFundModal (negOp : sig.Op .gSort) (bdiaOp : sig.Op .fSort)
    (bboxOp : sig.Op .gSort)
    (harNeg : sig.arity negOp = 1) (hotNeg : ∀ i, sig.ot negOp i = .dual)
    (harBdia : sig.arity bdiaOp = 1) (hotBdia : ∀ i, sig.ot bdiaOp i = .pos)
    (harBbox : sig.arity bboxOp = 1) (hotBbox : ∀ i, sig.ot bboxOp i = .pos)
    (hmem : ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox
      hotBbox ∈ RSet)
    (ρ : (s : SortTag) → ℕ → Struct sig α s)
    (wPrems : (i : Fin (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
        harBbox hotBbox).numPrem) →
      MaeharaWitness sig RSet
        (((ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
          harBbox hotBbox).premises i).inst ρ)) :
    MaeharaWitness sig RSet
      ((ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
        harBbox hotBbox).concl.inst ρ) := by
  let Γ : Struct sig α .fSort := ρ .fSort 0
  let Υ : Struct sig α .fSort := ρ .fSort 1
  let premRHS : Struct sig α .gSort :=
    sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
      (sUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) Υ)
  let conclRHS : Struct sig α .gSort :=
    sUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox)
      (sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) Υ)
  have wP : MaeharaWitness sig RSet (Γ, premRHS) := by
    have w0 := wPrems ⟨0, by rw [ruleFundModal_numPrem]; exact Nat.zero_lt_one⟩
    simp only [ruleFundModal_premises, MSequent.inst_mk, MStruct.inst_mvar,
      mUnary_inst (.prim negOp) .fSort (negArgSort negOp hotNeg),
      mUnary_inst (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia)] at w0
    exact w0
  have hvarsEq : ∀ pol, premRHS.vars pol = conclRHS.vars pol := fun pol => by
    simp only [premRHS, conclRHS,
      sUnary_vars (.prim negOp) harNeg .dual hotNeg .fSort (negArgSort negOp hotNeg),
      sUnary_vars (.prim bdiaOp) harBdia .pos hotBdia .fSort (fPosArgSort bdiaOp hotBdia),
      sUnary_vars (.prim bboxOp) harBbox .pos hotBbox .gSort (gPosArgSort bboxOp hotBbox),
      OrderType.mul_pos]
  have hconclEq :
      (ruleFundModal negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia harBbox hotBbox).concl.inst ρ
        = (Γ, conclRHS) := by
    simp only [ruleFundModal_concl, MSequent.inst_mk, MStruct.inst_mvar,
      mUnary_inst (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox),
      mUnary_inst (.prim negOp) .fSort (negArgSort negOp hotNeg)]
    rfl
  rw [hconclEq]
  intro h C Z hplug
  match h, C, Z, hplug with
  | h, .left c Δ', Z, hplug =>
    simp only [SeqCtx.plug_left] at hplug; obtain ⟨hc, rfl⟩ := Prod.mk.inj hplug
    let d := wP h (.left c premRHS) Z (by simp [hc])
    refine MaeharaInterpData.mkOfVars d.formula d.derivLeft ?_ fun pol => ?_
    · rw [SeqCtx.plug_left]
      exact cutFree_ruleFundModal_apply negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
        harBbox hotBbox hmem (by simpa [SeqCtx.plug_left] using d.derivCtx)
    · have hC : (SeqCtx.left c premRHS).vars pol = (SeqCtx.left c conclRHS).vars pol := by
        cases h <;> simp [SeqCtx.vars_left_fSort, SeqCtx.vars_left_gSort, hvarsEq]
      rw [← hC]; exact d.vars_sub pol
  | _, .right Γ' .hole, Z, hplug =>
    simp only [SeqCtx.plug_right, Ctx.plug_hole] at hplug; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hplug
    let d := wP .gSort (.right Γ .hole) premRHS (by simp)
    refine MaeharaInterpData.mkOfVars d.formula ?_ d.derivCtx fun pol => ?_
    · exact cutFree_ruleFundModal_apply negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
        harBbox hotBbox hmem d.derivLeft
    · rw [← hvarsEq pol]; exact d.vars_sub pol
  | h, .right Γ' (.op o₁ j₁ rest₁ sub₁), Z, hplug =>
    simp only [SeqCtx.plug_right] at hplug; obtain ⟨hΓ, hc₁⟩ := Prod.mk.inj hplug; subst hΓ
    obtain rfl := plug_op_sUnary_arg (.prim bboxOp) (gPosArgSort bboxOp hotBbox) hc₁
    have hsub₁ := plug_op_sUnary_sub (.prim bboxOp) (gPosArgSort bboxOp hotBbox) hc₁
    let C₀ : SeqCtx sig α h := .right Γ (.op (.prim bboxOp) j₁ rest₁ sub₁)
    let sub₁' : Ctx sig α h .gSort :=
      cast (congrArg (Ctx sig α h) (gPosArgSort bboxOp hotBbox j₁)) sub₁
    have hsub₁' : sub₁'.plug Z = sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) Υ :=
      (ctx_cast_plug (gPosArgSort bboxOp hotBbox j₁) sub₁ Z).trans hsub₁
    have hplug₀ : ∀ W : Struct sig α h,
        C₀.plug W =
          (Γ, sUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox) (sub₁'.plug W)) := fun W =>
      by
        rw [show C₀ = .right Γ (.op (.prim bboxOp) j₁ rest₁ sub₁) from rfl, SeqCtx.plug_right,
          plug_op_sUnary_replace (.prim bboxOp) harBbox (gPosArgSort bboxOp hotBbox),
          ctx_cast_plug (gPosArgSort bboxOp hotBbox j₁) sub₁ W]
    have hvars₀ : ∀ pol, C₀.vars pol = (SeqCtx.right Γ sub₁').vars pol := fun pol => by
      cases h <;> simp [C₀, sub₁', SeqCtx.vars_right_fSort, SeqCtx.vars_right_gSort,
        vars_ctx_op_unary (.prim bboxOp) harBbox .pos hotBbox,
        ctx_cast_vars (gPosArgSort bboxOp hotBbox j₁) sub₁, OrderType.mul_pos]
    change MaeharaInterpData sig RSet C₀ Z
    match h, C₀, sub₁', Z, hsub₁', hplug₀, hvars₀ with
    | _, C₀, .hole, Z, hsub₁', hplug₀, hvars₀ =>
      rw [Ctx.plug_hole] at hsub₁'; subst hsub₁'
      let C₁ : SeqCtx sig α .fSort :=
        .right Γ (mkUnaryCtx (.prim negOp) harNeg (negArgSort negOp hotNeg)
          (mkUnaryCtx (.prim bdiaOp) harBdia (fPosArgSort bdiaOp hotBdia) .hole))
      let d := wP .fSort C₁ Υ (by
        rw [show C₁ = _ from rfl, SeqCtx.plug_right,
          mkUnaryCtx_plug (.prim negOp) harNeg (negArgSort negOp hotNeg),
          mkUnaryCtx_plug (.prim bdiaOp) harBdia (fPosArgSort bdiaOp hotBdia), Ctx.plug_hole])
      let γ : Formula sig α := fUnary negOp d.formula
      have dLeft : CutFreeDeriv sig RSet α
          (mkFormulaSeq (sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) Υ) γ) :=
        .gL negOp (fun _ => d.formula) _ fun i =>
          cutFree_mkFormulaSeq_cast (negArgSort negOp hotNeg i).symm Υ d.formula d.derivLeft
      have dCtx₁ := cutFree_ruleFundModal_apply negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
        harBbox hotBbox hmem (by
          have hplugC₁ : ∀ W : Struct sig α .fSort,
              C₁.plug W =
                (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
                  (sUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) W)) := fun W => by
            rw [show C₁ = _ from rfl, SeqCtx.plug_right,
              mkUnaryCtx_plug (.prim negOp) harNeg (negArgSort negOp hotNeg),
              mkUnaryCtx_plug (.prim bdiaOp) harBdia (fPosArgSort bdiaOp hotBdia), Ctx.plug_hole]
          have hd := d.derivCtx
          rw [hplugC₁] at hd
          exact hd)
      have dCtx₂ : CutFreeDeriv sig RSet α
          (Γ, sUnary (.prim bboxOp) .gSort (gPosArgSort bboxOp hotBbox) (.form .gSort γ)) := by
        let k₀ : Fin (sig.arity bboxOp) := ⟨0, by omega⟩
        let args₁ : (i : Fin (sig.arity bboxOp)) →
            Struct sig α (SortTag.gSort.act (sig.ot bboxOp i)) :=
          fun i => cast (congrArg (Struct sig α) (gPosArgSort bboxOp hotBbox i).symm)
            (sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) (.form .fSort d.formula))
        let args₂ : (i : Fin (sig.arity bboxOp)) →
            Struct sig α (SortTag.gSort.act (sig.ot bboxOp i)) :=
          fun i => cast (congrArg (Struct sig α) (gPosArgSort bboxOp hotBbox i).symm)
            (.form .gSort γ)
        have dF := CutFreeDeriv.display (DisplayStep.fwd bboxOp k₀ args₁ Γ) dCtx₁
        have hstep : CutFreeDeriv sig RSet α
            (mkOrientedSeq (args₂ k₀)
              (.op (sig.resStructOp bboxOp k₀) (resArgs bboxOp k₀ args₁ Γ))) := by
          have hP : ∀ (s₁ : SortTag) (heq : s₁ = .gSort) (P' : Struct sig α s₁.flip),
              CutFreeDeriv sig RSet α
                (mkOrientedSeq (cast (congrArg (Struct sig α) heq.symm)
                  (sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg) (.form .fSort d.formula)))
                  P') →
              CutFreeDeriv sig RSet α
                (mkOrientedSeq (cast (congrArg (Struct sig α) heq.symm) (.form .gSort γ)) P') := by
            intro s₁ heq P' dF'
            subst heq
            have hcastForm : ∀ {t₁ t₂ : SortTag} (h : t₁ = t₂) (A : Formula sig α),
                cast (congrArg (Struct sig α) h) (.form t₁ A) = .form t₂ A := by
              intro t₁ t₂ h A; subst h; rfl
            have hformEq : (fun i : Fin (sig.arity negOp) =>
                cast (congrArg (Struct sig α) (negArgSort negOp hotNeg i).symm)
                  (.form .fSort d.formula)) =
                (fun i => .form (SortTag.gSort.act (sig.ot negOp i)) d.formula) :=
              funext fun i => hcastForm (negArgSort negOp hotNeg i).symm d.formula
            let P'' : Struct sig α .fSort := P'
            have hdF'' : CutFreeDeriv sig RSet α
                (P'', .op (.prim negOp)
                  (fun i => .form (SortTag.gSort.act (sig.ot negOp i)) d.formula)) :=
              congrArg (fun f => (P'', Struct.op (.prim negOp) f)) hformEq ▸ dF'
            exact .gR negOp (fun _ => d.formula) hdF''
          exact hP _ (gPosArgSort bboxOp hotBbox k₀) _ dF
        have hresEq : resArgs bboxOp k₀ args₂ Γ = resArgs bboxOp k₀ args₁ Γ :=
          resArgs_congr bboxOp k₀ (fun i hi => absurd (Fin.ext (by omega)) hi) Γ
        rw [← hresEq] at hstep
        exact CutFreeDeriv.display (DisplayStep.bwd bboxOp k₀ args₂ Γ) hstep
      have dCtx : CutFreeDeriv sig RSet α (C₀.plug (.form .gSort γ)) := by
        rw [hplug₀, Ctx.plug_hole]; exact dCtx₂
      refine MaeharaInterpData.mkOfVars γ dLeft dCtx fun pol => ?_
      have hC₁vars : C₁.vars pol.opp = Γ.vars pol := by
        simp [C₁, SeqCtx.vars_right_fSort, mkUnaryCtx_vars (.prim negOp) harNeg .dual hotNeg,
          mkUnaryCtx_vars (.prim bdiaOp) harBdia .pos hotBdia]
      have hCvars : C₀.vars pol = Γ.vars pol := by
        rw [hvars₀]; simp [SeqCtx.vars_right_gSort]
      rw [fUnary_vars negOp harNeg .dual hotNeg,
        sUnary_vars (.prim negOp) harNeg .dual hotNeg .fSort (negArgSort negOp hotNeg), hCvars]
      simpa [hC₁vars] using d.vars_sub pol.opp
    | h, C₀, .op o₂ j₂ rest₂ sub₂, Z, hsub₁', hplug₀, hvars₀ =>
      obtain rfl := plug_op_sUnary_arg (.prim negOp) (negArgSort negOp hotNeg) hsub₁'
      have hsub₂ := plug_op_sUnary_sub (.prim negOp) (negArgSort negOp hotNeg) hsub₁'
      let sub₂' : Ctx sig α h .fSort :=
        cast (congrArg (Ctx sig α h) (negArgSort negOp hotNeg j₂)) sub₂
      have hsub₂' : sub₂'.plug Z = Υ :=
        (ctx_cast_plug (negArgSort negOp hotNeg j₂) sub₂ Z).trans hsub₂
      let C₁ : SeqCtx sig α h :=
        .right Γ (mkUnaryCtx (.prim negOp) harNeg (negArgSort negOp hotNeg)
          (mkUnaryCtx (.prim bdiaOp) harBdia (fPosArgSort bdiaOp hotBdia) sub₂'))
      let d := wP h C₁ Z (by
        rw [show C₁ = _ from rfl, SeqCtx.plug_right,
          mkUnaryCtx_plug (.prim negOp) harNeg (negArgSort negOp hotNeg),
          mkUnaryCtx_plug (.prim bdiaOp) harBdia (fPosArgSort bdiaOp hotBdia), hsub₂'])
      refine MaeharaInterpData.mkOfVars d.formula d.derivLeft ?_ fun pol => ?_
      · rw [hplug₀,
          plug_op_sUnary_replace (.prim negOp) harNeg (negArgSort negOp hotNeg),
          ← ctx_cast_plug (negArgSort negOp hotNeg j₂) sub₂ (.form h d.formula)]
        exact cutFree_ruleFundModal_apply negOp bdiaOp bboxOp harNeg hotNeg harBdia hotBdia
          harBbox hotBbox hmem (by
            have hplugC₁ : ∀ W : Struct sig α h,
                C₁.plug W =
                  (Γ, sUnary (.prim negOp) .fSort (negArgSort negOp hotNeg)
                    (sUnary (.prim bdiaOp) .fSort (fPosArgSort bdiaOp hotBdia) (sub₂'.plug W))) :=
              fun W => by
                rw [show C₁ = _ from rfl, SeqCtx.plug_right,
                  mkUnaryCtx_plug (.prim negOp) harNeg (negArgSort negOp hotNeg),
                  mkUnaryCtx_plug (.prim bdiaOp) harBdia (fPosArgSort bdiaOp hotBdia)]
            have hd := d.derivCtx
            rw [hplugC₁] at hd
            exact hd)
      · have hC : C₁.vars pol = C₀.vars pol := by
          rw [hvars₀]
          cases h <;> simp [C₁, sub₂', SeqCtx.vars_right_fSort, SeqCtx.vars_right_gSort,
            mkUnaryCtx_vars (.prim negOp) harNeg .dual hotNeg,
            mkUnaryCtx_vars (.prim bdiaOp) harBdia .pos hotBdia,
            vars_ctx_op_unary (.prim negOp) harNeg .dual hotNeg,
            ctx_cast_vars (negArgSort negOp hotNeg j₂) sub₂, OrderType.mul_pos]
        rw [← hC]; exact d.vars_sub pol

end MaeharaRuleFundModal

/-! ### Corollary 4.5: Constructive Lyndon Interpolation for Fundamental Logic and Expansions -/

section Corollary45

/-- The Lyndon interpolation property for an axiomatic LE-logic `LELogicDeriv sig ax`. -/
def HasLogicLyndonInterpolation (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) : Prop :=
  ∀ {φ ψ : Formula sig α}, LELogicDeriv sig ax φ ψ →
    ∃ γ : Formula sig α,
      LELogicDeriv sig ax φ γ ∧
      LELogicDeriv sig ax γ ψ ∧
      γ.posVars ⊆ φ.posVars ∩ ψ.posVars ∧
      γ.negVars ⊆ φ.negVars ∩ ψ.negVars

@[simp] theorem hasLogicLyndonInterpolation_iff (sig : LESig.{u}) {α : Type w}
    (ax : Set (Formula sig α × Formula sig α)) :
    HasLogicLyndonInterpolation sig ax ↔
      ∀ {φ ψ : Formula sig α}, LELogicDeriv sig ax φ ψ →
        ∃ γ : Formula sig α,
          LELogicDeriv sig ax φ γ ∧
          LELogicDeriv sig ax γ ψ ∧
          γ.posVars ⊆ φ.posVars ∩ ψ.posVars ∧
          γ.negVars ⊆ φ.negVars ∩ ψ.negVars := by rfl

/-- Corollary 4.5 (general unary tense modal expansion form): for ANY unary fully residuated
signature `sig` with unary antitone negation `negOp`, any analytic rule set `RSet` containing
`ruleFundNeg` whose remaining rules constructively preserve `MaeharaWitness`, and any axiom set
`ax` sound and complete for `D.LE + RSet`, both local Maehara/Lyndon interpolation for `D.LE + RSet`
and Lyndon interpolation for `LELogicDeriv sig ax` hold. -/
theorem corollary_4_5_lyndon_interpolation_of_unary_tense_rules {sig : LESig.{u}} {α : Type w}
    (hU : IsUnarySig sig) (hfull : sig.IsFullyResiduated)
    (negOp : sig.Op .gSort) (har : sig.arity negOp = 1) (hot : ∀ i, sig.ot negOp i = .dual)
    (ax : Set (Formula sig α × Formula sig α)) (RSet : Set (AnalyticStructuralRule sig))
    (hOther : ∀ (r : AnalyticStructuralRule sig), r ∈ RSet → r ≠ ruleFundNeg negOp har hot →
      ∀ (ρ : (s : SortTag) → ℕ → Struct sig α s),
        ((i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ)) →
        ((i : Fin r.numPrem) → MaeharaWitness sig RSet ((r.premises i).inst ρ)) →
        MaeharaWitness sig RSet (r.concl.inst ρ))
    (hComplete : ∀ {φ ψ : Formula sig α},
      Provable sig RSet α (.form .fSort φ, .form .gSort ψ) ↔ LELogicDeriv sig ax φ ψ) :
    (HasLocalMaeharaProp sig RSet α ∧ HasLocalLyndonProp sig RSet α) ∧
      HasLogicLyndonInterpolation sig ax := by
  classical
  have hR : ∀ (r : AnalyticStructuralRule sig) (_ : r ∈ RSet)
      (ρ : (s : SortTag) → ℕ → Struct sig α s),
      ((i : Fin r.numPrem) → CutFreeDeriv sig RSet α ((r.premises i).inst ρ)) →
      ((i : Fin r.numPrem) → MaeharaWitness sig RSet ((r.premises i).inst ρ)) →
      MaeharaWitness sig RSet (r.concl.inst ρ) := fun r hr ρ ds ws => by
    by_cases hneg : r = ruleFundNeg negOp har hot
    · subst hneg; exact proposition_4_4_ruleFundNeg_prim hU hfull negOp har hot hr ρ ds
    · exact hOther r hr hneg ρ ds ws
  refine ⟨local_maehara_lyndon_of_constructive_rules hR, fun {φ ψ} hd => ?_⟩
  rcases provable_iff_cutFreeProvable.mp (hComplete.mpr hd) with ⟨d⟩
  let w := computeMaehara_of_rules hR d
  have hL := (isLyndonInterpolant_iff ..).mp w.isLyndonInterpolant
  exact ⟨w.lyndonFormula, hComplete.mp hL.1, hComplete.mp hL.2.1,
    by simpa [Struct.vars_form] using hL.2.2.1, by simpa [Struct.vars_form] using hL.2.2.2⟩

/-- Corollary 4.5 (Fundamental Logic): Fundamental Logic (`LELogicDeriv sigFund (axFund α)`)
enjoys the constructive Lyndon interpolation property, and $\mathbf{D.FL}$ enjoys local Maehara
and local Lyndon interpolation. -/
theorem corollary_4_5_lyndon_interpolation_fundamentalLogic (α : Type w) :
    (HasLocalMaeharaProp sigFund rulesFund α ∧ HasLocalLyndonProp sigFund rulesFund α) ∧
      HasLogicLyndonInterpolation sigFund (axFund α) :=
  corollary_4_5_lyndon_interpolation_of_unary_tense_rules sigFund_isUnary sigFund_isFullyResiduated
    fundNeg rfl (fun _ => rfl) (axFund α) rulesFund
    (fun _ hr hne => False.elim (hne ((mem_rulesFund_iff _).mp hr)))
    provable_iff_leLogicDeriv_fund

/-- Corollary 4.5 (Tense Fundamental Modal Logic): Tense Fundamental Modal Logic
(`LELogicDeriv sigTenseFundModal (axTenseFundModal α)`) enjoys the constructive Lyndon
interpolation property, and $\mathbf{D.TFML}$ enjoys local Maehara and local Lyndon
interpolation. -/
theorem corollary_4_5_lyndon_interpolation_tenseFundamentalModalLogic (α : Type w) :
    (HasLocalMaeharaProp sigTenseFundModal rulesTenseFundModal α ∧
      HasLocalLyndonProp sigTenseFundModal rulesTenseFundModal α) ∧
      HasLogicLyndonInterpolation sigTenseFundModal (axTenseFundModal α) :=
  corollary_4_5_lyndon_interpolation_of_unary_tense_rules sigTenseFundModal_isUnary
    sigTenseFundModal_isFullyResiduated tfNeg rfl (fun _ => rfl)
    (axTenseFundModal α) rulesTenseFundModal
    (fun r hr hne ρ _ ws => by
      have hmod : r = ruleFundModal tfNeg tfBdia tfBbox rfl (fun _ => rfl)
          rfl (fun _ => rfl) rfl (fun _ => rfl) :=
        ((mem_rulesTenseFundModal_iff r).mp hr).resolve_left hne
      subst hmod
      exact maehara_ruleFundModal tfNeg tfBdia tfBbox
        rfl (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ => rfl)
        ((mem_rulesTenseFundModal_iff _).mpr (Or.inr rfl)) ρ ws)
    provable_iff_leLogicDeriv_tenseFundModal

end Corollary45

end Papers.arxiv_2605_17161

end
