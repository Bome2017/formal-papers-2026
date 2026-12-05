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

public import PaperLib.Logic.ProofTheory.DisplayCalculus.Context

/-!
# Display Equivalence and the Converse Display Property

Formalization of display-equivalence properties for proper display calculi ($\mathbf{D.LE}$),
culminating in the converse display decomposition lemma showing that whenever
$\Pi \vdash \Sigma \equiv_D \Pi' \vdash \Sigma'$, at least one of $\Pi'$ or $\Sigma'$ occurs as a
substructure of $\Pi \vdash \Sigma$ whose uniform display yields $\Pi' \vdash \Sigma'$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_17161.NoMultiCoordPrimRes`,
  `Papers.arxiv_2605_17161.noMultiCoordPrimRes_of_noPrimRes`,
  `Papers.arxiv_2605_17161.noMultiCoordPrimRes_of_unary`.
- `Papers.arxiv_2605_17161.displayEquiv_equivalence`.
- `Papers.arxiv_2605_17161.IsSubstruct`, `Papers.arxiv_2605_17161.substructPolarity`.
- `Papers.arxiv_2605_17161.displayEquiv_vars_eq`,
  `Papers.arxiv_2605_17161.seqCtx_vars_eq_of_uniform_display`.
- `Papers.arxiv_2605_17161.lemma_2_5_four_possible_decompositions`,
  `Papers.arxiv_2605_17161.counterexample_lemma_2_5_without_noMultiCoordPrimRes`.

## Source correspondence

- `main.tex` (Section 2.3, `def:display_equivalence`):
  `displayEquiv_equivalence`.
- `main.tex` (Section 2.3, substructures and polarity):
  `IsSubstruct`, `substructPolarity`.
- `main.tex` (Section 2.3, Lemma 2.5,
  `lem:four_possible_decompositions`, line 643): `lemma_2_5_four_possible_decompositions`
  (repaired with `NoMultiCoordPrimRes`) and
  `counterexample_lemma_2_5_without_noMultiCoordPrimRes` (necessity counterexample).

## Formalization notes

- Lemma 2.5 (`lem:four_possible_decompositions`, `main.tex:643`,
  `arXiv:2605.17161v1`) assumes no restriction on primitive residuals in an LE-signature. When
  multi-ary primitive connectives carry primitive residuals forming display cycles, a display
  equivalence `(Γ, Δ) ≡_D (Γ', Δ')` can permute arguments on both sides so that neither `Γ'` nor
  `Δ'` occurs as a substructure of `(Γ, Δ)`
  (`counterexample_lemma_2_5_without_noMultiCoordPrimRes`). Adding `NoMultiCoordPrimRes`
  (satisfied in particular by every signature with no primitive residuals or only unary
  connectives) yields the sharp repaired statement `lemma_2_5_four_possible_decompositions`.
-/

public section

universe u w

namespace Papers.arxiv_2605_17161

open DisplayCalculus

/-! ### Star-Shaped Display Condition, Substructures, and Polarity -/

/-- Star-shaped primitive-residuation condition on an LE-signature: no primitive connective of
arity at least two carries a primitive residual. -/
def NoMultiCoordPrimRes (sig : LESig.{u}) : Prop :=
  ∀ {s : SortTag} (o : sig.Op s) (k₁ k₂ : Fin (sig.arity o)),
    k₁ ≠ k₂ → sig.primRes o k₁ = none

/-- Definitional characterization of `NoMultiCoordPrimRes`. -/
theorem noMultiCoordPrimRes_def (sig : LESig.{u}) :
    NoMultiCoordPrimRes sig ↔
      ∀ {s : SortTag} (o : sig.Op s) (k₁ k₂ : Fin (sig.arity o)),
        k₁ ≠ k₂ → sig.primRes o k₁ = none := by rfl

/-- Any signature with no primitive residuals satisfies `NoMultiCoordPrimRes`. -/
theorem noMultiCoordPrimRes_of_noPrimRes {sig : LESig.{u}}
    (h : ∀ {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o)), sig.primRes o k = none) :
    NoMultiCoordPrimRes sig := fun o k₁ _ _ => h o k₁

/-- Any signature whose primitive connectives have arity at most one satisfies
`NoMultiCoordPrimRes`. -/
theorem noMultiCoordPrimRes_of_unary {sig : LESig.{u}}
    (h : ∀ {s : SortTag} (o : sig.Op s), sig.arity o ≤ 1) :
    NoMultiCoordPrimRes sig := by
  intro _ o k₁ k₂ hne; have := h o; exact absurd (Fin.ext (by omega)) hne

/-- Display equivalence is an equivalence relation on sequents. -/
theorem displayEquiv_equivalence {sig : LESig.{u}} {α : Type w} :
    Equivalence (DisplayEquiv sig α) where
  refl := DisplayEquiv.refl
  symm := DisplayEquiv.symm
  trans := DisplayEquiv.trans

/-- A structure `X` of sort `h` occurs as a substructure of a sequent `S` when some sequent
context `C` plugs `X` into `S`. -/
def IsSubstruct {sig : LESig.{u}} {α : Type w} (S : Sequent sig α) {h : SortTag}
    (X : Struct sig α h) : Prop :=
  ∃ C : SeqCtx sig α h, C.plug X = S

@[simp] theorem isSubstruct_iff {sig : LESig.{u}} {α : Type w} (S : Sequent sig α) {h : SortTag}
    (X : Struct sig α h) :
    IsSubstruct S X ↔ ∃ C : SeqCtx sig α h, C.plug X = S := by rfl

/-- Filling a sequent context `C` with `X` exhibits `X` as a substructure of `C.plug X`. -/
theorem isSubstruct_plug {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (C : SeqCtx sig α h) (X : Struct sig α h) : IsSubstruct (C.plug X) X := ⟨C, rfl⟩

/-- Polarity of a substructure occurrence according to its display sort: `pos` ($1$) on the
antecedent side and `dual` ($\partial$) on the succedent side. -/
def substructPolarity : SortTag → OrderType
  | .fSort => .pos
  | .gSort => .dual

@[simp] theorem substructPolarity_fSort : substructPolarity .fSort = .pos := by rfl
@[simp] theorem substructPolarity_gSort : substructPolarity .gSort = .dual := by rfl

/-- Display-equivalent sequents share identical polarized variable sets. -/
theorem displayEquiv_vars_eq {sig : LESig.{u}} {α : Type w} (pol : OrderType)
    {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    Sequent.vars pol S₁ = Sequent.vars pol S₂ := h.vars_eq pol

/-- Any structure `Y` uniformly displayed opposite the hole of a sequent context `C` carries
the exact same polarized variable set as `C`. -/
theorem seqCtx_vars_eq_of_uniform_display {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (pol : OrderType) (C : SeqCtx sig α h) (Y : Struct sig α h.flip)
    (hdisp : ∀ X : Struct sig α h, DisplayEquiv sig α (C.plug X) (mkOrientedSeq X Y)) :
    C.vars pol = Y.vars pol := by
  cases h with
  | fSort =>
    have hv := (hdisp .topHat).vars_eq pol
    rw [Sequent.vars_mkOrientedSeq] at hv
    cases C <;> simpa [Ctx.vars_plug] using hv
  | gSort =>
    have hv := (hdisp .botCheck).vars_eq pol.opp
    rw [Sequent.vars_mkOrientedSeq] at hv
    cases C <;> simpa [Ctx.vars_plug] using hv

/-! ### Private Structural Helpers for Converse Display Decomposition -/

section Internal

variable {sig : LESig.{u}} {α : Type w}

private theorem op_heq_congr {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    {o₁ : StructOp sig s₁} {o₂ : StructOp sig s₂} (ho : HEq o₁ o₂)
    {a₁ : (i : Fin o₁.arity) → Struct sig α (s₁.act (o₁.ot i))}
    {a₂ : (i : Fin o₂.arity) → Struct sig α (s₂.act (o₂.ot i))}
    (ha : ∀ (i : Fin o₁.arity) (j : Fin o₂.arity), i.val = j.val → HEq (a₁ i) (a₂ j)) :
    HEq (Struct.op o₁ a₁) (Struct.op o₂ a₂) := by
  subst hs; exact heq_of_eq (Struct.op_congr (eq_of_heq ho) ha)

private theorem op_inj_heq {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    {o₁ : StructOp sig s₁} {o₂ : StructOp sig s₂}
    {a₁ : (i : Fin o₁.arity) → Struct sig α (s₁.act (o₁.ot i))}
    {a₂ : (i : Fin o₂.arity) → Struct sig α (s₂.act (o₂.ot i))}
    (h : HEq (Struct.op o₁ a₁) (Struct.op o₂ a₂)) :
    HEq o₁ o₂ ∧ ∀ (i : Fin o₁.arity) (j : Fin o₂.arity), i.val = j.val → HEq (a₁ i) (a₂ j) := by
  subst hs; cases eq_of_heq h
  exact ⟨HEq.rfl, fun i j hij => by cases Fin.ext hij; rfl⟩

private theorem prim_cast_heq {s₁ s₂ : SortTag} (hs : s₁ = s₂) (o : sig.Op s₁) :
    HEq (StructOp.prim (cast (congrArg sig.Op hs) o)) (StructOp.prim o) := by subst hs; rfl

private theorem prim_ne_res_heq {s₁ s₀ : SortTag} (f : sig.Op s₁)
    (o : sig.Op s₀) (k : Fin (sig.arity o)) (hnone : sig.primRes o k = none)
    (hs : s₁ = OrderType.resSort s₀ (sig.ot o k))
    (h : HEq (StructOp.prim f) (StructOp.res o k hnone)) : False := by
  have aux : ∀ {t₁ t₂ : SortTag} (ht : t₁ = t₂) (x : StructOp sig t₁) (y : StructOp sig t₂),
      HEq x y → x.isPrim → y.isPrim := by
    intro _ _ ht x y hxy; subst ht; cases eq_of_heq hxy; exact id
  exact StructOp.isPrim_res o k hnone (aux hs _ _ h (StructOp.isPrim_prim f))

private theorem prim_inj_heq {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    {f : sig.Op s₁} {o : sig.Op s₂} (h : HEq (StructOp.prim f) (StructOp.prim o)) : HEq f o := by
  subst hs; cases eq_of_heq h; rfl

private theorem res_inj_heq {s₁ s₂ : SortTag}
    {f : sig.Op s₁} {j : Fin (sig.arity f)} {hf : sig.primRes f j = none}
    {o : sig.Op s₂} {k : Fin (sig.arity o)} {ho : sig.primRes o k = none}
    (hs : OrderType.resSort s₁ (sig.ot f j) = OrderType.resSort s₂ (sig.ot o k))
    (h : HEq (StructOp.res f j hf) (StructOp.res o k ho)) :
    s₁ = s₂ ∧ HEq f o ∧ j.val = k.val := by
  have aux : ∀ {t₁ t₂ : SortTag} (ht : t₁ = t₂) (x : StructOp sig t₁) (y : StructOp sig t₂),
      HEq x y →
      match x, y with
      | .res (s := a₁) f₁ j₁ _, .res (s := a₂) f₂ j₂ _ => a₁ = a₂ ∧ HEq f₁ f₂ ∧ j₁.val = j₂.val
      | _, _ => True := by
    intro _ _ ht x y hxy; subst ht; cases eq_of_heq hxy
    cases x with
    | prim _ => trivial
    | res _ _ _ => exact ⟨rfl, HEq.rfl, rfl⟩
  exact aux hs _ _ h

private theorem mkOrientedSeq_eq_cases {s h : SortTag}
    {A : Struct sig α s} {B : Struct sig α s.flip}
    {X : Struct sig α h} {Y : Struct sig α h.flip}
    (heq : mkOrientedSeq A B = mkOrientedSeq X Y) :
    (s = h ∧ HEq A X ∧ HEq B Y) ∨ (s = h.flip ∧ HEq A Y ∧ HEq B X) := by
  cases s <;> cases h
  · have h' : (A, B) = (X, Y) := heq; cases h'; exact Or.inl ⟨rfl, HEq.rfl, HEq.rfl⟩
  · have h' : (A, B) = (Y, X) := heq; cases h'; exact Or.inr ⟨rfl, HEq.rfl, HEq.rfl⟩
  · have h' : (B, A) = (X, Y) := heq; cases h'; exact Or.inr ⟨rfl, HEq.rfl, HEq.rfl⟩
  · have h' : (B, A) = (Y, X) := heq; cases h'; exact Or.inl ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem mkOrientedSeq_eq_of_heq {s h : SortTag}
    {A : Struct sig α s} {B : Struct sig α s.flip}
    {X : Struct sig α h} {Y : Struct sig α h.flip}
    (hs : s = h) (hA : HEq A X) (hB : HEq B Y) :
    mkOrientedSeq A B = mkOrientedSeq X Y := by
  subst hs; rw [eq_of_heq hA, eq_of_heq hB]

private theorem mkOrientedSeq_eq_of_heq_flip {s h : SortTag}
    {A : Struct sig α s} {B : Struct sig α s.flip}
    {X : Struct sig α h} {Y : Struct sig α h.flip}
    (hs : s = h.flip) (hA : HEq A Y) (hB : HEq B X) :
    mkOrientedSeq A B = mkOrientedSeq X Y := by
  cases s <;> cases h <;> cases hs
  · have h' : (A, B) = (Y, X) := Prod.ext (eq_of_heq hA) (eq_of_heq hB); exact h'
  · have h' : (B, A) = (X, Y) := Prod.ext (eq_of_heq hB) (eq_of_heq hA); exact h'

private theorem resArgs_inj_heq {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    {a₁ a₂ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i))}
    {Y₁ Y₂ : Struct sig α s.flip}
    (h : ∀ (i j : Fin (sig.resStructOp o k).arity), i.val = j.val →
      HEq (resArgs o k a₁ Y₁ i) (resArgs o k a₂ Y₂ j)) :
    Y₁ = Y₂ ∧ ∀ i, i ≠ k → a₁ i = a₂ i := by
  constructor
  · let k' : Fin (sig.resStructOp o k).arity := k.cast (sig.resStructOp_arity o k).symm
    exact eq_of_heq ((resArgs_heq_self o k a₁ Y₁ k' rfl).symm.trans
      ((h k' k' rfl).trans (resArgs_heq_self o k a₂ Y₂ k' rfl)))
  · intro i hik
    let i' : Fin (sig.resStructOp o k).arity := i.cast (sig.resStructOp_arity o k).symm
    have h1 := resArgs_heq_ne o k a₁ Y₁ i' (fun heq => hik (Fin.ext heq))
    have h2 := resArgs_heq_ne o k a₂ Y₂ i' (fun heq => hik (Fin.ext heq))
    have hic : i'.cast (sig.resStructOp_arity o k) = i := Fin.ext rfl
    rw [hic] at h1 h2; exact eq_of_heq (h1.symm.trans ((h i' i' rfl).trans h2))

/-! #### Local Peeling and Display Partner -/

private def fillRest {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (Z : Struct sig α (s.act (o.ot k))) :
    (i : Fin o.arity) → Struct sig α (s.act (o.ot i)) :=
  fun i => if hi : i = k then hi ▸ Z else rest i hi

private theorem fillRest_self {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (Z : Struct sig α (s.act (o.ot k))) : fillRest o k rest Z k = Z := by
  dsimp only [fillRest]; split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem fillRest_ne {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (Z : Struct sig α (s.act (o.ot k))) {i : Fin o.arity} (hi : i ≠ k) :
    fillRest o k rest Z i = rest i hi := by
  dsimp only [fillRest]; split_ifs with h
  · exact absurd h hi
  · rfl

private theorem fillRest_eta {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (args : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))) :
    fillRest o k (fun i _ => args i) (args k) = args := by
  funext i; by_cases hi : i = k
  · subst hi; exact fillRest_self o i _ (args i)
  · exact fillRest_ne o k _ (args k) hi

private def unpeelArgs {s₀ : SortTag} (f : sig.Op s₀) (j : Fin (sig.arity f))
    (rargs : (i : Fin (sig.arity f)) →
      Struct sig α ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j i)))
    (Y : Struct sig α (OrderType.resSort s₀ (sig.ot f j)).flip) :
    (i : Fin (sig.arity f)) → Struct sig α (s₀.act (sig.ot f i)) :=
  fun i =>
    if hi : i = j then cast (congrArg (Struct sig α) (by rw [hi, OrderType.resSort_flip])) Y
    else cast (congrArg (Struct sig α) (OrderType.act_resOT_ne s₀ (sig.ot f) hi)) (rargs i)

private theorem unpeelArgs_self {s₀ : SortTag} (f : sig.Op s₀) (j : Fin (sig.arity f))
    (rargs : (i : Fin (sig.arity f)) →
      Struct sig α ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j i)))
    (Y : Struct sig α (OrderType.resSort s₀ (sig.ot f j)).flip) :
    HEq (unpeelArgs f j rargs Y j) Y := by
  dsimp only [unpeelArgs]; split_ifs with h
  · exact cast_heq _ Y
  · exact absurd rfl h

private theorem unpeelArgs_ne {s₀ : SortTag} (f : sig.Op s₀) (j : Fin (sig.arity f))
    (rargs : (i : Fin (sig.arity f)) →
      Struct sig α ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j i)))
    (Y : Struct sig α (OrderType.resSort s₀ (sig.ot f j)).flip)
    {i : Fin (sig.arity f)} (hi : i ≠ j) :
    HEq (unpeelArgs f j rargs Y i) (rargs i) := by
  dsimp only [unpeelArgs]; split_ifs with h
  · exact absurd h hi
  · exact cast_heq _ (rargs i)

private theorem unpeelArgs_congr {s₀ : SortTag} (f : sig.Op s₀) (j : Fin (sig.arity f))
    {r₁ r₂ : (i : Fin (sig.arity f)) →
      Struct sig α ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j i))}
    (hr : ∀ i, i ≠ j → r₁ i = r₂ i)
    (Y : Struct sig α (OrderType.resSort s₀ (sig.ot f j)).flip) :
    unpeelArgs f j r₁ Y = unpeelArgs f j r₂ Y := by
  funext i; dsimp only [unpeelArgs]; split_ifs with hi
  · rfl
  · rw [hr i hi]

private theorem unpeelRes_step {s₀ : SortTag} (f : sig.Op s₀) (j : Fin (sig.arity f))
    (hnone : sig.primRes f j = none)
    (rargs : (i : Fin (StructOp.res f j hnone).arity) →
      Struct sig α ((OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot i)))
    (Y : Struct sig α (OrderType.resSort s₀ (sig.ot f j)).flip) :
    DisplayStep sig α
      (mkOrientedSeq (.op (.res f j hnone) rargs) Y)
      (mkOrientedSeq (.op (.prim f) (unpeelArgs f j rargs Y))
        (cast (congrArg (Struct sig α) (OrderType.act_resOT_self s₀ (sig.ot f) j)) (rargs j))) := by
  let Y₀ := cast (congrArg (Struct sig α) (OrderType.act_resOT_self s₀ (sig.ot f) j)) (rargs j)
  have hstep := DisplayStep.bwd f j (unpeelArgs f j rargs Y) Y₀
  have hop : Struct.op (sig.resStructOp f j) (resArgs f j (unpeelArgs f j rargs Y) Y₀) =
      Struct.op (.res f j hnone) rargs := by
    refine Struct.op_congr (sig.resStructOp_of_none f j hnone) fun i i' hi => ?_
    let i₀ : Fin (sig.arity f) := i'
    by_cases hij : i₀ = j
    · have hi' : i' = j := Fin.ext (congrArg Fin.val hij)
      have hheq : HEq (rargs j) (rargs i') := by cases hi'; rfl
      exact (resArgs_heq_self f j _ Y₀ i (hi.trans (congrArg Fin.val hij))).trans
        ((cast_heq _ _).trans hheq)
    · have h1 := resArgs_heq_ne f j (unpeelArgs f j rargs Y) Y₀ i
        (by rw [hi]; exact fun h => hij (Fin.ext h))
      have hic : i.cast (sig.resStructOp_arity f j) = i₀ := Fin.ext hi
      rw [hic] at h1; exact h1.trans (unpeelArgs_ne f j rargs Y hij)
  have hseq := mkOrientedSeq_eq_of_heq_flip (OrderType.resSort_flip s₀ (sig.ot f j)).symm
    (unpeelArgs_self f j rargs Y) (heq_of_eq hop)
  exact hseq ▸ hstep

private def peelPrim {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (rest : (i : Fin (sig.arity o)) → i ≠ k → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) : Struct sig α (OrderType.resSort s (sig.ot o k)) :=
  .op (sig.resStructOp o k) (resArgs o k (fillRest (.prim o) k rest (.form _ .bot)) Y)

private theorem peelPrim_display {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (rest : (i : Fin (sig.arity o)) → i ≠ k → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) (Z : Struct sig α (s.act (sig.ot o k))) :
    DisplayEquiv sig α
      (mkOrientedSeq (.op (.prim o) (fillRest (.prim o) k rest Z)) Y)
      (mkOrientedSeq Z (peelPrim o k rest Y)) := by
  have hstep := DisplayStep.fwd o k (fillRest (.prim o) k rest Z) Y
  have hargk : fillRest (.prim o) k rest Z k = Z := fillRest_self (.prim o) k rest Z
  have hres := resArgs_congr o k (args₁ := fillRest (.prim o) k rest Z)
    (args₂ := fillRest (.prim o) k rest (.form _ .bot))
    (fun i hi =>
      (fillRest_ne (.prim o) k rest Z hi).trans
        (fillRest_ne (.prim o) k rest (.form _ .bot) hi).symm) Y
  rw [hargk, hres] at hstep; exact DisplayEquiv.single hstep

private def peelOp : {s : SortTag} → (o : StructOp sig s) → (k : Fin o.arity) →
    ((i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i))) →
    Struct sig α s.flip → Struct sig α (s.act (o.ot k)).flip
  | _, .prim f, k, rest, Y => peelPrim f k rest Y
  | _, .res (s := s₀) f j hnone, k, rest, Y =>
    let k' : Fin (sig.arity f) := k
    let r0 := fillRest (.res f j hnone) k rest (.form _ .bot)
    if hk : k' = j then
      cast (congrArg (Struct sig α) (Eq.symm (by
        change ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k')).flip = s₀
        rw [hk, OrderType.act_resOT_self, SortTag.flip_flip])))
        (.op (.prim f) (unpeelArgs f j r0 Y))
    else
      cast (congrArg (Struct sig α) (Eq.symm (by
        change ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k')).flip =
          OrderType.resSort s₀ (sig.ot f k')
        rw [OrderType.act_resOT_ne s₀ (sig.ot f) hk]; rfl)))
        (peelPrim f k' (fun i _ => unpeelArgs f j r0 Y i)
          (cast (congrArg (Struct sig α) (OrderType.act_resOT_self s₀ (sig.ot f) j)) (r0 j)))

private theorem peelOp_display {s : SortTag} (o : StructOp sig s) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (s.act (o.ot i)))
    (Y : Struct sig α s.flip) (Z : Struct sig α (s.act (o.ot k))) :
    DisplayEquiv sig α
      (mkOrientedSeq (.op o (fillRest o k rest Z)) Y)
      (mkOrientedSeq Z (peelOp o k rest Y)) := by
  cases o with
  | prim f => exact peelPrim_display f k rest Y Z
  | res f j hnone =>
    rename_i s₀
    let k' : Fin (sig.arity f) := k
    let rZ := fillRest (.res f j hnone) k rest Z
    let r0 := fillRest (.res f j hnone) k rest (.form _ .bot)
    have hstep1 := unpeelRes_step f j hnone rZ Y
    dsimp only [peelOp]
    split_ifs with hk
    · have hk' : k' = j := hk
      have hu : unpeelArgs f j rZ Y = unpeelArgs f j r0 Y :=
        unpeelArgs_congr f j (fun i hi => by
          have hik : (i : Fin (StructOp.res f j hnone).arity) ≠ k := fun h => hi (h.trans hk)
          exact (fillRest_ne (.res f j hnone) k rest Z hik).trans
            (fillRest_ne (.res f j hnone) k rest (.form _ .bot) hik).symm) Y
      have hrj : HEq (rZ j) Z := by
        have hjk : (j : Fin (StructOp.res f j hnone).arity) = k := hk.symm
        subst hjk; exact heq_of_eq (fillRest_self _ _ rest Z)
      refine DisplayEquiv.single (Eq.mp (congrArg (DisplayStep sig α _) ?_) hstep1)
      refine mkOrientedSeq_eq_of_heq_flip ?_ ?_ ?_
      · change s₀ =
          ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k')).flip
        rw [hk', OrderType.act_resOT_self, SortTag.flip_flip]
      · exact (heq_of_eq (congrArg (Struct.op (.prim f)) hu)).trans (cast_heq _ _).symm
      · exact (cast_heq _ _).trans hrj
    · let Z' : Struct sig α (s₀.act (sig.ot f k')) := unpeelArgs f j rZ Y k'
      have hZ' : HEq Z' Z :=
        (unpeelArgs_ne f j rZ Y hk).trans (heq_of_eq (fillRest_self _ k rest Z))
      have hrest : fillRest (.prim f) k' (fun i _ => unpeelArgs f j r0 Y i) Z' =
          unpeelArgs f j rZ Y := by
        funext i; by_cases hi : i = k'
        · subst hi; exact fillRest_self (.prim f) i _ Z'
        · refine (fillRest_ne (.prim f) k' (fun i _ => unpeelArgs f j r0 Y i) Z' hi).trans ?_
          dsimp only [unpeelArgs]; split_ifs with hj
          · rfl
          · congr 1
            have hik : (i : Fin (StructOp.res f j hnone).arity) ≠ k := hi
            exact (fillRest_ne (.res f j hnone) k rest (.form _ .bot) hik).trans
              (fillRest_ne (.res f j hnone) k rest Z hik).symm
      have hrj : rZ j = r0 j := by
        have hjk : (j : Fin (StructOp.res f j hnone).arity) ≠ k := Ne.symm hk
        exact (fillRest_ne (.res f j hnone) k rest Z hjk).trans
          (fillRest_ne (.res f j hnone) k rest (.form _ .bot) hjk).symm
      have hstep2 := peelPrim_display f k' (fun i _ => unpeelArgs f j r0 Y i)
        (cast (congrArg (Struct sig α) (OrderType.act_resOT_self s₀ (sig.ot f) j)) (r0 j)) Z'
      have hmid : mkOrientedSeq (.op (.prim f) (fillRest (.prim f) k'
            (fun i _ => unpeelArgs f j r0 Y i) Z'))
          (cast (congrArg (Struct sig α) (OrderType.act_resOT_self s₀ (sig.ot f) j)) (r0 j)) =
          mkOrientedSeq (.op (.prim f) (unpeelArgs f j rZ Y))
          (cast (congrArg (Struct sig α) (OrderType.act_resOT_self s₀ (sig.ot f) j)) (rZ j)) := by
        rw [hrest, hrj]
      refine DisplayEquiv.trans (DisplayEquiv.single hstep1) ?_
      rw [← hmid]
      refine Eq.mp (congrArg (DisplayEquiv sig α _) ?_) hstep2
      refine mkOrientedSeq_eq_of_heq
        (show s₀.act (sig.ot f k') =
          (OrderType.resSort s₀ (sig.ot f j)).act ((StructOp.res f j hnone).ot k) by
          change s₀.act (sig.ot f k') =
            (OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k')
          rw [OrderType.act_resOT_ne s₀ (sig.ot f) hk])
        hZ' (cast_heq _ _).symm

private def localPartnerCtx {h : SortTag} :
    {s : SortTag} → Ctx sig α h s → Struct sig α s.flip → Struct sig α h.flip
  | _, .hole, Y => Y
  | _, .op o k rest sub, Y => localPartnerCtx sub (peelOp o k rest Y)

private theorem localPartnerCtx_display {h s : SortTag} (C : Ctx sig α h s)
    (Y : Struct sig α s.flip) (X : Struct sig α h) :
    DisplayEquiv sig α (mkOrientedSeq (C.plug X) Y) (mkOrientedSeq X (localPartnerCtx C Y)) := by
  induction C with
  | hole => rw [Ctx.plug_hole]; exact DisplayEquiv.refl _
  | op o k rest sub ih =>
    rw [Ctx.plug_op]
    exact DisplayEquiv.trans (peelOp_display o k rest Y (sub.plug X)) (ih (peelOp o k rest Y))

private def localPartner {h : SortTag} : SeqCtx sig α h → Struct sig α h.flip
  | .left C Δ => localPartnerCtx C Δ
  | .right Γ C => localPartnerCtx C Γ

private theorem localPartner_display {h : SortTag} (C : SeqCtx sig α h) (X : Struct sig α h) :
    DisplayEquiv sig α (C.plug X) (mkOrientedSeq X (localPartner C)) := by
  cases C with
  | left C Δ => rw [SeqCtx.plug_left]; exact localPartnerCtx_display C Δ X
  | right Γ C => rw [SeqCtx.plug_right]; exact localPartnerCtx_display C Γ X

/-! #### Context Snoc Extension and Decomposition -/

private def ctxSnoc {h₁ s : SortTag} :
    Ctx sig α h₁ s → (o : StructOp sig h₁) → (k : Fin o.arity) →
    ((i : Fin o.arity) → i ≠ k → Struct sig α (h₁.act (o.ot i))) →
    Ctx sig α (h₁.act (o.ot k)) s
  | .hole, o, k, rest => .op o k rest .hole
  | .op o' k' rest' sub, o, k, rest => .op o' k' rest' (ctxSnoc sub o k rest)

private theorem ctxSnoc_plug {h₁ s : SortTag} (C : Ctx sig α h₁ s)
    (o : StructOp sig h₁) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h₁.act (o.ot i)))
    (X : Struct sig α (h₁.act (o.ot k))) :
    (ctxSnoc C o k rest).plug X = C.plug (.op o (fillRest o k rest X)) := by
  induction C with
  | hole => simp only [ctxSnoc, Ctx.plug_op, Ctx.plug_hole]; rfl
  | op o' k' rest' sub ih => simp only [ctxSnoc, Ctx.plug_op, ih]

private theorem localPartnerCtx_snoc {h₁ s : SortTag} (C : Ctx sig α h₁ s)
    (o : StructOp sig h₁) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h₁.act (o.ot i)))
    (Y : Struct sig α s.flip) :
    localPartnerCtx (ctxSnoc C o k rest) Y = peelOp o k rest (localPartnerCtx C Y) := by
  induction C with
  | hole => rfl
  | op o' k' rest' sub ih => exact ih (peelOp o' k' rest' Y)

private def seqCtxSnoc {h : SortTag} (C : SeqCtx sig α h)
    (o : StructOp sig h) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h.act (o.ot i))) :
    SeqCtx sig α (h.act (o.ot k)) :=
  match C with
  | .left ctx Δ => .left (ctxSnoc ctx o k rest) Δ
  | .right Γ ctx => .right Γ (ctxSnoc ctx o k rest)

private theorem seqCtxSnoc_plug {h : SortTag} (C : SeqCtx sig α h)
    (o : StructOp sig h) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h.act (o.ot i)))
    (X : Struct sig α (h.act (o.ot k))) :
    (seqCtxSnoc C o k rest).plug X = C.plug (.op o (fillRest o k rest X)) := by
  cases C with
  | left ctx Δ => simp only [seqCtxSnoc, SeqCtx.plug_left, ctxSnoc_plug]
  | right Γ ctx => simp only [seqCtxSnoc, SeqCtx.plug_right, ctxSnoc_plug]

private theorem localPartner_seqCtxSnoc {h : SortTag} (C : SeqCtx sig α h)
    (o : StructOp sig h) (k : Fin o.arity)
    (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h.act (o.ot i))) :
    localPartner (seqCtxSnoc C o k rest) = peelOp o k rest (localPartner C) := by
  cases C with
  | left ctx Δ => exact localPartnerCtx_snoc ctx o k rest Δ
  | right Γ ctx => exact localPartnerCtx_snoc ctx o k rest Γ

private theorem ctx_hole_or_snoc {h s : SortTag} (C : Ctx sig α h s) :
    (∃ _ : h = s, HEq C (Ctx.hole (sig := sig) (α := α) (h := s))) ∨
    ∃ (h₀ : SortTag) (C₀ : Ctx sig α h₀ s) (o : StructOp sig h₀) (k : Fin o.arity)
      (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h₀.act (o.ot i)))
      (_ : h₀.act (o.ot k) = h),
      HEq C (ctxSnoc C₀ o k rest) := by
  induction C with
  | hole => exact Or.inl ⟨rfl, HEq.rfl⟩
  | op o' k' rest' sub ih =>
    rcases ih with ⟨hs, hsub⟩ | ⟨h₀, sub₀, o, k, rest, hh, hsub⟩
    · subst hs; cases eq_of_heq hsub; exact Or.inr ⟨_, .hole, o', k', rest', rfl, HEq.rfl⟩
    · subst hh; cases eq_of_heq hsub
      exact Or.inr ⟨h₀, .op o' k' rest' sub₀, o, k, rest, rfl, HEq.rfl⟩

private theorem seqCtx_empty_or_snoc {h : SortTag} (C : SeqCtx sig α h) :
    (∀ X : Struct sig α h,
      ∃ C' : SeqCtx sig α h.flip,
        C'.plug (localPartner C) = C.plug X ∧ HEq (localPartner C') X) ∨
    ∃ (h₀ : SortTag) (C₀ : SeqCtx sig α h₀) (o : StructOp sig h₀) (k : Fin o.arity)
      (rest : (i : Fin o.arity) → i ≠ k → Struct sig α (h₀.act (o.ot i)))
      (_ : h₀.act (o.ot k) = h),
      HEq C (seqCtxSnoc C₀ o k rest) := by
  cases C with
  | left ctx Δ =>
    rcases ctx_hole_or_snoc ctx with ⟨hs, hctx⟩ | ⟨h₀, ctx₀, o, k, rest, hh, hctx⟩
    · subst hs; cases eq_of_heq hctx
      exact Or.inl fun X => ⟨.right X .hole, by simp [localPartner, localPartnerCtx], HEq.rfl⟩
    · subst hh; cases eq_of_heq hctx
      exact Or.inr ⟨h₀, .left ctx₀ Δ, o, k, rest, rfl, HEq.rfl⟩
  | right Γ ctx =>
    rcases ctx_hole_or_snoc ctx with ⟨hs, hctx⟩ | ⟨h₀, ctx₀, o, k, rest, hh, hctx⟩
    · subst hs; cases eq_of_heq hctx
      exact Or.inl fun X => ⟨.left .hole X, by simp [localPartner, localPartnerCtx], HEq.rfl⟩
    · subst hh; cases eq_of_heq hctx
      exact Or.inr ⟨h₀, .right Γ ctx₀, o, k, rest, rfl, HEq.rfl⟩

/-! #### Reduction of Primitive-Residual Backward Steps to Forward Steps -/

private theorem displayStep_bwd_eq_fwd_of_some {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) {o' : sig.Op (OrderType.resSort s (sig.ot o k))}
    (hp : sig.primRes o k = some o')
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip) :
    ∃ (k' : Fin (sig.arity o'))
      (args' : (i : Fin (sig.arity o')) →
        Struct sig α ((OrderType.resSort s (sig.ot o k)).act (sig.ot o' i)))
      (W' : Struct sig α (OrderType.resSort s (sig.ot o k)).flip),
      mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args W)) =
        mkOrientedSeq (.op (.prim o') args') W' ∧
      mkOrientedSeq (.op (.prim o) args) W =
        mkOrientedSeq (args' k') (.op (sig.resStructOp o' k') (resArgs o' k' args' W')) := by
  let k' : Fin (sig.arity o') := k.cast (sig.primRes_arity o k o' hp).symm
  let args' : (i : Fin (sig.arity o')) →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act (sig.ot o' i)) := fun i =>
    let j : Fin (sig.arity o) := i.cast (sig.primRes_arity o k o' hp)
    if hj : j = k then
      cast (congrArg (Struct sig α) (by
        have hot := sig.primRes_ot o k o' hp j
        have hcast : j.cast (sig.primRes_arity o k o' hp).symm = i := Fin.ext rfl
        rw [hcast] at hot; rw [hot, hj, OrderType.act_resOT_self])) W
    else
      cast (congrArg (Struct sig α) (by
        have hot := sig.primRes_ot o k o' hp j
        have hcast : j.cast (sig.primRes_arity o k o' hp).symm = i := Fin.ext rfl
        rw [hcast] at hot; rw [hot, OrderType.act_resOT_ne s (sig.ot o) hj])) (args j)
  let W' : Struct sig α (OrderType.resSort s (sig.ot o k)).flip :=
    cast (congrArg (Struct sig α) (OrderType.resSort_flip s (sig.ot o k)).symm) (args k)
  refine ⟨k', args', W', ?_, ?_⟩
  · refine mkOrientedSeq_eq_of_heq_flip (OrderType.resSort_flip s (sig.ot o k)).symm
      (cast_heq _ _).symm ?_
    refine op_heq_congr rfl (heq_of_eq (sig.resStructOp_of_some o k hp)) fun i i₂ hi => ?_
    let j : Fin (sig.arity o) := i₂.cast (sig.primRes_arity o k o' hp)
    by_cases hj : j = k
    · have h2 : HEq (args' i₂) W := by
        dsimp only [args']; split_ifs with h'
        · exact cast_heq _ W
        · exact absurd hj h'
      exact (resArgs_heq_self o k args W i (hi.trans (congrArg Fin.val hj))).trans h2.symm
    · have h1 := resArgs_heq_ne o k args W i (by rw [hi]; exact fun h => hj (Fin.ext h))
      have hic : i.cast (sig.resStructOp_arity o k) = j := Fin.ext hi
      rw [hic] at h1
      have h2 : HEq (args' i₂) (args j) := by
        dsimp only [args']; split_ifs with h'
        · exact absurd h' hj
        · exact cast_heq _ _
      exact h1.trans h2.symm
  · have hsort : (OrderType.resSort s (sig.ot o k)).act (sig.ot o' k') = s.flip := by
      rw [sig.primRes_ot o k o' hp k, OrderType.act_resOT_self]
    have hsort2 : OrderType.resSort (OrderType.resSort s (sig.ot o k)) (sig.ot o' k') = s := by
      rw [sig.primRes_ot o k o' hp k, OrderType.resOT_self, OrderType.resSort_resSort]
    refine mkOrientedSeq_eq_of_heq_flip (by rw [hsort, SortTag.flip_flip]) ?_ ?_
    · refine op_heq_congr hsort2.symm ?_ fun j i hi => ?_
      · rw [sig.resStructOp_of_some o' k' (sig.primRes_symm o k o' hp)]
        exact (prim_cast_heq hsort2.symm o).symm
      · by_cases hjk : j = k
        · subst hjk
          exact (cast_heq _ (args j)).symm.trans (resArgs_heq_self o' k' args' W' i hi.symm).symm
        · have h1 := resArgs_heq_ne o' k' args' W' i (by rw [← hi]; exact fun h => hjk (Fin.ext h))
          let i' : Fin (sig.arity o') := i.cast (sig.resStructOp_arity o' k')
          have hj' : i'.cast (sig.primRes_arity o k o' hp) = j := Fin.ext hi.symm
          have h2 : HEq (args' i') (args j) := by
            dsimp only [args']; split_ifs with h'
            · exact absurd (hj'.symm.trans h') hjk
            · exact (cast_heq _ _).trans (by rw [hj'])
          exact h2.symm.trans h1.symm
    · dsimp only [args']; split_ifs with h'
      · exact (cast_heq _ W).symm
      · exact absurd (Fin.ext rfl : k'.cast (sig.primRes_arity o k o' hp) = k) h'

/-! #### Invariance of Display Decompositions Under Single Display Steps -/

private def IsDisplayDecomp (S S' : Sequent sig α) : Prop :=
  ∃ (h : SortTag) (C : SeqCtx sig α h) (X : Struct sig α h),
    C.plug X = S ∧ S' = mkOrientedSeq X (localPartner C)

private theorem isDisplayDecomp_fwd_X {S : Sequent sig α} {h s : SortTag}
    (C : SeqCtx sig α h) (X : Struct sig α h) (hplug : C.plug X = S)
    (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip)
    (hs : s = h) (hX : HEq (Struct.op (.prim o) args) X) (hW : HEq W (localPartner C)) :
    IsDisplayDecomp S
      (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args W))) := by
  subst hs; cases eq_of_heq hX; cases eq_of_heq hW
  let k' : Fin (StructOp.prim o).arity := k
  let rest : (i : Fin (StructOp.prim o).arity) → i ≠ k' →
      Struct sig α (s.act ((StructOp.prim o).ot i)) := fun i _ => args i
  refine ⟨s.act (sig.ot o k), seqCtxSnoc C (.prim o) k' rest, args k, ?_, ?_⟩
  · refine (seqCtxSnoc_plug C (.prim o) k' rest (args k)).trans ?_
    rw [fillRest_eta (.prim o) k' args, hplug]
  · refine mkOrientedSeq_eq_of_heq rfl HEq.rfl ?_
    refine (heq_of_eq (congrArg _ (resArgs_congr o k
      (fun i hi => (fillRest_ne (.prim o) k' rest (.form _ .bot) hi).symm) (localPartner C)))).trans
      (heq_of_eq (localPartner_seqCtxSnoc C (.prim o) k' rest).symm)

private theorem isDisplayDecomp_bwd_none_X {S : Sequent sig α} {h s : SortTag}
    (C : SeqCtx sig α h) (X : Struct sig α h) (hplug : C.plug X = S)
    (o : sig.Op s) (k : Fin (sig.arity o)) (hnone : sig.primRes o k = none)
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip)
    (hs : OrderType.resSort s (sig.ot o k) = h)
    (hX : HEq (Struct.op (sig.resStructOp o k) (resArgs o k args W)) X)
    (hW : HEq (args k) (localPartner C)) :
    IsDisplayDecomp S (mkOrientedSeq (.op (.prim o) args) W) := by
  subst hs
  let k' : Fin (StructOp.res o k hnone).arity := k
  let rargs : (i : Fin (StructOp.res o k hnone).arity) →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((StructOp.res o k hnone).ot i)) :=
    fun i =>
      let i' : Fin (sig.arity o) := i
      if hi : i' = k then
        cast (congrArg (Struct sig α) (by
          change s.flip = (OrderType.resSort s (sig.ot o k)).act (OrderType.resOT (sig.ot o) k i')
          rw [hi, OrderType.act_resOT_self])) W
      else
        cast (congrArg (Struct sig α) (by
          change s.act (sig.ot o i') =
            (OrderType.resSort s (sig.ot o k)).act (OrderType.resOT (sig.ot o) k i')
          rw [OrderType.act_resOT_ne s (sig.ot o) hi])) (args i')
  have hXeq : Struct.op (.res o k hnone) rargs = X := by
    rw [← eq_of_heq hX]
    refine Struct.op_congr (sig.resStructOp_of_none o k hnone).symm fun i j hij => ?_
    let i' : Fin (sig.arity o) := i
    by_cases hik : i' = k
    · have h1 : HEq (rargs i) W := by
        dsimp only [rargs]; split_ifs with h'
        · exact cast_heq _ W
        · exact absurd hik h'
      exact h1.trans (resArgs_heq_self o k args W j (hij.symm.trans (congrArg Fin.val hik))).symm
    · have h1 : HEq (rargs i) (args i') := by
        dsimp only [rargs]; split_ifs with h'
        · exact absurd h' hik
        · exact cast_heq _ _
      have h2 := resArgs_heq_ne o k args W j (by rw [← hij]; exact fun h => hik (Fin.ext h))
      have hji : j.cast (sig.resStructOp_arity o k) = i' := Fin.ext hij.symm
      rw [hji] at h2; exact h1.trans h2.symm
  let rest : (i : Fin (StructOp.res o k hnone).arity) → i ≠ k' →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((StructOp.res o k hnone).ot i)) :=
    fun i _ => rargs i
  refine ⟨_, seqCtxSnoc C (.res o k hnone) k' rest, rargs k', ?_, ?_⟩
  · refine (seqCtxSnoc_plug C (.res o k hnone) k' rest (rargs k')).trans ?_
    rw [fillRest_eta (.res o k hnone) k' rargs, hXeq, hplug]
  · rw [localPartner_seqCtxSnoc]; dsimp only [peelOp]; split_ifs with hk
    · refine mkOrientedSeq_eq_of_heq_flip
        (show s = ((OrderType.resSort s (sig.ot o k)).act ((StructOp.res o k hnone).ot k')).flip by
          change s = ((OrderType.resSort s (sig.ot o k)).act (OrderType.resOT (sig.ot o) k k)).flip
          rw [OrderType.act_resOT_self, SortTag.flip_flip]) ?_ ?_
      · refine (op_heq_congr rfl HEq.rfl fun i j hij => ?_).trans (cast_heq _ _).symm
        cases Fin.ext hij
        by_cases hik : i = k
        · subst hik; exact hW.trans (unpeelArgs_self o i _ (localPartner C)).symm
        · have h1 : HEq (rargs i) (args i) := by
            dsimp only [rargs]; split_ifs with h'
            · exact absurd h' hik
            · exact cast_heq _ _
          have h2 : fillRest (.res o k hnone) k' rest (.form _ .bot) i = rargs i :=
            fillRest_ne (.res o k hnone) k' rest (.form _ .bot) hik
          exact h1.symm.trans ((heq_of_eq h2.symm).trans
            (unpeelArgs_ne o k _ (localPartner C) hik).symm)
      · dsimp only [rargs]; split_ifs
        exact (cast_heq _ W).symm
    · exact absurd rfl hk

private theorem isDisplayDecomp_fwd_Y_snoc {S : Sequent sig α}
    (hsig : NoMultiCoordPrimRes sig) {h₀ s : SortTag}
    (C₀ : SeqCtx sig α h₀) (o₁ : StructOp sig h₀) (k₁ : Fin o₁.arity)
    (rest₁ : (i : Fin o₁.arity) → i ≠ k₁ → Struct sig α (h₀.act (o₁.ot i)))
    (X : Struct sig α (h₀.act (o₁.ot k₁)))
    (hplug : (seqCtxSnoc C₀ o₁ k₁ rest₁).plug X = S)
    (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip)
    (hs : s = (h₀.act (o₁.ot k₁)).flip)
    (hY : HEq (Struct.op (.prim o) args) (localPartner (seqCtxSnoc C₀ o₁ k₁ rest₁)))
    (hW : HEq W X) :
    IsDisplayDecomp S
      (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args W))) := by
  rw [localPartner_seqCtxSnoc] at hY
  set Y₀ := localPartner C₀
  cases o₁ with
  | prim f =>
    let k₁' : Fin (sig.arity f) := k₁
    dsimp only [peelOp, peelPrim] at hY
    obtain ⟨ho, hargs⟩ := op_inj_heq hs hY
    cases hp : sig.primRes f k₁' with
    | none =>
      rw [sig.resStructOp_of_none f k₁' hp] at ho
      exact False.elim (prim_ne_res_heq o f k₁' hp hs ho)
    | some o' =>
      rw [sig.resStructOp_of_some f k₁' hp] at ho
      have hfo := prim_inj_heq hs ho
      have hs' : s = OrderType.resSort h₀ (sig.ot f k₁') := hs
      subst hs'; have hfo' : o = o' := eq_of_heq hfo; subst o'
      have hk_eq : k.cast (sig.primRes_arity f k₁' o hp) = k₁' := by
        by_contra hne
        have hnone := hsig f k₁' (k.cast (sig.primRes_arity f k₁' o hp)) (Ne.symm hne)
        rw [hp] at hnone; cases hnone
      have hkk : k = k₁'.cast (sig.primRes_arity f k₁' o hp).symm :=
        Fin.ext (congrArg (Fin.val : Fin (sig.arity f) → ℕ) hk_eq)
      refine ⟨h₀, C₀, .op (.prim f) (fillRest (.prim f) k₁ rest₁ X),
        (seqCtxSnoc_plug C₀ (.prim f) k₁ rest₁ X).symm.trans hplug, ?_⟩
      have hsort : (OrderType.resSort h₀ (sig.ot f k₁')).act (sig.ot o k) = h₀.flip := by
        rw [hkk, sig.primRes_ot f k₁' o hp k₁', OrderType.act_resOT_self]
      have hsort2 :
          OrderType.resSort (OrderType.resSort h₀ (sig.ot f k₁')) (sig.ot o k) = h₀ := by
        rw [hkk, sig.primRes_ot f k₁' o hp k₁', OrderType.resOT_self, OrderType.resSort_resSort]
      refine mkOrientedSeq_eq_of_heq_flip hsort ?_ ?_
      · let j : Fin (sig.resStructOp f k₁').arity := k₁'.cast (sig.resStructOp_arity f k₁').symm
        exact (hargs k j (congrArg Fin.val hk_eq)).trans (resArgs_heq_self f k₁' _ Y₀ j rfl)
      · refine op_heq_congr hsort2 ?_ fun i j hij => ?_
        · have hsymm := sig.primRes_symm f k₁' o hp
          have hsymm' : sig.primRes o k = some (cast (congrArg sig.Op hsort2.symm) f) := by
            subst hkk; exact hsymm
          rw [sig.resStructOp_of_some o k hsymm']
          exact prim_cast_heq hsort2.symm f
        · have hjk : j = k₁ := by
            by_contra hne
            have hnone := hsig f k₁' j (Ne.symm hne)
            rw [hp] at hnone; cases hnone
          have hik : i.val = k.val :=
            hij.trans ((congrArg Fin.val hjk).trans (congrArg Fin.val hk_eq).symm)
          have hfr : HEq X (fillRest (.prim f) k₁ rest₁ X j) := by
            cases hjk; exact heq_of_eq (fillRest_self (.prim f) k₁ rest₁ X).symm
          exact (resArgs_heq_self o k args W i hik).trans (hW.trans hfr)
  | res f j hnone =>
    rename_i s₀
    let k₁' : Fin (sig.arity f) := k₁
    dsimp only [peelOp] at hY
    split_ifs at hY with hk₁
    · have hk₁' : k₁' = j := hk₁
      have hsort : ((OrderType.resSort s₀ (sig.ot f j)).act
          ((StructOp.res f j hnone).ot k₁)).flip = s₀ := by
        change ((OrderType.resSort s₀ (sig.ot f j)).act
          (OrderType.resOT (sig.ot f) j k₁')).flip = s₀
        rw [hk₁', OrderType.act_resOT_self, SortTag.flip_flip]
      have hs₀ : s = s₀ := hs.trans hsort
      obtain ⟨ho, hargs⟩ := op_inj_heq hs₀ (hY.trans (cast_heq _ _))
      have hfo := prim_inj_heq hs₀ ho
      subst hs₀; have hfo' : o = f := eq_of_heq hfo; subst o
      by_cases hkj : k = j
      · subst hkj
        refine ⟨_, C₀, .op (.res f k hnone) (fillRest (.res f k hnone) k₁ rest₁ X),
          (seqCtxSnoc_plug C₀ (.res f k hnone) k₁ rest₁ X).symm.trans hplug, ?_⟩
        refine mkOrientedSeq_eq_of_heq_flip (OrderType.resSort_flip s (sig.ot f k)).symm
          ((hargs k k rfl).trans (unpeelArgs_self f k _ Y₀)) ?_
        refine op_heq_congr rfl (heq_of_eq (sig.resStructOp_of_none f k hnone)) fun i i₂ hi => ?_
        let i₀ : Fin (sig.arity f) := i₂
        by_cases hik : i₀ = k
        · have hi₂ : i₂ = k₁ := Fin.ext ((congrArg Fin.val hik).trans (congrArg Fin.val hk₁).symm)
          have hfr : HEq X (fillRest (.res f k hnone) k₁ rest₁ X i₂) := by
            cases hi₂; exact heq_of_eq (fillRest_self (.res f k hnone) k₁ rest₁ X).symm
          exact (resArgs_heq_self f k args W i (hi.trans (congrArg Fin.val hik))).trans
            (hW.trans hfr)
        · have h1 := resArgs_heq_ne f k args W i (by rw [hi]; exact fun h => hik (Fin.ext h))
          have hic : i.cast (sig.resStructOp_arity f k) = i₀ := Fin.ext hi
          rw [hic] at h1
          have hi₂k₁ : i₂ ≠ k₁ := fun h => hik (h.trans hk₁)
          exact h1.trans ((hargs i₀ i₀ rfl).trans ((unpeelArgs_ne f k _ Y₀ hik).trans
            (heq_of_eq ((fillRest_ne _ k₁ _ _ hi₂k₁).trans (fillRest_ne _ k₁ _ _ hi₂k₁).symm))))
      · let k₂ : Fin (StructOp.res f j hnone).arity := k
        let rest₂ : (i : Fin (StructOp.res f j hnone).arity) → i ≠ k₂ →
            Struct sig α ((OrderType.resSort s (sig.ot f j)).act
              ((StructOp.res f j hnone).ot i)) := fun i _ => fillRest (.res f j hnone) k₁ rest₁ X i
        let X' := rest₁ k₂ (fun h => hkj (h.trans hk₁))
        refine ⟨_, seqCtxSnoc C₀ (.res f j hnone) k₂ rest₂, X', ?_, ?_⟩
        · refine (seqCtxSnoc_plug C₀ (.res f j hnone) k₂ rest₂ X').trans ?_
          rw [← hplug, seqCtxSnoc_plug]; congr 1; congr 1; funext i
          by_cases h1 : i = k₂
          · subst h1
            have hk₂k₁ : k₂ ≠ k₁ := fun h => hkj (h.trans hk₁)
            rw [fillRest_self, fillRest_ne _ k₁ _ _ hk₂k₁]
          · rw [fillRest_ne _ k₂ _ _ h1]
        · rw [localPartner_seqCtxSnoc]; dsimp only [peelOp]; split_ifs with hkj'
          · exact absurd hkj' hkj
          · have hsort' : s.act (sig.ot f k) =
                (OrderType.resSort s (sig.ot f j)).act ((StructOp.res f j hnone).ot k₂) := by
              change s.act (sig.ot f k) =
                (OrderType.resSort s (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k)
              rw [OrderType.act_resOT_ne s (sig.ot f) hkj]
            refine mkOrientedSeq_eq_of_heq hsort' ?_ ?_
            · have hk₂k₁ : k₂ ≠ k₁ := fun h => hkj (h.trans hk₁)
              exact (hargs k k rfl).trans ((unpeelArgs_ne f j _ Y₀ hkj).trans
                (heq_of_eq (fillRest_ne _ k₁ _ _ hk₂k₁)))
            · refine (heq_of_eq (congrArg _ ?_)).trans (cast_heq _ _).symm
              have hYeq : W = cast (congrArg (Struct sig α)
                  (OrderType.act_resOT_self s (sig.ot f) j))
                  (fillRest (.res f j hnone) k₂ rest₂ (.form _ .bot) j) := by
                have hjk : (j : Fin (StructOp.res f j hnone).arity) ≠ k₂ := Ne.symm hkj
                have hjk₁ : (j : Fin (StructOp.res f j hnone).arity) = k₁ := hk₁.symm
                refine eq_of_heq (hW.trans ?_)
                have hr : HEq X (fillRest (.res f j hnone) k₂ rest₂ (.form _ .bot) j) := by
                  rw [fillRest_ne _ k₂ _ _ hjk]; dsimp only [rest₂]
                  subst hjk₁; exact heq_of_eq (fillRest_self _ _ rest₁ X).symm
                exact hr.trans (cast_heq _ _).symm
              rw [hYeq]
              refine resArgs_congr f k (fun i hik => eq_of_heq ?_) _
              have h1 := hargs i i rfl
              have hne_fr : fillRest (.prim f) k
                  (fun i _ => unpeelArgs f j
                    (fillRest (.res f j hnone) k₂ rest₂ (.form _ .bot)) Y₀ i)
                  (.form _ .bot) i =
                  unpeelArgs f j (fillRest (.res f j hnone) k₂ rest₂ (.form _ .bot)) Y₀ i :=
                fillRest_ne (.prim f) k _ _ hik
              refine HEq.trans ?_ (heq_of_eq hne_fr.symm)
              by_cases hij : i = j
              · subst hij; exact h1.trans ((unpeelArgs_self f i _ Y₀).trans
                  (unpeelArgs_self f i _ Y₀).symm)
              · have hik₁ : (i : Fin (StructOp.res f j hnone).arity) ≠ k₁ :=
                  fun h => hij (h.trans hk₁)
                have hik₂ : (i : Fin (StructOp.res f j hnone).arity) ≠ k₂ := hik
                have hrf : fillRest (.res f j hnone) k₁ rest₁ (.form _ .bot) i =
                    fillRest (.res f j hnone) k₂ rest₂ (.form _ .bot) i := by
                  rw [fillRest_ne _ k₁ _ _ hik₁, fillRest_ne _ k₂ _ _ hik₂]
                  dsimp only [rest₂]; exact (fillRest_ne _ k₁ _ _ hik₁).symm
                exact h1.trans ((unpeelArgs_ne f j _ Y₀ hij).trans
                  ((heq_of_eq hrf).trans (unpeelArgs_ne f j _ Y₀ hij).symm))
    · have hnone' : sig.primRes f k₁' = none := hsig f k₁' j hk₁
      have hsort : ((OrderType.resSort s₀ (sig.ot f j)).act
          ((StructOp.res f j hnone).ot k₁)).flip = OrderType.resSort s₀ (sig.ot f k₁') := by
        change ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k₁')).flip = _
        rw [OrderType.act_resOT_ne s₀ (sig.ot f) hk₁]; rfl
      have hs' : s = OrderType.resSort s₀ (sig.ot f k₁') := hs.trans hsort
      obtain ⟨ho, _⟩ := op_inj_heq hs' (hY.trans (cast_heq _ _))
      rw [sig.resStructOp_of_none f k₁' hnone'] at ho
      exact False.elim (prim_ne_res_heq o f k₁' hnone' hs' ho)

private theorem isDisplayDecomp_bwd_none_Y_snoc {S : Sequent sig α}
    (hsig : NoMultiCoordPrimRes sig) {h₀ s : SortTag}
    (C₀ : SeqCtx sig α h₀) (o₁ : StructOp sig h₀) (k₁ : Fin o₁.arity)
    (rest₁ : (i : Fin o₁.arity) → i ≠ k₁ → Struct sig α (h₀.act (o₁.ot i)))
    (X : Struct sig α (h₀.act (o₁.ot k₁)))
    (hplug : (seqCtxSnoc C₀ o₁ k₁ rest₁).plug X = S)
    (o : sig.Op s) (k : Fin (sig.arity o)) (hnone_o : sig.primRes o k = none)
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip)
    (hs : OrderType.resSort s (sig.ot o k) = (h₀.act (o₁.ot k₁)).flip)
    (hY : HEq (Struct.op (sig.resStructOp o k) (resArgs o k args W))
      (localPartner (seqCtxSnoc C₀ o₁ k₁ rest₁)))
    (hW : HEq (args k) X) :
    IsDisplayDecomp S (mkOrientedSeq (.op (.prim o) args) W) := by
  rw [localPartner_seqCtxSnoc] at hY
  set Y₀ := localPartner C₀
  cases o₁ with
  | prim f =>
    dsimp only [peelOp, peelPrim] at hY
    obtain ⟨ho, hargs⟩ := op_inj_heq hs hY
    rw [sig.resStructOp_of_none o k hnone_o] at ho
    cases hp : sig.primRes f k₁ with
    | some o' =>
      rw [sig.resStructOp_of_some f k₁ hp] at ho
      exact False.elim (prim_ne_res_heq o' o k hnone_o hs.symm ho.symm)
    | none =>
      rw [sig.resStructOp_of_none f k₁ hp] at ho
      obtain ⟨hsf, hof, hkk⟩ := res_inj_heq hs ho
      subst hsf; have hof' : o = f := eq_of_heq hof; subst f
      have hk_eq : k = k₁ := Fin.ext hkk; subst k₁
      obtain ⟨hWY, hrest⟩ := resArgs_inj_heq o k hargs
      refine ⟨s, C₀, .op (.prim o) (fillRest (.prim o) k rest₁ X),
        (seqCtxSnoc_plug C₀ (.prim o) k rest₁ X).symm.trans hplug, ?_⟩
      refine mkOrientedSeq_eq_of_heq rfl
        (op_heq_congr rfl HEq.rfl fun i j hij => ?_) (heq_of_eq hWY)
      cases Fin.ext hij
      by_cases hik : i = k
      · subst hik; exact hW.trans (heq_of_eq (fillRest_self (.prim o) i rest₁ X).symm)
      · exact heq_of_eq ((hrest i hik).trans
          ((fillRest_ne (.prim o) k _ _ hik).trans (fillRest_ne (.prim o) k _ _ hik).symm))
  | res f j hnone =>
    rename_i s₀
    let k₁' : Fin (sig.arity f) := k₁
    dsimp only [peelOp] at hY
    split_ifs at hY with hk₁
    · have hk₁' : k₁' = j := hk₁
      have hsort : ((OrderType.resSort s₀ (sig.ot f j)).act
          ((StructOp.res f j hnone).ot k₁)).flip = s₀ := by
        change ((OrderType.resSort s₀ (sig.ot f j)).act
          (OrderType.resOT (sig.ot f) j k₁')).flip = s₀
        rw [hk₁', OrderType.act_resOT_self, SortTag.flip_flip]
      have hs' : OrderType.resSort s (sig.ot o k) = s₀ := hs.trans hsort
      obtain ⟨ho, _⟩ := op_inj_heq hs' (hY.trans (cast_heq _ _))
      rw [sig.resStructOp_of_none o k hnone_o] at ho
      exact False.elim (prim_ne_res_heq f o k hnone_o hs'.symm ho.symm)
    · have hnone' : sig.primRes f k₁' = none := hsig f k₁' j hk₁
      have hsort : ((OrderType.resSort s₀ (sig.ot f j)).act
          ((StructOp.res f j hnone).ot k₁)).flip = OrderType.resSort s₀ (sig.ot f k₁') := by
        change ((OrderType.resSort s₀ (sig.ot f j)).act (OrderType.resOT (sig.ot f) j k₁')).flip = _
        rw [OrderType.act_resOT_ne s₀ (sig.ot f) hk₁]; rfl
      have hs' : OrderType.resSort s (sig.ot o k) = OrderType.resSort s₀ (sig.ot f k₁') :=
        hs.trans hsort
      obtain ⟨ho, hargs⟩ := op_inj_heq hs' (hY.trans (cast_heq _ _))
      rw [sig.resStructOp_of_none o k hnone_o, sig.resStructOp_of_none f k₁' hnone'] at ho
      obtain ⟨hsf, hof, hkk⟩ := res_inj_heq hs' ho
      subst hsf; have hof' : o = f := eq_of_heq hof; subst f
      have hk_eq : k = k₁' := Fin.ext hkk; subst k
      obtain ⟨hWY, hrest⟩ := resArgs_inj_heq o k₁' hargs
      let j' : Fin (StructOp.res o j hnone).arity := j
      let rest₂ : (i : Fin (StructOp.res o j hnone).arity) → i ≠ j' →
          Struct sig α ((OrderType.resSort s (sig.ot o j)).act
            ((StructOp.res o j hnone).ot i)) := fun i _ => fillRest (.res o j hnone) k₁ rest₁ X i
      let X' := rest₁ j' (Ne.symm hk₁)
      refine ⟨_, seqCtxSnoc C₀ (.res o j hnone) j' rest₂, X', ?_, ?_⟩
      · refine (seqCtxSnoc_plug C₀ (.res o j hnone) j' rest₂ X').trans ?_
        rw [← hplug, seqCtxSnoc_plug]; congr 1; congr 1; funext i
        by_cases h1 : i = j'
        · have hjk₁ : j' ≠ k₁ := Ne.symm hk₁
          exact eq_of_heq ((by cases h1; exact heq_of_eq (fillRest_self _ j' rest₂ X') :
              HEq (fillRest (.res o j hnone) j' rest₂ X' i) X').trans
            ((heq_of_eq (fillRest_ne (.res o j hnone) k₁ rest₁ X hjk₁).symm).trans
              (by cases h1; rfl)))
        · rw [fillRest_ne _ j' _ _ h1]
      · rw [localPartner_seqCtxSnoc]; dsimp only [peelOp]; split_ifs with hjj
        · refine mkOrientedSeq_eq_of_heq_flip
            (show s = ((OrderType.resSort s (sig.ot o j)).act
                ((StructOp.res o j hnone).ot j')).flip by
              change s = ((OrderType.resSort s (sig.ot o j)).act
                (OrderType.resOT (sig.ot o) j j)).flip
              rw [OrderType.act_resOT_self, SortTag.flip_flip]) ?_ ?_
          · refine (op_heq_congr rfl HEq.rfl fun i i₂ hi => ?_).trans (cast_heq _ _).symm
            cases Fin.ext hi
            by_cases hik : i = k₁'
            · rw [hik]
              have hkj : (k₁ : Fin (StructOp.res o j hnone).arity) ≠ j' := hk₁
              have hrf : fillRest (.res o j hnone) j' rest₂ (.form _ .bot) k₁ = X := by
                rw [fillRest_ne _ j' _ _ hkj]; exact fillRest_self _ k₁ rest₁ X
              exact hW.trans ((heq_of_eq hrf.symm).trans (unpeelArgs_ne o j _ Y₀ hk₁).symm)
            · have hi_eq : args i = unpeelArgs o j
                  (fillRest (.res o j hnone) k₁ rest₁ (.form _ .bot)) Y₀ i :=
                (hrest i hik).trans (fillRest_ne (.prim o) k₁'
                  (fun l _ => unpeelArgs o j
                    (fillRest (.res o j hnone) k₁ rest₁ (.form _ .bot)) Y₀ l)
                  (.form _ .bot) hik)
              rw [hi_eq]
              by_cases hij : i = j
              · subst hij; exact (unpeelArgs_self o i _ Y₀).trans (unpeelArgs_self o i _ Y₀).symm
              · have hij' : (i : Fin (StructOp.res o j hnone).arity) ≠ j' := hij
                have hik₁ : (i : Fin (StructOp.res o j hnone).arity) ≠ k₁ := hik
                have hrf : fillRest (.res o j hnone) k₁ rest₁ (.form _ .bot) i =
                    fillRest (.res o j hnone) j' rest₂ (.form _ .bot) i := by
                  rw [fillRest_ne _ k₁ _ _ hik₁, fillRest_ne _ j' _ _ hij']
                  dsimp only [rest₂]; exact (fillRest_ne _ k₁ _ _ hik₁).symm
                exact (unpeelArgs_ne o j _ Y₀ hij).trans
                  ((heq_of_eq hrf).trans (unpeelArgs_ne o j _ Y₀ hij).symm)
          · rw [hWY]
            have hjk₁ : (j : Fin (StructOp.res o j hnone).arity) ≠ k₁ := Ne.symm hk₁
            exact (cast_heq _ _).trans (heq_of_eq (fillRest_ne _ k₁ _ _ hjk₁))
        · exact absurd rfl hjj

private theorem isDisplayDecomp_fwd {S S' : Sequent sig α}
    (hsig : NoMultiCoordPrimRes sig) (hd : IsDisplayDecomp S S')
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip)
    (hS' : mkOrientedSeq (.op (.prim o) args) W = S') :
    IsDisplayDecomp S
      (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args W))) := by
  rcases hd with ⟨h, C, X, hplug, rfl⟩
  rcases mkOrientedSeq_eq_cases hS' with ⟨hs, hX, hW⟩ | ⟨hs, hY, hW⟩
  · exact isDisplayDecomp_fwd_X C X hplug o k args W hs hX hW
  · rcases seqCtx_empty_or_snoc C with hempty | ⟨h₀, C₀, o₁, k₁, rest₁, hh, hC⟩
    · obtain ⟨C', hplug', hpart'⟩ := hempty X
      exact isDisplayDecomp_fwd_X C' (localPartner C) (hplug'.trans hplug) o k args W
        hs hY (hW.trans hpart'.symm)
    · subst hh; cases eq_of_heq hC
      exact isDisplayDecomp_fwd_Y_snoc hsig C₀ o₁ k₁ rest₁ X hplug o k args W hs hY hW

private theorem isDisplayDecomp_bwd_none {S S' : Sequent sig α}
    (hsig : NoMultiCoordPrimRes sig) (hd : IsDisplayDecomp S S')
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o)) (hnone : sig.primRes o k = none)
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (W : Struct sig α s.flip)
    (hS' : mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args W)) = S') :
    IsDisplayDecomp S (mkOrientedSeq (.op (.prim o) args) W) := by
  rcases hd with ⟨h, C, X, hplug, rfl⟩
  rcases mkOrientedSeq_eq_cases hS' with ⟨hs, hW, hY⟩ | ⟨hs, hW, hX⟩
  · have hs' : OrderType.resSort s (sig.ot o k) = h.flip := by rw [← hs]; rfl
    rcases seqCtx_empty_or_snoc C with hempty | ⟨h₀, C₀, o₁, k₁, rest₁, hh, hC⟩
    · obtain ⟨C', hplug', hpart'⟩ := hempty X
      exact isDisplayDecomp_bwd_none_X C' (localPartner C) (hplug'.trans hplug)
        o k hnone args W hs' hY (hW.trans hpart'.symm)
    · subst hh; cases eq_of_heq hC
      exact isDisplayDecomp_bwd_none_Y_snoc hsig C₀ o₁ k₁ rest₁ X hplug o k hnone args W hs' hY hW
  · have hs' : OrderType.resSort s (sig.ot o k) = h := by rw [← SortTag.flip_flip h, ← hs]; rfl
    exact isDisplayDecomp_bwd_none_X C X hplug o k hnone args W hs' hX hW

private theorem isDisplayDecomp_step {S S' S'' : Sequent sig α}
    (hsig : NoMultiCoordPrimRes sig)
    (hd : IsDisplayDecomp S S') (hstep : DisplayStep sig α S' S'') :
    IsDisplayDecomp S S'' := by
  cases hstep with
  | fwd o k args W => exact isDisplayDecomp_fwd hsig hd o k args W rfl
  | bwd o k args W =>
    cases hp : sig.primRes o k with
    | none => exact isDisplayDecomp_bwd_none hsig hd o k hp args W rfl
    | some o' =>
      obtain ⟨k', args', W', h1, h2⟩ := displayStep_bwd_eq_fwd_of_some o k hp args W
      rw [h2]; exact isDisplayDecomp_fwd hsig hd o' k' args' W' h1.symm

private theorem isDisplayDecomp_of_displayEquiv {S S' : Sequent sig α}
    (hsig : NoMultiCoordPrimRes sig) (h : DisplayEquiv sig α S S') :
    IsDisplayDecomp S S' := by
  rw [displayEquiv_def] at h
  induction h with
  | refl => rcases S with ⟨Γ, Δ⟩; exact ⟨.fSort, .left .hole Δ, Γ, by simp, rfl⟩
  | tail _ hstep ih => exact isDisplayDecomp_step hsig ih hstep

end Internal

/-! ### Converse Display Decomposition -/

/-- Whenever two sequents are display-equivalent over a signature satisfying `NoMultiCoordPrimRes`,
either the antecedent of the target sequent occurs as a substructure of the source sequent whose
uniform display partner is the target succedent, or the target succedent occurs as a substructure
of the source sequent whose uniform display partner is the target antecedent. -/
theorem lemma_2_5_four_possible_decompositions {sig : LESig.{u}} {α : Type w}
    (hsig : NoMultiCoordPrimRes sig) {Γ Γ' : Struct sig α .fSort}
    {Δ Δ' : Struct sig α .gSort}
    (h : DisplayEquiv sig α (Γ, Δ) (Γ', Δ')) :
    (∃ C : SeqCtx sig α .fSort, C.plug Γ' = (Γ, Δ) ∧
      ∀ X : Struct sig α .fSort, DisplayEquiv sig α (C.plug X) (X, Δ')) ∨
    (∃ C : SeqCtx sig α .gSort, C.plug Δ' = (Γ, Δ) ∧
      ∀ Y : Struct sig α .gSort, DisplayEquiv sig α (C.plug Y) (Γ', Y)) := by
  obtain ⟨s, C, X, hplug, heq⟩ := isDisplayDecomp_of_displayEquiv hsig h
  cases s with
  | fSort =>
    have heq' : (Γ', Δ') = (X, localPartner C) := heq
    cases heq'
    exact Or.inl ⟨C, hplug, fun Z => localPartner_display C Z⟩
  | gSort =>
    have heq' : (Γ', Δ') = (localPartner C, X) := heq
    cases heq'
    exact Or.inr ⟨C, hplug, fun Z => localPartner_display C Z⟩

/-! ### Necessity of `NoMultiCoordPrimRes` -/

section Counterexample

private def cexSig : LESig.{0} where
  Op _ := Bool
  arity _ := 2
  ot o i := match o, i with
    | false, _ => .pos
    | true, ⟨0, _⟩ => .dual
    | true, ⟨1, _⟩ => .pos
  primRes o k := match o, k with
    | false, ⟨0, _⟩ => none
    | false, ⟨1, _⟩ => some true
    | true, ⟨0, _⟩ => some true
    | true, ⟨1, _⟩ => some false
  primRes_arity _ _ _ _ := rfl
  primRes_ot o k o' h j := by
    cases o <;> rcases k with ⟨_ | _ | k, hk⟩ <;> try omega
    all_goals cases h
    all_goals rcases j with ⟨_ | _ | j, hj⟩ <;> try omega
    all_goals rfl
  primRes_symm {s} o k o' h := by
    cases s <;> cases o <;> rcases k with ⟨_ | _ | k, hk⟩ <;> try omega
    all_goals cases h
    all_goals rfl

private def cexAtom (s : SortTag) (n : ℕ) : Struct cexSig ℕ s :=
  .form s (.atom n)

private def cexPairArgs (s : SortTag) (a b : Struct cexSig ℕ s) :
    (i : Fin (StructOp.prim (sig := cexSig) (s := s) false).arity) →
      Struct cexSig ℕ (s.act ((StructOp.prim (sig := cexSig) (s := s) false).ot i))
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def cexPair (s : SortTag) (a b : Struct cexSig ℕ s) : Struct cexSig ℕ s :=
  .op (.prim false) (cexPairArgs s a b)

private def cexResArgs (s : SortTag) (a : Struct cexSig ℕ s.flip) (b : Struct cexSig ℕ s) :
    (i : Fin (StructOp.prim (sig := cexSig) (s := s) true).arity) →
      Struct cexSig ℕ (s.act ((StructOp.prim (sig := cexSig) (s := s) true).ot i))
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def cexRes (s : SortTag) (a : Struct cexSig ℕ s.flip) (b : Struct cexSig ℕ s) :
    Struct cexSig ℕ s :=
  .op (.prim true) (cexResArgs s a b)

private theorem cexPair_ne_form (s : SortTag) (a b : Struct cexSig ℕ s) (A : Formula cexSig ℕ) :
    cexPair s a b ≠ .form s A := fun h => by cases h

private theorem dep_congr_heq {ι : Type*} {P : ι → Type*} (f : ∀ i, P i) {i j : ι} (h : i = j) :
    HEq (f i) (f j) := by subst h; rfl

private theorem cexPair_swap_fSort (a b : Struct cexSig ℕ .fSort) (W : Struct cexSig ℕ .gSort) :
    DisplayEquiv cexSig ℕ (cexPair .fSort a b, W) (cexPair .fSort b a, W) := by
  have h1 : DisplayStep cexSig ℕ (cexPair .fSort a b, W) (b, cexRes .gSort a W) := by
    have hs : DisplayStep cexSig ℕ (cexPair .fSort a b, W)
        (b, Struct.op (cexSig.resStructOp (s := .fSort) false (1 : Fin 2))
          (resArgs (sig := cexSig) (s := .fSort) false (1 : Fin 2) (cexPairArgs .fSort a b) W)) :=
      DisplayStep.fwd (sig := cexSig) (s := .fSort) false (1 : Fin 2) (cexPairArgs .fSort a b) W
    have hres : Struct.op (cexSig.resStructOp (s := .fSort) false (1 : Fin 2))
        (resArgs (sig := cexSig) (s := .fSort) false (1 : Fin 2) (cexPairArgs .fSort a b) W) =
        cexRes .gSort a W := by
      refine Struct.op_congr (cexSig.resStructOp_of_some (s := .fSort) false (1 : Fin 2) rfl)
        fun i j hij => ?_
      rcases j with ⟨_ | _ | j, hj⟩
      · exact (resArgs_heq_ne (sig := cexSig) (s := .fSort) false (1 : Fin 2)
          (cexPairArgs .fSort a b) W i (by rw [hij]; simp)).trans
          (dep_congr_heq (cexPairArgs .fSort a b) (Fin.ext (b := (0 : Fin 2)) hij))
      · exact resArgs_heq_self (sig := cexSig) (s := .fSort) false (1 : Fin 2)
          (cexPairArgs .fSort a b) W i hij
      · exfalso; change j + 2 < 2 at hj; omega
    exact congrArg (Prod.mk b) hres ▸ hs
  have h2 : DisplayStep cexSig ℕ (b, cexRes .gSort a W) (a, cexRes .gSort b W) := by
    have hs : DisplayStep cexSig ℕ (b, cexRes .gSort a W)
        (a, Struct.op (cexSig.resStructOp (s := .gSort) true (0 : Fin 2))
          (resArgs (sig := cexSig) (s := .gSort) true (0 : Fin 2) (cexResArgs .gSort a W) b)) :=
      DisplayStep.fwd (sig := cexSig) (s := .gSort) true (0 : Fin 2) (cexResArgs .gSort a W) b
    have hres : Struct.op (cexSig.resStructOp (s := .gSort) true (0 : Fin 2))
        (resArgs (sig := cexSig) (s := .gSort) true (0 : Fin 2) (cexResArgs .gSort a W) b) =
        cexRes .gSort b W := by
      refine Struct.op_congr (cexSig.resStructOp_of_some (s := .gSort) true (0 : Fin 2) rfl)
        fun i j hij => ?_
      rcases j with ⟨_ | _ | j, hj⟩
      · exact resArgs_heq_self (sig := cexSig) (s := .gSort) true (0 : Fin 2)
          (cexResArgs .gSort a W) b i hij
      · exact (resArgs_heq_ne (sig := cexSig) (s := .gSort) true (0 : Fin 2)
          (cexResArgs .gSort a W) b i (by rw [hij]; simp)).trans
          (dep_congr_heq (cexResArgs .gSort a W) (Fin.ext (b := (1 : Fin 2)) hij))
      · exfalso; change j + 2 < 2 at hj; omega
    exact congrArg (Prod.mk a) hres ▸ hs
  have h3 : DisplayStep cexSig ℕ (a, cexRes .gSort b W) (cexPair .fSort b a, W) := by
    have hs : DisplayStep cexSig ℕ (a, cexRes .gSort b W)
        (Struct.op (cexSig.resStructOp (s := .gSort) true (1 : Fin 2))
          (resArgs (sig := cexSig) (s := .gSort) true (1 : Fin 2) (cexResArgs .gSort b W) a), W) :=
      DisplayStep.fwd (sig := cexSig) (s := .gSort) true (1 : Fin 2) (cexResArgs .gSort b W) a
    have hres : Struct.op (cexSig.resStructOp (s := .gSort) true (1 : Fin 2))
        (resArgs (sig := cexSig) (s := .gSort) true (1 : Fin 2) (cexResArgs .gSort b W) a) =
        cexPair .fSort b a := by
      refine Struct.op_congr (cexSig.resStructOp_of_some (s := .gSort) true (1 : Fin 2) rfl)
        fun i j hij => ?_
      rcases j with ⟨_ | _ | j, hj⟩
      · exact (resArgs_heq_ne (sig := cexSig) (s := .gSort) true (1 : Fin 2)
          (cexResArgs .gSort b W) a i (by rw [hij]; simp)).trans
          (dep_congr_heq (cexResArgs .gSort b W) (Fin.ext (b := (0 : Fin 2)) hij))
      · exact resArgs_heq_self (sig := cexSig) (s := .gSort) true (1 : Fin 2)
          (cexResArgs .gSort b W) a i hij
      · exfalso; change j + 2 < 2 at hj; omega
    exact congrArg (fun z => (z, W)) hres ▸ hs
  exact (DisplayEquiv.single h1).trans ((DisplayEquiv.single h2).trans (DisplayEquiv.single h3))

private theorem cexPair_swap_gSort (U : Struct cexSig ℕ .fSort) (c d : Struct cexSig ℕ .gSort) :
    DisplayEquiv cexSig ℕ (U, cexPair .gSort c d) (U, cexPair .gSort d c) := by
  have h1 : DisplayStep cexSig ℕ (U, cexPair .gSort c d) (cexRes .fSort c U, d) := by
    have hs : DisplayStep cexSig ℕ (U, cexPair .gSort c d)
        (Struct.op (cexSig.resStructOp (s := .gSort) false (1 : Fin 2))
          (resArgs (sig := cexSig) (s := .gSort) false (1 : Fin 2)
            (cexPairArgs .gSort c d) U), d) :=
      DisplayStep.fwd (sig := cexSig) (s := .gSort) false (1 : Fin 2) (cexPairArgs .gSort c d) U
    have hres : Struct.op (cexSig.resStructOp (s := .gSort) false (1 : Fin 2))
        (resArgs (sig := cexSig) (s := .gSort) false (1 : Fin 2) (cexPairArgs .gSort c d) U) =
        cexRes .fSort c U := by
      refine Struct.op_congr (cexSig.resStructOp_of_some (s := .gSort) false (1 : Fin 2) rfl)
        fun i j hij => ?_
      rcases j with ⟨_ | _ | j, hj⟩
      · exact (resArgs_heq_ne (sig := cexSig) (s := .gSort) false (1 : Fin 2)
          (cexPairArgs .gSort c d) U i (by rw [hij]; simp)).trans
          (dep_congr_heq (cexPairArgs .gSort c d) (Fin.ext (b := (0 : Fin 2)) hij))
      · exact resArgs_heq_self (sig := cexSig) (s := .gSort) false (1 : Fin 2)
          (cexPairArgs .gSort c d) U i hij
      · exfalso; change j + 2 < 2 at hj; omega
    exact congrArg (fun z => (z, d)) hres ▸ hs
  have h2 : DisplayStep cexSig ℕ (cexRes .fSort c U, d) (cexRes .fSort d U, c) := by
    have hs : DisplayStep cexSig ℕ (cexRes .fSort c U, d)
        (Struct.op (cexSig.resStructOp (s := .fSort) true (0 : Fin 2))
          (resArgs (sig := cexSig) (s := .fSort) true (0 : Fin 2) (cexResArgs .fSort c U) d), c) :=
      DisplayStep.fwd (sig := cexSig) (s := .fSort) true (0 : Fin 2) (cexResArgs .fSort c U) d
    have hres : Struct.op (cexSig.resStructOp (s := .fSort) true (0 : Fin 2))
        (resArgs (sig := cexSig) (s := .fSort) true (0 : Fin 2) (cexResArgs .fSort c U) d) =
        cexRes .fSort d U := by
      refine Struct.op_congr (cexSig.resStructOp_of_some (s := .fSort) true (0 : Fin 2) rfl)
        fun i j hij => ?_
      rcases j with ⟨_ | _ | j, hj⟩
      · exact resArgs_heq_self (sig := cexSig) (s := .fSort) true (0 : Fin 2)
          (cexResArgs .fSort c U) d i hij
      · exact (resArgs_heq_ne (sig := cexSig) (s := .fSort) true (0 : Fin 2)
          (cexResArgs .fSort c U) d i (by rw [hij]; simp)).trans
          (dep_congr_heq (cexResArgs .fSort c U) (Fin.ext (b := (1 : Fin 2)) hij))
      · exfalso; change j + 2 < 2 at hj; omega
    exact congrArg (fun z => (z, c)) hres ▸ hs
  have h3 : DisplayStep cexSig ℕ (cexRes .fSort d U, c) (U, cexPair .gSort d c) := by
    have hs : DisplayStep cexSig ℕ (cexRes .fSort d U, c)
        (U, Struct.op (cexSig.resStructOp (s := .fSort) true (1 : Fin 2))
          (resArgs (sig := cexSig) (s := .fSort) true (1 : Fin 2) (cexResArgs .fSort d U) c)) :=
      DisplayStep.fwd (sig := cexSig) (s := .fSort) true (1 : Fin 2) (cexResArgs .fSort d U) c
    have hres : Struct.op (cexSig.resStructOp (s := .fSort) true (1 : Fin 2))
        (resArgs (sig := cexSig) (s := .fSort) true (1 : Fin 2) (cexResArgs .fSort d U) c) =
        cexPair .gSort d c := by
      refine Struct.op_congr (cexSig.resStructOp_of_some (s := .fSort) true (1 : Fin 2) rfl)
        fun i j hij => ?_
      rcases j with ⟨_ | _ | j, hj⟩
      · exact (resArgs_heq_ne (sig := cexSig) (s := .fSort) true (1 : Fin 2)
          (cexResArgs .fSort d U) c i (by rw [hij]; simp)).trans
          (dep_congr_heq (cexResArgs .fSort d U) (Fin.ext (b := (0 : Fin 2)) hij))
      · exact resArgs_heq_self (sig := cexSig) (s := .fSort) true (1 : Fin 2)
          (cexResArgs .fSort d U) c i hij
      · exfalso; change j + 2 < 2 at hj; omega
    exact congrArg (Prod.mk U) hres ▸ hs
  exact (DisplayEquiv.single h1).trans ((DisplayEquiv.single h2).trans (DisplayEquiv.single h3))

private theorem cex_not_ctx_plug_atom {h s : SortTag} (c : Ctx cexSig ℕ h s)
    (X : Struct cexSig ℕ h) (n : ℕ) (hX : ∀ A, X ≠ .form h A) :
    c.plug X ≠ cexAtom s n := by
  cases c with
  | hole => rw [Ctx.plug_hole]; exact hX (.atom n)
  | op _ _ _ _ => simp [Ctx.plug_op, cexAtom]

private theorem cex_not_ctx_plug_pair {h s : SortTag} (c : Ctx cexSig ℕ h s)
    (X : Struct cexSig ℕ h) (m n : ℕ) (hX : ∀ A, X ≠ .form h A)
    (hne : ∀ (hs : h = s), hs ▸ X ≠ cexPair s (cexAtom s m) (cexAtom s n)) :
    c.plug X ≠ cexPair s (cexAtom s m) (cexAtom s n) := by
  cases c with
  | hole => rw [Ctx.plug_hole]; exact hne rfl
  | op o k rest sub =>
    intro heq
    rw [Ctx.plug_op] at heq
    obtain ⟨ho, ha⟩ := op_inj_heq rfl (heq_of_eq heq)
    cases eq_of_heq ho
    have hk := eq_of_heq (ha k k rfl)
    dsimp only at hk
    split_ifs at hk with hkk
    · rcases k with ⟨_ | _ | k, hlt⟩
      · exact cex_not_ctx_plug_atom sub X m hX hk
      · exact cex_not_ctx_plug_atom sub X n hX hk
      · exfalso; change k + 2 < 2 at hlt; omega
    · exact absurd rfl hkk

private theorem cexPair_ne_of_first_ne (s : SortTag) {m₁ n₁ m₂ n₂ : ℕ} (h : m₁ ≠ m₂) :
    cexPair s (cexAtom s m₁) (cexAtom s n₁) ≠ cexPair s (cexAtom s m₂) (cexAtom s n₂) := by
  intro heq
  obtain ⟨_, ha⟩ := op_inj_heq rfl (heq_of_eq heq)
  have h0 := eq_of_heq (ha (0 : Fin 2) (0 : Fin 2) rfl)
  dsimp only [cexPairArgs, cexAtom] at h0
  cases h0
  exact h rfl

end Counterexample

/-- Without `NoMultiCoordPrimRes`, the converse display decomposition
(`lemma_2_5_four_possible_decompositions`) fails for arbitrary LE-signatures: there exists a
concrete LE-signature with binary primitive residuals and display-equivalent sequents
`(Γ, Δ) ≡_D (Γ', Δ')` such that neither `Γ'` nor `Δ'` occurs as a substructure of `(Γ, Δ)`. -/
theorem counterexample_lemma_2_5_without_noMultiCoordPrimRes :
    ∃ (sig : LESig.{0}) (Γ Γ' : Struct sig ℕ .fSort) (Δ Δ' : Struct sig ℕ .gSort),
      DisplayEquiv sig ℕ (Γ, Δ) (Γ', Δ') ∧
      ¬ IsSubstruct (Γ, Δ) Γ' ∧
      ¬ IsSubstruct (Γ, Δ) Δ' := by
  let Γ := cexPair .fSort (cexAtom .fSort 0) (cexAtom .fSort 1)
  let Γ' := cexPair .fSort (cexAtom .fSort 1) (cexAtom .fSort 0)
  let Δ := cexPair .gSort (cexAtom .gSort 2) (cexAtom .gSort 3)
  let Δ' := cexPair .gSort (cexAtom .gSort 3) (cexAtom .gSort 2)
  refine ⟨cexSig, Γ, Γ', Δ, Δ', ?_, ?_, ?_⟩
  · exact (cexPair_swap_fSort (cexAtom .fSort 0) (cexAtom .fSort 1) Δ).trans
      (cexPair_swap_gSort Γ' (cexAtom .gSort 2) (cexAtom .gSort 3))
  · rintro ⟨C, hC⟩
    cases C with
    | left c _ =>
      rw [SeqCtx.plug_left] at hC
      exact cex_not_ctx_plug_pair c Γ' 0 1 (cexPair_ne_form .fSort _ _)
        (fun _ => cexPair_ne_of_first_ne .fSort (by decide)) (Prod.mk.inj hC).1
    | right _ c =>
      rw [SeqCtx.plug_right] at hC
      exact cex_not_ctx_plug_pair c Γ' 2 3 (cexPair_ne_form .fSort _ _)
        (fun hs => by cases hs) (Prod.mk.inj hC).2
  · rintro ⟨C, hC⟩
    cases C with
    | left c _ =>
      rw [SeqCtx.plug_left] at hC
      exact cex_not_ctx_plug_pair c Δ' 0 1 (cexPair_ne_form .gSort _ _)
        (fun hs => by cases hs) (Prod.mk.inj hC).1
    | right _ c =>
      rw [SeqCtx.plug_right] at hC
      exact cex_not_ctx_plug_pair c Δ' 2 3 (cexPair_ne_form .gSort _ _)
        (fun _ => cexPair_ne_of_first_ne .gSort (by decide)) (Prod.mk.inj hC).2

end Papers.arxiv_2605_17161

end
