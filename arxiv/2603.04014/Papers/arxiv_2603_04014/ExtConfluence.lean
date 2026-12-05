module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04014.ExtSyntax

/-!
# Reduction and Church–Rosser Confluence for Extensions of $\lambda P2$

This module formalizes the one-step reduction relations (`ExtStep` and `ExactExtStep`), conversion
equivalences, Takahashi parallel reduction, complete development, and the Church–Rosser confluence
theorem for $\lambda P2$ extended with identity types and $\Sigma$-types under standard Lean
axioms, following Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*
(`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165, `\label{def.extensions}` and
`\label{sec.extensions}`).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.ExtStep`, `LambdaP2Ext.ExactExtStep`, `LambdaP2Ext.ExtRed`, `LambdaP2Ext.ExtConv`,
  `LambdaP2Ext.ExactExtConv`: left-linear and verbatim one-step reduction and conversion closures.
* `LambdaP2Ext.extCompleteDev`, `LambdaP2Ext.isConfluent_extStep`,
  `LambdaP2Ext.isChurchRosser_extStep`: complete development, confluence, and Church–Rosser theorem.
* `LambdaP2Ext.extConv_pi_inj`, `LambdaP2Ext.extConv_idTy_inj`, `LambdaP2Ext.extConv_sigma_inj`:
  injectivity and constructor-distinctness consequences under `ExtConv`.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 2.1 and Section 5: `LambdaP2Ext.ExactExtStep`,
  `LambdaP2Ext.ExtStep`,
  `LambdaP2Ext.isConfluent_extStep`, `LambdaP2Ext.isChurchRosser_extStep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

section Reduction

/-- Orthogonal left-linear one-step reduction on `ExtTerm`, combining $\beta$-reduction,
left-linear $\mathsf{J}(c, a, b, \mathsf{refl}) \to c\,a$, and $\Sigma$-type projections. -/
inductive ExtStep : ExtTerm → ExtTerm → Prop where
  | betaTerm (U b a : ExtTerm) : ExtStep (.app (.lam .term U b) a) (substT0 a b)
  | betaCtor (U b P : ExtTerm) : ExtStep (.app (.lam .ctor U b) P) (substC0 P b)
  | jReflLin (c a b : ExtTerm) : ExtStep (.jElim c a b .refl) (.app c a)
  | fstPair (a b : ExtTerm) : ExtStep (.fst (.pair a b)) a
  | sndPair (a b : ExtTerm) : ExtStep (.snd (.pair a b)) b
  | piDom {s : VarSort} {U U' : ExtTerm} (B : ExtTerm) :
      ExtStep U U' → ExtStep (.pi s U B) (.pi s U' B)
  | piBody (s : VarSort) (U : ExtTerm) {B B' : ExtTerm} :
      ExtStep B B' → ExtStep (.pi s U B) (.pi s U B')
  | lamDom {s : VarSort} {U U' : ExtTerm} (b : ExtTerm) :
      ExtStep U U' → ExtStep (.lam s U b) (.lam s U' b)
  | lamBody (s : VarSort) (U : ExtTerm) {b b' : ExtTerm} :
      ExtStep b b' → ExtStep (.lam s U b) (.lam s U b')
  | appLeft {f f' : ExtTerm} (a : ExtTerm) : ExtStep f f' → ExtStep (.app f a) (.app f' a)
  | appRight (f : ExtTerm) {a a' : ExtTerm} : ExtStep a a' → ExtStep (.app f a) (.app f a')
  | idTyTy {σ σ' : ExtTerm} (a b : ExtTerm) :
      ExtStep σ σ' → ExtStep (.idTy σ a b) (.idTy σ' a b)
  | idTyLeft (σ : ExtTerm) {a a' : ExtTerm} (b : ExtTerm) :
      ExtStep a a' → ExtStep (.idTy σ a b) (.idTy σ a' b)
  | idTyRight (σ a : ExtTerm) {b b' : ExtTerm} :
      ExtStep b b' → ExtStep (.idTy σ a b) (.idTy σ a b')
  | jElimC {c c' : ExtTerm} (a b q : ExtTerm) :
      ExtStep c c' → ExtStep (.jElim c a b q) (.jElim c' a b q)
  | jElimA (c : ExtTerm) {a a' : ExtTerm} (b q : ExtTerm) :
      ExtStep a a' → ExtStep (.jElim c a b q) (.jElim c a' b q)
  | jElimB (c a : ExtTerm) {b b' : ExtTerm} (q : ExtTerm) :
      ExtStep b b' → ExtStep (.jElim c a b q) (.jElim c a b' q)
  | jElimQ (c a b : ExtTerm) {q q' : ExtTerm} :
      ExtStep q q' → ExtStep (.jElim c a b q) (.jElim c a b q')
  | sigmaDom {σ σ' : ExtTerm} (τ : ExtTerm) :
      ExtStep σ σ' → ExtStep (.sigma σ τ) (.sigma σ' τ)
  | sigmaBody (σ : ExtTerm) {τ τ' : ExtTerm} :
      ExtStep τ τ' → ExtStep (.sigma σ τ) (.sigma σ τ')
  | pairFst {a a' : ExtTerm} (b : ExtTerm) : ExtStep a a' → ExtStep (.pair a b) (.pair a' b)
  | pairSnd (a : ExtTerm) {b b' : ExtTerm} : ExtStep b b' → ExtStep (.pair a b) (.pair a b')
  | fstArg {p p' : ExtTerm} : ExtStep p p' → ExtStep (.fst p) (.fst p')
  | sndArg {p p' : ExtTerm} : ExtStep p p' → ExtStep (.snd p) (.snd p')

/-- Verbatim one-step reduction from Definition `def.extensions`, using
$\mathsf{J}(c, a, a, \mathsf{refl}) \to c\,a$. -/
inductive ExactExtStep : ExtTerm → ExtTerm → Prop where
  | betaTerm (U b a : ExtTerm) : ExactExtStep (.app (.lam .term U b) a) (substT0 a b)
  | betaCtor (U b P : ExtTerm) : ExactExtStep (.app (.lam .ctor U b) P) (substC0 P b)
  | jReflExact (c a : ExtTerm) : ExactExtStep (.jElim c a a .refl) (.app c a)
  | fstPair (a b : ExtTerm) : ExactExtStep (.fst (.pair a b)) a
  | sndPair (a b : ExtTerm) : ExactExtStep (.snd (.pair a b)) b
  | piDom {s : VarSort} {U U' : ExtTerm} (B : ExtTerm) :
      ExactExtStep U U' → ExactExtStep (.pi s U B) (.pi s U' B)
  | piBody (s : VarSort) (U : ExtTerm) {B B' : ExtTerm} :
      ExactExtStep B B' → ExactExtStep (.pi s U B) (.pi s U B')
  | lamDom {s : VarSort} {U U' : ExtTerm} (b : ExtTerm) :
      ExactExtStep U U' → ExactExtStep (.lam s U b) (.lam s U' b)
  | lamBody (s : VarSort) (U : ExtTerm) {b b' : ExtTerm} :
      ExactExtStep b b' → ExactExtStep (.lam s U b) (.lam s U b')
  | appLeft {f f' : ExtTerm} (a : ExtTerm) :
      ExactExtStep f f' → ExactExtStep (.app f a) (.app f' a)
  | appRight (f : ExtTerm) {a a' : ExtTerm} :
      ExactExtStep a a' → ExactExtStep (.app f a) (.app f a')
  | idTyTy {σ σ' : ExtTerm} (a b : ExtTerm) :
      ExactExtStep σ σ' → ExactExtStep (.idTy σ a b) (.idTy σ' a b)
  | idTyLeft (σ : ExtTerm) {a a' : ExtTerm} (b : ExtTerm) :
      ExactExtStep a a' → ExactExtStep (.idTy σ a b) (.idTy σ a' b)
  | idTyRight (σ a : ExtTerm) {b b' : ExtTerm} :
      ExactExtStep b b' → ExactExtStep (.idTy σ a b) (.idTy σ a b')
  | jElimC {c c' : ExtTerm} (a b q : ExtTerm) :
      ExactExtStep c c' → ExactExtStep (.jElim c a b q) (.jElim c' a b q)
  | jElimA (c : ExtTerm) {a a' : ExtTerm} (b q : ExtTerm) :
      ExactExtStep a a' → ExactExtStep (.jElim c a b q) (.jElim c a' b q)
  | jElimB (c a : ExtTerm) {b b' : ExtTerm} (q : ExtTerm) :
      ExactExtStep b b' → ExactExtStep (.jElim c a b q) (.jElim c a b' q)
  | jElimQ (c a b : ExtTerm) {q q' : ExtTerm} :
      ExactExtStep q q' → ExactExtStep (.jElim c a b q) (.jElim c a b q')
  | sigmaDom {σ σ' : ExtTerm} (τ : ExtTerm) :
      ExactExtStep σ σ' → ExactExtStep (.sigma σ τ) (.sigma σ' τ)
  | sigmaBody (σ : ExtTerm) {τ τ' : ExtTerm} :
      ExactExtStep τ τ' → ExactExtStep (.sigma σ τ) (.sigma σ τ')
  | pairFst {a a' : ExtTerm} (b : ExtTerm) :
      ExactExtStep a a' → ExactExtStep (.pair a b) (.pair a' b)
  | pairSnd (a : ExtTerm) {b b' : ExtTerm} :
      ExactExtStep b b' → ExactExtStep (.pair a b) (.pair a b')
  | fstArg {p p' : ExtTerm} : ExactExtStep p p' → ExactExtStep (.fst p) (.fst p')
  | sndArg {p p' : ExtTerm} : ExactExtStep p p' → ExactExtStep (.snd p) (.snd p')

/-- Multi-step reduction generated by `ExtStep`. -/
def ExtRed : ExtTerm → ExtTerm → Prop := Relation.ReflTransGen ExtStep
/-- Definitional expansion of `ExtRed`. -/
theorem extRed_def : ExtRed = Relation.ReflTransGen ExtStep := rfl
/-- Conversion equivalence generated by `ExtStep`. -/
def ExtConv : ExtTerm → ExtTerm → Prop := Relation.EqvGen ExtStep
/-- Definitional expansion of `ExtConv`. -/
theorem extConv_def : ExtConv = Relation.EqvGen ExtStep := rfl
/-- Conversion equivalence generated by `ExactExtStep`. -/
def ExactExtConv : ExtTerm → ExtTerm → Prop := Relation.EqvGen ExactExtStep
/-- Definitional expansion of `ExactExtConv`. -/
theorem exactExtConv_def : ExactExtConv = Relation.EqvGen ExactExtStep := rfl

/-- Every `ExactExtStep` is an `ExtStep`. -/
theorem ExactExtStep.toExtStep {M N : ExtTerm} (h : ExactExtStep M N) : ExtStep M N := by
  induction h with
  | betaTerm U b a => exact .betaTerm U b a | betaCtor U b P => exact .betaCtor U b P
  | jReflExact c a => exact .jReflLin c a a
  | fstPair a b => exact .fstPair a b | sndPair a b => exact .sndPair a b
  | piDom B _ ih => exact .piDom B ih | piBody s U _ ih => exact .piBody s U ih
  | lamDom b _ ih => exact .lamDom b ih | lamBody s U _ ih => exact .lamBody s U ih
  | appLeft a _ ih => exact .appLeft a ih | appRight f _ ih => exact .appRight f ih
  | idTyTy a b _ ih => exact .idTyTy a b ih | idTyLeft σ b _ ih => exact .idTyLeft σ b ih
  | idTyRight σ a _ ih => exact .idTyRight σ a ih | jElimC a b q _ ih => exact .jElimC a b q ih
  | jElimA c b q _ ih => exact .jElimA c b q ih | jElimB c a q _ ih => exact .jElimB c a q ih
  | jElimQ c a b _ ih => exact .jElimQ c a b ih | sigmaDom τ _ ih => exact .sigmaDom τ ih
  | sigmaBody σ _ ih => exact .sigmaBody σ ih | pairFst b _ ih => exact .pairFst b ih
  | pairSnd a _ ih => exact .pairSnd a ih | fstArg _ ih => exact .fstArg ih
  | sndArg _ ih => exact .sndArg ih

/-- Every `ExactExtConv` conversion holds under `ExtConv`. -/
theorem ExactExtConv.toExtConv {M N : ExtTerm} (h : ExactExtConv M N) : ExtConv M N := by
  induction h with
  | rel _ _ hs => exact .rel _ _ hs.toExtStep | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- One-step reduction is preserved by simultaneous renaming. -/
theorem ExtStep.ren {M N : ExtTerm} (h : ExtStep M N) (rt rc : ℕ → ℕ) :
    ExtStep (LambdaP2Ext.ren rt rc M) (LambdaP2Ext.ren rt rc N) := by
  induction h generalizing rt rc with
  | betaTerm _ _ _ => rw [ren_substT0]; exact .betaTerm _ _ _
  | betaCtor _ _ _ => rw [ren_substC0]; exact .betaCtor _ _ _
  | jReflLin _ _ _ => exact .jReflLin _ _ _
  | fstPair _ _ => exact .fstPair _ _ | sndPair _ _ => exact .sndPair _ _
  | @piDom s _ _ _ _ ih => cases s <;> exact .piDom _ (ih _ _)
  | piBody s _ _ ih => cases s <;> exact .piBody _ _ (ih _ _)
  | @lamDom s _ _ _ _ ih => cases s <;> exact .lamDom _ (ih _ _)
  | lamBody s _ _ ih => cases s <;> exact .lamBody _ _ (ih _ _)
  | appLeft _ _ ih => exact .appLeft _ (ih _ _) | appRight _ _ ih => exact .appRight _ (ih _ _)
  | idTyTy _ _ _ ih => exact .idTyTy _ _ (ih _ _)
  | idTyLeft _ _ _ ih => exact .idTyLeft _ _ (ih _ _)
  | idTyRight _ _ _ ih => exact .idTyRight _ _ (ih _ _)
  | jElimC _ _ _ _ ih => exact .jElimC _ _ _ (ih _ _)
  | jElimA _ _ _ _ ih => exact .jElimA _ _ _ (ih _ _)
  | jElimB _ _ _ _ ih => exact .jElimB _ _ _ (ih _ _)
  | jElimQ _ _ _ _ ih => exact .jElimQ _ _ _ (ih _ _)
  | sigmaDom _ _ ih => exact .sigmaDom _ (ih _ _)
  | sigmaBody _ _ ih => exact .sigmaBody _ (ih _ _)
  | pairFst _ _ ih => exact .pairFst _ (ih _ _) | pairSnd _ _ ih => exact .pairSnd _ (ih _ _)
  | fstArg _ ih => exact .fstArg (ih _ _) | sndArg _ ih => exact .sndArg (ih _ _)

/-- Conversion `ExtConv` is preserved by simultaneous renaming. -/
theorem ExtConv.ren {M N : ExtTerm} (h : ExtConv M N) (rt rc : ℕ → ℕ) :
    ExtConv (LambdaP2Ext.ren rt rc M) (LambdaP2Ext.ren rt rc N) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (hs.ren rt rc) | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private inductive ParExtStep : ExtTerm → ExtTerm → Prop where
  | star : ParExtStep .star .star | box : ParExtStep .box .box
  | tvar (n : ℕ) : ParExtStep (.tvar n) (.tvar n) | cvar (n : ℕ) : ParExtStep (.cvar n) (.cvar n)
  | uipAx : ParExtStep .uipAx .uipAx | refl : ParExtStep .refl .refl
  | pi {s : VarSort} {U U' B B' : ExtTerm} :
      ParExtStep U U' → ParExtStep B B' → ParExtStep (.pi s U B) (.pi s U' B')
  | lam {s : VarSort} {U U' b b' : ExtTerm} :
      ParExtStep U U' → ParExtStep b b' → ParExtStep (.lam s U b) (.lam s U' b')
  | app {f f' a a' : ExtTerm} :
      ParExtStep f f' → ParExtStep a a' → ParExtStep (.app f a) (.app f' a')
  | betaTerm {U b b' a a' : ExtTerm} :
      ParExtStep b b' → ParExtStep a a' → ParExtStep (.app (.lam .term U b) a) (substT0 a' b')
  | betaCtor {U b b' P P' : ExtTerm} :
      ParExtStep b b' → ParExtStep P P' → ParExtStep (.app (.lam .ctor U b) P) (substC0 P' b')
  | idTy {σ σ' a a' b b' : ExtTerm} :
      ParExtStep σ σ' → ParExtStep a a' → ParExtStep b b' →
      ParExtStep (.idTy σ a b) (.idTy σ' a' b')
  | jElim {c c' a a' b b' q q' : ExtTerm} :
      ParExtStep c c' → ParExtStep a a' → ParExtStep b b' → ParExtStep q q' →
      ParExtStep (.jElim c a b q) (.jElim c' a' b' q')
  | jReflLin {c c' a a' b : ExtTerm} :
      ParExtStep c c' → ParExtStep a a' → ParExtStep (.jElim c a b .refl) (.app c' a')
  | sigma {σ σ' τ τ' : ExtTerm} :
      ParExtStep σ σ' → ParExtStep τ τ' → ParExtStep (.sigma σ τ) (.sigma σ' τ')
  | pair {a a' b b' : ExtTerm} :
      ParExtStep a a' → ParExtStep b b' → ParExtStep (.pair a b) (.pair a' b')
  | fst {p p' : ExtTerm} : ParExtStep p p' → ParExtStep (.fst p) (.fst p')
  | fstPair {a a' b : ExtTerm} : ParExtStep a a' → ParExtStep (.fst (.pair a b)) a'
  | snd {p p' : ExtTerm} : ParExtStep p p' → ParExtStep (.snd p) (.snd p')
  | sndPair {a b b' : ExtTerm} : ParExtStep b b' → ParExtStep (.snd (.pair a b)) b'

private theorem ParExtStep.refl_term (M : ExtTerm) : ParExtStep M M := by
  induction M with
  | star => exact .star | box => exact .box | tvar n => exact .tvar n | cvar n => exact .cvar n
  | uipAx => exact .uipAx | refl => exact .refl
  | pi _ _ _ ihU ihB => exact .pi ihU ihB | lam _ _ _ ihU ihb => exact .lam ihU ihb
  | app _ _ ihf iha => exact .app ihf iha | idTy _ _ _ ihσ iha ihb => exact .idTy ihσ iha ihb
  | jElim _ _ _ _ ihc iha ihb ihq => exact .jElim ihc iha ihb ihq
  | sigma _ _ ihσ ihτ => exact .sigma ihσ ihτ | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ihp => exact .fst ihp | snd _ ihp => exact .snd ihp

private theorem ExtStep.toParExtStep {M N : ExtTerm} (h : ExtStep M N) : ParExtStep M N := by
  induction h with
  | betaTerm _ b a => exact .betaTerm (.refl_term b) (.refl_term a)
  | betaCtor _ b P => exact .betaCtor (.refl_term b) (.refl_term P)
  | jReflLin c a _ => exact .jReflLin (.refl_term c) (.refl_term a)
  | fstPair a _ => exact .fstPair (.refl_term a) | sndPair _ b => exact .sndPair (.refl_term b)
  | piDom B _ ih => exact .pi ih (.refl_term B) | piBody _ U _ ih => exact .pi (.refl_term U) ih
  | lamDom b _ ih => exact .lam ih (.refl_term b) | lamBody _ U _ ih => exact .lam (.refl_term U) ih
  | appLeft a _ ih => exact .app ih (.refl_term a)
  | appRight f _ ih => exact .app (.refl_term f) ih
  | idTyTy a b _ ih => exact .idTy ih (.refl_term a) (.refl_term b)
  | idTyLeft σ b _ ih => exact .idTy (.refl_term σ) ih (.refl_term b)
  | idTyRight σ a _ ih => exact .idTy (.refl_term σ) (.refl_term a) ih
  | jElimC a b q _ ih => exact .jElim ih (.refl_term a) (.refl_term b) (.refl_term q)
  | jElimA c b q _ ih => exact .jElim (.refl_term c) ih (.refl_term b) (.refl_term q)
  | jElimB c a q _ ih => exact .jElim (.refl_term c) (.refl_term a) ih (.refl_term q)
  | jElimQ c a b _ ih => exact .jElim (.refl_term c) (.refl_term a) (.refl_term b) ih
  | sigmaDom τ _ ih => exact .sigma ih (.refl_term τ)
  | sigmaBody σ _ ih => exact .sigma (.refl_term σ) ih
  | pairFst b _ ih => exact .pair ih (.refl_term b)
  | pairSnd a _ ih => exact .pair (.refl_term a) ih
  | fstArg _ ih => exact .fst ih | sndArg _ ih => exact .snd ih

private theorem extRed_map (f : ExtTerm → ExtTerm)
    (hf : ∀ {x y}, ExtStep x y → ExtStep (f x) (f y)) {a b : ExtTerm} (h : ExtRed a b) :
    ExtRed (f a) (f b) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hf hs)

private theorem ParExtStep.toExtRed {M N : ExtTerm} (h : ParExtStep M N) : ExtRed M N := by
  induction h with
  | star | box | tvar _ | cvar _ | uipAx | refl => exact .refl
  | pi _ _ ihU ihB =>
    exact (extRed_map (ExtTerm.pi _ · _) (.piDom _) ihU).trans
      (extRed_map (ExtTerm.pi _ _ ·) (.piBody _ _) ihB)
  | lam _ _ ihU ihb =>
    exact (extRed_map (ExtTerm.lam _ · _) (.lamDom _) ihU).trans
      (extRed_map (ExtTerm.lam _ _ ·) (.lamBody _ _) ihb)
  | app _ _ ihf iha =>
    exact (extRed_map (ExtTerm.app · _) (.appLeft _) ihf).trans
      (extRed_map (ExtTerm.app _ ·) (.appRight _) iha)
  | @betaTerm U _ b' _ a' _ _ ihb iha =>
    exact ((extRed_map (ExtTerm.app · _) (.appLeft _)
      (extRed_map (ExtTerm.lam .term U ·) (.lamBody .term U) ihb)).trans
      (extRed_map (ExtTerm.app _ ·) (.appRight _) iha)).tail (.betaTerm U b' a')
  | @betaCtor U _ b' _ P' _ _ ihb ihP =>
    exact ((extRed_map (ExtTerm.app · _) (.appLeft _)
      (extRed_map (ExtTerm.lam .ctor U ·) (.lamBody .ctor U) ihb)).trans
      (extRed_map (ExtTerm.app _ ·) (.appRight _) ihP)).tail (.betaCtor U b' P')
  | idTy _ _ _ ihσ iha ihb =>
    exact ((extRed_map (ExtTerm.idTy · _ _) (.idTyTy _ _) ihσ).trans
      (extRed_map (ExtTerm.idTy _ · _) (.idTyLeft _ _) iha)).trans
      (extRed_map (ExtTerm.idTy _ _ ·) (.idTyRight _ _) ihb)
  | jElim _ _ _ _ ihc iha ihb ihq =>
    exact (((extRed_map (ExtTerm.jElim · _ _ _) (.jElimC _ _ _) ihc).trans
      (extRed_map (ExtTerm.jElim _ · _ _) (.jElimA _ _ _) iha)).trans
      (extRed_map (ExtTerm.jElim _ _ · _) (.jElimB _ _ _) ihb)).trans
      (extRed_map (ExtTerm.jElim _ _ _ ·) (.jElimQ _ _ _) ihq)
  | @jReflLin _ c' _ a' b _ _ ihc iha =>
    exact ((extRed_map (ExtTerm.jElim · _ b .refl) (.jElimC _ b .refl) ihc).trans
      (extRed_map (ExtTerm.jElim c' · b .refl) (.jElimA c' b .refl) iha)).tail (.jReflLin c' a' b)
  | sigma _ _ ihσ ihτ =>
    exact (extRed_map (ExtTerm.sigma · _) (.sigmaDom _) ihσ).trans
      (extRed_map (ExtTerm.sigma _ ·) (.sigmaBody _) ihτ)
  | pair _ _ iha ihb =>
    exact (extRed_map (ExtTerm.pair · _) (.pairFst _) iha).trans
      (extRed_map (ExtTerm.pair _ ·) (.pairSnd _) ihb)
  | fst _ ihp => exact extRed_map ExtTerm.fst .fstArg ihp
  | @fstPair _ a' b _ iha =>
    exact (extRed_map ExtTerm.fst .fstArg
      (extRed_map (ExtTerm.pair · b) (.pairFst b) iha)).tail (.fstPair a' b)
  | snd _ ihp => exact extRed_map ExtTerm.snd .sndArg ihp
  | @sndPair a _ b' _ ihb =>
    exact (extRed_map ExtTerm.snd .sndArg
      (extRed_map (ExtTerm.pair a ·) (.pairSnd a) ihb)).tail (.sndPair a b')

private theorem ParExtStep.ren {M N : ExtTerm} (h : ParExtStep M N) (rt rc : ℕ → ℕ) :
    ParExtStep (LambdaP2Ext.ren rt rc M) (LambdaP2Ext.ren rt rc N) := by
  induction h generalizing rt rc with
  | star => exact .star | box => exact .box | tvar n => exact .tvar (rt n)
  | cvar n => exact .cvar (rc n) | uipAx => exact .uipAx | refl => exact .refl
  | @pi s _ _ _ _ _ _ ihU ihB => cases s <;> exact .pi (ihU _ _) (ihB _ _)
  | @lam s _ _ _ _ _ _ ihU ihb => cases s <;> exact .lam (ihU _ _) (ihb _ _)
  | app _ _ ihf iha => exact .app (ihf _ _) (iha _ _)
  | betaTerm _ _ ihb iha => rw [ren_substT0]; exact .betaTerm (ihb _ _) (iha _ _)
  | betaCtor _ _ ihb ihP => rw [ren_substC0]; exact .betaCtor (ihb _ _) (ihP _ _)
  | idTy _ _ _ ihσ iha ihb => exact .idTy (ihσ _ _) (iha _ _) (ihb _ _)
  | jElim _ _ _ _ ihc iha ihb ihq => exact .jElim (ihc _ _) (iha _ _) (ihb _ _) (ihq _ _)
  | jReflLin _ _ ihc iha => exact .jReflLin (ihc _ _) (iha _ _)
  | sigma _ _ ihσ ihτ => exact .sigma (ihσ _ _) (ihτ _ _)
  | pair _ _ iha ihb => exact .pair (iha _ _) (ihb _ _)
  | fst _ ihp => exact .fst (ihp _ _) | fstPair _ iha => exact .fstPair (iha _ _)
  | snd _ ihp => exact .snd (ihp _ _) | sndPair _ ihb => exact .sndPair (ihb _ _)

private theorem ParExtStep.subst {M N : ExtTerm} (h : ParExtStep M N)
    {st st' sc sc' : ℕ → ExtTerm}
    (hst : ∀ n, ParExtStep (st n) (st' n)) (hsc : ∀ n, ParExtStep (sc n) (sc' n)) :
    ParExtStep (LambdaP2Ext.subst st sc M) (LambdaP2Ext.subst st' sc' N) := by
  have hlt {f g : ℕ → ExtTerm} (hfg : ∀ n, ParExtStep (f n) (g n)) (n : ℕ) :
      ParExtStep (liftSubstT f n) (liftSubstT g n) := by
    cases n with | zero => exact .tvar 0 | succ k => exact (hfg k).ren Nat.succ id
  have hlc {f g : ℕ → ExtTerm} (hfg : ∀ n, ParExtStep (f n) (g n)) (n : ℕ) :
      ParExtStep (liftSubstC f n) (liftSubstC g n) := by
    cases n with | zero => exact .cvar 0 | succ k => exact (hfg k).ren id Nat.succ
  induction h generalizing st st' sc sc' with
  | star => exact .star | box => exact .box | tvar n => exact hst n | cvar n => exact hsc n
  | uipAx => exact .uipAx | refl => exact .refl
  | @pi s _ _ _ _ _ _ ihU ihB =>
    cases s
    · exact .pi (ihU hst hsc) (ihB (hlt hst) fun n ↦ (hsc n).ren Nat.succ id)
    · exact .pi (ihU hst hsc) (ihB (fun n ↦ (hst n).ren id Nat.succ) (hlc hsc))
  | @lam s _ _ _ _ _ _ ihU ihb =>
    cases s
    · exact .lam (ihU hst hsc) (ihb (hlt hst) fun n ↦ (hsc n).ren Nat.succ id)
    · exact .lam (ihU hst hsc) (ihb (fun n ↦ (hst n).ren id Nat.succ) (hlc hsc))
  | app _ _ ihf iha => exact .app (ihf hst hsc) (iha hst hsc)
  | betaTerm _ _ ihb iha =>
    rw [subst_substT0]
    exact .betaTerm (ihb (hlt hst) fun n ↦ (hsc n).ren Nat.succ id) (iha hst hsc)
  | betaCtor _ _ ihb ihP =>
    rw [subst_substC0]
    exact .betaCtor (ihb (fun n ↦ (hst n).ren id Nat.succ) (hlc hsc)) (ihP hst hsc)
  | idTy _ _ _ ihσ iha ihb => exact .idTy (ihσ hst hsc) (iha hst hsc) (ihb hst hsc)
  | jElim _ _ _ _ ihc iha ihb ihq =>
    exact .jElim (ihc hst hsc) (iha hst hsc) (ihb hst hsc) (ihq hst hsc)
  | jReflLin _ _ ihc iha => exact .jReflLin (ihc hst hsc) (iha hst hsc)
  | sigma _ _ ihσ ihτ =>
    exact .sigma (ihσ hst hsc) (ihτ (hlt hst) fun n ↦ (hsc n).ren Nat.succ id)
  | pair _ _ iha ihb => exact .pair (iha hst hsc) (ihb hst hsc)
  | fst _ ihp => exact .fst (ihp hst hsc) | fstPair _ iha => exact .fstPair (iha hst hsc)
  | snd _ ihp => exact .snd (ihp hst hsc) | sndPair _ ihb => exact .sndPair (ihb hst hsc)

/-- Reflexivity of `ExtConv`. -/
theorem ExtConv.refl (M : ExtTerm) : ExtConv M M := Relation.EqvGen.refl M
/-- Symmetry of `ExtConv`. -/
theorem ExtConv.symm {M N : ExtTerm} (h : ExtConv M N) : ExtConv N M :=
  Relation.EqvGen.symm M N h
/-- Transitivity of `ExtConv`. -/
theorem ExtConv.trans {M N P : ExtTerm} (h₁ : ExtConv M N) (h₂ : ExtConv N P) : ExtConv M P :=
  Relation.EqvGen.trans M N P h₁ h₂
/-- Multi-step reduction implies conversion `ExtConv`. -/
theorem ExtRed.toExtConv {M N : ExtTerm} (h : ExtRed M N) : ExtConv M N :=
  Relation.EqvGen.reflTransGen_le_eqvGen ExtStep M N h

private theorem extConv_map (f : ExtTerm → ExtTerm)
    (hf : ∀ {x y}, ExtStep x y → ExtStep (f x) (f y)) {a b : ExtTerm} (h : ExtConv a b) :
    ExtConv (f a) (f b) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (hf hs) | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm ih | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Conversion congruence for $\Pi$-types. -/
theorem ExtConv.pi {s : VarSort} {U U' B B' : ExtTerm} (hU : ExtConv U U') (hB : ExtConv B B') :
    ExtConv (.pi s U B) (.pi s U' B') :=
  (extConv_map (ExtTerm.pi s · B) (.piDom B) hU).trans
    (extConv_map (ExtTerm.pi s U' ·) (.piBody s U') hB)

/-- Conversion congruence for identity types. -/
theorem ExtConv.idTy {σ σ' a a' b b' : ExtTerm}
    (hσ : ExtConv σ σ') (ha : ExtConv a a') (hb : ExtConv b b') :
    ExtConv (.idTy σ a b) (.idTy σ' a' b') :=
  ((extConv_map (ExtTerm.idTy · a b) (.idTyTy a b) hσ).trans
    (extConv_map (ExtTerm.idTy σ' · b) (.idTyLeft σ' b) ha)).trans
    (extConv_map (ExtTerm.idTy σ' a' ·) (.idTyRight σ' a') hb)

/-- Conversion congruence for $\Sigma$-types. -/
theorem ExtConv.sigma {σ σ' τ τ' : ExtTerm} (hσ : ExtConv σ σ') (hτ : ExtConv τ τ') :
    ExtConv (.sigma σ τ) (.sigma σ' τ') :=
  (extConv_map (ExtTerm.sigma · τ) (.sigmaDom τ) hσ).trans
    (extConv_map (ExtTerm.sigma σ' ·) (.sigmaBody σ') hτ)

/-- Conversion congruence for first projections. -/
theorem ExtConv.fst {p p' : ExtTerm} (hp : ExtConv p p') : ExtConv (.fst p) (.fst p') :=
  extConv_map ExtTerm.fst .fstArg hp

/-- Conversion `ExtConv` is preserved by simultaneous convertible substitutions. -/
theorem ExtConv.subst {st st' sc sc' : ℕ → ExtTerm}
    (hst : ∀ n, ExtConv (st n) (st' n)) (hsc : ∀ n, ExtConv (sc n) (sc' n))
    {M N : ExtTerm} (hMN : ExtConv M N) :
    ExtConv (LambdaP2Ext.subst st sc M) (LambdaP2Ext.subst st' sc' N) := by
  have hlt {f g : ℕ → ExtTerm} (hfg : ∀ n, ExtConv (f n) (g n)) (n : ℕ) :
      ExtConv (liftSubstT f n) (liftSubstT g n) := by
    cases n with | zero => exact .refl _ | succ k => exact (hfg k).ren _ _
  have hlc {f g : ℕ → ExtTerm} (hfg : ∀ n, ExtConv (f n) (g n)) (n : ℕ) :
      ExtConv (liftSubstC f n) (liftSubstC g n) := by
    cases n with | zero => exact .refl _ | succ k => exact (hfg k).ren _ _
  have hCong : ∀ P, ExtConv (LambdaP2Ext.subst st sc P) (LambdaP2Ext.subst st' sc' P) := by
    intro P; induction P generalizing st st' sc sc' with
    | star | box | uipAx | refl => exact .refl _
    | tvar n => exact hst n | cvar n => exact hsc n
    | pi s _ _ ihU ihB =>
      cases s
      · exact .pi (ihU hst hsc) (ihB (hlt hst) fun n ↦ (hsc n).ren _ _)
      · exact .pi (ihU hst hsc) (ihB (fun n ↦ (hst n).ren _ _) (hlc hsc))
    | lam s _ _ ihU ihb =>
      cases s
      · exact (extConv_map (ExtTerm.lam .term · _) (.lamDom _) (ihU hst hsc)).trans
          (extConv_map (ExtTerm.lam .term _ ·) (.lamBody _ _)
            (ihb (hlt hst) fun n ↦ (hsc n).ren _ _))
      · exact (extConv_map (ExtTerm.lam .ctor · _) (.lamDom _) (ihU hst hsc)).trans
          (extConv_map (ExtTerm.lam .ctor _ ·) (.lamBody _ _)
            (ihb (fun n ↦ (hst n).ren _ _) (hlc hsc)))
    | app _ _ ihf iha =>
      exact (extConv_map (ExtTerm.app · _) (.appLeft _) (ihf hst hsc)).trans
        (extConv_map (ExtTerm.app _ ·) (.appRight _) (iha hst hsc))
    | idTy _ _ _ ihσ iha ihb => exact .idTy (ihσ hst hsc) (iha hst hsc) (ihb hst hsc)
    | jElim _ _ _ _ ihc iha ihb ihq =>
      exact (((extConv_map (ExtTerm.jElim · _ _ _) (.jElimC _ _ _) (ihc hst hsc)).trans
        (extConv_map (ExtTerm.jElim _ · _ _) (.jElimA _ _ _) (iha hst hsc))).trans
        (extConv_map (ExtTerm.jElim _ _ · _) (.jElimB _ _ _) (ihb hst hsc))).trans
        (extConv_map (ExtTerm.jElim _ _ _ ·) (.jElimQ _ _ _) (ihq hst hsc))
    | sigma _ _ ihσ ihτ => exact .sigma (ihσ hst hsc) (ihτ (hlt hst) fun n ↦ (hsc n).ren _ _)
    | pair _ _ iha ihb =>
      exact (extConv_map (ExtTerm.pair · _) (.pairFst _) (iha hst hsc)).trans
        (extConv_map (ExtTerm.pair _ ·) (.pairSnd _) (ihb hst hsc))
    | fst _ ihp => exact .fst (ihp hst hsc)
    | snd _ ihp => exact extConv_map ExtTerm.snd .sndArg (ihp hst hsc)
  refine (hCong M).trans ?_
  induction hMN with
  | rel _ _ hs =>
    exact (hs.toParExtStep.subst (fun _ ↦ .refl_term _) (fun _ ↦ .refl_term _)).toExtRed.toExtConv
  | refl _ => exact .refl _ | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `ExtConv` congruence for `substT0`. -/
theorem ExtConv.substT0 {a a' b b' : ExtTerm} (ha : ExtConv a a') (hb : ExtConv b b') :
    ExtConv (LambdaP2Ext.substT0 a b) (LambdaP2Ext.substT0 a' b') :=
  ExtConv.subst (fun n ↦ by cases n with | zero => exact ha | succ _ => exact .refl _)
    (fun _ ↦ .refl _) hb

/-- `ExtConv` congruence for `substC0`. -/
theorem ExtConv.substC0 {P P' b b' : ExtTerm} (hP : ExtConv P P') (hb : ExtConv b b') :
    ExtConv (LambdaP2Ext.substC0 P b) (LambdaP2Ext.substC0 P' b') :=
  ExtConv.subst (fun _ ↦ .refl _)
    (fun n ↦ by cases n with | zero => exact hP | succ _ => exact .refl _) hb

/-- `ExtConv` congruence for `substJ`. -/
theorem ExtConv.substJ {a a' b b' q q' τ τ' : ExtTerm}
    (ha : ExtConv a a') (hb : ExtConv b b') (hq : ExtConv q q') (hτ : ExtConv τ τ') :
    ExtConv (LambdaP2Ext.substJ a b q τ) (LambdaP2Ext.substJ a' b' q' τ') :=
  ExtConv.subst
    (fun n ↦ by
      match n with | 0 => exact hq | 1 => exact hb | 2 => exact ha | _ + 3 => exact .refl _)
    (fun _ ↦ .refl _) hτ

/-- Takahashi complete development for `ExtTerm`, contracting all visible redexes simultaneously. -/
def extCompleteDev : ExtTerm → ExtTerm
  | .star => .star | .box => .box | .tvar n => .tvar n | .cvar n => .cvar n
  | .uipAx => .uipAx | .refl => .refl
  | .pi s U B => .pi s (extCompleteDev U) (extCompleteDev B)
  | .lam s U b => .lam s (extCompleteDev U) (extCompleteDev b)
  | .app (.lam .term _ b) a => substT0 (extCompleteDev a) (extCompleteDev b)
  | .app (.lam .ctor _ b) P => substC0 (extCompleteDev P) (extCompleteDev b)
  | .app f a => .app (extCompleteDev f) (extCompleteDev a)
  | .idTy σ a b => .idTy (extCompleteDev σ) (extCompleteDev a) (extCompleteDev b)
  | .jElim c a _ .refl => .app (extCompleteDev c) (extCompleteDev a)
  | .jElim c a b q => .jElim (extCompleteDev c) (extCompleteDev a) (extCompleteDev b)
      (extCompleteDev q)
  | .sigma σ τ => .sigma (extCompleteDev σ) (extCompleteDev τ)
  | .pair a b => .pair (extCompleteDev a) (extCompleteDev b)
  | .fst (.pair a _) => extCompleteDev a | .fst p => .fst (extCompleteDev p)
  | .snd (.pair _ b) => extCompleteDev b | .snd p => .snd (extCompleteDev p)

private theorem ParExtStep.to_extCompleteDev {M N : ExtTerm} (h : ParExtStep M N) :
    ParExtStep N (extCompleteDev M) := by
  induction h with
  | star => exact .star | box => exact .box | tvar n => exact .tvar n | cvar n => exact .cvar n
  | uipAx => exact .uipAx | refl => exact .refl
  | pi _ _ ihU ihB => exact .pi ihU ihB | lam _ _ ihU ihb => exact .lam ihU ihb
  | @app f _ _ _ hf _ ihf iha =>
    match f with
    | .lam .term _ _ =>
      cases hf with | lam _ _ => cases ihf with | lam _ ihb => exact .betaTerm ihb iha
    | .lam .ctor _ _ =>
      cases hf with | lam _ _ => cases ihf with | lam _ ihb => exact .betaCtor ihb iha
    | .star | .box | .tvar _ | .cvar _ | .uipAx | .refl | .pi _ _ _ | .app _ _
    | .idTy _ _ _ | .jElim _ _ _ _ | .sigma _ _ | .pair _ _ | .fst _ | .snd _ => exact .app ihf iha
  | betaTerm _ _ ihb iha =>
    exact ihb.subst (fun n ↦ by cases n with | zero => exact iha | succ k => exact .tvar k) .cvar
  | betaCtor _ _ ihb ihP =>
    exact ihb.subst .tvar (fun n ↦ by cases n with | zero => exact ihP | succ k => exact .cvar k)
  | idTy _ _ _ ihσ iha ihb => exact .idTy ihσ iha ihb
  | @jElim _ _ _ _ _ _ q _ _ _ _ hq ihc iha ihb ihq =>
    match q with
    | .refl => cases hq; exact .jReflLin ihc iha
    | .star | .box | .tvar _ | .cvar _ | .uipAx | .pi _ _ _ | .lam _ _ _ | .app _ _
    | .idTy _ _ _ | .jElim _ _ _ _ | .sigma _ _ | .pair _ _ | .fst _ | .snd _ =>
      exact .jElim ihc iha ihb ihq
  | jReflLin _ _ ihc iha => exact .app ihc iha
  | sigma _ _ ihσ ihτ => exact .sigma ihσ ihτ | pair _ _ iha ihb => exact .pair iha ihb
  | @fst p _ hp ihp =>
    match p with
    | .pair _ _ => cases hp with | pair _ _ => cases ihp with | pair iha _ => exact .fstPair iha
    | .star | .box | .tvar _ | .cvar _ | .uipAx | .refl | .pi _ _ _ | .lam _ _ _ | .app _ _
    | .idTy _ _ _ | .jElim _ _ _ _ | .sigma _ _ | .fst _ | .snd _ => exact .fst ihp
  | fstPair _ iha => exact iha
  | @snd p _ hp ihp =>
    match p with
    | .pair _ _ => cases hp with | pair _ _ => cases ihp with | pair _ ihb => exact .sndPair ihb
    | .star | .box | .tvar _ | .cvar _ | .uipAx | .refl | .pi _ _ _ | .lam _ _ _ | .app _ _
    | .idTy _ _ _ | .jElim _ _ _ _ | .sigma _ _ | .fst _ | .snd _ => exact .snd ihp
  | sndPair _ ihb => exact ihb

/-- **Confluence of `ExtStep`**: the extended reduction relation `ExtStep` is confluent. -/
theorem isConfluent_extStep : Relation.IsConfluent ExtStep := by
  have hiff : ∀ {A B}, ExtRed A B ↔ Relation.ReflTransGen ParExtStep A B :=
    ⟨fun h ↦ by
        induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail hs.toParExtStep,
      fun h ↦ by
        induction h with | refl => exact .refl | tail _ hs ih => exact ih.trans hs.toExtRed⟩
  have hstrip : ∀ {A B₁ B₂}, ParExtStep A B₁ → Relation.ReflTransGen ParExtStep A B₂ →
      ∃ D, Relation.ReflTransGen ParExtStep B₁ D ∧ ParExtStep B₂ D := by
    intro A B₁ B₂ h₁ h₂; induction h₂ generalizing B₁ with
    | refl => exact ⟨B₁, .refl, h₁⟩
    | tail _ hs ih =>
      rcases ih h₁ with ⟨D₁, hB₁D₁, hXD₁⟩
      exact ⟨extCompleteDev _, hB₁D₁.tail hXD₁.to_extCompleteDev, hs.to_extCompleteDev⟩
  intro M N₁ N₂ h₁ h₂
  rw [← extRed_def, hiff] at h₁ h₂
  have hConflPar : ∀ A B₁ B₂, Relation.ReflTransGen ParExtStep A B₁ →
      Relation.ReflTransGen ParExtStep A B₂ →
      ∃ D, Relation.ReflTransGen ParExtStep B₁ D ∧ Relation.ReflTransGen ParExtStep B₂ D := by
    intro A B₁ B₂ hAB₁; induction hAB₁ generalizing B₂ with
    | refl => exact fun h ↦ ⟨B₂, h, .refl⟩
    | tail _ hs ih =>
      intro hAB₂; rcases ih B₂ hAB₂ with ⟨D₁, hXD₁, hB₂D₁⟩
      rcases hstrip hs hXD₁ with ⟨D, hB₁D, hD₁D⟩
      exact ⟨D, hB₁D, hB₂D₁.tail hD₁D⟩
  rcases hConflPar M N₁ N₂ h₁ h₂ with ⟨D, hN₁D, hN₂D⟩
  exact ⟨D, hiff.mpr hN₁D, hiff.mpr hN₂D⟩

/-- **Church–Rosser Theorem for `ExtStep`**: convertible extended pseudo-terms are joinable. -/
theorem isChurchRosser_extStep : Relation.IsChurchRosser ExtStep :=
  isConfluent_extStep.isChurchRosser

/-- Multi-step reduction from `.star` stays at `.star`. -/
theorem extRed_star_inv {N : ExtTerm} (h : ExtRed .star N) : N = .star :=
  (Relation.eq_of_isNormalForm_of_reflTransGen (by intro _ hs; cases hs) h).symm

/-- Multi-step reduction from `.box` stays at `.box`. -/
theorem extRed_box_inv {N : ExtTerm} (h : ExtRed .box N) : N = .box :=
  (Relation.eq_of_isNormalForm_of_reflTransGen (by intro _ hs; cases hs) h).symm

/-- Multi-step reduction from a $\Pi$-type preserves the $\Pi$ head and binder sort. -/
theorem extRed_pi_inv {s : VarSort} {U B N : ExtTerm} (h : ExtRed (.pi s U B) N) :
    ∃ U' B', N = .pi s U' B' ∧ ExtRed U U' ∧ ExtRed B B' := by
  generalize hM : ExtTerm.pi s U B = M at h
  induction h generalizing U B with
  | refl => subst hM; exact ⟨U, B, rfl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih hM with ⟨U₁, B₁, rfl, hU₁, hB₁⟩
    cases hs with
    | piDom _ hU' => exact ⟨_, B₁, rfl, hU₁.tail hU', hB₁⟩
    | piBody _ _ hB' => exact ⟨U₁, _, rfl, hU₁, hB₁.tail hB'⟩

/-- Multi-step reduction from an identity type preserves the `idTy` head. -/
theorem extRed_idTy_inv {σ a b N : ExtTerm} (h : ExtRed (.idTy σ a b) N) :
    ∃ σ' a' b', N = .idTy σ' a' b' ∧ ExtRed σ σ' ∧ ExtRed a a' ∧ ExtRed b b' := by
  generalize hM : ExtTerm.idTy σ a b = M at h
  induction h generalizing σ a b with
  | refl => subst hM; exact ⟨σ, a, b, rfl, .refl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih hM with ⟨σ₁, a₁, b₁, rfl, hσ₁, ha₁, hb₁⟩
    cases hs with
    | idTyTy _ _ hσ' => exact ⟨_, a₁, b₁, rfl, hσ₁.tail hσ', ha₁, hb₁⟩
    | idTyLeft _ _ ha' => exact ⟨σ₁, _, b₁, rfl, hσ₁, ha₁.tail ha', hb₁⟩
    | idTyRight _ _ hb' => exact ⟨σ₁, a₁, _, rfl, hσ₁, ha₁, hb₁.tail hb'⟩

/-- Multi-step reduction from a $\Sigma$-type preserves the `sigma` head. -/
theorem extRed_sigma_inv {σ τ N : ExtTerm} (h : ExtRed (.sigma σ τ) N) :
    ∃ σ' τ', N = .sigma σ' τ' ∧ ExtRed σ σ' ∧ ExtRed τ τ' := by
  generalize hM : ExtTerm.sigma σ τ = M at h
  induction h generalizing σ τ with
  | refl => subst hM; exact ⟨σ, τ, rfl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih hM with ⟨σ₁, τ₁, rfl, hσ₁, hτ₁⟩
    cases hs with
    | sigmaDom _ hσ' => exact ⟨_, τ₁, rfl, hσ₁.tail hσ', hτ₁⟩
    | sigmaBody _ hτ' => exact ⟨σ₁, _, rfl, hσ₁, hτ₁.tail hτ'⟩

/-- Injectivity of $\Pi$-types under conversion `ExtConv`. -/
theorem extConv_pi_inj {s₁ s₂ : VarSort} {U₁ B₁ U₂ B₂ : ExtTerm}
    (h : ExtConv (.pi s₁ U₁ B₁) (.pi s₂ U₂ B₂)) :
    s₁ = s₂ ∧ ExtConv U₁ U₂ ∧ ExtConv B₁ B₂ := by
  rcases isChurchRosser_extStep _ _ h with ⟨D, h₁, h₂⟩
  rcases extRed_pi_inv h₁ with ⟨_, _, rfl, hU₁, hB₁⟩
  rcases extRed_pi_inv h₂ with ⟨_, _, heq, hU₂, hB₂⟩
  injection heq with hs hU hB; subst hs hU hB
  exact ⟨rfl, hU₁.toExtConv.trans hU₂.toExtConv.symm, hB₁.toExtConv.trans hB₂.toExtConv.symm⟩

/-- Injectivity of identity types $a =^\sigma b$ under conversion `ExtConv`. -/
theorem extConv_idTy_inj {σ₁ a₁ b₁ σ₂ a₂ b₂ : ExtTerm}
    (h : ExtConv (.idTy σ₁ a₁ b₁) (.idTy σ₂ a₂ b₂)) :
    ExtConv σ₁ σ₂ ∧ ExtConv a₁ a₂ ∧ ExtConv b₁ b₂ := by
  rcases isChurchRosser_extStep _ _ h with ⟨D, h₁, h₂⟩
  rcases extRed_idTy_inv h₁ with ⟨_, _, _, rfl, hσ₁, ha₁, hb₁⟩
  rcases extRed_idTy_inv h₂ with ⟨_, _, _, heq, hσ₂, ha₂, hb₂⟩
  injection heq with hσ ha hb; subst hσ ha hb
  exact ⟨hσ₁.toExtConv.trans hσ₂.toExtConv.symm,
    ha₁.toExtConv.trans ha₂.toExtConv.symm, hb₁.toExtConv.trans hb₂.toExtConv.symm⟩

/-- Injectivity of $\Sigma$-types under conversion `ExtConv`. -/
theorem extConv_sigma_inj {σ₁ τ₁ σ₂ τ₂ : ExtTerm}
    (h : ExtConv (.sigma σ₁ τ₁) (.sigma σ₂ τ₂)) :
    ExtConv σ₁ σ₂ ∧ ExtConv τ₁ τ₂ := by
  rcases isChurchRosser_extStep _ _ h with ⟨D, h₁, h₂⟩
  rcases extRed_sigma_inv h₁ with ⟨_, _, rfl, hσ₁, hτ₁⟩
  rcases extRed_sigma_inv h₂ with ⟨_, _, heq, hσ₂, hτ₂⟩
  injection heq with hσ hτ; subst hσ hτ
  exact ⟨hσ₁.toExtConv.trans hσ₂.toExtConv.symm, hτ₁.toExtConv.trans hτ₂.toExtConv.symm⟩

/-- $\star$ and $\Box$ are not convertible under `ExtConv`. -/
theorem not_extConv_star_box : ¬ ExtConv .star .box := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rw [extRed_star_inv h1] at h2; exact absurd (extRed_box_inv h2) (by decide)

/-- $\star$ and $\Pi$-types are not convertible under `ExtConv`. -/
theorem not_extConv_star_pi {s : VarSort} {U B : ExtTerm} : ¬ ExtConv .star (.pi s U B) := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rcases extRed_pi_inv h2 with ⟨_, _, rfl, _, _⟩; cases extRed_star_inv h1

/-- $\Box$ and $\Pi$-types are not convertible under `ExtConv`. -/
theorem not_extConv_box_pi {s : VarSort} {U B : ExtTerm} : ¬ ExtConv .box (.pi s U B) := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rcases extRed_pi_inv h2 with ⟨_, _, rfl, _, _⟩; cases extRed_box_inv h1

/-- $\star$ and identity types are not convertible under `ExtConv`. -/
theorem not_extConv_star_idTy {σ a b : ExtTerm} : ¬ ExtConv .star (.idTy σ a b) := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rcases extRed_idTy_inv h2 with ⟨_, _, _, rfl, _, _, _⟩; cases extRed_star_inv h1

/-- $\Box$ and identity types are not convertible under `ExtConv`. -/
theorem not_extConv_box_idTy {σ a b : ExtTerm} : ¬ ExtConv .box (.idTy σ a b) := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rcases extRed_idTy_inv h2 with ⟨_, _, _, rfl, _, _, _⟩; cases extRed_box_inv h1

/-- $\star$ and $\Sigma$-types are not convertible under `ExtConv`. -/
theorem not_extConv_star_sigma {σ τ : ExtTerm} : ¬ ExtConv .star (.sigma σ τ) := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rcases extRed_sigma_inv h2 with ⟨_, _, rfl, _, _⟩; cases extRed_star_inv h1

/-- $\Box$ and $\Sigma$-types are not convertible under `ExtConv`. -/
theorem not_extConv_box_sigma {σ τ : ExtTerm} : ¬ ExtConv .box (.sigma σ τ) := by
  intro h; rcases isChurchRosser_extStep _ _ h with ⟨D, h1, h2⟩
  rcases extRed_sigma_inv h2 with ⟨_, _, rfl, _, _⟩; cases extRed_box_inv h1

end Reduction

end LambdaP2Ext

end Papers.arxiv_2603_04014
