module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19279.MnistAddition
public import Mathlib.Control.Monad.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Batch Monad, Batch Transformer, Rectangular $[B, k]$ Representation, and Pointwise Evaluation

This module formalizes Section 5 (`\label{sec:training}`, "Training with Monads", Definition 5
and Proposition 6), the batched MNIST addition program of Section 4 (`\label{sec:mnist}`,
lines 386–399), and Appendix A Proposition 7 (`\label{prop:pointwise}`, "Pointwise evaluation",
lines 654–663) of Daniel Romero Schellhorn, Till Mossakowski, and Björn Gehrke, *NeSyCat Torch:
A Differentiable Tensor Implementation of Categorical Semantics for Neurosymbolic Learning*
(`arXiv:2606.19279v1`).

## Main declarations

- **The batch monad $\mathcal{B}$ (Table 1 `\label{tab:monads-nesycat}` and Section 5,
  Definition 5)**:
  - `Papers.arxiv_2606_19279.Batch`: `ReaderT B Id`, the $B$-fold power / reader monad on a
    batch index type $B$ reusing core `ReaderT` and `Id`, with `Monad` and `LawfulMonad`
    inherited from `ReaderT`, scoped `CategoryTheory.CommMonad` (`instCommMonadBatchT`),
    `Batch.bind_comm`, `Batch.kleisliTriple`, and categorical bridges to
    `CategoryTheory.Cokleisli` / `CategoryTheory.BiKleisliObj`.
- **The batch monad transformer $\mathcal{B}\mathcal{M}$ (Section 5, Proposition 6)**:
  - `Papers.arxiv_2606_19279.BatchT`: `ReaderT B M`, the reader monad transformer at $B$ applied
    to any strong/lawful monad $\mathcal{M}$ (with canonical right tensorial strength
    `BatchT.rightStrength` and commutativity `BatchT.isCommutative_rightStrength`), together with
    `BatchT.kleisliTriple` and `BatchT.biKleisliEquiv` (`BiKleisliObj.equivKleisliReaderT`).
  - `Papers.arxiv_2606_19279.BatchT.liftM`, `Papers.arxiv_2606_19279.BatchT.liftMHom`,
    `Papers.arxiv_2606_19279.BatchT.liftMMonadHom`,
    `Papers.arxiv_2606_19279.BatchT.liftB`, `Papers.arxiv_2606_19279.BatchT.liftBHom`,
    `Papers.arxiv_2606_19279.BatchT.liftBMonadHom`: the two canonical monad morphisms
    $\mathrm{lift}_{\mathcal{M}} = \mathrm{const}$ and
    $\mathrm{lift}_{\mathcal{B}} = \eta_{\mathcal{M}} \circ (-)$ bundled as both `TypeMonadHom`
    and categorical `CategoryTheory.MonadHom`.
- **Rectangular $[B, k]$ matrix representation and one-hot log-weight leaf (Section 5,
  lines 511–517)**:
  - `Papers.arxiv_2606_19279.batchFunTensEquivMatrix`,
    `Papers.arxiv_2606_19279.batchTensEquivMatrix`,
    `Papers.arxiv_2606_19279.batchTensEquivMatrix_liftB`,
    `Papers.arxiv_2606_19279.oneHotLogWeight`,
    `Papers.arxiv_2606_19279.exp_oneHotLogWeight`,
    `Papers.arxiv_2606_19279.tendsto_oneHotLogWeight_of_ne`,
    `Papers.arxiv_2606_19279.tendsto_exp_oneHotLogWeight`: canonical $\mathbb{R}$-linear
    isomorphism to `Matrix (Fin B) (Fin k) ℝ` via `Matrix.ofLinearEquiv`, one-hot embedding of
    $\mathrm{lift}_{\mathcal{B}}$, $\epsilon$-floored log-weights, and the $\epsilon \to 0^+$
    limit.
- **Pointwise evaluation of $\mathbf{do}$-notation programs (Appendix A, Proposition 7
  `\label{prop:pointwise}`) and batched MNIST program (Section 4, lines 386–399)**:
  - `Papers.arxiv_2606_19279.BatchT.ev`, `Papers.arxiv_2606_19279.BatchT.evHom`,
    `Papers.arxiv_2606_19279.BatchT.evMonadHom`,
    `Papers.arxiv_2606_19279.DomainInterpretation.toBatchT`,
    `Papers.arxiv_2606_19279.sem_toBatchT_tarski`,
    `Papers.arxiv_2606_19279.ev_sem_toBatchT_monadic`,
    `Papers.arxiv_2606_19279.semBatched`,
    `Papers.arxiv_2606_19279.ev_semBatched`,
    `Papers.arxiv_2606_19279.batchedMnistProgram`,
    `Papers.arxiv_2606_19279.ev_batchedMnistProgram_nesy`,
    `Papers.arxiv_2606_19279.ev_batchedMnistProgram`.

## Source correspondence

- `nesy2026-paper.tex`:
  - Section 2, Table 1 (`\label{tab:monads-nesycat}`, lines 142–144) and item 3 (lines 160–165):
    `Batch`, `Batch.pure_apply`, `Batch.bind_apply`.
  - Section 4 (`\label{sec:mnist}`, code box lines 386–399):
    `batchedMnistProgram`, `ev_batchedMnistProgram_nesy`, `ev_batchedMnistProgram`.
  - Section 5 (`\label{sec:training}`, lines 468–517):
    - Definition 5 (Batch monad, lines 473–483): `Batch`, `Batch.pure_apply`, `Batch.bind_apply`,
      `Batch.bind_comm`.
    - Proposition 6 (Batch transformer, lines 486–502): `BatchT`, `BatchT.rightStrength`,
      `BatchT.liftM`, `BatchT.liftMHom`, `BatchT.liftMMonadHom`, `BatchT.liftB`, `BatchT.liftBHom`,
      `BatchT.liftBMonadHom`.
    - Lines 511–517 (Rectangularity and one-hot log-weight leaf): `batchFunTensEquivMatrix`,
      `batchTensEquivMatrix`, `batchTensEquivMatrix_liftB`, `oneHotLogWeight`,
      `exp_oneHotLogWeight`, `tendsto_exp_oneHotLogWeight`.
  - Appendix A (`\label{app:cat}`, Proposition 7 `\label{prop:pointwise}`, lines 654–663):
    `BatchT.ev`, `BatchT.evHom`, `BatchT.evMonadHom`, `DomainInterpretation.toBatchT`,
    `sem_toBatchT_tarski`, `ev_sem_toBatchT_monadic`, `semBatched`, `ev_semBatched`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open CategoryTheory

namespace Papers.arxiv_2606_19279

universe v u

/-! ### 1. The Batch Monad Transformer $\mathcal{B}\mathcal{M}$ and Batch Monad $\mathcal{B}$
(Section 2, Table 1 & Section 5, Definition 5, Proposition 6) -/

section BatchAndTransformer

/-- The composite batch monad transformer $\mathcal{B}_B\mathcal{M}\,X = (B \to \mathcal{M}\,X)$,
realized directly as Mathlib's reader monad transformer `ReaderT B M` (Section 5, Proposition 6,
lines 486–491). -/
abbrev BatchT (B : Type u) (M : Type u → Type v) (X : Type u) : Type (max u v) :=
  ReaderT B M X

/-- The batch monad carrier $\mathcal{B}_B\,X = (B \to X) \cong X^B$, realized as `ReaderT B Id`
(Section 2, Table 1 `\label{tab:monads-nesycat}` and Section 5, Definition 5, lines 473–483). -/
abbrev Batch (B : Type u) (X : Type u) : Type u :=
  ReaderT B Id X

/-- Scoped commutativity of the reader/batch transformer `BatchT B M` for any commutative monad
`M` (Section 3.2, line 318 and Section 5, Proposition 6): independent diagonal binds commute
pointwise at each batch index $b \in B$. -/
scoped instance instCommMonadBatchT {B : Type u} {M : Type u → Type v} [Monad M]
    [CommMonad M] : CommMonad (BatchT B M) where
  bind_comm m₁ m₂ k := by
    refine ReaderT.ext fun b ↦ ?_
    simp only [ReaderT.run_bind]
    exact CommMonad.bind_comm (m₁.run b) (m₂.run b) (fun x y ↦ (k x y).run b)

namespace Batch

variable {B X Y Z : Type u}

/-- Unit evaluation $\eta_{\mathcal{B}}(x)(b) = x$ (Section 5, Definition 5, line 479). -/
lemma pure_apply (x : X) (b : B) : (Pure.pure x : Batch B X).run b = x := rfl

/-- Diagonal bind evaluation $(m \mathbin{\bind} f)(b) = f(m(b))(b)$ (Section 5, Definition 5,
lines 480–482). -/
lemma bind_apply (m : Batch B X) (f : X → Batch B Y) (b : B) :
    (m >>= f).run b = (f (m.run b)).run b := rfl

/-- Functorial map evaluation $\mathcal{B}(g)(m)(b) = g(m(b))$. -/
lemma map_apply (g : X → Y) (m : Batch B X) (b : B) : (g <$> m).run b = g (m.run b) := rfl

/-- Commutativity of the batch monad $\mathcal{B}$ (Section 3.2, line 318): independent diagonal
binds commute pointwise at every batch index $b \in B$. -/
theorem bind_comm (m₁ : Batch B X) (m₂ : Batch B Y) (k : X → Y → Batch B Z) :
    (m₁ >>= fun x ↦ m₂ >>= fun y ↦ k x y) = (m₂ >>= fun y ↦ m₁ >>= fun x ↦ k x y) := rfl

/-- The batch monad $\mathcal{B}_B$ satisfies `CategoryTheory.CommMonad`. -/
theorem commMonad (B : Type u) : CommMonad (Batch B) := inferInstance

/-- Categorical `KleisliTriple (Type u)` of the batch monad $\mathcal{B}_B$. -/
def kleisliTriple (B : Type u) : KleisliTriple (Type u) :=
  KleisliTriple.ofTypeMonad (Batch B)

/-- The co-Kleisli fiber `Cokleisli (typesProdComonad B)` of the cartesian context comonad
$X \mapsto B \times X$ is isomorphic to the bi-Kleisli fiber of `Id`, hence equivalent to
`Kleisli (ofTypeMonad (Batch B))` (Appendix A and Section 5, Definition 5). -/
def coKleisliEquivKleisli (B : Type u) :
    Cokleisli (typesProdComonad B) ≌ Kleisli (ofTypeMonad (Batch B)) :=
  (Cat.equivOfIso (coKleisliIsoBiKleisliId.{u}.app (Opposite.op B))).trans
    (BiKleisliObj.equivKleisliReaderT Id.{u} B)

end Batch

namespace BatchT

variable {B : Type u} {M : Type u → Type v} {X Y Z : Type u}

/-- Unit evaluation $(\eta_{\mathcal{B}\mathcal{M}}(x))(b) = \eta_{\mathcal{M}}(x)$ of the
batch monad transformer (Section 5, Proposition 6). -/
lemma pure_apply [Monad M] (x : X) (b : B) :
    (Pure.pure x : BatchT B M X).run b = Pure.pure x := rfl

/-- Diagonal monadic bind evaluation $(m \mathbin{\bind} f)(b) =
m(b) \mathbin{\bind}_{\mathcal{M}} (\lambda x.\, f(x)(b))$ of the batch transformer. -/
lemma bind_apply [Monad M] (m : BatchT B M X) (f : X → BatchT B M Y) (b : B) :
    (m >>= f).run b = (m.run b >>= fun x ↦ (f x).run b) := rfl

/-- Functorial map evaluation $(g \mathbin{<\$>} m)(b) = g \mathbin{<\$>} m(b)$. -/
lemma map_apply [Monad M] (g : X → Y) (m : BatchT B M X) (b : B) :
    (g <$> m).run b = (g <$> m.run b) := rfl

/-- Proposition 6 (first claim, Section 5, lines 487–491): for every lawful (and hence strong)
monad $\mathcal{M}$, the composite `BatchT B M` is again a lawful monad. -/
theorem lawfulMonad (B : Type u) (M : Type u → Type v) [Monad M] [LawfulMonad M] :
    LawfulMonad (BatchT B M) := inferInstance

/-- Whenever `M` is a commutative monad, `BatchT B M` is also a commutative monad. -/
theorem commMonad (B : Type u) (M : Type u → Type v) [Monad M] [CommMonad M] :
    CommMonad (BatchT B M) := inferInstance

/-- Canonical right tensorial strength `(ofTypeMonad (BatchT B M)).RightStrength` on `BatchT B M`
for any lawful/strong monad `M : Type u → Type u` (Section 5, Proposition 6, lines 487–491). -/
def rightStrength (B : Type u) (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    (ofTypeMonad (BatchT B M)).RightStrength :=
  typeRightStrength (BatchT B M)

/-- For any commutative monad `M : Type u → Type u`, the canonical right strength on `BatchT B M`
is commutative in Kock's double-strength sense. -/
theorem isCommutative_rightStrength (B : Type u) (M : Type u → Type u) [Monad M] [CommMonad M] :
    (rightStrength B M).IsCommutative :=
  (isCommutative_typeRightStrength_iff_commMonad (BatchT B M)).mpr (commMonad B M)

/-- The categorical `KleisliTriple (Type u)` of the composite batch monad $\mathcal{B}_B\mathcal{M}$
for any lawful monad $\mathcal{M} : \mathrm{Type}\,u \to \mathrm{Type}\,u$. -/
def kleisliTriple (B : Type u) (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    KleisliTriple (Type u) :=
  KleisliTriple.ofTypeMonad (BatchT B M)

/-- Canonical equivalence between the bi-Kleisli fiber category `BiKleisliObj M B` (context-
dependent Kleisli arrows `B × A → M C`) and `Kleisli (ofTypeMonad (BatchT B M))`. -/
def biKleisliEquiv (B : Type u) (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    BiKleisliObj M B ≌ Kleisli (ofTypeMonad (BatchT B M)) :=
  BiKleisliObj.equivKleisliReaderT M B

/-- The first canonical lift $\mathrm{lift}_{\mathcal{M}} : \mathcal{M}\,X \to
\mathcal{B}_B\mathcal{M}\,X$, $\mathrm{lift}_{\mathcal{M}}(m) = \mathrm{const}\,m$, embedding a
batch-constant effect into $\mathcal{B}_B\mathcal{M}$ (Section 5, Proposition 6,
lines 493–500). -/
@[expose] def liftM (m : M X) : BatchT B M X :=
  ReaderT.mk fun _ ↦ m

@[simp, grind =]
lemma liftM_apply (m : M X) (b : B) : (liftM m : BatchT B M X).run b = m := rfl

@[simp]
lemma liftM_pure [Monad M] (x : X) :
    (liftM (Pure.pure x : M X) : BatchT B M X) = Pure.pure x := rfl

@[simp]
lemma liftM_bind [Monad M] (m : M X) (f : X → M Y) :
    (liftM (m >>= f) : BatchT B M Y) = (liftM m >>= fun x ↦ liftM (f x)) := rfl

/-- Proposition 6 (second claim, Section 5, lines 491–500):
$\mathrm{lift}_{\mathcal{M}} = \mathrm{const} : \mathcal{M} \to \mathcal{B}_B\mathcal{M}$
bundled as a `TypeMonadHom`. -/
@[expose] def liftMHom (B : Type u) (M : Type u → Type v) [Monad M] :
    TypeMonadHom M (BatchT B M) where
  app m := liftM m
  map_pure _ := rfl
  map_bind _ _ := rfl

@[simp, grind =]
lemma liftMHom_app (B : Type u) (M : Type u → Type v) [Monad M] {X : Type u} (m : M X) :
    (liftMHom B M).app m = liftM m := rfl

/-- Proposition 6 (second claim as a categorical `CategoryTheory.MonadHom` on `Type u`). -/
noncomputable def liftMMonadHom (B : Type u) (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    ofTypeMonad M ⟶ ofTypeMonad (BatchT B M) :=
  TypeMonadHom.equivMonadHom M (BatchT B M) (liftMHom B M)

/-- The second canonical lift $\mathrm{lift}_{\mathcal{B}} : \mathcal{B}_B\,X \to
\mathcal{B}_B\mathcal{M}\,X$, $\mathrm{lift}_{\mathcal{B}}(m) = \eta_{\mathcal{M}} \circ m$,
embedding a batched but certain value into $\mathcal{B}_B\mathcal{M}$ (Section 5, Proposition 6,
lines 496–501). -/
@[expose] def liftB [Monad M] (m : Batch B X) : BatchT B M X :=
  ReaderT.mk fun b ↦ Pure.pure (Id.run (m.run b))

@[simp, grind =]
lemma liftB_apply [Monad M] (m : Batch B X) (b : B) :
    (liftB m : BatchT B M X).run b = Pure.pure (Id.run (m.run b)) := rfl

@[simp]
lemma liftB_pure [Monad M] (x : X) :
    (liftB (Pure.pure x : Batch B X) : BatchT B M X) = Pure.pure x := rfl

lemma liftB_bind [Monad M] [LawfulMonad M] (m : Batch B X) (f : X → Batch B Y) :
    (liftB (m >>= f) : BatchT B M Y) = (liftB m >>= fun x ↦ liftB (f x)) := by
  refine ReaderT.ext fun b ↦ ?_
  rw [liftB_apply, Batch.bind_apply, bind_apply, liftB_apply]
  simp only [liftB_apply, pure_bind]
  rfl

/-- Proposition 6 (third claim, Section 5, lines 491–501):
$\mathrm{lift}_{\mathcal{B}} = \eta_{\mathcal{M}} \circ (-) : \mathcal{B}_B \to
\mathcal{B}_B\mathcal{M}$ bundled as a `TypeMonadHom`. -/
@[expose] def liftBHom (B : Type u) (M : Type u → Type v) [Monad M] [LawfulMonad M] :
    TypeMonadHom (Batch B) (BatchT B M) where
  app m := liftB m
  map_pure _ := rfl
  map_bind := liftB_bind

@[simp, grind =]
lemma liftBHom_app (B : Type u) (M : Type u → Type v) [Monad M] [LawfulMonad M] {X : Type u}
    (m : Batch B X) : (liftBHom B M).app m = liftB m := rfl

/-- Proposition 6 (third claim as a categorical `CategoryTheory.MonadHom` on `Type u`). -/
noncomputable def liftBMonadHom (B : Type u) (M : Type u → Type u) [Monad M] [LawfulMonad M] :
    ofTypeMonad (Batch B) ⟶ ofTypeMonad (BatchT B M) :=
  TypeMonadHom.equivMonadHom (Batch B) (BatchT B M) (liftBHom B M)

/-- Pointwise evaluation $\mathrm{ev}_i : \mathcal{B}_B\mathcal{M}\,X \to \mathcal{M}\,X$,
$m \mapsto m(i)$, at batch index $i \in B$ (Appendix A, Proposition 7 `\label{prop:pointwise}`,
lines 655–656). -/
@[expose] def ev (i : B) (m : BatchT B M X) : M X :=
  m.run i

@[simp, grind =]
lemma ev_apply (i : B) (m : BatchT B M X) : ev i m = m.run i := rfl

@[simp]
lemma ev_pure [Monad M] (i : B) (x : X) :
    ev i (Pure.pure x : BatchT B M X) = Pure.pure x := rfl

@[simp]
lemma ev_bind [Monad M] (i : B) (m : BatchT B M X) (f : X → BatchT B M Y) :
    ev i (m >>= f) = (ev i m >>= fun x ↦ ev i (f x)) := rfl

@[simp]
lemma ev_map [Monad M] (i : B) (g : X → Y) (m : BatchT B M X) :
    ev i (g <$> m) = (g <$> ev i m) := rfl

@[simp]
lemma ev_liftM (i : B) (m : M X) : ev i (liftM m : BatchT B M X) = m := rfl

@[simp]
lemma ev_liftB [Monad M] (i : B) (m : Batch B X) :
    ev i (liftB m : BatchT B M X) = Pure.pure (Id.run (m.run i)) := rfl

/-- Appendix A, Proposition 7 (first claim, lines 655–656): for each
$i \in \underline{B}$, evaluation $\mathrm{ev}_i : \mathcal{B}_B\mathcal{M} \to \mathcal{M}$
bundled as a `TypeMonadHom`. -/
@[expose] def evHom (M : Type u → Type v) [Monad M] (i : B) : TypeMonadHom (BatchT B M) M where
  app m := ev i m
  map_pure _ := rfl
  map_bind _ _ := rfl

@[simp, grind =]
lemma evHom_app (M : Type u → Type v) [Monad M] (i : B) {X : Type u} (m : BatchT B M X) :
    (evHom M i).app m = ev i m := rfl

/-- Appendix A, Proposition 7 (first claim as a categorical `CategoryTheory.MonadHom` on
`Type u`). -/
noncomputable def evMonadHom (M : Type u → Type u) [Monad M] [LawfulMonad M] (i : B) :
    ofTypeMonad (BatchT B M) ⟶ ofTypeMonad M :=
  TypeMonadHom.equivMonadHom (BatchT B M) M (evHom M i)

end BatchT

end BatchAndTransformer

/-! ### 2. Rectangular $[B, k]$ Matrix Representation and One-Hot Log-Weight Embedding
(Section 5, lines 511–517) -/

section Rectangularity

/-- Canonical $\mathbb{R}$-linear isomorphism between rectangular batched weight families
$(\mathrm{Fin}\,B \to \mathcal{T}(\mathrm{Fin}\,k))$ and `[B, k]` real matrices
`Matrix (Fin B) (Fin k) ℝ` (Section 5, lines 511–514). -/
@[expose] noncomputable def batchFunTensEquivMatrix (B k : ℕ) :
    (Fin B → Tens (Fin k)) ≃ₗ[ℝ] Matrix (Fin B) (Fin k) ℝ :=
  (LinearEquiv.piCongrRight (fun _ : Fin B ↦ Tens.finEquivVec k)).trans
    (Matrix.ofLinearEquiv ℝ)

@[simp, grind =]
lemma batchFunTensEquivMatrix_apply (B k : ℕ) (m : Fin B → Tens (Fin k)) (b : Fin B) (j : Fin k) :
    batchFunTensEquivMatrix B k m b j = m b j := by
  simp [batchFunTensEquivMatrix]

@[simp, grind =]
lemma batchFunTensEquivMatrix_symm_apply (B k : ℕ) (W : Matrix (Fin B) (Fin k) ℝ)
    (b : Fin B) (j : Fin k) :
    (batchFunTensEquivMatrix B k).symm W b j = W b j := by
  simp [batchFunTensEquivMatrix]

/-- Under the rectangularity invariant (all $B$ component measures of a batch share one finite
support $\underline{k} = \mathrm{Fin}\,k$), the training carrier
$\mathcal{B}_{\underline{B}}\mathcal{T}(\underline{k}) = \mathrm{BatchT}\,(\mathrm{Fin}\,B)\,
\mathcal{T}\,(\mathrm{Fin}\,k)$ is canonically equivalent to `Matrix (Fin B) (Fin k) ℝ`
(Section 5, lines 511–514). -/
@[expose] noncomputable def batchTensEquivMatrix (B k : ℕ) :
    BatchT (Fin B) Tens (Fin k) ≃ Matrix (Fin B) (Fin k) ℝ where
  toFun m := batchFunTensEquivMatrix B k m.run
  invFun W := ReaderT.mk ((batchFunTensEquivMatrix B k).symm W)
  left_inv m := ReaderT.ext fun b ↦ congrFun ((batchFunTensEquivMatrix B k).left_inv m.run) b
  right_inv W := (batchFunTensEquivMatrix B k).right_inv W

@[simp, grind =]
lemma batchTensEquivMatrix_apply (B k : ℕ) (m : BatchT (Fin B) Tens (Fin k))
    (b : Fin B) (j : Fin k) :
    batchTensEquivMatrix B k m b j = (m.run b) j :=
  batchFunTensEquivMatrix_apply B k m.run b j

@[simp, grind =]
lemma batchTensEquivMatrix_symm_apply (B k : ℕ) (W : Matrix (Fin B) (Fin k) ℝ)
    (b : Fin B) (j : Fin k) :
    ((batchTensEquivMatrix B k).symm W).run b j = W b j :=
  batchFunTensEquivMatrix_symm_apply B k W b j

lemma batchTensEquivMatrix_eq_fun (B k : ℕ) (m : BatchT (Fin B) Tens (Fin k)) :
    batchTensEquivMatrix B k m = batchFunTensEquivMatrix B k m.run := rfl

/-- Under the rectangular `[B, k]` matrix representation,
$\mathrm{lift}_{\mathcal{B}} : \mathcal{B}_{\underline{B}}(\underline{k}) \to
\mathcal{B}_{\underline{B}}\mathcal{T}(\underline{k})$ is the `[B, k]` one-hot matrix embedding
(Section 5, lines 515–516). -/
theorem batchTensEquivMatrix_liftB {B k : ℕ} (m : Batch (Fin B) (Fin k))
    (b : Fin B) (j : Fin k) :
    batchTensEquivMatrix B k (BatchT.liftB (M := Tens) m) b j =
      if Id.run (m.run b) = j then 1 else 0 := by
  rw [batchTensEquivMatrix_apply, BatchT.liftB_apply]
  exact Tens.pure_apply (Id.run (m.run b)) j

/-- The `[B, k]` one-hot log-weight leaf matrix with numerical floor $\epsilon > 0$ standing in
for $\log 0 = -\infty$ (Section 5, lines 515–517): entry $(b, j)$ is $0 = \log 1$ when $m(b) = j$
and $\log \epsilon$ when $m(b) \ne j$. -/
@[expose] noncomputable def oneHotLogWeight {B k : ℕ} (ε : ℝ) (m : Batch (Fin B) (Fin k)) :
    Matrix (Fin B) (Fin k) ℝ :=
  Matrix.of fun b j ↦ if Id.run (m.run b) = j then 0 else Real.log ε

@[simp, grind =]
lemma oneHotLogWeight_apply {B k : ℕ} (ε : ℝ) (m : Batch (Fin B) (Fin k))
    (b : Fin B) (j : Fin k) :
    oneHotLogWeight ε m b j = if Id.run (m.run b) = j then 0 else Real.log ε := rfl

/-- Exponentiating the $\epsilon$-floored `[B, k]` one-hot log-weight leaf recovers $1$ at the
observed index $j = m(b)$ and the numerical floor $\epsilon$ at $j \ne m(b)$ (Section 5,
lines 515–517). -/
theorem exp_oneHotLogWeight {B k : ℕ} {ε : ℝ} (hε : 0 < ε) (m : Batch (Fin B) (Fin k))
    (b : Fin B) (j : Fin k) :
    Real.exp (oneHotLogWeight ε m b j) = if Id.run (m.run b) = j then 1 else ε := by
  rw [oneHotLogWeight_apply]
  split_ifs
  · exact Real.exp_zero
  · exact Real.exp_log hε

/-- Off the observed index ($m(b) \ne j$), the $\epsilon$-floored log-weight tends to $-\infty$
(`Filter.atBot`) as $\epsilon \to 0^+$. -/
theorem tendsto_oneHotLogWeight_of_ne {B k : ℕ} (m : Batch (Fin B) (Fin k))
    {b : Fin B} {j : Fin k} (hne : Id.run (m.run b) ≠ j) :
    Filter.Tendsto (fun ε : ℝ ↦ oneHotLogWeight ε m b j)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hfn : (fun ε : ℝ ↦ oneHotLogWeight ε m b j) = Real.log := by
    funext ε
    simp [oneHotLogWeight_apply, hne]
  rw [hfn]
  exact Real.tendsto_log_nhdsGT_zero

/-- As the numerical floor $\epsilon \to 0^+$, exponentiating `oneHotLogWeight ε m` converges
entrywise to the exact one-hot matrix `batchTensEquivMatrix B k (BatchT.liftB m)` representing
$\mathrm{lift}_{\mathcal{B}}(m)$ (Section 5, lines 515–517). -/
theorem tendsto_exp_oneHotLogWeight {B k : ℕ} (m : Batch (Fin B) (Fin k))
    (b : Fin B) (j : Fin k) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.exp (oneHotLogWeight ε m b j))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (batchTensEquivMatrix B k (BatchT.liftB (M := Tens) m) b j)) := by
  rw [batchTensEquivMatrix_liftB]
  by_cases h : Id.run (m.run b) = j
  · simp [h, oneHotLogWeight_apply]
  · simp only [h, ↓reduceIte]
    have heq : Filter.Tendsto (fun ε : ℝ ↦ Real.exp (oneHotLogWeight ε m b j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ↔
        Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Filter.tendsto_congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        simp [oneHotLogWeight_apply, h, Real.exp_log hε])
    exact heq.mpr nhdsWithin_le_nhds

end Rectangularity

/-! ### 3. Pointwise Evaluation of $\mathbf{do}$-Notation Programs (Appendix A, Proposition 7) -/

section PointwiseEvaluation

variable {sig : DomainSignature} {M : Type → Type v} [Monad M]

/-- Lift a domain interpretation $\mathcal{I}$ over $\mathcal{M}$ to the composite batch monad
$\mathcal{B}_B\mathcal{M} = \mathrm{BatchT}\,B\,M$ (Section 5, lines 468–471 and Appendix A,
Proposition 7 `\label{prop:pointwise}`, lines 654–663). -/
@[expose] def DomainInterpretation.toBatchT (B : Type) (I : DomainInterpretation sig M) :
    DomainInterpretation sig (BatchT B M) where
  dom := I.dom
  conn := I.conn
  funTarski := I.funTarski
  funKleisli f args := BatchT.liftM (I.funKleisli f args)
  funNesy f margs := ReaderT.mk fun b ↦ I.funNesy f (margs.map (fun _ m ↦ BatchT.ev b m))
  relTarski := I.relTarski
  relKleisli R args := BatchT.liftM (I.relKleisli R args)
  relNesy R margs := ReaderT.mk fun b ↦ I.relNesy R (margs.map (fun _ m ↦ BatchT.ev b m))
  quan Q S body := ReaderT.mk fun b ↦ I.quan Q S (fun a ↦ BatchT.ev b (body a))

/-- On any Tarskian ($\bigcirc$-free) term or formula $t$ and any batch index type $B$ (without
any nonemptiness/inhabited assumption), the batched semantics
$\llbracket t \rrbracket^{\mathcal{B}_B\mathcal{M}}$ coincides with $\llbracket t \rrbracket$
(by `sem_tarski_eq`). -/
@[simp]
theorem sem_toBatchT_tarski (I : DomainInterpretation sig M) (B : Type)
    {Γ : List (TarskiType sig.Dom)} {T : TarskiType sig.Dom}
    (t : Term sig Γ (.tarski T)) (ν : I.Valuation Γ) :
    sem (I.toBatchT B) t ν = sem I t ν := by
  have h := sem_tarski_eq (I.toBatchT B) I rfl (fun _ _ ↦ rfl)
    (fun _ _ _ hxy ↦ by cases eq_of_heq hxy; exact HEq.rfl)
    (fun _ _ _ hxy ↦ by cases eq_of_heq hxy; rfl)
    t ν ν HEq.rfl
  exact ULift.ext (eq_of_heq h)

/-- On any monadic term or formula $t$ in the grammar of Definition 4, evaluating the batched
semantics $\llbracket t \rrbracket^{\mathcal{B}_B\mathcal{M}}(\nu)$ at batch index $i \in B$
via $\mathrm{ev}_i$ equals $\llbracket t \rrbracket^{\mathcal{M}}(\nu)$, proved directly via the
monad-morphism transfer theorem `sem_map_monadHom` (Appendix A, Proposition 7
`\label{prop:pointwise}`). -/
theorem ev_sem_toBatchT_monadic (I : DomainInterpretation sig M) {B : Type} (i : B)
    {Γ : List (TarskiType sig.Dom)} {U : TarskiType sig.Dom}
    (t : Term sig Γ (.monadic U)) (ν : I.Valuation Γ) :
    BatchT.ev i (sem (I.toBatchT B) t ν) = sem I t ν := by
  have h := sem_map_monadHom (BatchT.evHom M i) (I.toBatchT B) I rfl (fun _ _ ↦ rfl)
    (fun _ _ _ hxy ↦ by cases eq_of_heq hxy; exact HEq.rfl)
    (fun f xs ys hxy ↦ by cases eq_of_heq hxy; exact HEq.rfl)
    (fun f ms ns hmn ↦ by
      cases eq_of_heq hmn
      exact HEq.rfl)
    (fun _ _ _ hxy ↦ by cases eq_of_heq hxy; rfl)
    (fun R xs ys hxy ↦ by cases eq_of_heq hxy; rfl)
    (fun R ms ns hmn ↦ by
      cases eq_of_heq hmn
      rfl)
    (fun Q S f₁ f₂ hf ↦ by
      change I.quan Q S (fun a ↦ BatchT.ev i (f₁ a)) = I.quan Q S f₂
      congr 1
      funext a
      exact hf a a HEq.rfl)
    t ν ν HEq.rfl
  exact eq_of_heq h

/-- Batched evaluation $\llbracket \varphi \rrbracket^{\mathcal{B}_B\mathcal{M}}(s)$ of a
monadic term/formula $\varphi$ on a batch of samples $s : \mathcal{B}_B(\mathcal{I}(\Gamma))$
entered through $\mathrm{lift}_{\mathcal{B}} = \eta_{\mathcal{M}} \circ (-)$ via the
$\mathbf{do}$-bind $\nu \leftarrow \mathrm{lift}_{\mathcal{B}}(s)$ (Section 5, lines 504–510 and
Appendix A, Proposition 7 `\label{prop:pointwise}`, lines 654–663). -/
@[expose] def semBatched (I : DomainInterpretation sig M) {B : Type}
    {Γ : List (TarskiType sig.Dom)} {U : TarskiType sig.Dom}
    (φ : Term sig Γ (.monadic U)) (s : Batch B (I.Valuation Γ)) :
    BatchT B M (I.interpTarskiType U) :=
  BatchT.liftB s >>= fun (ν : I.Valuation Γ) ↦ sem (I.toBatchT B) φ ν

/-- Appendix A, Proposition 7 (Pointwise evaluation, lines 654–663):
for every lawful monad $\mathcal{M}$, monadic term/formula $\varphi$, batch of samples
$s : \underline{B} \to \mathcal{I}(\Gamma)$, and batch index $i \in \underline{B}$,
$$\llbracket \varphi \rrbracket^{\mathcal{B}\mathcal{M}}(s)(i) =
\llbracket \varphi \rrbracket^{\mathcal{M}}(s_i).$$ -/
theorem ev_semBatched [LawfulMonad M] (I : DomainInterpretation sig M) {B : Type}
    {Γ : List (TarskiType sig.Dom)} {U : TarskiType sig.Dom}
    (φ : Term sig Γ (.monadic U)) (s : Batch B (I.Valuation Γ)) (i : B) :
    BatchT.ev i (semBatched I φ s) = sem I φ (Id.run (s.run i)) := by
  change BatchT.ev i
      (BatchT.liftB s >>= fun (ν : I.Valuation Γ) ↦ sem (I.toBatchT B) φ ν) = _
  rw [BatchT.ev_bind, BatchT.ev_liftB]
  have hp := pure_bind (Id.run (s.run i))
    (fun (ν : I.Valuation Γ) ↦ BatchT.ev i (sem (I.toBatchT B) φ ν))
  exact hp.trans (ev_sem_toBatchT_monadic I i φ (Id.run (s.run i)))

/-- The batched MNIST addition program with explicit two-sided classifier `digNesy` and
monadic observation bind `s = yield n` from the Python code box in Section 4 (lines 386–399):
```
d1 = yield self.digit(m, x)
d2 = yield self.digit(m, y)
s = yield n
return s == d1 + d2
```
for monadic batch inputs `x, y : BatchT B M Image` and `n : BatchT B M ℕ`. -/
@[expose] def batchedMnistProgram {B Image : Type} (digNesy : M Image → M (Fin 10))
    (x y : BatchT B M Image) (n : BatchT B M ℕ) : BatchT B M Bool :=
  (ReaderT.mk fun b ↦ digNesy (BatchT.ev b x)) >>= fun d₁ ↦
    (ReaderT.mk fun b ↦ digNesy (BatchT.ev b y)) >>= fun d₂ ↦
      n >>= fun s ↦
        Pure.pure (decide (s = d₁.1 + d₂.1))

/-- Pointwise evaluation of `batchedMnistProgram` (Section 4, lines 389–399 and Appendix A,
Proposition 7) for a general two-sided neural classifier `digNesy : M Image → M (Fin 10)`:
on lifted batch inputs `BatchT.liftB x`, `BatchT.liftB y`, `BatchT.liftB n`, evaluation at index
$i \in B$ equals `sem (mnistInterpretation Image dig digNesy) mnistAdditionNesyFormula` at
$(x_i, y_i, n_i)$. -/
theorem ev_batchedMnistProgram_nesy [LawfulMonad M] {B Image : Type}
    (dig : Image → M (Fin 10)) (digNesy : M Image → M (Fin 10))
    (x y : Batch B Image) (n : Batch B ℕ) (i : B) :
    BatchT.ev i
        (batchedMnistProgram digNesy (BatchT.liftB x) (BatchT.liftB y) (BatchT.liftB n)) =
      sem (mnistInterpretation Image dig digNesy) mnistAdditionNesyFormula
        (.cons (Id.run (x.run i)) (.cons (Id.run (y.run i)) (.cons (Id.run (n.run i)) .nil))) := by
  have hsem := sem_mnistAdditionNesyFormula (M := M) dig digNesy
    (Id.run (x.run i)) (Id.run (y.run i)) (Id.run (n.run i))
  refine Eq.trans ?_ hsem.symm
  change (digNesy (Pure.pure (Id.run (x.run i))) >>= fun d₁ ↦
    digNesy (Pure.pure (Id.run (y.run i))) >>= fun d₂ ↦
      Pure.pure (Id.run (n.run i)) >>= fun s ↦ Pure.pure (decide (s = d₁.1 + d₂.1))) = _
  congr 1
  funext d₁
  congr 1
  funext d₂
  exact pure_bind (Id.run (n.run i)) (fun s ↦ Pure.pure (decide (s = d₁.1 + d₂.1)))

/-- Pointwise evaluation of `batchedMnistProgram` specialized to the Kleisli classifier
`digNesy mx := mx >>= dig`: evaluation at index $i \in B$ equals
`sem (mnistInterpretation Image dig) mnistAdditionFormula` at $(x_i, y_i, n_i)$
(Section 4, lines 389–399 and Appendix A, Proposition 7). -/
theorem ev_batchedMnistProgram [LawfulMonad M] {B Image : Type}
    (dig : Image → M (Fin 10))
    (x y : Batch B Image) (n : Batch B ℕ) (i : B) :
    BatchT.ev i (batchedMnistProgram (fun mx ↦ mx >>= dig)
        (BatchT.liftB x) (BatchT.liftB y) (BatchT.liftB n)) =
      sem (mnistInterpretation Image dig) mnistAdditionFormula
        (.cons (Id.run (x.run i)) (.cons (Id.run (y.run i)) (.cons (Id.run (n.run i)) .nil))) := by
  have heq := sem_mnistAdditionNesyFormula_eq (M := M) dig
    (Id.run (x.run i)) (Id.run (y.run i)) (Id.run (n.run i))
  exact (ev_batchedMnistProgram_nesy dig (fun mx ↦ mx >>= dig) x y n i).trans heq

end PointwiseEvaluation

end Papers.arxiv_2606_19279
