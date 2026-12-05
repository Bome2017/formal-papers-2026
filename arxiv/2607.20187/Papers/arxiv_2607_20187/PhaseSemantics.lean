module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Suzuki, Charles Grellois, Katsuhiko Sano, "Phase Semantic Cut-elimination for Intuitionistic
Linear Logic with Fixed Points", arXiv:2607.20187 (v1), https://arxiv.org/abs/2607.20187,
EPTCS 449, 2026, pp. 221-238, DOI: 10.4204/EPTCS.449.14. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Logic.LinearLogic.PhaseSpace
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Papers.arxiv_2607_20187.Sequent

/-!
# Phase Semantics and Soundness for `μIMALL`

This module formalizes Section 4 of Suzuki, Grellois, and Sano (2026):
- Intuitionistic `μ`-phase spaces (`MuPhaseSpace`) consisting of an intuitionistic phase space
  `(M, D_M)` together with a restricted collection `𝒟 ⊆ D_M` of candidate closed sets, and
  `𝒟`-valuations `val : V ⊕ A → Set M` landing in `𝒟` (`MuPhaseModel`).
- Formula interpretation `MuPhaseSpace.interp` (`⟦F⟧^V`) defined over any valuation `V`, with
  least fixpoint `⟦μ x. B⟧^V = ⋂ {X ∈ 𝒟 | ⟦B⟧^{V[x ↦ X]} ⊆ X}` and greatest fixpoint
  `⟦ν x. B⟧^V = cl(⋃ {X ∈ 𝒟 | X ⊆ ⟦B⟧^{V[x ↦ X]}})`, proved well-defined with respect to
  α-equivalence (`interp_mu`, `interp_nu`), closed (`interp_mem_closedSets`), and compatible with
  parallel and single substitution (`interp_psubst`, `interp_subst`).
- Admissibility (`MuPhaseSpace.IsAdmissibleVal`, `MuPhaseModel.IsAdmissible`), including the
  automatic admissibility when `𝒟 = D_M` (`isAdmissible_of_candidates_eq_closedSets`).
- Monotonicity and antitonicity of interpretation with respect to variable polarity (Lemma 4.3,
  `\label{Monotonicity}`), which holds generally for every valuation `V` and every `X, Y ⊆ M` with
  `X ⊆ Y`.
- Soundness of `μIMALL` for all admissible intuitionistic `μ`-phase models (Lemma 4.4,
  `\label{SoundnessАorMuIMALL}`).

## Main declarations

- `Papers.arxiv_2607_20187.MuPhaseSpace`, `Papers.arxiv_2607_20187.MuPhaseModel`: intuitionistic
  `μ`-phase spaces and `μ`-phase models `(M, D_M, 𝒟, V)`.
- `Papers.arxiv_2607_20187.MuPhaseSpace.updateVal`,
  `Papers.arxiv_2607_20187.MuPhaseSpace.updateValTuple`: single and tuple valuation updates
  `V[x ↦ X]` and `V[x₁ ↦ X₁]⋯[xₙ ↦ Xₙ]`.
- `Papers.arxiv_2607_20187.MuPhaseSpace.interp`: phase-semantic interpretation `⟦F⟧^V` of `μIMALL`
  formulas, with `interp_mu`, `interp_nu`, `interp_mem_closedSets`, `interp_psubst`,
  `interp_subst`.
- `Papers.arxiv_2607_20187.MuPhaseSpace.IsAdmissibleVal`,
  `Papers.arxiv_2607_20187.MuPhaseModel.IsAdmissible`,
  `Papers.arxiv_2607_20187.MuPhaseModel.isAdmissible_of_candidates_eq_closedSets`: Definition 4.2.
- `Papers.arxiv_2607_20187.MuPhaseSpace.interp_mono_pos`,
  `Papers.arxiv_2607_20187.MuPhaseSpace.interp_anti_neg`,
  `Papers.arxiv_2607_20187.MuPhaseModel.monotonicity`: Lemma 4.3 (`\label{Monotonicity}`).
- `Papers.arxiv_2607_20187.MuIMALLProves.soundness`,
  `Papers.arxiv_2607_20187.MuIMALLProves.soundness_empty`: Lemma 4.4
  (`\label{SoundnessАorMuIMALL}`).

## Source correspondence

Corresponds to `example.tex` (`arXiv:2607.20187v1`), Section 4:

- Definition 4.1: `Papers.arxiv_2607_20187.MuPhaseSpace`, `Papers.arxiv_2607_20187.MuPhaseModel`,
  `Papers.arxiv_2607_20187.MuPhaseSpace.interp`,
  `Papers.arxiv_2607_20187.MuPhaseSpace.interp_mem_closedSets`.
- Definition 4.2: `Papers.arxiv_2607_20187.MuPhaseSpace.IsAdmissibleVal`,
  `Papers.arxiv_2607_20187.MuPhaseModel.IsAdmissible`,
  `Papers.arxiv_2607_20187.MuPhaseModel.isAdmissible_of_candidates_eq_closedSets`.
- Lemma 4.3 (`\label{Monotonicity}`): `Papers.arxiv_2607_20187.MuPhaseSpace.interp_mono_pos`,
  `Papers.arxiv_2607_20187.MuPhaseSpace.interp_anti_neg`,
  `Papers.arxiv_2607_20187.MuPhaseModel.monotonicity`.
- Lemma 4.4 (`\label{SoundnessАorMuIMALL}`): `Papers.arxiv_2607_20187.MuIMALLProves.soundness`,
  `Papers.arxiv_2607_20187.MuIMALLProves.soundness_empty`.
-/

@[expose] public section

open scoped Pointwise
open LinearLogic

namespace Papers.arxiv_2607_20187

/-! ### `μ`-phase spaces, valuations, and interpretation -/

/-- An intuitionistic `μ`-phase space `(M, D_M, 𝒟)` consists of an intuitionistic phase space
`space` on a commutative monoid `M` together with a collection `candidates ⊆ space.closedSets`
(`𝒟 ⊆ D_M`) of candidate closed sets. -/
structure MuPhaseSpace (M : Type*) [CommMonoid M] where
  /-- Underlying intuitionistic phase space `(M, D_M)`. -/
  space : IntuitionisticPhaseSpace M
  /-- Candidate collection `𝒟 ⊆ D_M`. -/
  candidates : Set (Set M)
  /-- Every candidate set is closed in `space`. -/
  candidates_subset : candidates ⊆ space.closedSets

/-- An intuitionistic `μ`-phase model `(M, D_M, 𝒟, V)` over variable type `V` and atom type `A`
consists of a `μ`-phase space `(M, D_M, 𝒟)` and a `𝒟`-valuation `val : V ⊕ A → Set M` landing in
`𝒟` (Definition 4.1; disjointness of `𝒱` and `𝒜` is modeled canonically by the disjoint union
`V ⊕ A`). -/
structure MuPhaseModel (V A M : Type*) [CommMonoid M] extends MuPhaseSpace M where
  /-- Valuation on variables `Sum.inl x` and atomic formulas `Sum.inr a`. -/
  val : V ⊕ A → Set M
  /-- Every variable and atom is interpreted in `𝒟`. -/
  val_mem : ∀ p : V ⊕ A, val p ∈ candidates

namespace MuPhaseSpace

section ValEnv

variable {V A M : Type*}

/-- Update a valuation `val : V ⊕ A → Set M` at free variable `x : V` to `X : Set M`
(`V[x ↦ X]`). -/
def updateVal [DecidableEq V] (val : V ⊕ A → Set M) (x : V) (X : Set M) : V ⊕ A → Set M
  | .inl y => if y = x then X else val (.inl y)
  | .inr a => val (.inr a)

@[simp, grind =]
theorem updateVal_inl_self [DecidableEq V] (val : V ⊕ A → Set M) (x : V) (X : Set M) :
    updateVal val x X (.inl x) = X := by
  simp [updateVal]

theorem updateVal_inl_ne [DecidableEq V] (val : V ⊕ A → Set M) {x y : V} (hyx : y ≠ x)
    (X : Set M) : updateVal val x X (.inl y) = val (.inl y) := by
  simp [updateVal, hyx]

@[simp, grind =]
theorem updateVal_inr [DecidableEq V] (val : V ⊕ A → Set M) (x : V) (X : Set M) (a : A) :
    updateVal val x X (.inr a) = val (.inr a) := rfl

/-- Iterated valuation update `V[x₁ ↦ X₁]⋯[xₙ ↦ Xₙ]` along an `n`-tuple. -/
def updateValTuple [DecidableEq V] :
    ∀ {n : ℕ}, (V ⊕ A → Set M) → (Fin n → V) → (Fin n → Set M) → (V ⊕ A → Set M)
  | 0, val, _, _ => val
  | _ + 1, val, xs, Xs =>
    updateVal (updateValTuple val (Fin.init xs) (Fin.init Xs)) (xs (Fin.last _)) (Xs (Fin.last _))

@[simp, grind =]
theorem updateValTuple_zero [DecidableEq V] (val : V ⊕ A → Set M) (xs : Fin 0 → V)
    (Xs : Fin 0 → Set M) : updateValTuple val xs Xs = val := rfl

@[simp, grind =]
theorem updateValTuple_succ [DecidableEq V] {n : ℕ} (val : V ⊕ A → Set M)
    (xs : Fin (n + 1) → V) (Xs : Fin (n + 1) → Set M) :
    updateValTuple val xs Xs =
      updateVal (updateValTuple val (Fin.init xs) (Fin.init Xs))
        (xs (Fin.last n)) (Xs (Fin.last n)) := rfl

/-- Extend a bound-variable environment `benv : ℕ → Set M` by pushing `X` at de Bruijn index `0`. -/
def consBEnv (X : Set M) (benv : ℕ → Set M) : ℕ → Set M
  | 0 => X
  | i + 1 => benv i

@[simp, grind =] theorem consBEnv_zero (X : Set M) (benv : ℕ → Set M) :
    consBEnv X benv 0 = X := rfl
@[simp, grind =] theorem consBEnv_succ (X : Set M) (benv : ℕ → Set M) (i : ℕ) :
    consBEnv X benv (i + 1) = benv i := rfl

/-- Push `X` at position `k` of a bound-variable environment `benv`. -/
private def insertBEnv (k : ℕ) (X : Set M) (benv : ℕ → Set M) (i : ℕ) : Set M :=
  if i < k then benv i else if i = k then X else benv (i - 1)

private theorem consBEnv_insertBEnv (Y : Set M) (k : ℕ) (X : Set M) (benv : ℕ → Set M) :
    consBEnv Y (insertBEnv k X benv) = insertBEnv (k + 1) X (consBEnv Y benv) := by
  funext i
  cases i with
  | zero => simp [consBEnv, insertBEnv]
  | succ j =>
    simp only [consBEnv, insertBEnv, Nat.succ_lt_succ_iff, Nat.succ_inj]
    split
    · rfl
    · split
      · rfl
      · rename_i hlt hne
        cases j with
        | zero => omega
        | succ m => rfl

end ValEnv

section Interp

variable {V A M : Type*} [CommMonoid M]

/-- Raw locally nameless evaluation `rawInterp P val benv B`, interpreting free variables/atoms
via `val : V ⊕ A → Set M` and bound de Bruijn indices via `benv : ℕ → Set M`. -/
def rawInterp (P : MuPhaseSpace M) (val : V ⊕ A → Set M) :
    (ℕ → Set M) → MuRawFormula V A → Set M
  | _, .fvar x => val (.inl x)
  | benv, .bvar i => benv i
  | _, .atom a => val (.inr a)
  | _, .one => P.space.closure {1}
  | _, .top => Set.univ
  | _, .zero => P.space.closure ∅
  | benv, .tensor B C => P.space.closure (rawInterp P val benv B * rawInterp P val benv C)
  | benv, .with_ B C => rawInterp P val benv B ∩ rawInterp P val benv C
  | benv, .oplus B C => P.space.closure (rawInterp P val benv B ∪ rawInterp P val benv C)
  | benv, .lolli B C => setLolli (rawInterp P val benv B) (rawInterp P val benv C)
  | benv, .mu B =>
    ⋂₀ {X ∈ P.candidates | rawInterp P val (consBEnv X benv) B ⊆ X}
  | benv, .nu B =>
    P.space.closure (⋃₀ {X ∈ P.candidates | X ⊆ rawInterp P val (consBEnv X benv) B})

/-- Phase-semantic interpretation `⟦F⟧^V` of a well-formed `μIMALL` formula `F` in `(P, val)`. -/
def interp (P : MuPhaseSpace M) (val : V ⊕ A → Set M) (F : MuIMALLFormula V A) : Set M :=
  P.rawInterp val (fun _ ↦ ∅) F.raw

@[simp, grind =] theorem interp_var (P : MuPhaseSpace M) (val : V ⊕ A → Set M) (x : V) :
    P.interp val (.var x) = val (.inl x) := rfl
@[simp, grind =] theorem interp_atom (P : MuPhaseSpace M) (val : V ⊕ A → Set M) (a : A) :
    P.interp val (.atom a) = val (.inr a) := rfl
@[simp, grind =] theorem interp_one (P : MuPhaseSpace M) (val : V ⊕ A → Set M) :
    P.interp val .one = P.space.closure {1} := rfl
@[simp, grind =] theorem interp_top (P : MuPhaseSpace M) (val : V ⊕ A → Set M) :
    P.interp val .top = Set.univ := rfl
@[simp, grind =] theorem interp_zero (P : MuPhaseSpace M) (val : V ⊕ A → Set M) :
    P.interp val .zero = P.space.closure ∅ := rfl
@[simp, grind =] theorem interp_tensor (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (F G : MuIMALLFormula V A) :
    P.interp val (F.tensor G) = P.space.closure (P.interp val F * P.interp val G) := rfl
@[simp, grind =] theorem interp_with (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (F G : MuIMALLFormula V A) :
    P.interp val (F.with_ G) = P.interp val F ∩ P.interp val G := rfl
@[simp, grind =] theorem interp_oplus (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (F G : MuIMALLFormula V A) :
    P.interp val (F.oplus G) = P.space.closure (P.interp val F ∪ P.interp val G) := rfl
@[simp, grind =] theorem interp_lolli (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (F G : MuIMALLFormula V A) :
    P.interp val (F.lolli G) = setLolli (P.interp val F) (P.interp val G) := rfl

/-! #### Metatheory of `rawInterp` and `interp` -/

private theorem rawInterp_congr_benv (P : MuPhaseSpace M) (val : V ⊕ A → Set M) :
    ∀ {B : MuRawFormula V A} {k : ℕ} {b₁ b₂ : ℕ → Set M},
      B.lcAt k → (∀ i < k, b₁ i = b₂ i) → P.rawInterp val b₁ B = P.rawInterp val b₂ B
  | .fvar _, _, _, _, _, _ => rfl
  | .bvar i, _, _, _, hi, hb => hb i hi
  | .atom _, _, _, _, _, _ => rfl
  | .one, _, _, _, _, _ => rfl
  | .top, _, _, _, _, _ => rfl
  | .zero, _, _, _, _, _ => rfl
  | .tensor _ _, _, _, _, ⟨h₁, h₂⟩, hb => by
    simp [rawInterp, rawInterp_congr_benv P val h₁ hb, rawInterp_congr_benv P val h₂ hb]
  | .with_ _ _, _, _, _, ⟨h₁, h₂⟩, hb => by
    simp [rawInterp, rawInterp_congr_benv P val h₁ hb, rawInterp_congr_benv P val h₂ hb]
  | .oplus _ _, _, _, _, ⟨h₁, h₂⟩, hb => by
    simp [rawInterp, rawInterp_congr_benv P val h₁ hb, rawInterp_congr_benv P val h₂ hb]
  | .lolli _ _, _, _, _, ⟨h₁, h₂⟩, hb => by
    simp [rawInterp, rawInterp_congr_benv P val h₁ hb, rawInterp_congr_benv P val h₂ hb]
  | .mu B, k, b₁, b₂, h, hb => by
    have heq : ∀ X : Set M,
        P.rawInterp val (consBEnv X b₁) B = P.rawInterp val (consBEnv X b₂) B := by
      intro X
      refine rawInterp_congr_benv P val h fun i hi ↦ ?_
      cases i with
      | zero => rfl
      | succ j => exact hb j (Nat.lt_of_succ_lt_succ hi)
    simp only [rawInterp, heq]
  | .nu B, k, b₁, b₂, h, hb => by
    have heq : ∀ X : Set M,
        P.rawInterp val (consBEnv X b₁) B = P.rawInterp val (consBEnv X b₂) B := by
      intro X
      refine rawInterp_congr_benv P val h fun i hi ↦ ?_
      cases i with
      | zero => rfl
      | succ j => exact hb j (Nat.lt_of_succ_lt_succ hi)
    simp only [rawInterp, heq]

private theorem rawInterp_closeVar [DecidableEq V] (P : MuPhaseSpace M) (x : V) (X : Set M) :
    ∀ {B : MuRawFormula V A} (val : V ⊕ A → Set M) (k : ℕ) (benv : ℕ → Set M),
      B.lcAt k →
      P.rawInterp val (insertBEnv k X benv) (B.closeVar k x) =
        P.rawInterp (updateVal val x X) benv B
  | .fvar y, val, k, benv, _ => by
    by_cases hyx : y = x
    · subst hyx; simp [rawInterp, insertBEnv]
    · simp [hyx, rawInterp, updateVal]
  | .bvar i, _, k, benv, hi => by
    have hik : i < k := hi
    simp [rawInterp, insertBEnv, hik]
  | .atom _, _, _, _, _ => rfl
  | .one, _, _, _, _ => rfl
  | .top, _, _, _, _ => rfl
  | .zero, _, _, _, _ => rfl
  | .tensor _ _, val, k, benv, ⟨h₁, h₂⟩ => by
    simp [rawInterp, rawInterp_closeVar P x X val k benv h₁,
      rawInterp_closeVar P x X val k benv h₂]
  | .with_ _ _, val, k, benv, ⟨h₁, h₂⟩ => by
    simp [rawInterp, rawInterp_closeVar P x X val k benv h₁,
      rawInterp_closeVar P x X val k benv h₂]
  | .oplus _ _, val, k, benv, ⟨h₁, h₂⟩ => by
    simp [rawInterp, rawInterp_closeVar P x X val k benv h₁,
      rawInterp_closeVar P x X val k benv h₂]
  | .lolli _ _, val, k, benv, ⟨h₁, h₂⟩ => by
    simp [rawInterp, rawInterp_closeVar P x X val k benv h₁,
      rawInterp_closeVar P x X val k benv h₂]
  | .mu B, val, k, benv, h => by
    have heq : ∀ Y : Set M,
        P.rawInterp val (consBEnv Y (insertBEnv k X benv)) (B.closeVar (k + 1) x) =
          P.rawInterp (updateVal val x X) (consBEnv Y benv) B := by
      intro Y
      rw [consBEnv_insertBEnv]
      exact rawInterp_closeVar P x X val (k + 1) (consBEnv Y benv) h
    simp only [MuRawFormula.closeVar_mu, rawInterp, heq]
  | .nu B, val, k, benv, h => by
    have heq : ∀ Y : Set M,
        P.rawInterp val (consBEnv Y (insertBEnv k X benv)) (B.closeVar (k + 1) x) =
          P.rawInterp (updateVal val x X) (consBEnv Y benv) B := by
      intro Y
      rw [consBEnv_insertBEnv]
      exact rawInterp_closeVar P x X val (k + 1) (consBEnv Y benv) h
    simp only [MuRawFormula.closeVar_nu, rawInterp, heq]

/-- Unfolding formula for `⟦μ x. F⟧^V` matching Section 4.1:
`⟦μ x. F⟧^V = ⋂₀ {X ∈ 𝒟 | ⟦F⟧^{V[x ↦ X]} ⊆ X}`. -/
@[simp]
theorem interp_mu [DecidableEq V] (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (x : V) (F : MuIMALLFormula V A) (hpos : F.IsPosVar x) :
    P.interp val (.mu x F hpos) =
      ⋂₀ {X ∈ P.candidates | P.interp (updateVal val x X) F ⊆ X} := by
  have heq : ∀ X : Set M,
      P.rawInterp val (consBEnv X (fun _ ↦ ∅)) (F.raw.closeVar 0 x) =
        P.interp (updateVal val x X) F := by
    intro X
    have hins : consBEnv X (fun _ ↦ ∅) = insertBEnv 0 X (fun _ ↦ ∅) := by
      funext i; cases i <;> rfl
    rw [hins]
    exact rawInterp_closeVar P x X val 0 (fun _ ↦ ∅) F.wf.1
  simp only [interp, MuIMALLFormula.raw_mu, rawInterp, heq]

/-- Unfolding formula for `⟦ν x. F⟧^V` matching Section 4.1:
`⟦ν x. F⟧^V = cl(⋃₀ {X ∈ 𝒟 | X ⊆ ⟦F⟧^{V[x ↦ X]}})`. -/
@[simp]
theorem interp_nu [DecidableEq V] (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (x : V) (F : MuIMALLFormula V A) (hpos : F.IsPosVar x) :
    P.interp val (.nu x F hpos) =
      P.space.closure (⋃₀ {X ∈ P.candidates | X ⊆ P.interp (updateVal val x X) F}) := by
  have heq : ∀ X : Set M,
      P.rawInterp val (consBEnv X (fun _ ↦ ∅)) (F.raw.closeVar 0 x) =
        P.interp (updateVal val x X) F := by
    intro X
    have hins : consBEnv X (fun _ ↦ ∅) = insertBEnv 0 X (fun _ ↦ ∅) := by
      funext i; cases i <;> rfl
    rw [hins]
    exact rawInterp_closeVar P x X val 0 (fun _ ↦ ∅) F.wf.1
  simp only [interp, MuIMALLFormula.raw_nu, rawInterp, heq]

private theorem rawInterp_psubst (P : MuPhaseSpace M) (σ : V → MuRawFormula V A)
    (hσ : ∀ x, (σ x).lcAt 0) :
    ∀ {B : MuRawFormula V A} (val : V ⊕ A → Set M) (benv : ℕ → Set M),
      P.rawInterp val benv (B.psubst σ) =
        P.rawInterp (fun p ↦ match p with
          | .inl x => P.rawInterp val (fun _ ↦ ∅) (σ x)
          | .inr a => val (.inr a)) benv B
  | .fvar x, val, _ =>
    rawInterp_congr_benv P val (hσ x) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  | .bvar _, _, _ => rfl
  | .atom _, _, _ => rfl
  | .one, _, _ => rfl
  | .top, _, _ => rfl
  | .zero, _, _ => rfl
  | .tensor _ _, val, benv => by
    simp [rawInterp, rawInterp_psubst P σ hσ val benv]
  | .with_ _ _, val, benv => by
    simp [rawInterp, rawInterp_psubst P σ hσ val benv]
  | .oplus _ _, val, benv => by
    simp [rawInterp, rawInterp_psubst P σ hσ val benv]
  | .lolli _ _, val, benv => by
    simp [rawInterp, rawInterp_psubst P σ hσ val benv]
  | .mu B, val, benv => by
    have heq : ∀ X : Set M,
        P.rawInterp val (consBEnv X benv) (B.psubst σ) =
          P.rawInterp (fun p ↦ match p with
            | .inl x => P.rawInterp val (fun _ ↦ ∅) (σ x)
            | .inr a => val (.inr a)) (consBEnv X benv) B :=
      fun X ↦ rawInterp_psubst P σ hσ val (consBEnv X benv)
    simp only [MuRawFormula.psubst_mu_raw, rawInterp, heq]
  | .nu B, val, benv => by
    have heq : ∀ X : Set M,
        P.rawInterp val (consBEnv X benv) (B.psubst σ) =
          P.rawInterp (fun p ↦ match p with
            | .inl x => P.rawInterp val (fun _ ↦ ∅) (σ x)
            | .inr a => val (.inr a)) (consBEnv X benv) B :=
      fun X ↦ rawInterp_psubst P σ hσ val (consBEnv X benv)
    simp only [MuRawFormula.psubst_nu_raw, rawInterp, heq]

/-- Substitution lemma for parallel substitution: interpreting `F[σ]` under `val` equals
interpreting `F` under the valuation mapping each variable `x` to `⟦σ x⟧^val`. -/
theorem interp_psubst (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (σ : V → MuIMALLFormula V A) (F : MuIMALLFormula V A) :
    P.interp val (F.psubst σ) =
      P.interp (fun p ↦ match p with | .inl x => P.interp val (σ x) | .inr a => val (.inr a)) F :=
  rawInterp_psubst P (fun x ↦ (σ x).raw) (fun x ↦ (σ x).wf.1) val (fun _ ↦ ∅)

/-- Substitution lemma for single substitution: `⟦F(G/x)⟧^V = ⟦F⟧^{V[x ↦ ⟦G⟧^V]}`. -/
theorem interp_subst [DecidableEq V] (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    (F : MuIMALLFormula V A) (x : V) (G : MuIMALLFormula V A) :
    P.interp val (F.subst x G) = P.interp (updateVal val x (P.interp val G)) F := by
  rw [MuIMALLFormula.subst_def, interp_psubst]
  congr 1
  funext p
  cases p with
  | inl y => by_cases hyx : y = x <;> simp [updateVal, hyx]
  | inr a => rfl

private theorem rawInterp_mem_closedSets (P : MuPhaseSpace M) {val : V ⊕ A → Set M}
    (hval : ∀ p, val p ∈ P.space.closedSets) :
    ∀ {B : MuRawFormula V A} {benv : ℕ → Set M},
      (∀ i, benv i ∈ P.space.closedSets) → P.rawInterp val benv B ∈ P.space.closedSets
  | .fvar x, _, _ => hval (.inl x)
  | .bvar i, _, hb => hb i
  | .atom a, _, _ => hval (.inr a)
  | .one, _, _ => P.space.closure_mem _
  | .top, _, _ => P.space.univ_mem
  | .zero, _, _ => P.space.closure_mem _
  | .tensor _ _, _, _ => P.space.closure_mem _
  | .with_ _ _, _, hb => P.space.inter_mem
      (rawInterp_mem_closedSets P hval hb) (rawInterp_mem_closedSets P hval hb)
  | .oplus _ _, _, _ => P.space.closure_mem _
  | .lolli _ _, _, hb => P.space.setLolli_mem _ (rawInterp_mem_closedSets P hval hb)
  | .mu _, _, _ => P.space.sInter_mem fun _ hX ↦ P.candidates_subset hX.1
  | .nu _, _, _ => P.space.closure_mem _

/-- For every valuation `val` whose values lie in `D_M`, `⟦F⟧^val ∈ D_M` for every formula
`F ∈ ℒ_μ` (Section 4.1). -/
theorem interp_mem_closedSets (P : MuPhaseSpace M) {val : V ⊕ A → Set M}
    (hval : ∀ p, val p ∈ P.space.closedSets) (F : MuIMALLFormula V A) :
    P.interp val F ∈ P.space.closedSets := by
  have hbenv : ∀ i : ℕ, P.space.closure ∅ ∈ P.space.closedSets :=
    fun _ ↦ P.space.closure_mem ∅
  have hcongr : P.interp val F = P.rawInterp val (fun _ ↦ P.space.closure ∅) F.raw :=
    rawInterp_congr_benv P val F.wf.1 (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  rw [hcongr]
  exact rawInterp_mem_closedSets P hval hbenv

/-! #### Monotonicity (Lemma 4.3) -/

private theorem rawInterp_polarity_mono [DecidableEq V] (P : MuPhaseSpace M) (x : V) :
    ∀ {B : MuRawFormula V A} (p : Bool) (val : V ⊕ A → Set M) (benv : ℕ → Set M)
      {X Y : Set M},
      X ⊆ Y → B.polarityVar x p →
      (if p then P.rawInterp (updateVal val x X) benv B ⊆ P.rawInterp (updateVal val x Y) benv B
       else P.rawInterp (updateVal val x Y) benv B ⊆ P.rawInterp (updateVal val x X) benv B)
  | .fvar y, true, val, _, _, _, hXY, _ => by
    by_cases hyx : y = x
    · subst hyx; simpa [rawInterp, updateVal] using hXY
    · simp [rawInterp, updateVal, hyx]
  | .fvar y, false, val, _, _, _, _, hpol => by
    have hyx : y ≠ x := by simpa using hpol
    simp [rawInterp, updateVal, hyx]
  | .bvar _, p, _, _, _, _, _, _ => by cases p <;> simp [rawInterp]
  | .atom _, p, _, _, _, _, _, _ => by cases p <;> simp [rawInterp]
  | .one, p, _, _, _, _, _, _ => by cases p <;> simp [rawInterp]
  | .top, p, _, _, _, _, _, _ => by cases p <;> simp [rawInterp]
  | .zero, p, _, _, _, _, _, _ => by cases p <;> simp [rawInterp]
  | .tensor _ _, p, val, benv, _, _, hXY, ⟨h₁, h₂⟩ => by
    have ih₁ := rawInterp_polarity_mono P x p val benv hXY h₁
    have ih₂ := rawInterp_polarity_mono P x p val benv hXY h₂
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, rawInterp] at ih₁ ih₂ ⊢ <;>
      exact P.space.closure_mono (Set.mul_subset_mul ih₁ ih₂)
  | .with_ _ _, p, val, benv, _, _, hXY, ⟨h₁, h₂⟩ => by
    have ih₁ := rawInterp_polarity_mono P x p val benv hXY h₁
    have ih₂ := rawInterp_polarity_mono P x p val benv hXY h₂
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, rawInterp] at ih₁ ih₂ ⊢ <;>
      exact Set.inter_subset_inter ih₁ ih₂
  | .oplus _ _, p, val, benv, _, _, hXY, ⟨h₁, h₂⟩ => by
    have ih₁ := rawInterp_polarity_mono P x p val benv hXY h₁
    have ih₂ := rawInterp_polarity_mono P x p val benv hXY h₂
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, rawInterp] at ih₁ ih₂ ⊢ <;>
      exact P.space.closure_mono (Set.union_subset_union ih₁ ih₂)
  | .lolli _ _, p, val, benv, _, _, hXY, ⟨h₁, h₂⟩ => by
    have ih₁ := rawInterp_polarity_mono P x (!p) val benv hXY h₁
    have ih₂ := rawInterp_polarity_mono P x p val benv hXY h₂
    cases p <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      rawInterp] at ih₁ ih₂ ⊢ <;>
      exact setLolli_mono ih₁ ih₂
  | .mu B, p, val, benv, X, Y, hXY, hpol => by
    cases p with
    | true =>
      simp only [↓reduceIte, rawInterp]
      refine Set.sInter_subset_sInter fun Z ⟨hZc, hZ⟩ ↦ ⟨hZc, ?_⟩
      have ih := rawInterp_polarity_mono (B := B) P x true val (consBEnv Z benv) hXY hpol
      simp only [↓reduceIte] at ih
      exact ih.trans hZ
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, rawInterp]
      refine Set.sInter_subset_sInter fun Z ⟨hZc, hZ⟩ ↦ ⟨hZc, ?_⟩
      have ih := rawInterp_polarity_mono (B := B) P x false val (consBEnv Z benv) hXY hpol
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      exact ih.trans hZ
  | .nu B, p, val, benv, X, Y, hXY, hpol => by
    cases p with
    | true =>
      simp only [↓reduceIte, rawInterp]
      refine P.space.closure_mono (Set.sUnion_subset_sUnion fun Z ⟨hZc, hZ⟩ ↦ ⟨hZc, ?_⟩)
      have ih := rawInterp_polarity_mono (B := B) P x true val (consBEnv Z benv) hXY hpol
      simp only [↓reduceIte] at ih
      exact hZ.trans ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, rawInterp]
      refine P.space.closure_mono (Set.sUnion_subset_sUnion fun Z ⟨hZc, hZ⟩ ↦ ⟨hZc, ?_⟩)
      have ih := rawInterp_polarity_mono (B := B) P x false val (consBEnv Z benv) hXY hpol
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      exact hZ.trans ih

/-- Positive monotonicity of `⟦F⟧^{V[x ↦ X]}`: if `x` is positive in `F` and `X ⊆ Y`, then
`⟦F⟧^{V[x ↦ X]} ⊆ ⟦F⟧^{V[x ↦ Y]}`. -/
theorem interp_mono_pos [DecidableEq V] (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    {x : V} {F : MuIMALLFormula V A} {X Y : Set M}
    (hpos : F.IsPosVar x) (hXY : X ⊆ Y) :
    P.interp (updateVal val x X) F ⊆ P.interp (updateVal val x Y) F := by
  simpa [interp] using rawInterp_polarity_mono P x true val (fun _ ↦ ∅) hXY hpos

/-- Negative antitonicity of `⟦F⟧^{V[x ↦ X]}`: if `x` is negative in `F` and `X ⊆ Y`, then
`⟦F⟧^{V[x ↦ Y]} ⊆ ⟦F⟧^{V[x ↦ X]}`. -/
theorem interp_anti_neg [DecidableEq V] (P : MuPhaseSpace M) (val : V ⊕ A → Set M)
    {x : V} {F : MuIMALLFormula V A} {X Y : Set M}
    (hneg : F.IsNegVar x) (hXY : X ⊆ Y) :
    P.interp (updateVal val x Y) F ⊆ P.interp (updateVal val x X) F := by
  simpa [interp] using rawInterp_polarity_mono P x false val (fun _ ↦ ∅) hXY hneg

/-- Definition 4.2: a valuation `val` is admissible in `P` if it is a `𝒟`-valuation and
`⟦F⟧^val ∈ 𝒟` for all formulas `F ∈ ℒ_μ`. -/
def IsAdmissibleVal (P : MuPhaseSpace M) (val : V ⊕ A → Set M) : Prop :=
  (∀ p, val p ∈ P.candidates) ∧ ∀ F : MuIMALLFormula V A, P.interp val F ∈ P.candidates

end Interp

end MuPhaseSpace

namespace MuPhaseModel

section ModelAPI

variable {V A M : Type*} [CommMonoid M]

/-- Interpretation `⟦F⟧^V` of a formula `F` in an intuitionistic `μ`-phase model `ℳ`. -/
def interp (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A) : Set M :=
  ℳ.toMuPhaseSpace.interp ℳ.val F

/-- Definitional unfolding of `MuPhaseModel.interp`. -/
theorem interp_def (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A) :
    ℳ.interp F = ℳ.toMuPhaseSpace.interp ℳ.val F := rfl

/-- Every formula's interpretation in `ℳ` belongs to `D_M`. -/
theorem interp_mem_closedSets (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A) :
    ℳ.interp F ∈ ℳ.space.closedSets :=
  ℳ.toMuPhaseSpace.interp_mem_closedSets (fun p ↦ ℳ.candidates_subset (ℳ.val_mem p)) F

/-- Definition 4.2: an intuitionistic `μ`-phase model `ℳ` is admissible if `⟦F⟧^V ∈ 𝒟` for all
formulas `F ∈ ℒ_μ`. -/
def IsAdmissible (ℳ : MuPhaseModel V A M) : Prop :=
  ∀ F : MuIMALLFormula V A, ℳ.interp F ∈ ℳ.candidates

/-- Definitional characterization of `MuPhaseModel.IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff (ℳ : MuPhaseModel V A M) :
    ℳ.IsAdmissible ↔ ∀ F : MuIMALLFormula V A, ℳ.interp F ∈ ℳ.candidates := Iff.rfl

/-- Section 4.1 remark: when `𝒟 = D_M`, every intuitionistic `μ`-phase model is admissible. -/
theorem isAdmissible_of_candidates_eq_closedSets (ℳ : MuPhaseModel V A M)
    (h : ℳ.candidates = ℳ.space.closedSets) : ℳ.IsAdmissible :=
  fun F ↦ h ▸ ℳ.interp_mem_closedSets F

/-- Lemma 4.3 (`Monotonicity`): in any intuitionistic `μ`-phase model `ℳ`, if `x` is positive in
`F` and `X ⊆ Y` (in particular for any `X, Y ∈ 𝒟`), then
`⟦F⟧^{V[x ↦ X]} ⊆ ⟦F⟧^{V[x ↦ Y]}`. -/
theorem monotonicity [DecidableEq V] (ℳ : MuPhaseModel V A M) {X Y : Set M}
    {x : V} {F : MuIMALLFormula V A} (hpos : F.IsPosVar x) (hXY : X ⊆ Y) :
    ℳ.toMuPhaseSpace.interp (MuPhaseSpace.updateVal ℳ.val x X) F ⊆
      ℳ.toMuPhaseSpace.interp (MuPhaseSpace.updateVal ℳ.val x Y) F :=
  ℳ.toMuPhaseSpace.interp_mono_pos ℳ.val hpos hXY

/-- Pointwise product of interpretations of a finite multiset `Γ` of `μIMALL` formulas in `ℳ`,
with empty product `{1}`. -/
def interpCtx (ℳ : MuPhaseModel V A M) (Γ : Multiset (MuIMALLFormula V A)) : Set M :=
  (Γ.map ℳ.interp).prod

@[simp, grind =]
theorem interpCtx_zero (ℳ : MuPhaseModel V A M) : ℳ.interpCtx 0 = ({1} : Set M) := by
  simp only [interpCtx, Multiset.map_zero, Multiset.prod_zero]
  rfl

@[simp, grind =]
theorem interpCtx_cons (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A)
    (Γ : Multiset (MuIMALLFormula V A)) :
    ℳ.interpCtx (F ::ₘ Γ) = ℳ.interp F * ℳ.interpCtx Γ := by
  simp [interpCtx]

@[simp, grind =]
theorem interpCtx_add (ℳ : MuPhaseModel V A M) (Γ Δ : Multiset (MuIMALLFormula V A)) :
    ℳ.interpCtx (Γ + Δ) = ℳ.interpCtx Γ * ℳ.interpCtx Δ := by
  simp [interpCtx]

@[simp, grind =]
theorem interpCtx_singleton (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A) :
    ℳ.interpCtx {F} = ℳ.interp F := by
  simp [interpCtx]

/-- A formula `F` is true in `ℳ` if `1 ∈ ℳ.interp F`. -/
def IsTrue (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A) : Prop :=
  (1 : M) ∈ ℳ.interp F

@[simp, grind =]
theorem isTrue_iff (ℳ : MuPhaseModel V A M) (F : MuIMALLFormula V A) :
    ℳ.IsTrue F ↔ (1 : M) ∈ ℳ.interp F := Iff.rfl

end ModelAPI

end MuPhaseModel

/-! ### Soundness for `μIMALL` (Lemma 4.4) -/

/-- Lemma 4.4 (`SoundnessАorMuIMALL`): if `Γ ⊢ C` is provable in `μIMALL` (`allowCut = true`) or
`μIMALL⁻` (`allowCut = false`), then `ℳ.interpCtx Γ ⊆ ℳ.interp C` in every admissible
intuitionistic `μ`-phase model `ℳ`. -/
theorem MuIMALLProves.soundness {V A M : Type*} [DecidableEq V] [CommMonoid M] {allowCut : Bool}
    {Γ : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A}
    (h : MuIMALLProves allowCut Γ C) (ℳ : MuPhaseModel V A M) (hadm : ℳ.IsAdmissible) :
    ℳ.interpCtx Γ ⊆ ℳ.interp C := by
  rcases h with ⟨d⟩
  induction d with
  | id F => simp
  | cut _ _ _ ih₁ ih₂ =>
    rw [MuPhaseModel.interpCtx_add]
    exact (Set.mul_subset_mul ih₁ Set.Subset.rfl).trans (by simpa using ih₂)
  | oneR =>
    simp only [MuPhaseModel.interpCtx_zero, MuPhaseModel.interp, MuPhaseSpace.interp_one]
    exact ℳ.space.subset_closure ({1} : Set M)
  | @oneL Γ₁ C₁ _ ih =>
    rw [MuPhaseModel.interpCtx_cons]
    change ℳ.space.closure {1} * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁
    have h₁ : ({1} : Set M) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by simpa using ih
    exact (ℳ.space.closure_mul_subset {1} (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | topR _ =>
    intro _ _
    trivial
  | zeroL Γ₁ C₁ =>
    rw [MuPhaseModel.interpCtx_cons]
    change ℳ.space.closure ∅ * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁
    have h₁ : (∅ : Set M) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by simp
    exact (ℳ.space.closure_mul_subset ∅ (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | tensorR _ _ ih₁ ih₂ =>
    rw [MuPhaseModel.interpCtx_add]
    exact (Set.mul_subset_mul ih₁ ih₂).trans (ℳ.space.subset_closure _)
  | @tensorL Γ₁ A₁ B₁ C₁ _ ih =>
    rw [MuPhaseModel.interpCtx_cons]
    change ℳ.space.closure (ℳ.interp A₁ * ℳ.interp B₁) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁
    have h₁ : (ℳ.interp A₁ * ℳ.interp B₁) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by
      simpa [mul_assoc] using ih
    exact (ℳ.space.closure_mul_subset (ℳ.interp A₁ * ℳ.interp B₁) (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | withR _ _ ih₁ ih₂ =>
    exact Set.subset_inter ih₁ ih₂
  | withL₁ _ ih =>
    rw [MuPhaseModel.interpCtx_cons]
    change (ℳ.interp _ ∩ ℳ.interp _) * ℳ.interpCtx _ ⊆ ℳ.interp _
    exact (Set.mul_subset_mul Set.inter_subset_left Set.Subset.rfl).trans (by simpa using ih)
  | withL₂ _ ih =>
    rw [MuPhaseModel.interpCtx_cons]
    change (ℳ.interp _ ∩ ℳ.interp _) * ℳ.interpCtx _ ⊆ ℳ.interp _
    exact (Set.mul_subset_mul Set.inter_subset_right Set.Subset.rfl).trans (by simpa using ih)
  | oplusR₁ _ ih =>
    exact ih.trans (Set.subset_union_left.trans (ℳ.space.subset_closure _))
  | oplusR₂ _ ih =>
    exact ih.trans (Set.subset_union_right.trans (ℳ.space.subset_closure _))
  | @oplusL Γ₁ A₁ B₁ C₁ _ _ ih₁ ih₂ =>
    rw [MuPhaseModel.interpCtx_cons]
    change ℳ.space.closure (ℳ.interp A₁ ∪ ℳ.interp B₁) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁
    have h₁ : (ℳ.interp A₁ ∪ ℳ.interp B₁) * ℳ.interpCtx Γ₁ ⊆ ℳ.interp C₁ := by
      intro z hz
      rcases Set.mem_mul.mp hz with ⟨x, hx | hx, y, hy, rfl⟩
      · exact (MuPhaseModel.interpCtx_cons ℳ A₁ Γ₁ ▸ ih₁) (Set.mul_mem_mul hx hy)
      · exact (MuPhaseModel.interpCtx_cons ℳ B₁ Γ₁ ▸ ih₂) (Set.mul_mem_mul hx hy)
    exact (ℳ.space.closure_mul_subset (ℳ.interp A₁ ∪ ℳ.interp B₁) (ℳ.interpCtx Γ₁)).trans
      (ℳ.space.closure_minimal h₁ (ℳ.interp_mem_closedSets C₁))
  | lolliR _ ih =>
    change ℳ.interpCtx _ ⊆ setLolli (ℳ.interp _) (ℳ.interp _)
    rw [← mul_subset_iff_subset_setLolli]
    simpa using ih
  | @lolliL Γ₁ Δ₁ A₁ B₁ C₁ _ _ ih₁ ih₂ =>
    rw [MuPhaseModel.interpCtx_cons, MuPhaseModel.interpCtx_add]
    intro z hz
    rcases Set.mem_mul.mp hz with ⟨f, hf, xy, hxy, rfl⟩
    rcases Set.mem_mul.mp hxy with ⟨x, hx, y, hy, rfl⟩
    have hfx : x * f ∈ ℳ.interp B₁ := hf x (ih₁ hx)
    have hmul : (x * f) * y ∈ ℳ.interp B₁ * ℳ.interpCtx Δ₁ := Set.mul_mem_mul hfx hy
    have hres : (x * f) * y ∈ ℳ.interp C₁ :=
      (MuPhaseModel.interpCtx_cons ℳ B₁ Δ₁ ▸ ih₂) hmul
    simpa [mul_assoc, mul_comm, mul_left_comm] using hres
  | @muR Γ₁ x B₁ hpos _ ih =>
    refine ih.trans ?_
    simp only [MuPhaseModel.interp, MuPhaseSpace.interp_subst, MuPhaseSpace.interp_mu]
    intro m hm
    refine Set.mem_sInter.mpr ?_
    rintro X ⟨hXc, hBX⟩
    have hsub : ⋂₀ {Y ∈ ℳ.candidates |
        ℳ.toMuPhaseSpace.interp (MuPhaseSpace.updateVal ℳ.val x Y) B₁ ⊆ Y} ⊆ X :=
      Set.sInter_subset_of_mem ⟨hXc, hBX⟩
    exact hBX (ℳ.toMuPhaseSpace.interp_mono_pos ℳ.val hpos hsub hm)
  | @muL Γ₁ x B₁ S C₁ hpos _ _ ih₁ ih₂ =>
    rw [MuPhaseModel.interpCtx_cons]
    have hsub : ℳ.interp (.mu x B₁ hpos) ⊆ ℳ.interp S := by
      simp only [MuPhaseModel.interp, MuPhaseSpace.interp_mu]
      refine Set.sInter_subset_of_mem ⟨hadm S, ?_⟩
      have ih₁' : ℳ.interp (B₁.subst x S) ⊆ ℳ.interp S := by
        simpa using ih₁
      simpa [MuPhaseModel.interp, MuPhaseSpace.interp_subst] using ih₁'
    exact (Set.mul_subset_mul hsub Set.Subset.rfl).trans (by simpa using ih₂)
  | @nuR Γ₁ x B₁ S hpos _ _ ih₁ ih₂ =>
    refine ih₁.trans ?_
    simp only [MuPhaseModel.interp, MuPhaseSpace.interp_nu]
    refine (Set.subset_sUnion_of_mem (S := {Y ∈ ℳ.candidates |
        Y ⊆ ℳ.toMuPhaseSpace.interp (MuPhaseSpace.updateVal ℳ.val x Y) B₁}) ?_).trans
      (ℳ.space.subset_closure _)
    refine ⟨hadm S, ?_⟩
    have ih₂' : ℳ.interp S ⊆ ℳ.interp (B₁.subst x S) := by
      simpa using ih₂
    simpa [MuPhaseModel.interp, MuPhaseSpace.interp_subst] using ih₂'
  | @nuL Γ₁ x B₁ C₁ hpos _ ih =>
    rw [MuPhaseModel.interpCtx_cons]
    have hsub : ℳ.interp (.nu x B₁ hpos) ⊆ ℳ.interp (B₁.subst x (.nu x B₁ hpos)) := by
      have hclosed : ℳ.interp (B₁.subst x (.nu x B₁ hpos)) ∈ ℳ.space.closedSets :=
        ℳ.interp_mem_closedSets _
      simp only [MuPhaseModel.interp, MuPhaseSpace.interp_subst,
        MuPhaseSpace.interp_nu] at hclosed ⊢
      refine ℳ.space.closure_minimal ?_ hclosed
      refine Set.sUnion_subset ?_
      rintro X ⟨hXc, hXB⟩
      have hXle : X ⊆ ℳ.space.closure
          (⋃₀ {Y ∈ ℳ.candidates |
            Y ⊆ ℳ.toMuPhaseSpace.interp (MuPhaseSpace.updateVal ℳ.val x Y) B₁}) :=
        (Set.subset_sUnion_of_mem (S := {Y ∈ ℳ.candidates |
          Y ⊆ ℳ.toMuPhaseSpace.interp (MuPhaseSpace.updateVal ℳ.val x Y) B₁}) ⟨hXc, hXB⟩).trans
          (ℳ.space.subset_closure _)
      exact hXB.trans (ℳ.toMuPhaseSpace.interp_mono_pos ℳ.val hpos hXle)
    exact (Set.mul_subset_mul hsub Set.Subset.rfl).trans (by simpa using ih)

/-- Corollary of Lemma 4.4: if `⊢ F` is provable in `μIMALL`, then `F` is true in every admissible
intuitionistic `μ`-phase model. -/
theorem MuIMALLProves.soundness_empty {V A M : Type*} [DecidableEq V] [CommMonoid M]
    {allowCut : Bool} {F : MuIMALLFormula V A}
    (h : MuIMALLProves allowCut 0 F) (ℳ : MuPhaseModel V A M) (hadm : ℳ.IsAdmissible) :
    ℳ.IsTrue F := by
  have hsub := h.soundness ℳ hadm
  exact hsub (by simp)

end Papers.arxiv_2607_20187
