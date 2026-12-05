module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bluebirds and mockingbirds
   cannot produce a fixed-point combinator", arXiv:2609.21765, https://arxiv.org/abs/2609.21765.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21765.Normalisation

import Mathlib.Tactic.Cases

/-!
# Traces and Trace Invariants

Formalizes Sections 2.1 and 2.2 of Takuma Imamura, *Bluebirds and mockingbirds cannot produce a
fixed-point combinator* (`arXiv:2609.21765`), parameterized over any basis $\mathcal{B}$ whose
only duplicating constant is `cDup` (covering both `(bmiBasis, .M)` and `(bwiBasis, .W)`):

- Lemma `lem:infinite-events`: every infinite $\to_{\mathrm{li}}$-sequence in $BMI$ (respectively
  $BWI$) contains infinitely many $M$-contractions (respectively $W$-contractions).
- The $x$-trace $\tau_x(u) \in (\mathbb{N}^2)^{\mathbb{N}}$ recording `(preX, |A|_x)` at each
  duplicating step.
- Tail equivalence $\sim_{\mathrm{tail}}$, the quotient $\mathcal{A}_{\mathcal{B}} :=
  \mathcal{N}_{\mathcal{B}} \sqcup (\mathbb{N}^2)^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$, and
  the trace invariant $\mathrm{Tr}_x$.
- Lemma `lem:prefix`: invariance of $\mathrm{Tr}_x$ under $\to_{\mathrm{li}}^\ast$.
- Shift operators $S_c$ on $(\mathbb{N}^2)^{\mathbb{N}}$ and $\mathcal{S}_c$ on the quotient.

## Main declarations

- `liStepInfo`, `liStepRule`: metadata `(rule, preX, dupX)` for the redex contracted by `liStep`.
- `ValidDupBasis`, `infinite_dup_events`, `bmi_infinite_m_events`, `bwi_infinite_w_events`:
  Lemma `lem:infinite-events`.
- `dupStepIdx`, `xTrace`: step indices of duplicating contractions and the $x$-trace $\tau_x$.
- `TailEquiv`, `tailSetoid`, `TraceQuot`, `Alg`: tail equivalence and semantic domain
  $\mathcal{A}_{\mathcal{B}}$.
- `traceInv`: trace invariant $\mathrm{Tr}_x : \mathcal{T}_{\mathcal{B}} \to
  \mathcal{A}_{\mathcal{B}}$.
- `traceInv_eq_of_reflTransGen_leftmostInnermost`: Lemma `lem:prefix`.
- `shiftSeq`, `shiftQuot`: shift operators $S_c$ and $\mathcal{S}_c$.

## Source correspondence

- `main.tex` (`\label{lem:infinite-events}` and Sections 2.1--2.2,
  lines 254--345): `infinite_dup_events`, `xTrace`, `TailEquiv`, `Alg`, `traceInv`,
  `traceInv_eq_of_reflTransGen_leftmostInnermost`, `shiftSeq`, `shiftQuot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe v

section StepInformation

/-- Combinator rule fired by a root contraction, if the term is a head redex. -/
def rootRule {ℬ : Set CombConst} {V : Type v} : CombTerm ↥ℬ V → Option CombConst
  | .app (.app (.app (.const ⟨.B, _⟩) _) _) _ => some .B
  | .app (.app (.app (.const ⟨.C, _⟩) _) _) _ => some .C
  | .app (.const ⟨.I, _⟩) _ => some .I
  | .app (.const ⟨.M, _⟩) _ => some .M
  | .app (.app (.const ⟨.W, _⟩) _) _ => some .W
  | _ => none

/-- Definitional expansion of `rootRule`. -/
lemma rootRule_def {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    rootRule t = match t with
      | .app (.app (.app (.const ⟨.B, _⟩) _) _) _ => some .B
      | .app (.app (.app (.const ⟨.C, _⟩) _) _) _ => some .C
      | .app (.const ⟨.I, _⟩) _ => some .I
      | .app (.const ⟨.M, _⟩) _ => some .M
      | .app (.app (.const ⟨.W, _⟩) _) _ => some .W
      | _ => none := by
  cases t with
  | const _ | var _ => rfl
  | app a b =>
    cases a with
    | const c => rcases c with ⟨c, _⟩; cases c <;> rfl
    | var _ => rfl
    | app c d =>
      cases c with
      | const c' => rcases c' with ⟨c', _⟩; cases c' <;> rfl
      | var _ => rfl
      | app e f =>
        cases e with
        | const c'' => rcases c'' with ⟨c'', _⟩; cases c'' <;> rfl
        | var _ | app _ _ => rfl

/-- Number of occurrences of `x` in the duplicated argument of a root redex (`A` for `MA` and
`v` for `Wuv`; `0` for non-duplicating root contractions). -/
noncomputable def rootDupVarCount {ℬ : Set CombConst} {V : Type v} (x : V) :
    CombTerm ↥ℬ V → ℕ
  | .app (.const ⟨.M, _⟩) a => a.varCount x
  | .app (.app (.const ⟨.W, _⟩) _) v => v.varCount x
  | _ => 0

/-- Definitional expansion of `rootDupVarCount`. -/
lemma rootDupVarCount_def {ℬ : Set CombConst} {V : Type v} (x : V) (t : CombTerm ↥ℬ V) :
    rootDupVarCount x t = match t with
      | .app (.const ⟨.M, _⟩) a => a.varCount x
      | .app (.app (.const ⟨.W, _⟩) _) v => v.varCount x
      | _ => 0 := by
  cases t with
  | const _ | var _ => rfl
  | app a b =>
    cases a with
    | const c => rcases c with ⟨c, _⟩; cases c <;> rfl
    | var _ => rfl
    | app c d =>
      cases c with
      | const c' => rcases c' with ⟨c', _⟩; cases c' <;> rfl
      | var _ | app _ _ => rfl

private lemma rootRule_isSome_iff_rootContract {ℬ : Set CombConst} {V : Type v}
    (t : CombTerm ↥ℬ V) :
    (rootRule t).isSome ↔ (rootContract t).isSome := by
  rw [rootRule_def, rootContract_def]
  cases t with
  | const _ | var _ => simp
  | app a b =>
    cases a with
    | const c => rcases c with ⟨c, _⟩; cases c <;> simp
    | var _ => simp
    | app c d =>
      cases c with
      | const c' => rcases c' with ⟨c', _⟩; cases c' <;> simp
      | var _ => simp
      | app e f =>
        cases e with
        | const c'' => rcases c'' with ⟨c'', _⟩; cases c'' <;> simp
        | var _ | app _ _ => simp

private lemma rootRule_eq_some_imp_mem {ℬ : Set CombConst} {V : Type v}
    {c : CombConst} {t : CombTerm ↥ℬ V} (h : rootRule t = some c) : c ∈ ℬ := by
  rw [rootRule_def] at h
  cases t with
  | const _ | var _ => cases h
  | app a b =>
    cases a with
    | const d =>
      rcases d with ⟨d, hd⟩
      cases d <;> (dsimp only at h; cases h)
      · exact hd
      · exact hd
    | var _ => dsimp only at h; cases h
    | app a₁ a₂ =>
      cases a₁ with
      | const d =>
        rcases d with ⟨d, hd⟩
        cases d <;> (dsimp only at h; cases h)
        exact hd
      | var _ => dsimp only at h; cases h
      | app a₁₁ a₁₂ =>
        cases a₁₁ with
        | const d =>
          rcases d with ⟨d, hd⟩
          cases d <;> (dsimp only at h; cases h)
          · exact hd
          · exact hd
        | var _ | app _ _ => dsimp only at h; cases h

/-- Metadata `(rule, preX, dupX)` for the next leftmost-innermost step on `t`:
`rule` is the contracted combinator constant, `preX` counts occurrences of `x` strictly before the
selected redex, and `dupX` counts occurrences of `x` in its duplicated argument (`0` if `B/C/I`).
-/
noncomputable def liStepInfo {ℬ : Set CombConst} {V : Type v} (x : V) :
    CombTerm ↥ℬ V → Option (CombConst × ℕ × ℕ)
  | .const _ => none
  | .var _ => none
  | .app u v =>
    match liStepInfo x u with
    | some info => some info
    | none =>
      match liStepInfo x v with
      | some (r, p, q) => some (r, u.varCount x + p, q)
      | none =>
        match rootRule (.app u v) with
        | some r => some (r, 0, rootDupVarCount x (.app u v))
        | none => none

/-- Definitional expansion of `liStepInfo`. -/
lemma liStepInfo_def {ℬ : Set CombConst} {V : Type v} (x : V) (t : CombTerm ↥ℬ V) :
    liStepInfo x t = match t with
      | .const _ => none
      | .var _ => none
      | .app u v =>
        match liStepInfo x u with
        | some info => some info
        | none =>
          match liStepInfo x v with
          | some (r, p, q) => some (r, u.varCount x + p, q)
          | none =>
            match rootRule (.app u v) with
            | some r => some (r, 0, rootDupVarCount x (.app u v))
            | none => none := by
  cases t <;> rfl

@[simp]
lemma liStepInfo_const {ℬ : Set CombConst} {V : Type v} (x : V) (c : ↥ℬ) :
    liStepInfo x (CombTerm.const c : CombTerm ↥ℬ V) = none := by
  rw [liStepInfo_def]

@[simp]
lemma liStepInfo_var {ℬ : Set CombConst} {V : Type v} (x y : V) :
    liStepInfo x (CombTerm.var y : CombTerm ↥ℬ V) = none := by
  rw [liStepInfo_def]

lemma liStepInfo_app {ℬ : Set CombConst} {V : Type v} (x : V) (u v : CombTerm ↥ℬ V) :
    liStepInfo x (.app u v) =
      match liStepInfo x u with
      | some info => some info
      | none =>
        match liStepInfo x v with
        | some (r, p, q) => some (r, u.varCount x + p, q)
        | none =>
          match rootRule (.app u v) with
          | some r => some (r, 0, rootDupVarCount x (.app u v))
          | none => none := by
  rw [liStepInfo_def]

/-- `liStepInfo x t = none` iff `liStep t = none` (i.e. `t` is weakly normal). -/
@[simp]
lemma liStepInfo_eq_none_iff {ℬ : Set CombConst} {V : Type v} (x : V) (t : CombTerm ↥ℬ V) :
    liStepInfo x t = none ↔ liStep t = none := by
  induction t with
  | const _ | var _ => simp
  | app u v ihu ihv =>
    rw [liStepInfo_app, liStep_app]
    cases hu : liStepInfo x u with
    | some _ =>
      have hu' : liStep u ≠ none := by intro h; rw [← ihu, hu] at h; cases h
      cases hlu : liStep u with
      | none => exact False.elim (hu' hlu)
      | some _ => simp
    | none =>
      have hu' := ihu.mp hu
      rw [hu']
      cases hv : liStepInfo x v with
      | some _ =>
        have hv' : liStep v ≠ none := by intro h; rw [← ihv, hv] at h; cases h
        cases hlv : liStep v with
        | none => exact False.elim (hv' hlv)
        | some _ => simp
      | none =>
        have hv' := ihv.mp hv
        rw [hv']
        dsimp only
        have his := rootRule_isSome_iff_rootContract (CombTerm.app u v)
        cases hr : rootRule (.app u v) <;> cases hc : rootContract (.app u v) <;> simp_all

lemma liStepInfo_isSome_of_liStep {ℬ : Set CombConst} {V : Type v} (x : V)
    {t w : CombTerm ↥ℬ V} (h : liStep t = some w) : (liStepInfo x t).isSome := by
  cases hi : liStepInfo x t with
  | some _ => rfl
  | none =>
    have hnone := (liStepInfo_eq_none_iff x t).mp hi
    rw [h] at hnone
    cases hnone

/-- Left subterm reduction preserves `liStepInfo` on `u.app v`. -/
lemma liStepInfo_app_of_isSome {ℬ : Set CombConst} {V : Type v} (x : V)
    {u v : CombTerm ↥ℬ V} (hu : (liStepInfo x u).isSome) :
    liStepInfo x (.app u v) = liStepInfo x u := by
  rw [liStepInfo_app]
  cases h : liStepInfo x u with
  | none => simp [h] at hu
  | some info => rfl

/-- When `u` is weakly normal and `v` is non-normal, `liStepInfo x (u.app v)` shifts `preX` by
`|u|_x`. -/
lemma liStepInfo_app_of_isNormalForm {ℬ : Set CombConst} {V : Type v} (x : V)
    {u v : CombTerm ↥ℬ V} (hu : Relation.IsNormalForm (WeakRed ℬ) u)
    {r : CombConst} {p q : ℕ} (hv : liStepInfo x v = some (r, p, q)) :
    liStepInfo x (.app u v) = some (r, u.varCount x + p, q) := by
  have hu' : liStepInfo x u = none := (liStepInfo_eq_none_iff x u).mpr (liStep_eq_none_iff.mpr hu)
  rw [liStepInfo_app, hu', hv]

/-- Root $M$-step `liStepInfo`. -/
lemma liStepInfo_m {ℬ : Set CombConst} {V : Type v} (hM : CombConst.M ∈ ℬ) (x : V)
    {a : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a) :
    liStepInfo x ((CombTerm.bconst .M hM).app a) = some (.M, 0, a.varCount x) := by
  have ha' : liStepInfo x a = none :=
    (liStepInfo_eq_none_iff x a).mpr (liStep_eq_none_iff.mpr ha)
  rw [CombTerm.bconst_def, liStepInfo_app, liStepInfo_const, ha']
  simp [rootRule_def, rootDupVarCount_def]

/-- Root $W$-step `liStepInfo`. -/
lemma liStepInfo_w {ℬ : Set CombConst} {V : Type v} (hW : CombConst.W ∈ ℬ) (x : V)
    {a b : CombTerm ↥ℬ V} (ha : Relation.IsNormalForm (WeakRed ℬ) a)
    (hb : Relation.IsNormalForm (WeakRed ℬ) b) :
    liStepInfo x (((CombTerm.bconst .W hW).app a).app b) = some (.W, 0, b.varCount x) := by
  have ha' : liStepInfo x a = none :=
    (liStepInfo_eq_none_iff x a).mpr (liStep_eq_none_iff.mpr ha)
  have hb' : liStepInfo x b = none :=
    (liStepInfo_eq_none_iff x b).mpr (liStep_eq_none_iff.mpr hb)
  have hab : liStepInfo x ((CombTerm.const ⟨.W, hW⟩).app a) = none := by
    rw [liStepInfo_app, liStepInfo_const, ha']
    simp [rootRule_def]
  rw [CombTerm.bconst_def, liStepInfo_app, hab, hb']
  simp [rootRule_def, rootDupVarCount_def]

/-- Combinator rule fired by the leftmost-innermost step on `t`, independent of variable `x`. -/
def liStepRule {ℬ : Set CombConst} {V : Type v} : CombTerm ↥ℬ V → Option CombConst
  | .const _ => none
  | .var _ => none
  | .app u v =>
    match liStepRule u with
    | some r => some r
    | none =>
      match liStepRule v with
      | some r => some r
      | none => rootRule (.app u v)

/-- Definitional expansion of `liStepRule`. -/
lemma liStepRule_def {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    liStepRule t = match t with
      | .const _ => none
      | .var _ => none
      | .app u v =>
        match liStepRule u with
        | some r => some r
        | none =>
          match liStepRule v with
          | some r => some r
          | none => rootRule (.app u v) := by
  cases t <;> rfl

lemma liStepRule_app {ℬ : Set CombConst} {V : Type v} (u v : CombTerm ↥ℬ V) :
    liStepRule (.app u v) =
      match liStepRule u with
      | some r => some r
      | none =>
        match liStepRule v with
        | some r => some r
        | none => rootRule (.app u v) := by
  rw [liStepRule_def]

lemma liStepRule_eq_map_fst {ℬ : Set CombConst} {V : Type v} (x : V) (t : CombTerm ↥ℬ V) :
    liStepRule t = (liStepInfo x t).map Prod.fst := by
  induction t with
  | const _ | var _ => simp [liStepRule_def]
  | app u v ihu ihv =>
    rw [liStepRule_app, liStepInfo_app]
    cases hu : liStepInfo x u with
    | some _ =>
      rw [ihu, hu]; rfl
    | none =>
      rw [ihu, hu]
      cases hv : liStepInfo x v with
      | some _ =>
        rw [ihv, hv]; rfl
      | none =>
        rw [ihv, hv]
        cases rootRule (.app u v) <;> rfl

lemma liStepRule_eq_none_iff {ℬ : Set CombConst} {V : Type v} (t : CombTerm ↥ℬ V) :
    liStepRule t = none ↔ liStep t = none := by
  induction t with
  | const _ | var _ => simp [liStepRule_def]
  | app u v ihu ihv =>
    rw [liStepRule_app, liStep_app]
    cases hu : liStepRule u with
    | some r =>
      have hlu : liStep u ≠ none := fun h ↦ by rw [← ihu, hu] at h; cases h
      cases hlu_eq : liStep u with
      | none => exact False.elim (hlu hlu_eq)
      | some _ => simp
    | none =>
      rw [ihu.mp hu]
      cases hv : liStepRule v with
      | some r =>
        have hlv : liStep v ≠ none := fun h ↦ by rw [← ihv, hv] at h; cases h
        cases hlv_eq : liStep v with
        | none => exact False.elim (hlv hlv_eq)
        | some _ => simp
      | none =>
        rw [ihv.mp hv]
        dsimp only
        have his := rootRule_isSome_iff_rootContract (CombTerm.app u v)
        cases hr : rootRule (.app u v) <;> cases hc : rootContract (.app u v) <;> simp_all

/-- Non-duplicating rules (`B`, `C`, `I`) strictly reduce `leafCount`. -/
theorem leafCount_lt_of_liStep_of_ne_dup {ℬ : Set CombConst} {V : Type v}
    {t w : CombTerm ↥ℬ V} (hstep : liStep t = some w)
    (hneM : liStepRule t ≠ some .M) (hneW : liStepRule t ≠ some .W) :
    w.leafCount < t.leafCount := by
  induction t generalizing w with
  | const _ | var _ => simp at hstep
  | app u v ihu ihv =>
    rw [liStep_app] at hstep
    rw [liStepRule_app] at hneM hneW
    cases hu : liStep u with
    | some u' =>
      rw [hu] at hstep
      dsimp only at hstep
      cases hstep
      have hru : liStepRule u ≠ none := fun h ↦ by rw [liStepRule_eq_none_iff, hu] at h; cases h
      cases hru_eq : liStepRule u with
      | none => exact False.elim (hru hru_eq)
      | some r =>
        rw [hru_eq] at hneM hneW
        dsimp only at hneM hneW
        have hlt := ihu hu (by rw [hru_eq]; exact hneM) (by rw [hru_eq]; exact hneW)
        simp only [CombTerm.leafCount_app]
        omega
    | none =>
      rw [hu] at hstep
      have hru : liStepRule u = none := (liStepRule_eq_none_iff u).mpr hu
      rw [hru] at hneM hneW
      cases hv : liStep v with
      | some v' =>
        rw [hv] at hstep
        dsimp only at hstep
        cases hstep
        have hrv : liStepRule v ≠ none := fun h ↦ by rw [liStepRule_eq_none_iff, hv] at h; cases h
        cases hrv_eq : liStepRule v with
        | none => exact False.elim (hrv hrv_eq)
        | some r =>
          rw [hrv_eq] at hneM hneW
          dsimp only at hneM hneW
          have hlt := ihv hv (by rw [hrv_eq]; exact hneM) (by rw [hrv_eq]; exact hneW)
          simp only [CombTerm.leafCount_app]
          omega
      | none =>
        rw [hv] at hstep
        have hrv : liStepRule v = none := (liStepRule_eq_none_iff v).mpr hv
        rw [hrv] at hneM hneW
        dsimp only at hstep hneM hneW
        rw [rootContract_def] at hstep
        rw [rootRule_def] at hneM hneW
        cases u with
        | const c =>
          rcases c with ⟨c, _⟩
          cases c with
          | I =>
            dsimp only at hstep; cases hstep
            simp only [CombTerm.leafCount_app, CombTerm.leafCount_const]
            omega
          | M => dsimp only at hneM; exact False.elim (hneM rfl)
          | B | C | W => dsimp only at hstep; cases hstep
        | var _ => dsimp only at hstep; cases hstep
        | app u₁ u₂ =>
          cases u₁ with
          | const c =>
            rcases c with ⟨c, _⟩
            cases c with
            | W => dsimp only at hneW; exact False.elim (hneW rfl)
            | B | C | I | M => dsimp only at hstep; cases hstep
          | var _ => dsimp only at hstep; cases hstep
          | app u₁₁ u₁₂ =>
            cases u₁₁ with
            | const c =>
              rcases c with ⟨c, _⟩
              cases c with
              | B | C =>
                dsimp only at hstep; cases hstep
                simp only [CombTerm.leafCount_app, CombTerm.leafCount_const]
                omega
              | I | M | W => dsimp only at hstep; cases hstep
            | var _ | app _ _ => dsimp only at hstep; cases hstep

end StepInformation

section InfiniteEventsAndTraces

/-- A pair `(ℬ, cDup)` is a valid single-duplicator basis if `cDup = .M` and `.W ∉ ℬ`, or
`cDup = .W` and `.M ∉ ℬ`. This covers `(bmiBasis, .M)`, `(bmBasis, .M)`, and `(bwiBasis, .W)`.
-/
def ValidDupBasis (ℬ : Set CombConst) (cDup : CombConst) : Prop :=
  (cDup = .M ∧ CombConst.W ∉ ℬ) ∨ (cDup = .W ∧ CombConst.M ∉ ℬ)

/-- `(bmiBasis, .M)` satisfies `ValidDupBasis`. -/
lemma validDupBasis_bmi : ValidDupBasis bmiBasis .M := by
  refine .inl ⟨rfl, ?_⟩
  intro h
  simp only [mem_bmiBasis_iff] at h
  rcases h with h | h | h <;> cases h

/-- `(bmBasis, .M)` satisfies `ValidDupBasis`. -/
lemma validDupBasis_bm : ValidDupBasis bmBasis .M := by
  refine .inl ⟨rfl, ?_⟩
  intro h
  simp only [mem_bmBasis_iff] at h
  rcases h with h | h <;> cases h

/-- `(bwiBasis, .W)` satisfies `ValidDupBasis`. -/
lemma validDupBasis_bwi : ValidDupBasis bwiBasis .W := by
  refine .inr ⟨rfl, ?_⟩
  intro h
  simp only [mem_bwiBasis_iff] at h
  rcases h with h | h | h <;> cases h

private lemma liStepRule_eq_some_imp_mem {ℬ : Set CombConst} {V : Type v}
    {c : CombConst} {t : CombTerm ↥ℬ V} (h : liStepRule t = some c) : c ∈ ℬ := by
  induction t with
  | const _ | var _ => simp [liStepRule_def] at h
  | app u v ihu ihv =>
    rw [liStepRule_app] at h
    cases hu : liStepRule u with
    | some r =>
      rw [hu] at h; dsimp only at h; cases h
      exact ihu hu
    | none =>
      rw [hu] at h
      cases hv : liStepRule v with
      | some r =>
        rw [hv] at h; dsimp only at h; cases h
        exact ihv hv
      | none =>
        rw [hv] at h
        exact rootRule_eq_some_imp_mem h

private lemma liStepRule_ne_of_not_mem {ℬ : Set CombConst} {V : Type v}
    {c : CombConst} (hc : c ∉ ℬ) (t : CombTerm ↥ℬ V) :
    liStepRule t ≠ some c :=
  fun h ↦ hc (liStepRule_eq_some_imp_mem h)

/-- Lemma `lem:infinite-events` (`main.tex:258-266`): in any infinite $\to_{\mathrm{li}}$-sequence
of a single-duplicator basis `(ℬ, cDup)`, the `cDup`-contraction occurs infinitely often. -/
theorem infinite_dup_events {ℬ : Set CombConst} {cDup : CombConst}
    (hval : ValidDupBasis ℬ cDup) {V : Type v} {t : CombTerm ↥ℬ V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) (k : ℕ) :
    ∃ m ≥ k, liStepRule (liSeq t m) = some cDup := by
  by_contra hnone
  push Not at hnone
  have hdrop : ∀ n : ℕ, (liSeq t (k + n)).leafCount + n ≤ (liSeq t k).leafCount := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : liStep (liSeq t (k + n)) = some (liSeq t (k + n + 1)) := by
        rw [liStep_eq_some_iff]
        exact liSeq_step_of_not_exists_hasNormalForm hinf (k + n)
      have hm := hnone (k + n) (by omega)
      have hneM : liStepRule (liSeq t (k + n)) ≠ some .M := by
        rcases hval with ⟨rfl, _⟩ | ⟨rfl, hM⟩
        · exact hm
        · exact liStepRule_ne_of_not_mem hM _
      have hneW : liStepRule (liSeq t (k + n)) ≠ some .W := by
        rcases hval with ⟨rfl, hW⟩ | ⟨rfl, _⟩
        · exact liStepRule_ne_of_not_mem hW _
        · exact hm
      have hlt := leafCount_lt_of_liStep_of_ne_dup hstep hneM hneW
      have hlt' : (liSeq t (k + (n + 1))).leafCount < (liSeq t (k + n)).leafCount := by
        simpa only [Nat.add_assoc] using hlt
      omega
  have hbig := hdrop ((liSeq t k).leafCount + 1)
  omega

/-- Specialization of `lem:infinite-events` to $BMI$ and $M$-contractions. -/
theorem bmi_infinite_m_events {V : Type v} {t : CombTerm ↥bmiBasis V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed bmiBasis) t N) (k : ℕ) :
    ∃ m ≥ k, liStepRule (liSeq t m) = some .M :=
  infinite_dup_events validDupBasis_bmi hinf k

/-- Specialization of `lem:infinite-events` to $BWI$ and $W$-contractions. -/
theorem bwi_infinite_w_events {V : Type v} {t : CombTerm ↥bwiBasis V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed bwiBasis) t N) (k : ℕ) :
    ∃ m ≥ k, liStepRule (liSeq t m) = some .W :=
  infinite_dup_events validDupBasis_bwi hinf k

/-- Step index $m_i$ of the $i$-th `cDup`-contraction in the infinite $\to_{\mathrm{li}}$-sequence
of `t`. -/
noncomputable def dupStepIdx {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup) : ℕ → ℕ
  | 0 => Nat.find (he 0)
  | i + 1 => Nat.find (he (dupStepIdx cDup t he i + 1))

private lemma dupStepIdx_zero {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup) :
    dupStepIdx cDup t he 0 = Nat.find (he 0) := rfl

private lemma dupStepIdx_succ {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup) (i : ℕ) :
    dupStepIdx cDup t he (i + 1) = Nat.find (he (dupStepIdx cDup t he i + 1)) := rfl

lemma dupStepIdx_spec {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup) (i : ℕ) :
    liStepRule (liSeq t (dupStepIdx cDup t he i)) = some cDup := by
  cases i with
  | zero => exact (Nat.find_spec (he 0)).2
  | succ i => exact (Nat.find_spec (he (dupStepIdx cDup t he i + 1))).2

lemma dupStepIdx_strictMono {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup) :
    StrictMono (dupStepIdx cDup t he) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hge := (Nat.find_spec (he (dupStepIdx cDup t he i + 1))).1
  simpa [dupStepIdx_succ] using Nat.lt_of_succ_le hge

private lemma dupStepIdx_lt_complete {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup) (i : ℕ) :
    ∀ m < dupStepIdx cDup t he i, liStepRule (liSeq t m) = some cDup →
      ∃ j < i, dupStepIdx cDup t he j = m := by
  induction i with
  | zero =>
    intro m hm hrule
    have hnot := Nat.find_min (he 0) hm
    exact False.elim (hnot ⟨Nat.zero_le m, hrule⟩)
  | succ i ih =>
    intro m hm hrule
    rcases lt_trichotomy m (dupStepIdx cDup t he i) with hlt | rfl | hgt
    · rcases ih m hlt hrule with ⟨j, hj, hmj⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hmj⟩
    · exact ⟨i, Nat.lt_succ_self i, rfl⟩
    · have hnot := Nat.find_min (he (dupStepIdx cDup t he i + 1)) hm
      exact False.elim (hnot ⟨hgt, hrule⟩)

/-- Every `cDup`-step index in `liSeq t` equals `dupStepIdx cDup t he j` for a unique `j`. -/
theorem exists_dupStepIdx_eq {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup)
    {m : ℕ} (hm : liStepRule (liSeq t m) = some cDup) :
    ∃ j, dupStepIdx cDup t he j = m := by
  have hlt : m < dupStepIdx cDup t he (m + 1) :=
    Nat.lt_of_le_of_lt ((dupStepIdx_strictMono cDup t he).id_le m)
      ((dupStepIdx_strictMono cDup t he) (Nat.lt_succ_self m))
  rcases dupStepIdx_lt_complete cDup t he (m + 1) m hlt hm with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Helper for computing `dupStepIdx` in concrete examples when an explicit closed-form step
sequence `g : ℕ → ℕ` covers every `cDup`-contraction. -/
theorem dupStepIdx_eq_of_steps {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (t : CombTerm ↥ℬ V) (he : ∀ k, ∃ m ≥ k, liStepRule (liSeq t m) = some cDup)
    (g : ℕ → ℕ)
    (hg_hit : ∀ i, liStepRule (liSeq t (g i)) = some cDup)
    (hg_init : ∀ m < g 0, liStepRule (liSeq t m) ≠ some cDup)
    (hg_lt : ∀ i, g i < g (i + 1))
    (hg_between : ∀ i m, g i < m → m < g (i + 1) → liStepRule (liSeq t m) ≠ some cDup) :
    ∀ i, dupStepIdx cDup t he i = g i := by
  intro i
  induction i with
  | zero =>
    rw [dupStepIdx_zero, Nat.find_eq_iff]
    exact ⟨⟨Nat.zero_le _, hg_hit 0⟩, fun m hm ⟨_, hrule⟩ ↦ hg_init m hm hrule⟩
  | succ i ih =>
    rw [dupStepIdx_succ, Nat.find_eq_iff, ih]
    refine ⟨⟨hg_lt i, hg_hit (i + 1)⟩, fun m hm ⟨hgt, hrule⟩ ↦ ?_⟩
    exact hg_between i m hgt hm hrule

/-- The $x$-trace $\tau_x(t) \in (\mathbb{N}^2)^{\mathbb{N}}$ of a non-normalising term `t`
in a single-duplicator basis `(ℬ, cDup)`. -/
noncomputable def xTrace {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    (x : V) (t : CombTerm ↥ℬ V) (hval : ValidDupBasis ℬ cDup)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) : ℕ → ℕ × ℕ :=
  fun i ↦
    let m := dupStepIdx cDup t (infinite_dup_events hval hinf) i
    match liStepInfo x (liSeq t m) with
    | some (_, p, q) => (p, q)
    | none => (0, 0)

/-- Formula for `xTrace` at index `i` via `liStepInfo`. -/
lemma xTrace_apply {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    {x : V} {t : CombTerm ↥ℬ V} (hval : ValidDupBasis ℬ cDup)
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) (i : ℕ)
    {p q : ℕ}
    (hinfo : liStepInfo x (liSeq t (dupStepIdx cDup t (infinite_dup_events hval hinf) i)) =
      some (cDup, p, q)) :
    xTrace cDup x t hval hinf i = (p, q) := by
  simp only [xTrace, hinfo]

end InfiniteEventsAndTraces

section TraceInvariantsAndShifts

/-- Independent-shift tail equivalence $\sim_{\mathrm{tail}}$ on $(\mathbb{N}^2)^{\mathbb{N}}$:
$\alpha \sim_{\mathrm{tail}} \beta$ iff $\exists i\, j,\, \forall k,\, \alpha(i+k) = \beta(j+k)$.
-/
@[expose] def TailEquiv (α β : ℕ → ℕ × ℕ) : Prop :=
  ∃ i j : ℕ, ∀ k : ℕ, α (i + k) = β (j + k)

/-- Definitional expansion of `TailEquiv`. -/
lemma tailEquiv_def (α β : ℕ → ℕ × ℕ) :
    TailEquiv α β = ∃ i j : ℕ, ∀ k : ℕ, α (i + k) = β (j + k) := (rfl)

@[simp, grind =]
lemma tailEquiv_iff {α β : ℕ → ℕ × ℕ} :
    TailEquiv α β ↔ ∃ i j : ℕ, ∀ k : ℕ, α (i + k) = β (j + k) := (Iff.rfl)

/-- `TailEquiv` is an equivalence relation on $(\mathbb{N}^2)^{\mathbb{N}}$. -/
theorem tailEquiv_equivalence : Equivalence TailEquiv where
  refl _ := ⟨0, 0, fun _ ↦ rfl⟩
  symm := fun ⟨i, j, h⟩ ↦ ⟨j, i, fun k ↦ (h k).symm⟩
  trans := by
    rintro α β γ ⟨i₁, j₁, h₁⟩ ⟨i₂, j₂, h₂⟩
    refine ⟨i₁ + i₂, j₂ + j₁, fun k ↦ ?_⟩
    have h₁' : α (i₁ + i₂ + k) = β (j₁ + (i₂ + k)) := by
      simpa only [Nat.add_assoc] using h₁ (i₂ + k)
    have h₂' : β (i₂ + (j₁ + k)) = γ (j₂ + j₁ + k) := by
      simpa only [Nat.add_assoc] using h₂ (j₁ + k)
    rw [h₁', Nat.add_left_comm j₁ i₂ k, h₂']

/-- Setoid of sequences in $(\mathbb{N}^2)^{\mathbb{N}}$ modulo `TailEquiv`. -/
@[expose] def tailSetoid : Setoid (ℕ → ℕ × ℕ) :=
  ⟨TailEquiv, tailEquiv_equivalence⟩

@[simp]
lemma tailSetoid_r_iff {α β : ℕ → ℕ × ℕ} : tailSetoid.r α β ↔ TailEquiv α β :=
  (Iff.rfl)

/-- Quotient $(\mathbb{N}^2)^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$. -/
abbrev TraceQuot : Type := Quotient tailSetoid

/-- Semantic algebra $\mathcal{A}_{\mathcal{B}} := \mathcal{N}_{\mathcal{B}} \sqcup
(\mathbb{N}^2)^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$. -/
abbrev Alg (ℬ : Set CombConst) (V : Type v) : Type v :=
  {N : CombTerm ↥ℬ V // Relation.IsNormalForm (WeakRed ℬ) N} ⊕ TraceQuot

/-- Trace invariant $\mathrm{Tr}_x(u) \in \mathcal{A}_{\mathcal{B}}$ (`main.tex:304-310`). -/
noncomputable def traceInv (ℬ : Set CombConst) (cDup : CombConst) {V : Type v}
    (x : V) (hval : ValidDupBasis ℬ cDup) (t : CombTerm ↥ℬ V) : Alg ℬ V := by
  classical
  exact if h : ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N then
    .inl ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  else
    .inr (Quotient.mk tailSetoid (xTrace cDup x t hval h))

/-- When `t` has weak normal form `N`, `traceInv` equals `.inl ⟨N, hN⟩`. -/
theorem traceInv_eq_inl_of_hasNormalForm {ℬ : Set CombConst} {cDup : CombConst} {V : Type v}
    {x : V} {hval : ValidDupBasis ℬ cDup} {t N : CombTerm ↥ℬ V}
    (h : Relation.HasNormalForm (WeakRed ℬ) t N) :
    traceInv ℬ cDup x hval t = .inl ⟨N, h.2⟩ := by
  classical
  rw [traceInv]
  split_ifs with hex
  · congr 1
    apply Subtype.ext
    exact Relation.normalForm_unique_of_isConfluent (weakRed_isConfluent ℬ V)
      (Classical.choose_spec hex) h
  · exact False.elim (hex ⟨N, h⟩)

/-- When `t` has no weak normal form, `traceInv` equals the quotient class of `xTrace`. -/
theorem traceInv_eq_inr_of_not_exists_hasNormalForm {ℬ : Set CombConst} {cDup : CombConst}
    {V : Type v} {x : V} {hval : ValidDupBasis ℬ cDup} {t : CombTerm ↥ℬ V}
    (hinf : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) t N) :
    traceInv ℬ cDup x hval t =
      .inr (Quotient.mk tailSetoid (xTrace cDup x t hval hinf)) := by
  classical
  rw [traceInv]
  split_ifs
  rfl

private lemma liSeq_step_one {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (huv : LeftmostInnermost ℬ u v) (n : ℕ) :
    liSeq u (n + 1) = liSeq v n := by
  induction n with
  | zero =>
    rw [liSeq_succ, liSeq_zero, liSeq_zero, liStep_eq_some_iff.mpr huv]
  | succ n ih =>
    rw [liSeq_succ, ih, liSeq_succ]

private lemma dupStepIdx_one_step {ℬ : Set CombConst} (cDup : CombConst) {V : Type v}
    {u v : CombTerm ↥ℬ V} (huv : LeftmostInnermost ℬ u v)
    (hu : ∀ k, ∃ m ≥ k, liStepRule (liSeq u m) = some cDup)
    (hv : ∀ k, ∃ m ≥ k, liStepRule (liSeq v m) = some cDup) :
    (liStepRule u = some cDup → ∀ i, dupStepIdx cDup u hu (i + 1) = dupStepIdx cDup v hv i + 1) ∧
    (liStepRule u ≠ some cDup → ∀ i, dupStepIdx cDup u hu i = dupStepIdx cDup v hv i + 1) := by
  constructor
  · intro hrule i
    induction i with
    | zero =>
      have h0 : dupStepIdx cDup u hu 0 = 0 := by
        rw [dupStepIdx_zero, Nat.find_eq_iff]
        exact ⟨⟨Nat.zero_le _, by simpa [liSeq_zero] using hrule⟩, fun _ hm _ ↦ by omega⟩
      rw [dupStepIdx_succ cDup u hu, Nat.find_eq_iff, h0, Nat.zero_add, dupStepIdx_zero cDup v hv]
      refine ⟨⟨Nat.le_add_left _ _, ?_⟩, fun m hm ⟨_, hmrule⟩ ↦ ?_⟩
      · simpa [liSeq_step_one huv] using (Nat.find_spec (hv 0)).2
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [liSeq_step_one huv] at hmrule
        exact Nat.find_min (hv 0) (by omega) ⟨Nat.zero_le _, hmrule⟩
    | succ i ih =>
      rw [dupStepIdx_succ cDup u hu, Nat.find_eq_iff, ih, dupStepIdx_succ cDup v hv]
      refine ⟨⟨Nat.succ_le_succ (Nat.find_spec (hv (dupStepIdx cDup v hv i + 1))).1, ?_⟩,
        fun m hm ⟨_, hmrule⟩ ↦ ?_⟩
      · simpa [liSeq_step_one huv] using (Nat.find_spec (hv (dupStepIdx cDup v hv i + 1))).2
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [liSeq_step_one huv] at hmrule
        exact Nat.find_min (hv (dupStepIdx cDup v hv i + 1)) (by omega) ⟨by omega, hmrule⟩
  · intro hne i
    induction i with
    | zero =>
      rw [dupStepIdx_zero cDup u hu, Nat.find_eq_iff, dupStepIdx_zero cDup v hv]
      refine ⟨⟨Nat.zero_le _, ?_⟩, fun m hm ⟨_, hmrule⟩ ↦ ?_⟩
      · simpa [liSeq_step_one huv] using (Nat.find_spec (hv 0)).2
      · cases m with
        | zero => exact hne (by simpa [liSeq_zero] using hmrule)
        | succ m' =>
          rw [liSeq_step_one huv] at hmrule
          exact Nat.find_min (hv 0) (by omega) ⟨Nat.zero_le _, hmrule⟩
    | succ i ih =>
      rw [dupStepIdx_succ cDup u hu, Nat.find_eq_iff, ih, dupStepIdx_succ cDup v hv]
      refine ⟨⟨Nat.succ_le_succ (Nat.find_spec (hv (dupStepIdx cDup v hv i + 1))).1, ?_⟩,
        fun m hm ⟨_, hmrule⟩ ↦ ?_⟩
      · simpa [liSeq_step_one huv] using (Nat.find_spec (hv (dupStepIdx cDup v hv i + 1))).2
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [liSeq_step_one huv] at hmrule
        exact Nat.find_min (hv (dupStepIdx cDup v hv i + 1)) (by omega) ⟨by omega, hmrule⟩

private lemma traceInv_eq_of_leftmostInnermost {ℬ : Set CombConst} {cDup : CombConst}
    {V : Type v} {x : V} {hval : ValidDupBasis ℬ cDup} {u v : CombTerm ↥ℬ V}
    (huv : LeftmostInnermost ℬ u v) :
    traceInv ℬ cDup x hval u = traceInv ℬ cDup x hval v := by
  by_cases hnf : ∃ N, Relation.HasNormalForm (WeakRed ℬ) v N
  · rcases hnf with ⟨N, hvN, hN⟩
    have huN : Relation.HasNormalForm (WeakRed ℬ) u N := ⟨.head huv.to_weakRed hvN, hN⟩
    rw [traceInv_eq_inl_of_hasNormalForm huN, traceInv_eq_inl_of_hasNormalForm ⟨hvN, hN⟩]
  · have hnf_u : ¬ ∃ N, Relation.HasNormalForm (WeakRed ℬ) u N := by
      rintro ⟨N, huN, hN⟩
      have hli := (weakRed_reflTransGen_iff_leftmostInnermost hN).mp huN
      cases hli using Relation.ReflTransGen.head_induction_on with
      | refl => exact huv.not_isNormalForm hN
      | head hstep hrest =>
        have hv' := LeftmostInnermost.deterministic huv hstep
        subst hv'
        exact hnf ⟨N, LeftmostInnermost.to_reflTransGen_weakRed hrest, hN⟩
    rw [traceInv_eq_inr_of_not_exists_hasNormalForm hnf_u,
      traceInv_eq_inr_of_not_exists_hasNormalForm hnf]
    congr 1
    apply Quotient.sound
    have hu := infinite_dup_events hval hnf_u
    have hv := infinite_dup_events hval hnf
    have hsplit := dupStepIdx_one_step cDup huv hu hv
    by_cases hrule : liStepRule u = some cDup
    · refine ⟨1, 0, fun k ↦ ?_⟩
      simp only [xTrace, Nat.zero_add, Nat.add_comm 1 k, hsplit.1 hrule k, liSeq_step_one huv]
    · refine ⟨0, 0, fun k ↦ ?_⟩
      simp only [xTrace, Nat.zero_add, hsplit.2 hrule k, liSeq_step_one huv]

/-- Lemma `lem:prefix` (`main.tex:313-326`): if $u \to_{\mathrm{li}}^\ast v$, then
$\mathrm{Tr}_x(u) = \mathrm{Tr}_x(v)$. -/
theorem traceInv_eq_of_reflTransGen_leftmostInnermost {ℬ : Set CombConst} {cDup : CombConst}
    {V : Type v} {x : V} {hval : ValidDupBasis ℬ cDup} {u v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (LeftmostInnermost ℬ) u v) :
    traceInv ℬ cDup x hval u = traceInv ℬ cDup x hval v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (traceInv_eq_of_leftmostInnermost hstep)

/-- Sequence shift operator $S_c((p_i, q_i)_{i\in\mathbb{N}}) = (p_i + c, q_i)_{i\in\mathbb{N}}$.
-/
def shiftSeq (c : ℕ) (α : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ :=
  fun i ↦ ((α i).1 + c, (α i).2)

/-- Definitional expansion of `shiftSeq`. -/
lemma shiftSeq_def (c : ℕ) (α : ℕ → ℕ × ℕ) :
    shiftSeq c α = fun i ↦ ((α i).1 + c, (α i).2) := (rfl)

@[simp, grind =]
lemma shiftSeq_apply (c : ℕ) (α : ℕ → ℕ × ℕ) (i : ℕ) :
    shiftSeq c α i = ((α i).1 + c, (α i).2) := (rfl)

@[simp]
lemma shiftSeq_zero (α : ℕ → ℕ × ℕ) : shiftSeq 0 α = α := by
  ext i <;> simp

lemma shiftSeq_add (c₁ c₂ : ℕ) (α : ℕ → ℕ × ℕ) :
    shiftSeq (c₁ + c₂) α = shiftSeq c₁ (shiftSeq c₂ α) := by
  ext i <;> simp [Nat.add_assoc, Nat.add_comm c₁ c₂]

lemma shiftSeq_respects_tailEquiv (c : ℕ) {α β : ℕ → ℕ × ℕ} (h : TailEquiv α β) :
    TailEquiv (shiftSeq c α) (shiftSeq c β) := by
  rcases h with ⟨i, j, hij⟩
  exact ⟨i, j, fun k ↦ by simp only [shiftSeq_apply, hij k]⟩

/-- Quotient shift operator $\mathcal{S}_c : (\mathbb{N}^2)^{\mathbb{N}} / {\sim_{\mathrm{tail}}}
\to (\mathbb{N}^2)^{\mathbb{N}} / {\sim_{\mathrm{tail}}}$. -/
def shiftQuot (c : ℕ) : TraceQuot → TraceQuot :=
  Quotient.map (shiftSeq c) (fun _ _ h ↦ shiftSeq_respects_tailEquiv c h)

/-- Definitional expansion of `shiftQuot`. -/
lemma shiftQuot_def (c : ℕ) :
    shiftQuot c = Quotient.map (shiftSeq c) (fun _ _ h ↦ shiftSeq_respects_tailEquiv c h) :=
  (rfl)

@[simp, grind =]
lemma shiftQuot_mk (c : ℕ) (α : ℕ → ℕ × ℕ) :
    shiftQuot c (Quotient.mk tailSetoid α) = Quotient.mk tailSetoid (shiftSeq c α) := by
  rw [shiftQuot_def]; rfl

@[simp]
lemma shiftQuot_zero (q : TraceQuot) : shiftQuot 0 q = q := by
  induction q using Quotient.ind with
  | _ α => simp

lemma shiftQuot_add (c₁ c₂ : ℕ) (q : TraceQuot) :
    shiftQuot (c₁ + c₂) q = shiftQuot c₁ (shiftQuot c₂ q) := by
  induction q using Quotient.ind with
  | _ α => simp [shiftSeq_add]

end TraceInvariantsAndShifts

end Papers.arxiv_2609_21765
