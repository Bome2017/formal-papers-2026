module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Burrieza, "Definability of
   Functional Properties in the Basic Modal-Temporal Language over Ordered Frames",
   arXiv:2607.01110 (v1), https://arxiv.org/abs/2607.01110. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01110.MultiflowDefinability
public import Papers.arxiv_2607_01110.MinimalSchemas
public import Papers.arxiv_2607_01110.MinimalUndefinability

/-!
# Classification of Functional Definability over Minimal Frames

This module assembles the complete definability classifications over minimal functional frames
($\mathsf{O}^2$) under both the standard ($G, H$) and strict ($G^\ast, H^\ast$) temporal
interpretations from Sections 4.1–4.2 and Appendix A.1 of Alfredo Burrieza, *"Definability of
Functional Properties in the Basic Modal-Temporal Language over Ordered Frames"*
(`arXiv:2607.01110v1`):

- **Section 4.1 (Minimal Frames under Standard Temporal Semantics)**: Lemmas 4.4–4.7 and
  Theorem 4.3 (`\label{prop:minimal-definability}`, Table 2
  `\label{tab:definability-minimal-frames}` and Table A.1
  `\label{tab:definability-formulas-general}`).
- **Section 4.2 (Minimal Frames under Strict Temporal Semantics)**: Lemma 4.8, Lemma 4.9, and
  Theorem 4.10
  (`\label{thm:strict-complete-classification}`, Table 3
  `\label{tab:definability-minimal-frames-strict}` and Table A.2
  `\label{tab:definability-formulas-strict}`).
- **Depth-$\le 1$ Canonical Defining Formulas**: whenever a functional property $P$ is definable
  in $\mathsf{O}^2$ (under either temporal reading), it is defined by a single schema from
  Table A.1 or Table A.2 of modal depth $1$
  (`exists_singleFormula_modalDepth_le_one_of_isDefinableIn_minimal`).

## Main declarations

- `Papers.arxiv_2607_01110.FuncProp.IsMinimalDefinableStandard`,
  `Papers.arxiv_2607_01110.FuncProp.IsMinimalDefinableStrict`,
  `Papers.arxiv_2607_01110.FuncProp.IsMinimalDefinable`
- `Papers.arxiv_2607_01110.isDefinableIn_standard_totality_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_standard_nonTotality_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_standard_surjectivity_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_standard_constancy_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_standard_injectivity_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass_iff`
- `Papers.arxiv_2607_01110.isDefinableIn_standard_minimalOrderFrameClass_iff`
- `Papers.arxiv_2607_01110.isDefinableIn_strict_prop_persistence`,
  `Papers.arxiv_2607_01110.not_isDefinableIn_strict_minimalOrderFrameClass_nonlinear`
- `Papers.arxiv_2607_01110.isDefinableIn_strict_minimalOrderFrameClass_iff`,
  `Papers.arxiv_2607_01110.isDefinableIn_minimalOrderFrameClass_iff`
- `Papers.arxiv_2607_01110.exists_singleFormula_modalDepth_le_one_of_isDefinableIn_minimal`

## Source correspondence

- `Functional_definibilidad_ordered_frames.tex`:
  - `\label{prop:minimal-definability}` (Theorem 4.3)
  - `\label{lem:total-surj-const}` (Lemma 4.4), `\label{lem:injectivity}` (Lemma 4.5),
    `\label{lem:monotonicity}` (Lemma 4.6), `\label{lem:strictness}` (Lemma 4.7)
  - `\label{lem:strict-persistence}` (Lemma 4.8), `\label{lem:strict-gains}` (Lemma 4.9),
    `\label{thm:strict-complete-classification}` (Theorem 4.10)
  - `\label{tab:definability-minimal-frames}`, `\label{tab:definability-formulas-strict}`

## Formalization Notes

None in the theorems formalized in this file; all defining schemas and classification tables hold
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_01110

universe u

/-! ### Classification Predicates for Minimal Frames ($\mathsf{O}^2$) -/

/-- Exact definability pattern of the nine functional properties over minimal frames $\mathsf{O}^2$
under the standard temporal interpretation ($G, H$). -/
def FuncProp.IsMinimalDefinableStandard (P : FuncProp) (O : OrderType) : Prop :=
  match P with
  | .totality | .nonTotality | .surjectivity | .constancy => O = .LO ∨ O = .sLO
  | .injectivity => O = .sLO
  | .monotonicity | .antitonicity => True
  | .strictMonotonicity | .strictAntitonicity => O = .sPRE ∨ O = .sLO

/-- Exact definability pattern of the nine functional properties over minimal frames $\mathsf{O}^2$
under the strict temporal interpretation ($G^\ast, H^\ast$). -/
def FuncProp.IsMinimalDefinableStrict (P : FuncProp) (O : OrderType) : Prop :=
  match P with
  | .totality | .nonTotality | .injectivity | .surjectivity | .constancy => O = .LO ∨ O = .sLO
  | .monotonicity | .strictMonotonicity | .antitonicity | .strictAntitonicity => True

/-- Parametric definability pattern of the nine functional properties over minimal frames
$\mathsf{O}^2$ indexed by temporal semantics `sem`. -/
def FuncProp.IsMinimalDefinable (sem : TemporalSem) (P : FuncProp) (O : OrderType) : Prop :=
  match sem with
  | .standard => P.IsMinimalDefinableStandard O
  | .strict => P.IsMinimalDefinableStrict O

@[simp]
lemma FuncProp.isMinimalDefinable_standard {P : FuncProp} {O : OrderType} :
    P.IsMinimalDefinable .standard O ↔ P.IsMinimalDefinableStandard O := by rfl

@[simp]
lemma FuncProp.isMinimalDefinable_strict {P : FuncProp} {O : OrderType} :
    P.IsMinimalDefinable .strict O ↔ P.IsMinimalDefinableStrict O := by rfl

lemma FuncProp.isMinimalDefinableStandard_iff {P : FuncProp} {O : OrderType} :
    P.IsMinimalDefinableStandard O ↔
      match P with
      | .totality | .nonTotality | .surjectivity | .constancy => O = .LO ∨ O = .sLO
      | .injectivity => O = .sLO
      | .monotonicity | .antitonicity => True
      | .strictMonotonicity | .strictAntitonicity => O = .sPRE ∨ O = .sLO := by rfl

lemma FuncProp.isMinimalDefinableStrict_iff {P : FuncProp} {O : OrderType} :
    P.IsMinimalDefinableStrict O ↔
      match P with
      | .totality | .nonTotality | .injectivity | .surjectivity | .constancy => O = .LO ∨ O = .sLO
      | .monotonicity | .strictMonotonicity | .antitonicity | .strictAntitonicity => True := by rfl

/-! ### Section 4.1: Definability in Minimal Frames under Standard Temporal Semantics -/

section StandardMinimalClassification

/-- Under either temporal interpretation, non-totality is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_nonTotality_minimalOrderFrameClass_iff
    {V : Type*} {sem : TemporalSem} {O : OrderType} :
    IsDefinableIn sem V .nonTotality (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | LO => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE =>
        exact False.elim (not_isDefinableIn_nonTotality_minimalOrderFrameClass (Or.inl rfl) h)
    | sPRE =>
        exact False.elim
          (not_isDefinableIn_nonTotality_minimalOrderFrameClass (Or.inr (Or.inl rfl)) h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_nonTotality_minimalOrderFrameClass (Or.inr (Or.inr rfl)) h)
  · intro hO
    exact isDefinableIn_nonTotality_minimalOrderFrameClass hO sem

/-- Under the standard temporal interpretation, non-totality is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_standard_nonTotality_minimalOrderFrameClass_iff
    {V : Type*} {O : OrderType} :
    IsDefinableIn .standard V .nonTotality (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO :=
  isDefinableIn_nonTotality_minimalOrderFrameClass_iff

variable {V : Type*} [Nonempty V]

/-- Under either temporal interpretation, totality is definable in the minimal frame class
$\mathsf{O}^2$ iff $\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_totality_minimalOrderFrameClass_iff {sem : TemporalSem} {O : OrderType} :
    IsDefinableIn sem V .totality (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | LO => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE => exact False.elim (not_isDefinableIn_totality_minimalOrderFrameClass (Or.inl rfl) h)
    | sPRE =>
        exact False.elim
          (not_isDefinableIn_totality_minimalOrderFrameClass (Or.inr (Or.inl rfl)) h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_totality_minimalOrderFrameClass (Or.inr (Or.inr rfl)) h)
  · exact isDefinableIn_totality_minimalOrderFrameClass

/-- Under the standard temporal interpretation, totality is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_standard_totality_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .standard V .totality (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO :=
  isDefinableIn_totality_minimalOrderFrameClass_iff

/-- Under either temporal interpretation, surjectivity is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_surjectivity_minimalOrderFrameClass_iff {sem : TemporalSem} {O : OrderType} :
    IsDefinableIn sem V .surjectivity (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | LO => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE =>
        exact False.elim (not_isDefinableIn_surjectivity_minimalOrderFrameClass (Or.inl rfl) h)
    | sPRE =>
        exact False.elim
          (not_isDefinableIn_surjectivity_minimalOrderFrameClass (Or.inr (Or.inl rfl)) h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_surjectivity_minimalOrderFrameClass (Or.inr (Or.inr rfl)) h)
  · exact isDefinableIn_surjectivity_minimalOrderFrameClass

/-- Under the standard temporal interpretation, surjectivity is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_standard_surjectivity_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .standard V .surjectivity (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO :=
  isDefinableIn_surjectivity_minimalOrderFrameClass_iff

/-- Under either temporal interpretation, constancy is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_constancy_minimalOrderFrameClass_iff {sem : TemporalSem} {O : OrderType} :
    IsDefinableIn sem V .constancy (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | LO => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE =>
        exact False.elim
          (not_isDefinableIn_constancy_minimalOrderFrameClass (Or.inl rfl) sem V h)
    | sPRE =>
        exact False.elim
          (not_isDefinableIn_constancy_minimalOrderFrameClass (Or.inr (Or.inl rfl)) sem V h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_constancy_minimalOrderFrameClass (Or.inr (Or.inr rfl)) sem V h)
  · intro hO
    exact isDefinableIn_constancy_minimalOrderFrameClass hO sem

/-- Under the standard temporal interpretation, constancy is definable in $\mathsf{O}^2$ iff
$\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_standard_constancy_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .standard V .constancy (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO :=
  isDefinableIn_constancy_minimalOrderFrameClass_iff

/-- Under the standard temporal interpretation, injectivity is definable in $\mathsf{O}^2$ iff
$\mathsf{O} = \mathsf{sLO}$. -/
theorem isDefinableIn_standard_injectivity_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .standard V .injectivity (minimalOrderFrameClass.{u} O) ↔ O = .sLO := by
  constructor
  · intro h
    cases O with
    | sLO => rfl
    | LO => exact False.elim (not_isDefinableIn_standard_injectivity_minimalOrderFrameClass_LO V h)
    | PRE =>
        exact False.elim
          (not_isDefinableIn_injectivity_minimalOrderFrameClass (Or.inl rfl) .standard V h)
    | sPRE =>
        exact False.elim
          (not_isDefinableIn_injectivity_minimalOrderFrameClass
            (Or.inr (Or.inl rfl)) .standard V h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_injectivity_minimalOrderFrameClass
            (Or.inr (Or.inr rfl)) .standard V h)
  · rintro rfl
    exact isDefinableIn_injectivity_minimalOrderFrameClass_standard

/-- Under the standard temporal interpretation, strict monotonicity is definable in $\mathsf{O}^2$
iff $\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .standard V .strictMonotonicity (minimalOrderFrameClass.{u} O) ↔
      O = .sPRE ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | sPRE => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE =>
        exact False.elim
          (not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass (Or.inl rfl) V h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass
            (Or.inr (Or.inl rfl)) V h)
    | LO =>
        exact False.elim
          (not_isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass
            (Or.inr (Or.inr rfl)) V h)
  · exact isDefinableIn_strictMonotonicity_minimalOrderFrameClass_standard

/-- Under the standard temporal interpretation, strict antitonicity is definable in $\mathsf{O}^2$
iff $\mathsf{O} \in \{\mathsf{sPRE}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .standard V .strictAntitonicity (minimalOrderFrameClass.{u} O) ↔
      O = .sPRE ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | sPRE => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE =>
        exact False.elim
          (not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass (Or.inl rfl) V h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass
            (Or.inr (Or.inl rfl)) V h)
    | LO =>
        exact False.elim
          (not_isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass
            (Or.inr (Or.inr rfl)) V h)
  · exact isDefinableIn_strictAntitonicity_minimalOrderFrameClass_standard

/-- Complete classification of functional property definability over minimal frames $\mathsf{O}^2$
under the standard temporal interpretation ($G, H$). -/
theorem isDefinableIn_standard_minimalOrderFrameClass_iff {P : FuncProp} {O : OrderType} :
    IsDefinableIn .standard V P (minimalOrderFrameClass.{u} O) ↔
      P.IsMinimalDefinableStandard O := by
  cases P with
  | totality => exact isDefinableIn_standard_totality_minimalOrderFrameClass_iff
  | nonTotality => exact isDefinableIn_standard_nonTotality_minimalOrderFrameClass_iff
  | injectivity => exact isDefinableIn_standard_injectivity_minimalOrderFrameClass_iff
  | surjectivity => exact isDefinableIn_standard_surjectivity_minimalOrderFrameClass_iff
  | monotonicity =>
      exact iff_true_intro (isDefinableIn_monotonicity_minimalOrderFrameClass O .standard)
  | strictMonotonicity => exact isDefinableIn_standard_strictMonotonicity_minimalOrderFrameClass_iff
  | antitonicity =>
      exact iff_true_intro (isDefinableIn_antitonicity_minimalOrderFrameClass O .standard)
  | strictAntitonicity => exact isDefinableIn_standard_strictAntitonicity_minimalOrderFrameClass_iff
  | constancy => exact isDefinableIn_standard_constancy_minimalOrderFrameClass_iff

end StandardMinimalClassification

/-! ### Section 4.2: Definability Improvements under Strict Temporal Semantics -/

section StrictMinimalClassification

variable {V : Type*}

/-- Over minimal frames in non-linear order types $\mathsf{O} \in \{\mathsf{PRE}, \mathsf{sPRE},
\mathsf{PO}\}$, totality, non-totality, injectivity, surjectivity, and constancy remain undefinable
under the strict temporal interpretation ($G^\ast, H^\ast$). -/
theorem not_isDefinableIn_strict_minimalOrderFrameClass_nonlinear {P : FuncProp} {O : OrderType}
    (hP : P = .totality ∨ P = .nonTotality ∨ P = .injectivity ∨ P = .surjectivity ∨ P = .constancy)
    (hO : O = .PRE ∨ O = .sPRE ∨ O = .PO) :
    ¬ IsDefinableIn .strict V P (minimalOrderFrameClass.{u} O) := by
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact not_isDefinableIn_totality_minimalOrderFrameClass hO
  · exact not_isDefinableIn_nonTotality_minimalOrderFrameClass hO
  · exact not_isDefinableIn_injectivity_minimalOrderFrameClass hO .strict V
  · exact not_isDefinableIn_surjectivity_minimalOrderFrameClass hO
  · exact not_isDefinableIn_constancy_minimalOrderFrameClass hO .strict V

variable [Nonempty V]

/-- Under the strict temporal interpretation ($G^\ast, H^\ast$), injectivity is definable in
$\mathsf{O}^2$ iff $\mathsf{O} \in \{\mathsf{LO}, \mathsf{sLO}\}$. -/
theorem isDefinableIn_strict_injectivity_minimalOrderFrameClass_iff {O : OrderType} :
    IsDefinableIn .strict V .injectivity (minimalOrderFrameClass.{u} O) ↔ O = .LO ∨ O = .sLO := by
  constructor
  · intro h
    cases O with
    | LO => exact Or.inl rfl
    | sLO => exact Or.inr rfl
    | PRE =>
        exact False.elim
          (not_isDefinableIn_injectivity_minimalOrderFrameClass (Or.inl rfl) .strict V h)
    | sPRE =>
        exact False.elim
          (not_isDefinableIn_injectivity_minimalOrderFrameClass
            (Or.inr (Or.inl rfl)) .strict V h)
    | PO =>
        exact False.elim
          (not_isDefinableIn_injectivity_minimalOrderFrameClass
            (Or.inr (Or.inr rfl)) .strict V h)
  · exact isDefinableIn_injectivity_minimalOrderFrameClass_strict

/-- Persistence of (un)definability over minimal frames when switching from $(G, H)$ to
$(G^\ast, H^\ast)$: for totality, non-totality, surjectivity, monotonicity, antitonicity, and
constancy, definability in $\mathsf{O}^2$ under `.strict` coincides with `.standard`. -/
theorem isDefinableIn_strict_prop_persistence
    {P : FuncProp} {O : OrderType}
    (hP : P = .totality ∨ P = .nonTotality ∨ P = .surjectivity ∨ P = .monotonicity ∨
      P = .antitonicity ∨ P = .constancy) :
    IsDefinableIn .strict V P (minimalOrderFrameClass.{u} O) ↔
      IsDefinableIn .standard V P (minimalOrderFrameClass.{u} O) := by
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isDefinableIn_totality_minimalOrderFrameClass_iff.trans
      isDefinableIn_totality_minimalOrderFrameClass_iff.symm
  · exact isDefinableIn_nonTotality_minimalOrderFrameClass_iff.trans
      isDefinableIn_nonTotality_minimalOrderFrameClass_iff.symm
  · exact isDefinableIn_surjectivity_minimalOrderFrameClass_iff.trans
      isDefinableIn_surjectivity_minimalOrderFrameClass_iff.symm
  · exact iff_of_true (isDefinableIn_monotonicity_minimalOrderFrameClass O .strict)
      (isDefinableIn_monotonicity_minimalOrderFrameClass O .standard)
  · exact iff_of_true (isDefinableIn_antitonicity_minimalOrderFrameClass O .strict)
      (isDefinableIn_antitonicity_minimalOrderFrameClass O .standard)
  · exact isDefinableIn_constancy_minimalOrderFrameClass_iff.trans
      isDefinableIn_constancy_minimalOrderFrameClass_iff.symm

/-- Complete classification of functional property definability over minimal frames $\mathsf{O}^2$
under the strict temporal interpretation ($G^\ast, H^\ast$). -/
theorem isDefinableIn_strict_minimalOrderFrameClass_iff {P : FuncProp} {O : OrderType} :
    IsDefinableIn .strict V P (minimalOrderFrameClass.{u} O) ↔
      P.IsMinimalDefinableStrict O := by
  cases P with
  | totality => exact isDefinableIn_totality_minimalOrderFrameClass_iff
  | nonTotality => exact isDefinableIn_nonTotality_minimalOrderFrameClass_iff
  | injectivity => exact isDefinableIn_strict_injectivity_minimalOrderFrameClass_iff
  | surjectivity => exact isDefinableIn_surjectivity_minimalOrderFrameClass_iff
  | monotonicity =>
      exact iff_true_intro (isDefinableIn_monotonicity_minimalOrderFrameClass O .strict)
  | strictMonotonicity =>
      exact iff_true_intro (isDefinableIn_strictMonotonicity_minimalOrderFrameClass_strict O)
  | antitonicity =>
      exact iff_true_intro (isDefinableIn_antitonicity_minimalOrderFrameClass O .strict)
  | strictAntitonicity =>
      exact iff_true_intro (isDefinableIn_strictAntitonicity_minimalOrderFrameClass_strict O)
  | constancy => exact isDefinableIn_constancy_minimalOrderFrameClass_iff

/-- Unified classification of functional property definability over minimal frames $\mathsf{O}^2$
for both the standard and strict temporal interpretations. -/
theorem isDefinableIn_minimalOrderFrameClass_iff
    {sem : TemporalSem} {P : FuncProp} {O : OrderType} :
    IsDefinableIn sem V P (minimalOrderFrameClass.{u} O) ↔
      P.IsMinimalDefinable sem O := by
  cases sem
  · exact isDefinableIn_standard_minimalOrderFrameClass_iff
  · exact isDefinableIn_strict_minimalOrderFrameClass_iff

/-- Whenever a functional property $P$ is definable in the minimal frame class $\mathsf{O}^2$,
it is defined by a single formula $A \in L_{T\times W}$ of functional modal depth at most $1$. -/
theorem exists_singleFormula_modalDepth_le_one_of_isDefinableIn_minimal
    {sem : TemporalSem} {P : FuncProp} {O : OrderType}
    (hdef : IsDefinableIn sem V P (minimalOrderFrameClass.{u} O)) :
    ∃ A : Formula V, A.modalDepth ≤ 1 ∧
      SingleFormulaDefinesPropIn sem A P (minimalOrderFrameClass.{u} O) := by
  obtain ⟨p⟩ := ‹Nonempty V›
  have hpat := isDefinableIn_minimalOrderFrameClass_iff.mp hdef
  cases sem with
  | standard =>
      cases P with
      | totality =>
          exact ⟨Formula.formTot p, by simp,
            singleFormulaDefinesPropIn_totality_minimalOrderFrameClass hpat .standard p⟩
      | nonTotality =>
          exact ⟨Formula.formNtot2, by simp,
            singleFormulaDefinesPropIn_nonTotality_minimalOrderFrameClass hpat .standard⟩
      | injectivity =>
          cases hpat
          exact ⟨Formula.formInj2 p, by simp,
            singleFormulaDefinesPropIn_injectivity_minimalOrderFrameClass_standard p⟩
      | surjectivity =>
          exact ⟨Formula.formSurj p, by simp,
            singleFormulaDefinesPropIn_surjectivity_minimalOrderFrameClass hpat .standard p⟩
      | monotonicity =>
          cases O with
          | PRE =>
              exact ⟨Formula.formInc2 p, by simp,
                singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_refl
                  (Or.inl rfl) p⟩
          | PO =>
              exact ⟨Formula.formInc2 p, by simp,
                singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_refl
                  (Or.inr (Or.inl rfl)) p⟩
          | LO =>
              exact ⟨Formula.formInc2 p, by simp,
                singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_refl
                  (Or.inr (Or.inr rfl)) p⟩
          | sPRE =>
              exact ⟨Formula.formInc2Strict p, by simp,
                singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_irrefl
                  (Or.inl rfl) p⟩
          | sLO =>
              exact ⟨Formula.formInc2Strict p, by simp,
                singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_irrefl
                  (Or.inr rfl) p⟩
      | strictMonotonicity =>
          exact ⟨Formula.formInc2 p, by simp,
            singleFormulaDefinesPropIn_strictMonotonicity_minimalOrderFrameClass_standard hpat p⟩
      | antitonicity =>
          cases O with
          | PRE =>
              exact ⟨Formula.formDec2 p, by simp,
                singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_refl
                  (Or.inl rfl) p⟩
          | PO =>
              exact ⟨Formula.formDec2 p, by simp,
                singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_refl
                  (Or.inr (Or.inl rfl)) p⟩
          | LO =>
              exact ⟨Formula.formDec2 p, by simp,
                singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_refl
                  (Or.inr (Or.inr rfl)) p⟩
          | sPRE =>
              exact ⟨Formula.formDec2Strict p, by simp,
                singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_irrefl
                  (Or.inl rfl) p⟩
          | sLO =>
              exact ⟨Formula.formDec2Strict p, by simp,
                singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_irrefl
                  (Or.inr rfl) p⟩
      | strictAntitonicity =>
          exact ⟨Formula.formDec2 p, by simp,
            singleFormulaDefinesPropIn_strictAntitonicity_minimalOrderFrameClass_standard hpat p⟩
      | constancy =>
          exact ⟨Formula.formCon2 p, by simp,
            singleFormulaDefinesPropIn_constancy_minimalOrderFrameClass hpat .standard p⟩
  | strict =>
      cases P with
      | totality =>
          exact ⟨Formula.formTot p, by simp,
            singleFormulaDefinesPropIn_totality_minimalOrderFrameClass hpat .strict p⟩
      | nonTotality =>
          exact ⟨Formula.formNtot2, by simp,
            singleFormulaDefinesPropIn_nonTotality_minimalOrderFrameClass hpat .strict⟩
      | injectivity =>
          exact ⟨Formula.formInj2 p, by simp,
            singleFormulaDefinesPropIn_injectivity_minimalOrderFrameClass_strict hpat p⟩
      | surjectivity =>
          exact ⟨Formula.formSurj p, by simp,
            singleFormulaDefinesPropIn_surjectivity_minimalOrderFrameClass hpat .strict p⟩
      | monotonicity =>
          exact ⟨Formula.formInc2Strict p, by simp,
            singleFormulaDefinesPropIn_monotonicity_minimalOrderFrameClass_strict O p⟩
      | strictMonotonicity =>
          exact ⟨Formula.formInc2 p, by simp,
            singleFormulaDefinesPropIn_strictMonotonicity_minimalOrderFrameClass_strict O p⟩
      | antitonicity =>
          exact ⟨Formula.formDec2Strict p, by simp,
            singleFormulaDefinesPropIn_antitonicity_minimalOrderFrameClass_strict O p⟩
      | strictAntitonicity =>
          exact ⟨Formula.formDec2 p, by simp,
            singleFormulaDefinesPropIn_strictAntitonicity_minimalOrderFrameClass_strict O p⟩
      | constancy =>
          exact ⟨Formula.formCon2 p, by simp,
            singleFormulaDefinesPropIn_constancy_minimalOrderFrameClass hpat .strict p⟩

end StrictMinimalClassification

end Papers.arxiv_2607_01110
