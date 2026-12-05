module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.IntegerLShaped

/-!
# General Bilevel Integer Programs and Lexicographic IBBD Subproblem (`arXiv:2604.01018`)

Formalizes the general bilevel integer programming model, master relaxation, Benders feasibility
cuts, and lexicographic aggregated subproblem of infeasibility-based Benders decomposition (IBBD)
from Definition `\label{def:ibbd}` and Appendix A of Kyungduk
Moon, Kangbok Lee, and Loïc Paulevé, *A Bilevel Integer Programming Approach for the Synchronous
Attractor Control Problem* (`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **General bilevel IP model and feasibility**: `BilevelIP`, `BilevelIP.IsLowerFeasible`,
  `BilevelIP.IsLowerOptimal`, `BilevelIP.IsCouplingFeasible`,
  `BilevelIP.IsUpperConstraintFeasible`, `BilevelIP.IsFeasible`, `BilevelIP.IsUpperFeasible`,
  `BilevelIP.IsMasterFeasible`, `BilevelIP.IsBendersCut`,
  `BilevelIP.isMasterFeasible_of_isUpperFeasible`,
  `BilevelIP.isMinOn_of_isMasterFeasible_of_isUpperFeasible`.
- **Lexicographic aggregated subproblem**: `BilevelIP.IsSubproblemFeasible`,
  `BilevelIP.IsSubproblemLexOptimal`, `BilevelIP.isSubproblemLexOptimal_iff`,
  `BilevelIP.not_isUpperFeasible_of_isSubproblemLexOptimal_pos`,
  `BilevelIP.isFeasible_of_isSubproblemLexOptimal_zero`,
  `BilevelIP.isUpperFeasible_of_isSubproblemLexOptimal_zero`,
  `BilevelIP.exists_isSubproblemLexOptimal_of_finite`,
  `BilevelIP.isUpperFeasible_iff_exists_isSubproblemLexOptimal_zero`.

## Source correspondence

Corresponds to `ijoc_main.tex` (`arXiv:2604.01018`):

- Definition `\label{def:ibbd}` (lines 775–786): master problem relaxation (i) and lexicographic
  aggregated subproblem (ii).
- Appendix A `\label{appendix:general-ibbd}` (lines 1699–1736), including
  `\label{eq:bilevel-example-obj}`, and
  `\label{eq:bilevel-example-domain}`: `BilevelIP`, feasibility and optimality predicates,
  `IsSubproblemFeasible`, `IsSubproblemLexOptimal`, `isSubproblemLexOptimal_iff`,
  `not_isUpperFeasible_of_isSubproblemLexOptimal_pos`,
  `isFeasible_of_isSubproblemLexOptimal_zero`, and `exists_isSubproblemLexOptimal_of_finite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

namespace IBBD

open scoped Matrix

/-! ### 1. General bilevel IP model, master relaxation, and Benders feasibility cuts -/

/-- General bilevel integer program with upper-level objective `cW ⬝ᵥ w`, upper-level-only
constraints `A *ᵥ w ≤ a`, coupling constraints `Bw *ᵥ w + Bz *ᵥ z ≤ b`, lower-level optimization
over `{z ∈ Z | Dw *ᵥ w + Dz *ᵥ z ≤ d}` minimizing `cZ ⬝ᵥ z`, and domain sets `W` and `Z`. -/
@[ext]
structure BilevelIP (m₁ m₂ m₃ n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂] where
  /-- Upper-level objective cost vector. -/
  cW : n₁ → ℝ
  /-- Lower-level objective cost vector. -/
  cZ : n₂ → ℝ
  /-- Upper-level-only constraint matrix. -/
  A : Matrix m₁ n₁ ℝ
  /-- Upper-level-only constraint right-hand side vector. -/
  a : m₁ → ℝ
  /-- Coupling constraint matrix for upper-level variables. -/
  Bw : Matrix m₂ n₁ ℝ
  /-- Coupling constraint matrix for lower-level variables. -/
  Bz : Matrix m₂ n₂ ℝ
  /-- Coupling constraint right-hand side vector. -/
  b : m₂ → ℝ
  /-- Lower-level constraint matrix for upper-level variables. -/
  Dw : Matrix m₃ n₁ ℝ
  /-- Lower-level constraint matrix for lower-level variables. -/
  Dz : Matrix m₃ n₂ ℝ
  /-- Lower-level constraint right-hand side vector. -/
  d : m₃ → ℝ
  /-- Domain set for upper-level variables. -/
  W : Set (n₁ → ℝ)
  /-- Domain set for lower-level variables. -/
  Z : Set (n₂ → ℝ)

namespace BilevelIP

section ModelAndFeasibility

variable {m₁ m₂ m₃ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Lower-level feasibility of `z` given upper-level decision `w`: `z ∈ P.Z` and
`P.Dw *ᵥ w + P.Dz *ᵥ z ≤ P.d` coordinatewise. -/
def IsLowerFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) : Prop :=
  z ∈ P.Z ∧ ∀ i, (P.Dw *ᵥ w + P.Dz *ᵥ z) i ≤ P.d i

lemma isLowerFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) :
    P.IsLowerFeasible w z = (z ∈ P.Z ∧ ∀ i, (P.Dw *ᵥ w + P.Dz *ᵥ z) i ≤ P.d i) := rfl

@[simp, grind =]
lemma isLowerFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ} :
    P.IsLowerFeasible w z ↔ z ∈ P.Z ∧ ∀ i, (P.Dw *ᵥ w + P.Dz *ᵥ z) i ≤ P.d i := Iff.rfl

/-- Lower-level optimality of `z` given upper-level decision `w`: `z` is lower-level feasible and
attains the minimum of `P.cZ ⬝ᵥ ·` among all lower-level feasible decisions. -/
def IsLowerOptimal (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) : Prop :=
  P.IsLowerFeasible w z ∧ ∀ z', P.IsLowerFeasible w z' → (P.cZ ⬝ᵥ z) ≤ (P.cZ ⬝ᵥ z')

lemma isLowerOptimal_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) :
    P.IsLowerOptimal w z =
      (P.IsLowerFeasible w z ∧ ∀ z', P.IsLowerFeasible w z' → (P.cZ ⬝ᵥ z) ≤ (P.cZ ⬝ᵥ z')) := rfl

@[simp, grind =]
lemma isLowerOptimal_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ} :
    P.IsLowerOptimal w z ↔
      P.IsLowerFeasible w z ∧ ∀ z', P.IsLowerFeasible w z' → (P.cZ ⬝ᵥ z) ≤ (P.cZ ⬝ᵥ z') :=
  Iff.rfl

/-- Satisfaction of the coupling constraints `P.Bw *ᵥ w + P.Bz *ᵥ z ≤ P.b` coordinatewise. -/
def IsCouplingFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) : Prop :=
  ∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i

lemma isCouplingFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) :
    P.IsCouplingFeasible w z = (∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i) := rfl

@[simp, grind =]
lemma isCouplingFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ} :
    P.IsCouplingFeasible w z ↔ ∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i := Iff.rfl

/-- Satisfaction of the upper-level-only constraints `w ∈ P.W` and `P.A *ᵥ w ≤ P.a`
coordinatewise. -/
def IsUpperConstraintFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) : Prop :=
  w ∈ P.W ∧ ∀ i, (P.A *ᵥ w) i ≤ P.a i

lemma isUpperConstraintFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) :
    P.IsUpperConstraintFeasible w = (w ∈ P.W ∧ ∀ i, (P.A *ᵥ w) i ≤ P.a i) := rfl

@[simp, grind =]
lemma isUpperConstraintFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} :
    P.IsUpperConstraintFeasible w ↔ w ∈ P.W ∧ ∀ i, (P.A *ᵥ w) i ≤ P.a i := Iff.rfl

/-- Joint bilevel feasibility of `(w, z)`: `w` satisfies the upper-level-only constraints, `(w, z)`
satisfies the coupling constraints, and `z` is optimal for the lower-level problem given `w`. -/
def IsFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) : Prop :=
  P.IsUpperConstraintFeasible w ∧ P.IsCouplingFeasible w z ∧ P.IsLowerOptimal w z

lemma isFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ) :
    P.IsFeasible w z =
      (P.IsUpperConstraintFeasible w ∧ P.IsCouplingFeasible w z ∧ P.IsLowerOptimal w z) := rfl

@[simp, grind =]
lemma isFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ} :
    P.IsFeasible w z ↔
      P.IsUpperConstraintFeasible w ∧ P.IsCouplingFeasible w z ∧ P.IsLowerOptimal w z := Iff.rfl

/-- Upper-level bilevel feasibility of `w`: there exists a lower-level decision `z` such that
`(w, z)` is bilevel feasible. -/
def IsUpperFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) : Prop :=
  ∃ z, P.IsFeasible w z

lemma isUpperFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) :
    P.IsUpperFeasible w = (∃ z, P.IsFeasible w z) := rfl

@[simp, grind =]
lemma isUpperFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} :
    P.IsUpperFeasible w ↔ ∃ z, P.IsFeasible w z := Iff.rfl

/-- Master-problem feasibility of `w` under accumulated feasibility cuts `cuts : Set (n₁ → ℝ)`. -/
def IsMasterFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (cuts : Set (n₁ → ℝ))
    (w : n₁ → ℝ) : Prop :=
  P.IsUpperConstraintFeasible w ∧ w ∈ cuts

lemma isMasterFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (cuts : Set (n₁ → ℝ))
    (w : n₁ → ℝ) :
    P.IsMasterFeasible cuts w = (P.IsUpperConstraintFeasible w ∧ w ∈ cuts) := rfl

@[simp, grind =]
lemma isMasterFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {cuts : Set (n₁ → ℝ)}
    {w : n₁ → ℝ} :
    P.IsMasterFeasible cuts w ↔ P.IsUpperConstraintFeasible w ∧ w ∈ cuts := Iff.rfl

/-- Validity of a Benders feasibility cut `C : Set (n₁ → ℝ)`: every upper-level bilevel
feasible decision `w` belongs to `C`. -/
def IsBendersCut (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (C : Set (n₁ → ℝ)) : Prop :=
  ∀ w, P.IsUpperFeasible w → w ∈ C

lemma isBendersCut_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (C : Set (n₁ → ℝ)) :
    P.IsBendersCut C = (∀ w, P.IsUpperFeasible w → w ∈ C) := rfl

@[simp, grind =]
lemma isBendersCut_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {C : Set (n₁ → ℝ)} :
    P.IsBendersCut C ↔ ∀ w, P.IsUpperFeasible w → w ∈ C := Iff.rfl

/-- Every upper-level bilevel feasible decision satisfies the upper-level-only constraints. -/
theorem IsUpperFeasible.isUpperConstraintFeasible {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {w : n₁ → ℝ} (hw : P.IsUpperFeasible w) :
    P.IsUpperConstraintFeasible w :=
  let ⟨_, hz⟩ := hw
  hz.1

/-- If `cuts` is a valid Benders feasibility cut set, every upper-level bilevel feasible decision
is master feasible under `cuts`. -/
theorem isMasterFeasible_of_isUpperFeasible {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {cuts : Set (n₁ → ℝ)} (hCuts : P.IsBendersCut cuts) {w : n₁ → ℝ}
    (hw : P.IsUpperFeasible w) :
    P.IsMasterFeasible cuts w :=
  ⟨hw.isUpperConstraintFeasible, hCuts w hw⟩

/-- An arbitrary intersection of valid Benders feasibility cuts is a valid Benders feasibility
cut. -/
theorem isBendersCut_iInter {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {ι : Type*}
    {C : ι → Set (n₁ → ℝ)} (hC : ∀ i, P.IsBendersCut (C i)) :
    P.IsBendersCut (⋂ i, C i) :=
  fun w hw ↦ Set.mem_iInter.mpr fun i ↦ hC i w hw

/-- The singleton complement `{w}ᶜ` excluding an infeasible candidate `w` is a valid Benders
feasibility cut. -/
theorem isBendersCut_compl_singleton_of_not_isUpperFeasible {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {w : n₁ → ℝ} (hNot : ¬ P.IsUpperFeasible w) :
    P.IsBendersCut ({w}ᶜ) :=
  fun _ hw' hEq ↦ hNot ((Set.mem_singleton_iff.mp hEq) ▸ hw')

/-- If `w` minimizes the upper-level objective over the master feasible set under valid Benders
cuts `cuts`, then `w` globally minimizes the upper-level objective over all upper-level bilevel
feasible decisions. -/
theorem isMinOn_of_isMasterFeasible_of_isUpperFeasible {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {cuts : Set (n₁ → ℝ)} (hCuts : P.IsBendersCut cuts) {w : n₁ → ℝ}
    (hMin : IsMinOn (fun x ↦ P.cW ⬝ᵥ x) {x | P.IsMasterFeasible cuts x} w) :
    IsMinOn (fun x ↦ P.cW ⬝ᵥ x) {x | P.IsUpperFeasible x} w :=
  fun _ hx ↦ hMin (isMasterFeasible_of_isUpperFeasible hCuts hx)

/-- If the master problem under valid Benders cuts `cuts` has no feasible solution, then the
bilevel program has no upper-level feasible solution. -/
theorem not_exists_isUpperFeasible_of_isEmpty_isMasterFeasible {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {cuts : Set (n₁ → ℝ)} (hCuts : P.IsBendersCut cuts)
    (hEmpty : ¬ ∃ w, P.IsMasterFeasible cuts w) :
    ¬ ∃ w, P.IsUpperFeasible w :=
  fun ⟨w, hw⟩ ↦ hEmpty ⟨w, isMasterFeasible_of_isUpperFeasible hCuts hw⟩

end ModelAndFeasibility

/-! ### 2. Lexicographic aggregated IBBD subproblem -/

section AggregatedSubproblem

variable {m₁ m₂ m₃ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Feasibility of `(z, Δ)` in the aggregated IBBD subproblem for candidate `w`: `z` is
lower-level feasible, `0 ≤ Δ`, and `P.Bw *ᵥ w + P.Bz *ᵥ z ≤ P.b + Δ · 1` coordinatewise. -/
def IsSubproblemFeasible (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ)
    (Δ : ℝ) : Prop :=
  P.IsLowerFeasible w z ∧ 0 ≤ Δ ∧ ∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i + Δ

lemma isSubproblemFeasible_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ)
    (Δ : ℝ) :
    P.IsSubproblemFeasible w z Δ =
      (P.IsLowerFeasible w z ∧ 0 ≤ Δ ∧ ∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i + Δ) := rfl

@[simp, grind =]
lemma isSubproblemFeasible_iff {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ}
    {Δ : ℝ} :
    P.IsSubproblemFeasible w z Δ ↔
      P.IsLowerFeasible w z ∧ 0 ≤ Δ ∧ ∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i + Δ := Iff.rfl

/-- Lexicographic optimality of `(z, Δ)` in the aggregated IBBD subproblem for candidate `w`,
minimizing `(P.cZ ⬝ᵥ z, Δ)` lexicographically over `IsSubproblemFeasible`. -/
def IsSubproblemLexOptimal (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ)
    (Δ : ℝ) : Prop :=
  P.IsSubproblemFeasible w z Δ ∧
    ∀ z' Δ', P.IsSubproblemFeasible w z' Δ' →
      (P.cZ ⬝ᵥ z < P.cZ ⬝ᵥ z' ∨ (P.cZ ⬝ᵥ z = P.cZ ⬝ᵥ z' ∧ Δ ≤ Δ'))

lemma isSubproblemLexOptimal_def (P : BilevelIP m₁ m₂ m₃ n₁ n₂) (w : n₁ → ℝ) (z : n₂ → ℝ)
    (Δ : ℝ) :
    P.IsSubproblemLexOptimal w z Δ =
      (P.IsSubproblemFeasible w z Δ ∧
        ∀ z' Δ', P.IsSubproblemFeasible w z' Δ' →
          (P.cZ ⬝ᵥ z < P.cZ ⬝ᵥ z' ∨ (P.cZ ⬝ᵥ z = P.cZ ⬝ᵥ z' ∧ Δ ≤ Δ'))) := rfl

@[simp, grind =]
lemma isSubproblemLexOptimal_iff_lex {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ}
    {Δ : ℝ} :
    P.IsSubproblemLexOptimal w z Δ ↔
      P.IsSubproblemFeasible w z Δ ∧
        ∀ z' Δ', P.IsSubproblemFeasible w z' Δ' →
          (P.cZ ⬝ᵥ z < P.cZ ⬝ᵥ z' ∨ (P.cZ ⬝ᵥ z = P.cZ ⬝ᵥ z' ∧ Δ ≤ Δ')) := Iff.rfl

private noncomputable def couplingSlackMax [Finite m₂] (P : BilevelIP m₁ m₂ m₃ n₁ n₂)
    (w : n₁ → ℝ) (z : n₂ → ℝ) : ℝ :=
  let s : Finset ℝ :=
    insert (0 : ℝ) (Set.finite_range (fun i : m₂ ↦ (P.Bw *ᵥ w + P.Bz *ᵥ z) i - P.b i)).toFinset
  s.max' (Finset.insert_nonempty _ _)

private lemma zero_le_couplingSlackMax [Finite m₂] (P : BilevelIP m₁ m₂ m₃ n₁ n₂)
    (w : n₁ → ℝ) (z : n₂ → ℝ) :
    0 ≤ couplingSlackMax P w z := by
  classical
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private lemma le_add_couplingSlackMax [Finite m₂] (P : BilevelIP m₁ m₂ m₃ n₁ n₂)
    (w : n₁ → ℝ) (z : n₂ → ℝ) (i : m₂) :
    (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i + couplingSlackMax P w z := by
  classical
  have hFin : (Set.range fun j : m₂ ↦ (P.Bw *ᵥ w + P.Bz *ᵥ z) j - P.b j).Finite :=
    Set.finite_range _
  have hMem :
      (P.Bw *ᵥ w + P.Bz *ᵥ z) i - P.b i ∈ insert (0 : ℝ) hFin.toFinset :=
    Finset.mem_insert_of_mem (hFin.mem_toFinset.mpr ⟨i, rfl⟩)
  have hLe := Finset.le_max' _ _ hMem
  change (P.Bw *ᵥ w + P.Bz *ᵥ z) i - P.b i ≤ couplingSlackMax P w z at hLe
  linarith

private lemma couplingSlackMax_le [Finite m₂] {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {w : n₁ → ℝ} {z : n₂ → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hCoup : ∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i + Δ) :
    couplingSlackMax P w z ≤ Δ := by
  classical
  refine Finset.max'_le _ _ _ fun r hr ↦ ?_
  rcases Finset.mem_insert.mp hr with rfl | hrImg
  · exact hΔ
  · rcases (Set.Finite.mem_toFinset _).mp hrImg with ⟨i, rfl⟩
    linarith [hCoup i]

/-- Characterization of lexicographic optimality in the aggregated IBBD subproblem when `m₂`
is finite: `(z, Δ)` is lexicographically optimal if and only if `z` is lower-level optimal and
`Δ` is the minimum nonnegative coupling slack over all lower-level optimal responses `z'`. -/
theorem isSubproblemLexOptimal_iff [Finite m₂] {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {w : n₁ → ℝ} {z : n₂ → ℝ} {Δ : ℝ} :
    P.IsSubproblemLexOptimal w z Δ ↔
      P.IsLowerOptimal w z ∧ 0 ≤ Δ ∧ (∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z) i ≤ P.b i + Δ) ∧
        ∀ z' Δ', P.IsLowerOptimal w z' → 0 ≤ Δ' →
          (∀ i, (P.Bw *ᵥ w + P.Bz *ᵥ z') i ≤ P.b i + Δ') → Δ ≤ Δ' := by
  constructor
  · rintro ⟨⟨hLowFeas, hΔ, hCoup⟩, hLex⟩
    have hLowOpt : P.IsLowerOptimal w z := by
      refine ⟨hLowFeas, fun z' hz' ↦ ?_⟩
      have hSub' : P.IsSubproblemFeasible w z' (couplingSlackMax P w z') :=
        ⟨hz', zero_le_couplingSlackMax P w z', le_add_couplingSlackMax P w z'⟩
      rcases hLex z' (couplingSlackMax P w z') hSub' with hLt | ⟨hEq, _⟩
      · exact hLt.le
      · exact hEq.le
    refine ⟨hLowOpt, hΔ, hCoup, fun z' Δ' hz'Opt hΔ' hCoup' ↦ ?_⟩
    have hSub' : P.IsSubproblemFeasible w z' Δ' := ⟨hz'Opt.1, hΔ', hCoup'⟩
    have hLe : P.cZ ⬝ᵥ z' ≤ P.cZ ⬝ᵥ z := hz'Opt.2 z hLowFeas
    rcases hLex z' Δ' hSub' with hLt | ⟨_, hΔLe⟩
    · exact False.elim (not_lt_of_ge hLe hLt)
    · exact hΔLe
  · rintro ⟨hLowOpt, hΔ, hCoup, hMin⟩
    refine ⟨⟨hLowOpt.1, hΔ, hCoup⟩, fun z' Δ' ⟨hz'Feas, hΔ', hCoup'⟩ ↦ ?_⟩
    rcases lt_or_eq_of_le (hLowOpt.2 z' hz'Feas) with hLt | hEq
    · exact Or.inl hLt
    · refine Or.inr ⟨hEq, hMin z' Δ' ⟨hz'Feas, fun z'' hz'' ↦ ?_⟩ hΔ' hCoup'⟩
      rw [← hEq]
      exact hLowOpt.2 z'' hz''

/-- If the lexicographic aggregated subproblem attains a strictly positive slack `0 < Δ` at
candidate `w`, then `w` is not upper-level bilevel feasible. -/
theorem not_isUpperFeasible_of_isSubproblemLexOptimal_pos {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {w : n₁ → ℝ} {z : n₂ → ℝ} {Δ : ℝ} (hLex : P.IsSubproblemLexOptimal w z Δ)
    (hPos : 0 < Δ) :
    ¬ P.IsUpperFeasible w := by
  rintro ⟨z', _, hCoup', hOpt'⟩
  have hSub' : P.IsSubproblemFeasible w z' 0 :=
    ⟨hOpt'.1, le_rfl, fun i ↦ by simpa only [add_zero] using hCoup' i⟩
  have hLe : P.cZ ⬝ᵥ z' ≤ P.cZ ⬝ᵥ z := hOpt'.2 z hLex.1.1
  rcases hLex.2 z' 0 hSub' with hLt | ⟨_, hΔLe⟩
  · exact not_lt_of_ge hLe hLt
  · linarith

/-- When `m₂` is finite, if `w` satisfies the upper-level-only constraints and `(z, 0)` is
lexicographically optimal for the aggregated subproblem at `w`, then `(w, z)` is bilevel
feasible. -/
theorem isFeasible_of_isSubproblemLexOptimal_zero [Finite m₂] {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    {w : n₁ → ℝ} {z : n₂ → ℝ} (hw : P.IsUpperConstraintFeasible w)
    (hLex : P.IsSubproblemLexOptimal w z 0) :
    P.IsFeasible w z := by
  have hChar := isSubproblemLexOptimal_iff.mp hLex
  refine ⟨hw, fun i ↦ ?_, hChar.1⟩
  simpa only [add_zero] using hChar.2.2.1 i

/-- When `m₂` is finite, if `w` satisfies the upper-level-only constraints and some `z` achieves
zero slack in the lexicographic aggregated subproblem at `w`, then `w` is upper-level bilevel
feasible. -/
theorem isUpperFeasible_of_isSubproblemLexOptimal_zero [Finite m₂]
    {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} {z : n₂ → ℝ}
    (hw : P.IsUpperConstraintFeasible w) (hLex : P.IsSubproblemLexOptimal w z 0) :
    P.IsUpperFeasible w :=
  ⟨z, isFeasible_of_isSubproblemLexOptimal_zero hw hLex⟩

/-- Existence of a lexicographically optimal solution `(z, Δ)` to the aggregated IBBD subproblem
when `m₂` is finite and the lower-level feasible set `{z | P.IsLowerFeasible w z}` is finite and
nonempty. -/
theorem exists_isSubproblemLexOptimal_of_finite [Finite m₂] (P : BilevelIP m₁ m₂ m₃ n₁ n₂)
    (w : n₁ → ℝ) (hFin : {z | P.IsLowerFeasible w z}.Finite)
    (hNe : {z | P.IsLowerFeasible w z}.Nonempty) :
    ∃ z Δ, P.IsSubproblemLexOptimal w z Δ := by
  classical
  rcases hNe with ⟨zInit, hzInit⟩
  obtain ⟨z₀, hz₀Mem, hz₀Min⟩ :=
    Finset.exists_min_image hFin.toFinset (fun z ↦ P.cZ ⬝ᵥ z) ⟨zInit, hFin.mem_toFinset.mpr hzInit⟩
  have hz₀Feas : P.IsLowerFeasible w z₀ := hFin.mem_toFinset.mp hz₀Mem
  let Sopt : Set (n₂ → ℝ) := {z | P.IsLowerOptimal w z}
  have hSoptSub : Sopt ⊆ {z | P.IsLowerFeasible w z} := fun _ hz ↦ hz.1
  have hSoptFin : Sopt.Finite := hFin.subset hSoptSub
  have hz₀Opt : z₀ ∈ Sopt := ⟨hz₀Feas, fun z' hz' ↦ hz₀Min z' (hFin.mem_toFinset.mpr hz')⟩
  obtain ⟨zStar, hzStarMem, hzStarMin⟩ := Finset.exists_min_image hSoptFin.toFinset
    (fun z ↦ couplingSlackMax P w z) ⟨z₀, hSoptFin.mem_toFinset.mpr hz₀Opt⟩
  have hzStarOpt : P.IsLowerOptimal w zStar := hSoptFin.mem_toFinset.mp hzStarMem
  refine ⟨zStar, couplingSlackMax P w zStar, isSubproblemLexOptimal_iff.mpr ?_⟩
  refine ⟨hzStarOpt, zero_le_couplingSlackMax P w zStar, le_add_couplingSlackMax P w zStar,
    fun z' Δ' hz'Opt hΔ' hCoup' ↦ ?_⟩
  exact le_trans (hzStarMin z' (hSoptFin.mem_toFinset.mpr hz'Opt)) (couplingSlackMax_le hΔ' hCoup')

/-- When `m₂` is finite, `{z | P.IsLowerFeasible w z}` is finite, and `w` satisfies the
upper-level-only constraints, `w` is upper-level bilevel feasible if and only if some lower-level
response `z` achieves zero slack in the lexicographic aggregated subproblem. -/
theorem isUpperFeasible_iff_exists_isSubproblemLexOptimal_zero [Finite m₂]
    {P : BilevelIP m₁ m₂ m₃ n₁ n₂} {w : n₁ → ℝ} (hw : P.IsUpperConstraintFeasible w)
    (hFin : {z | P.IsLowerFeasible w z}.Finite) :
    P.IsUpperFeasible w ↔ ∃ z, P.IsSubproblemLexOptimal w z 0 := by
  refine ⟨fun ⟨z₀, _, hCoup₀, hOpt₀⟩ ↦ ?_, fun ⟨z, hLex⟩ ↦
    isUpperFeasible_of_isSubproblemLexOptimal_zero hw hLex⟩
  obtain ⟨z, Δ, hLex⟩ :=
    exists_isSubproblemLexOptimal_of_finite P w hFin ⟨z₀, hOpt₀.1⟩
  have hChar := isSubproblemLexOptimal_iff.mp hLex
  have hΔLe : Δ ≤ 0 :=
    hChar.2.2.2 z₀ 0 hOpt₀ le_rfl fun i ↦ by simpa only [add_zero] using hCoup₀ i
  have hΔEq : Δ = 0 := le_antisymm hΔLe hChar.2.1
  exact ⟨z, hΔEq ▸ hLex⟩

end AggregatedSubproblem

end BilevelIP

end IBBD

end Papers.arxiv_2604_01018
