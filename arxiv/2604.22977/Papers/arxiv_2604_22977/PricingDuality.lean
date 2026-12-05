module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Dolatkhah, Hossein Hashemi Doulabi,
   Walter Rei, Michel Gendreau, "A Reinforcement-learning-based Column Generation Algorithm for
   Integrated Operating Room Planning and Scheduling", arXiv:2604.22977 (v1),
   https://arxiv.org/abs/2604.22977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22977.ColumnGeneration
public import Papers.arxiv_2604_22977.Reformulation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pricing Subproblem, LP Duality, and Convergence Bounds for Column Generation

Formalizes the linear programming dual of the column-generation master problem `M-CG`, weak LP
duality, column-generation stopping optimality, the multi-day pricing subproblem `S-CG` and its
daily decomposition, primal-dual convergence lower and upper bounds on three-index and four-index
IORPS schedules, a concrete multi-room counterexample to the literal parenthesized sign and room
summation in the published `S-CG` display equations, and a certified global LP optimality witness
on `twoRoomHospitalProblem`.

## Main declarations

- `Papers.arxiv_2604_22977.reducedCost`, `Papers.arxiv_2604_22977.reducedCost_eq_sum_x`,
  `Papers.arxiv_2604_22977.mcgDualObjective`, `Papers.arxiv_2604_22977.IsMCGDualFeasibleOn`
- `Papers.arxiv_2604_22977.mcgDualObjective_le_mcgObjective`,
  `Papers.arxiv_2604_22977.mcg_global_lp_optimal_of_pricing`
- `Papers.arxiv_2604_22977.scgObjective`, `Papers.arxiv_2604_22977.scgDayObjective`,
  `Papers.arxiv_2604_22977.sum_scgDayObjective_eq_scgObjective`,
  `Papers.arxiv_2604_22977.IsSCGFeasible`, `Papers.arxiv_2604_22977.IsSCGFeasible.dayPattern`,
  `Papers.arxiv_2604_22977.reducedCost_dayPattern`,
  `Papers.arxiv_2604_22977.exists_dayPattern_reducedCost_lt_zero`
- `Papers.arxiv_2604_22977.mcgDualObjective_le_pmiorpsObjective`,
  `Papers.arxiv_2604_22977.mcgDualObjective_le_miorpsObjective`,
  `Papers.arxiv_2604_22977.mcg_converged_bounds_pmiorps`,
  `Papers.arxiv_2604_22977.mcg_converged_bounds_miorps`,
  `Papers.arxiv_2604_22977.mcg_converged_sInf_sandwich`
- `Papers.arxiv_2604_22977.scgObjectiveLiteralEq38`,
  `Papers.arxiv_2604_22977.satisfiesLiteralEq39`,
  `Papers.arxiv_2604_22977.exists_literalEq38_eq39_discrepancy`,
  `Papers.arxiv_2604_22977.twoRoom_mcg_global_lp_optimal_witness`

## Source correspondence

- `main.tex` (`arXiv:2604.22977v1`), Section 6.1
  (`\label{CG_mathematical_model}`, Table `\ref{tab_3}`, Eqs. `\ref{Eq_34}`–`\ref{Eq_43}`):
  - LP dual of `M-CG` (`\ref{Eq_34}`–`\ref{Eq_37}`), reduced cost, weak duality, and stopping
    optimality: `reducedCost`, `mcgDualObjective`, `IsMCGDualFeasibleOn`,
    `mcgDualObjective_le_mcgObjective`, `mcg_global_lp_optimal_of_pricing`.
  - Pricing subproblem `S-CG` (`\ref{Eq_38}`–`\ref{Eq_43}`): `scgObjective`, `scgDayObjective`,
    `IsSCGFeasible`, `IsSCGFeasible.dayPattern`, `reducedCost_dayPattern`,
    `exists_dayPattern_reducedCost_lt_zero`.
  - Primal-dual convergence lower and upper bounds at column-generation termination:
    `mcgDualObjective_le_pmiorpsObjective`, `mcgDualObjective_le_miorpsObjective`,
    `mcg_converged_bounds_pmiorps`, `mcg_converged_bounds_miorps`, `mcg_converged_sInf_sandwich`.

## Formalization Notes

- `main.tex` (`arXiv:2604.22977v1`), Section 6.1, Eqs. `\ref{Eq_38}`
  and `\ref{Eq_39}`:
  1. In Eq. `\ref{Eq_38}`, the outer minus sign before the parenthesized dual block
     `-(∑_{i ∈ I₁} π¹_i (...) - ∑_{i ∈ I₂} π²_i (...) - ∑_{d ∈ D} π³_d)` flips the signs of the
     `π²_i` and `π³_d` terms upon expansion, whereas Eq. `\ref{Eq_43}` writes the intended
     distributed signs `- ∑_{i ∈ I₁} π¹_i (...) - ∑_{i ∈ I₂} π²_i (...) - ∑_{d ∈ D} π³_d ≤ 0`
     matching the LP dual of Eqs. `\ref{Eq_34}`–`\ref{Eq_37}`.
  2. In Eq. `\ref{Eq_39}`, the outer summation includes a vacuous room index `∑_{k ∈ K_d}` even
     though the summand `x_{idt}` carries no room index `k`, scaling the left-hand side by `|K_d|`
     whenever `|K_d| ≥ 2`.
  - Both discrepancies are formalized and refuted on `twoRoomHospitalProblem` in
    `exists_literalEq38_eq39_discrepancy`.
-/

@[expose] public section

namespace Papers.arxiv_2604_22977

open Optimization (IsBinary)

/-! ### Pricing Subproblem `S-CG` & LP Duality / Stopping Optimality -/

section PricingAndDuality

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Reduced cost `\bar{c}_p` of a daily schedule pattern `p` under dual variables `(π₁, π₂, π₃)`. -/
noncomputable def reducedCost (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (p : DailyPattern P) : ℝ :=
  patternCost P p - (∑ i ∈ P.mandatory with PatternCovers P p i, π₁ i) -
    (∑ i ∈ P.elective with PatternCovers P p i, π₂ i) - π₃ p.day

lemma reducedCost_def (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (p : DailyPattern P) :
    reducedCost P π₁ π₂ π₃ p = patternCost P p -
      (∑ i ∈ P.mandatory with PatternCovers P p i, π₁ i) -
      (∑ i ∈ P.elective with PatternCovers P p i, π₂ i) - π₃ p.day := rfl

private lemma sum_sub_filter_patternCovers {P : IORPSProblem ι σ δ ρ}
    (S : Finset ι) (hS : S ⊆ P.allSurgeries) (π : ι → ℝ) (p : DailyPattern P) :
    (∑ i ∈ S with PatternCovers P p i, π i) =
      ∑ i ∈ S with p.day ≤ P.dueDate i, π i * ∑ t ∈ P.startSlots i, p.x i t := by
  classical
  have h1 : (∑ i ∈ S with PatternCovers P p i, π i) =
      ∑ i ∈ S with p.day ≤ P.dueDate i, if PatternCovers P p i then π i else 0 := by
    simp only [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hcov : PatternCovers P p i
    · simp [hcov, hcov.day_le_dueDate]
    · simp [hcov]
  rw [h1]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [p.sum_startSlots_eq_ite (hS (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2]
  split_ifs <;> ring

/-- Explicit expression for `reducedCost` in terms of `p.x` and `p.y`. -/
theorem reducedCost_eq_sum_x (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (p : DailyPattern P) :
    reducedCost P π₁ π₂ π₃ p = P.orOpenCost * (p.y : ℝ) +
      (∑ i ∈ P.allSurgeries with p.day ≤ P.dueDate i,
        ∑ t ∈ P.startSlots i, P.surgeryCost i t * p.x i t) -
      (∑ i ∈ P.mandatory with p.day ≤ P.dueDate i, π₁ i * ∑ t ∈ P.startSlots i, p.x i t) -
      (∑ i ∈ P.elective with p.day ≤ P.dueDate i, π₂ i * ∑ t ∈ P.startSlots i, p.x i t) -
      π₃ p.day := by
  rw [reducedCost_def, patternCost_def,
    sum_sub_filter_patternCovers P.mandatory Finset.subset_union_left π₁ p,
    sum_sub_filter_patternCovers P.elective Finset.subset_union_right π₂ p]

/-- Objective function of the linear programming dual of `M-CG`. -/
def mcgDualObjective (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ) : ℝ :=
  (∑ i ∈ P.mandatory, π₁ i) + (∑ i ∈ P.elective, π₂ i) + (∑ d ∈ P.days, π₃ d)

lemma mcgDualObjective_def (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ) :
    mcgDualObjective P π₁ π₂ π₃ =
      (∑ i ∈ P.mandatory, π₁ i) + (∑ i ∈ P.elective, π₂ i) + (∑ d ∈ P.days, π₃ d) := rfl

/-- Dual feasibility predicate for the LP relaxation of `M-CG` restricted to column pool `J`. -/
structure IsMCGDualFeasibleOn (P : IORPSProblem ι σ δ ρ) (J : Finset (DailyPattern P))
    (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ) : Prop where
  /-- Nonnegativity `0 ≤ π¹_i` of dual multipliers for mandatory surgery coverage constraints. -/
  nonnegPi1 : ∀ i ∈ P.mandatory, 0 ≤ π₁ i
  /-- Nonnegativity `0 ≤ π²_i` of dual multipliers for elective surgery coverage constraints. -/
  nonnegPi2 : ∀ i ∈ P.elective, 0 ≤ π₂ i
  /-- Upper bound `π²_i ≤ c^{Pos}` from the elective postponement variable `z_i ≥ 0`. -/
  lePostponePi2 : ∀ i ∈ P.elective, π₂ i ≤ P.postponeCost
  /-- Nonpositivity `π³_d ≤ 0` of dual multipliers for daily single-pattern selection bounds. -/
  nonposPi3 : ∀ d ∈ P.days, π₃ d ≤ 0
  /-- Nonnegativity of reduced costs across all columns currently in the pool `J`. -/
  reducedCost_nonneg : ∀ j ∈ J, 0 ≤ reducedCost P π₁ π₂ π₃ j

/-- Lifting dual feasibility from `J₀` to any column pool `J` when every daily pattern has
nonnegative reduced cost. -/
lemma IsMCGDualFeasibleOn.of_forall_reducedCost {P : IORPSProblem ι σ δ ρ}
    {J₀ : Finset (DailyPattern P)} {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ}
    (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p)
    (J : Finset (DailyPattern P)) : IsMCGDualFeasibleOn P J π₁ π₂ π₃ where
  nonnegPi1 := hπ.nonnegPi1; nonnegPi2 := hπ.nonnegPi2
  lePostponePi2 := hπ.lePostponePi2; nonposPi3 := hπ.nonposPi3
  reducedCost_nonneg j _ := hpricing j

private lemma sum_filter_patternCovers_mul {P : IORPSProblem ι σ δ ρ}
    (S : Finset ι) (J : Finset (DailyPattern P)) (π : ι → ℝ) (x : DailyPattern P → ℝ) :
    (∑ i ∈ S, ∑ j ∈ J with PatternCovers P j i, π i * x j) =
      ∑ j ∈ J, (∑ i ∈ S with PatternCovers P j i, π i) * x j := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

/-- Weak LP duality for `M-CG`: for any LP-feasible primal `(x, z)` and dual-feasible
`(π₁, π₂, π₃)` on `J`, the dual objective is a lower bound on the primal objective. -/
theorem mcgDualObjective_le_mcgObjective {P : IORPSProblem ι σ δ ρ}
    {J : Finset (DailyPattern P)} {x : DailyPattern P → ℝ} {z : ι → ℝ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ}
    (hx : IsMCGLPFeasible P J x z) (hπ : IsMCGDualFeasibleOn P J π₁ π₂ π₃) :
    mcgDualObjective P π₁ π₂ π₃ ≤ mcgObjective P J x z := by
  classical
  rw [mcgDualObjective_def, mcgObjective_def]
  have h1 : (∑ i ∈ P.mandatory, π₁ i) ≤
      ∑ j ∈ J, (∑ i ∈ P.mandatory with PatternCovers P j i, π₁ i) * x j :=
    (Finset.sum_le_sum fun i hi ↦ le_mul_of_one_le_right (hπ.nonnegPi1 i hi)
      (hx.mandatoryCover i hi)).trans_eq ((Finset.sum_congr rfl fun i _ ↦
      Finset.mul_sum _ _ _).trans (sum_filter_patternCovers_mul P.mandatory J π₁ x))
  have h2 : (∑ i ∈ P.elective, π₂ i) ≤
      (∑ j ∈ J, (∑ i ∈ P.elective with PatternCovers P j i, π₂ i) * x j) +
        ∑ i ∈ P.elective, π₂ i * z i :=
    (Finset.sum_le_sum fun i hi ↦ le_mul_of_one_le_right (hπ.nonnegPi2 i hi)
      (hx.electiveCover i hi)).trans_eq (by
        simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        rw [sum_filter_patternCovers_mul P.elective J π₂ x])
  have h3 : (∑ d ∈ P.days, π₃ d) ≤ ∑ j ∈ J, π₃ j.day * x j :=
    (Finset.sum_le_sum fun d hd ↦ le_mul_of_le_one_right (hπ.nonposPi3 d hd)
      (hx.daySelect d hd)).trans_eq ((Finset.sum_congr rfl fun d _ ↦
      (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2])).trans
      (Finset.sum_fiberwise_of_maps_to (fun j _ ↦ j.day_mem) _))
  have hcol : (∑ j ∈ J, ((∑ i ∈ P.mandatory with PatternCovers P j i, π₁ i) +
      (∑ i ∈ P.elective with PatternCovers P j i, π₂ i) + π₃ j.day) * x j) ≤
      ∑ j ∈ J, patternCost P j * x j :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (by linarith [reducedCost_def P π₁ π₂ π₃ j, hπ.reducedCost_nonneg j hj]) (hx.nonnegX j hj)
  have hz : (∑ i ∈ P.elective, π₂ i * z i) ≤ ∑ i ∈ P.elective, P.postponeCost * z i :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (hπ.lePostponePi2 i hi) (hx.nonnegZ i hi)
  have hadd : (∑ j ∈ J, (∑ i ∈ P.mandatory with PatternCovers P j i, π₁ i) * x j) +
      (∑ j ∈ J, (∑ i ∈ P.elective with PatternCovers P j i, π₂ i) * x j) +
      (∑ j ∈ J, π₃ j.day * x j) =
      ∑ j ∈ J, ((∑ i ∈ P.mandatory with PatternCovers P j i, π₁ i) +
        (∑ i ∈ P.elective with PatternCovers P j i, π₂ i) + π₃ j.day) * x j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Column-generation stopping optimality theorem: if `(x, z)` is LP-feasible on `J₀` with zero
duality gap against `(π₁, π₂, π₃)` and every `DailyPattern P` has nonnegative reduced cost,
extending `(x, z)` by zero outside `J₀` is globally LP-optimal over every `J ⊇ J₀`. -/
theorem mcg_global_lp_optimal_of_pricing {P : IORPSProblem ι σ δ ρ}
    {J₀ J : Finset (DailyPattern P)} (hsub : J₀ ⊆ J) {x : DailyPattern P → ℝ} {z : ι → ℝ}
    (hx : IsMCGLPFeasible P J₀ x z) {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ}
    (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hgap : mcgDualObjective P π₁ π₂ π₃ = mcgObjective P J₀ x z)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p) :
    IsMCGLPFeasible P J (extendByZero J₀ x) z ∧
      ∀ x' : DailyPattern P → ℝ, ∀ z' : ι → ℝ, IsMCGLPFeasible P J x' z' →
        mcgObjective P J (extendByZero J₀ x) z ≤ mcgObjective P J x' z' :=
  ⟨hx.extendByZero hsub, fun x' z' hx' ↦ by
    rw [mcgObjective_extendByZero hsub, ← hgap]
    exact mcgDualObjective_le_mcgObjective hx' (hπ.of_forall_reducedCost hpricing J)⟩

/-- Objective function of the multi-day column-generation pricing subproblem `S-CG`. -/
def scgObjective (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) : ℝ :=
  ((∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
    (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t)) -
  (∑ i ∈ P.mandatory, π₁ i *
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
  (∑ i ∈ P.elective, π₂ i *
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
  (∑ d ∈ P.days, π₃ d)

lemma scgObjective_def (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) :
    scgObjective P π₁ π₂ π₃ x y =
      ((∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
        (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t)) -
      (∑ i ∈ P.mandatory, π₁ i *
        (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
      (∑ i ∈ P.elective, π₂ i *
        (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
      (∑ d ∈ P.days, π₃ d) := rfl

/-- Single-day `d` contribution to the `S-CG` pricing objective. -/
def scgDayObjective (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (d : δ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) : ℝ :=
  P.orOpenCost * (y d : ℝ) +
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t) -
    (∑ i ∈ P.mandatory with d ≤ P.dueDate i, π₁ i * ∑ t ∈ P.startSlots i, x i d t) -
    (∑ i ∈ P.elective with d ≤ P.dueDate i, π₂ i * ∑ t ∈ P.startSlots i, x i d t) - π₃ d

lemma scgDayObjective_def (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (d : δ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) :
    scgDayObjective P π₁ π₂ π₃ d x y = P.orOpenCost * (y d : ℝ) +
      (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
        ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t) -
      (∑ i ∈ P.mandatory with d ≤ P.dueDate i, π₁ i * ∑ t ∈ P.startSlots i, x i d t) -
      (∑ i ∈ P.elective with d ≤ P.dueDate i, π₂ i * ∑ t ∈ P.startSlots i, x i d t) - π₃ d := rfl

/-- Summing `scgDayObjective` over all `d ∈ P.days` recovers the multi-day `scgObjective`. -/
theorem sum_scgDayObjective_eq_scgObjective (P : IORPSProblem ι σ δ ρ)
    (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) :
    (∑ d ∈ P.days, scgDayObjective P π₁ π₂ π₃ d x y) = scgObjective P π₁ π₂ π₃ x y := by
  simp only [scgDayObjective_def, scgObjective_def, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [sum_days_filter_dueDate P.allSurgeries P.days P.dueDate
    (fun i d ↦ ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t),
    sum_days_filter_dueDate P.mandatory P.days P.dueDate
      (fun i d ↦ π₁ i * ∑ t ∈ P.startSlots i, x i d t),
    sum_days_filter_dueDate P.elective P.days P.dueDate
      (fun i d ↦ π₂ i * ∑ t ∈ P.startSlots i, x i d t)]
  simp_rw [Finset.mul_sum]

/-- Feasibility predicate for the multi-day column-generation pricing subproblem `S-CG`. -/
structure IsSCGFeasible (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) : Prop where
  /-- Surgery start indicators `x_{idt}` are binary on feasible surgery-day-slot triples. -/
  binX : ∀ i ∈ P.allSurgeries, ∀ d ∈ P.days, d ≤ P.dueDate i →
    ∀ t ∈ P.startSlots i, IsBinary (x i d t)
  /-- Number of opened operating rooms `y_d` on day `d` is nonnegative. -/
  nonnegY : ∀ d ∈ P.days, 0 ≤ y d
  /-- Number of opened operating rooms `y_d` does not exceed `|K_d|`. -/
  orMaxBound : ∀ d ∈ P.days, y d ≤ ((P.availRooms d).card : ℤ)
  /-- Each surgery starts at most once across the planning horizon on or before its due date. -/
  atMostOnce : ∀ i ∈ P.allSurgeries,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t) ≤ 1
  /-- Active surgeries at slot `t` on day `d` do not exceed opened rooms `y_d`. -/
  orCapacity : ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.allSurgeries with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') ≤ (y d : ℝ)
  /-- Each surgeon performs at most one active surgery at any slot `t` on day `d`. -/
  surgeonNoOverlap : ∀ l ∈ P.surgeons, ∀ d ∈ P.days, ∀ t ∈ P.allSlots,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t' ∈ P.startSlots i with IsActiveSlot (P.duration i) t t', x i d t') ≤ 1
  /-- Total duration of surgeries scheduled for surgeon `l` on day `d` respects `a_{ld}`. -/
  surgeonAvailBound : ∀ l ∈ P.surgeons, ∀ d ∈ P.days,
    (∑ i ∈ P.surgeonSurgeries l with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, (P.duration i : ℝ) * x i d t) ≤ (P.surgeonAvail l d : ℝ)
  /-- Multi-day reduced-cost objective is nonpositive. -/
  reducedCost_nonpos : scgObjective P π₁ π₂ π₃ x y ≤ 0

/-- Restricting any feasible `S-CG` solution `(x, y)` to a single day `d ∈ P.days` yields a valid
`DailyPattern P`. -/
def IsSCGFeasible.dayPattern {P : IORPSProblem ι σ δ ρ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ}
    (h : IsSCGFeasible P π₁ π₂ π₃ x y) (d : δ) (hd : d ∈ P.days) : DailyPattern P :=
  DailyPattern.ofDaySlice P d hd (fun i t ↦ x i d t) (y d)
    (fun i hi hdd t ht ↦ h.binX i hi d hd hdd t ht) (h.nonnegY d hd)
    (fun i hi hdd ↦
      (single_day_sum_le_horizon P.days (P.startSlots i) P.dueDate x hd hdd
        (fun d' hd' hdd' t ht ↦ h.binX i hi d' hd' hdd' t ht)).trans (h.atMostOnce i hi))
    (fun t ht ↦ h.orCapacity d hd t ht)
    (fun l hl t ht ↦ h.surgeonNoOverlap l hl d hd t ht)
    (fun l hl ↦ h.surgeonAvailBound l hl d hd) (h.orMaxBound d hd)

@[simp, grind =] lemma IsSCGFeasible.dayPattern_day {P : IORPSProblem ι σ δ ρ} {π₁ π₂ : ι → ℝ}
    {π₃ : δ → ℝ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} (h : IsSCGFeasible P π₁ π₂ π₃ x y)
    (d : δ) (hd : d ∈ P.days) : (h.dayPattern d hd).day = d := rfl
@[simp, grind =] lemma IsSCGFeasible.dayPattern_y {P : IORPSProblem ι σ δ ρ} {π₁ π₂ : ι → ℝ}
    {π₃ : δ → ℝ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} (h : IsSCGFeasible P π₁ π₂ π₃ x y)
    (d : δ) (hd : d ∈ P.days) : (h.dayPattern d hd).y = y d := rfl
@[simp, grind =] lemma IsSCGFeasible.dayPattern_x {P : IORPSProblem ι σ δ ρ} {π₁ π₂ : ι → ℝ}
    {π₃ : δ → ℝ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} (h : IsSCGFeasible P π₁ π₂ π₃ x y)
    (d : δ) (hd : d ∈ P.days) (i : ι) (t : ℕ) : (h.dayPattern d hd).x i t =
      if i ∈ P.allSurgeries ∧ d ≤ P.dueDate i ∧ t ∈ P.startSlots i then x i d t else 0 := rfl

private lemma sum_dayPattern_slots {P : IORPSProblem ι σ δ ρ} {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ}
    {x : ι → δ → ℕ → ℝ} {y : δ → ℤ} (h : IsSCGFeasible P π₁ π₂ π₃ x y)
    (d : δ) (hd : d ∈ P.days) (S : Finset ι) (hS : S ⊆ P.allSurgeries) (w : ι → ℕ → ℝ) :
    (∑ i ∈ S with (h.dayPattern d hd).day ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, w i t * (h.dayPattern d hd).x i t) =
      ∑ i ∈ S with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, w i t * x i d t :=
  sum_restrictX_slots (fun i t ↦ x i d t) S hS d w

/-- The reduced cost of the day-`d` pattern extracted from a feasible `S-CG` solution equals the
day-`d` `S-CG` objective. -/
@[simp] theorem reducedCost_dayPattern {P : IORPSProblem ι σ δ ρ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ}
    (h : IsSCGFeasible P π₁ π₂ π₃ x y) (d : δ) (hd : d ∈ P.days) :
    reducedCost P π₁ π₂ π₃ (h.dayPattern d hd) = scgDayObjective P π₁ π₂ π₃ d x y := by
  rw [reducedCost_eq_sum_x, scgDayObjective_def,
    sum_dayPattern_slots h d hd P.allSurgeries Finset.Subset.rfl P.surgeryCost]
  have h2 : (∑ i ∈ P.mandatory with (h.dayPattern d hd).day ≤ P.dueDate i,
      π₁ i * ∑ t ∈ P.startSlots i, (h.dayPattern d hd).x i t) =
      ∑ i ∈ P.mandatory with d ≤ P.dueDate i, π₁ i * ∑ t ∈ P.startSlots i, x i d t := by
    simp_rw [Finset.mul_sum]
    exact sum_dayPattern_slots h d hd P.mandatory Finset.subset_union_left (fun i _ ↦ π₁ i)
  have h3 : (∑ i ∈ P.elective with (h.dayPattern d hd).day ≤ P.dueDate i,
      π₂ i * ∑ t ∈ P.startSlots i, (h.dayPattern d hd).x i t) =
      ∑ i ∈ P.elective with d ≤ P.dueDate i, π₂ i * ∑ t ∈ P.startSlots i, x i d t := by
    simp_rw [Finset.mul_sum]
    exact sum_dayPattern_slots h d hd P.elective Finset.subset_union_right (fun i _ ↦ π₂ i)
  rw [h2, h3, IsSCGFeasible.dayPattern_day, IsSCGFeasible.dayPattern_y]

/-- Any strictly negative-objective solution of `S-CG` produces at least one `DailyPattern P`
with strictly negative reduced cost. -/
theorem exists_dayPattern_reducedCost_lt_zero {P : IORPSProblem ι σ δ ρ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ} {x : ι → δ → ℕ → ℝ} {y : δ → ℤ}
    (h : IsSCGFeasible P π₁ π₂ π₃ x y) (hneg : scgObjective P π₁ π₂ π₃ x y < 0) :
    ∃ p : DailyPattern P, reducedCost P π₁ π₂ π₃ p < 0 := by
  by_contra hnone; push Not at hnone
  have hnonneg : 0 ≤ scgObjective P π₁ π₂ π₃ x y := by
    rw [← sum_scgDayObjective_eq_scgObjective, ← Finset.sum_attach P.days]
    exact Finset.sum_nonneg fun d _ ↦
      (reducedCost_dayPattern h d.1 d.2).symm ▸ hnone (h.dayPattern d.1 d.2)
  linarith

end PricingAndDuality

/-! ### Column-Generation Convergence Lower and Upper Bounds -/

section ConvergenceBounds

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Any dual solution `(π₁, π₂, π₃)` dual-feasible on `J₀` with nonnegative reduced cost across
all `DailyPattern P` provides a global lower bound on every `PMIORPSSchedule P`. -/
theorem mcgDualObjective_le_pmiorpsObjective {P : IORPSProblem ι σ δ ρ}
    {J₀ : Finset (DailyPattern P)} {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ}
    (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p)
    (s : PMIORPSSchedule P) : mcgDualObjective P π₁ π₂ π₃ ≤ s.objective := by
  rw [← mcgObjective_toMCGSchedule s, MCGSchedule.objective_def]
  exact mcgDualObjective_le_mcgObjective s.toMCGSchedule.feasible.isMCGLPFeasible
    (hπ.of_forall_reducedCost hpricing _)

/-- Any dual solution `(π₁, π₂, π₃)` dual-feasible on `J₀` with nonnegative reduced cost across
all `DailyPattern P` provides a global lower bound on every `MIORPSSchedule P`. -/
theorem mcgDualObjective_le_miorpsObjective {P : IORPSProblem ι σ δ ρ}
    {J₀ : Finset (DailyPattern P)} {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ}
    (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p)
    (s : MIORPSSchedule P) : mcgDualObjective P π₁ π₂ π₃ ≤ s.objective := by
  rw [← pmiorpsObjective_toPMIORPSSchedule s]
  exact mcgDualObjective_le_pmiorpsObjective hπ hpricing s.toPMIORPSSchedule

/-- Primal-dual convergence sandwich for three-index `PMIORPS`: at column-generation convergence,
the restricted master LP objective lower-bounds every `PMIORPSSchedule P`, while any integer
master solution `s_IP : MCGSchedule P J₀` yields a feasible `PMIORPSSchedule P` with objective
at most `s_IP.objective`. -/
theorem mcg_converged_bounds_pmiorps {P : IORPSProblem ι σ δ ρ}
    {J₀ : Finset (DailyPattern P)} {x_LP : DailyPattern P → ℝ} {z_LP : ι → ℝ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ} (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hgap : mcgDualObjective P π₁ π₂ π₃ = mcgObjective P J₀ x_LP z_LP)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p)
    (hPos : 0 ≤ P.postponeCost) (hOR : 0 ≤ P.orOpenCost) (hOvt : 0 ≤ P.overtimeRate)
    (s_IP : MCGSchedule P J₀) :
    (∀ s : PMIORPSSchedule P, mcgObjective P J₀ x_LP z_LP ≤ s.objective) ∧
      s_IP.toPMIORPSSchedule.objective ≤ s_IP.objective :=
  ⟨fun s ↦ hgap ▸ mcgDualObjective_le_pmiorpsObjective hπ hpricing s,
    pmiorpsObjective_toPMIORPSSchedule_le s_IP hPos hOR hOvt⟩

/-- Primal-dual convergence sandwich for four-index `MIORPS`: at column-generation convergence,
the restricted master LP objective lower-bounds every `MIORPSSchedule P`, while lifting any
integer master solution `s_IP : MCGSchedule P J₀` yields a feasible `MIORPSSchedule P` with
objective at most `s_IP.objective`. -/
theorem mcg_converged_bounds_miorps {P : IORPSProblem ι σ δ ρ}
    {J₀ : Finset (DailyPattern P)} {x_LP : DailyPattern P → ℝ} {z_LP : ι → ℝ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ} (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hgap : mcgDualObjective P π₁ π₂ π₃ = mcgObjective P J₀ x_LP z_LP)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p)
    (hPos : 0 ≤ P.postponeCost) (hOR : 0 ≤ P.orOpenCost) (hOvt : 0 ≤ P.overtimeRate)
    (s_IP : MCGSchedule P J₀) :
    (∀ s : MIORPSSchedule P, mcgObjective P J₀ x_LP z_LP ≤ s.objective) ∧
      s_IP.toPMIORPSSchedule.toMIORPSSchedule.objective ≤ s_IP.objective :=
  ⟨fun s ↦ hgap ▸ mcgDualObjective_le_miorpsObjective hπ hpricing s,
    (miorpsObjective_toMIORPSSchedule s_IP.toPMIORPSSchedule).trans_le
      (pmiorpsObjective_toPMIORPSSchedule_le s_IP hPos hOR hOvt)⟩

/-- Optimal-value sandwich at column-generation convergence: the converged restricted master LP
objective and integer master objective bracket the exact global infimal objective value of
`PMIORPS` (and `MIORPS`). -/
theorem mcg_converged_sInf_sandwich {P : IORPSProblem ι σ δ ρ}
    {J₀ : Finset (DailyPattern P)} {x_LP : DailyPattern P → ℝ} {z_LP : ι → ℝ}
    {π₁ π₂ : ι → ℝ} {π₃ : δ → ℝ} (hπ : IsMCGDualFeasibleOn P J₀ π₁ π₂ π₃)
    (hgap : mcgDualObjective P π₁ π₂ π₃ = mcgObjective P J₀ x_LP z_LP)
    (hpricing : ∀ p : DailyPattern P, 0 ≤ reducedCost P π₁ π₂ π₃ p)
    (hPos : 0 ≤ P.postponeCost) (hOR : 0 ≤ P.orOpenCost) (hOvt : 0 ≤ P.overtimeRate)
    (s_IP : MCGSchedule P J₀) :
    mcgObjective P J₀ x_LP z_LP ≤
      sInf { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v } ∧
    sInf { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v } ≤ s_IP.objective := by
  obtain ⟨hlb, hub⟩ := mcg_converged_bounds_pmiorps hπ hgap hpricing hPos hOR hOvt s_IP
  have hne : { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v }.Nonempty :=
    ⟨s_IP.toPMIORPSSchedule.objective, s_IP.toPMIORPSSchedule, rfl⟩
  have hbdd : BddBelow { v : ℝ | ∃ s : PMIORPSSchedule P, s.objective = v } :=
    ⟨mcgObjective P J₀ x_LP z_LP, by rintro _ ⟨s, rfl⟩; exact hlb s⟩
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨s_IP.toPMIORPSSchedule, rfl⟩).trans hub⟩
  rintro _ ⟨s, rfl⟩; exact hlb s

end ConvergenceBounds

/-! ### Literal `S-CG` Discrepancy Counterexample & Certified LP Optimality Witness -/

section LiteralDiscrepancyAndWitness

variable {ι σ δ ρ : Type*} [DecidableEq ι] [LinearOrder δ]

/-- Literal parenthesized pricing objective expression written in the display equation before
distributing the outer minus sign across the `π₂` and `π₃` sums. -/
def scgObjectiveLiteralEq38 (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) : ℝ :=
  ((∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
    (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
      ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t)) -
  ((∑ i ∈ P.mandatory, π₁ i *
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
  (∑ i ∈ P.elective, π₂ i *
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
  (∑ d ∈ P.days, π₃ d))

lemma scgObjectiveLiteralEq38_def (P : IORPSProblem ι σ δ ρ) (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ)
    (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) :
    scgObjectiveLiteralEq38 P π₁ π₂ π₃ x y =
      ((∑ d ∈ P.days, P.orOpenCost * (y d : ℝ)) +
        (∑ i ∈ P.allSurgeries, ∑ d ∈ P.days with d ≤ P.dueDate i,
          ∑ t ∈ P.startSlots i, P.surgeryCost i t * x i d t)) -
      ((∑ i ∈ P.mandatory, π₁ i *
        (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
      (∑ i ∈ P.elective, π₂ i *
        (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) -
      (∑ d ∈ P.days, π₃ d)) := rfl

/-- Exact algebraic discrepancy between `scgObjectiveLiteralEq38` and `scgObjective`. -/
theorem scgObjectiveLiteralEq38_sub_scgObjective (P : IORPSProblem ι σ δ ρ)
    (π₁ π₂ : ι → ℝ) (π₃ : δ → ℝ) (x : ι → δ → ℕ → ℝ) (y : δ → ℤ) :
    scgObjectiveLiteralEq38 P π₁ π₂ π₃ x y - scgObjective P π₁ π₂ π₃ x y =
      2 * (∑ i ∈ P.elective, π₂ i *
        (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ t ∈ P.startSlots i, x i d t)) +
      2 * (∑ d ∈ P.days, π₃ d) := by
  rw [scgObjectiveLiteralEq38_def, scgObjective_def]; ring

/-- Literal single-assignment constraint with the redundant outer summation over
`k ∈ P.availRooms d` summing the room-independent variable `x i d t`. -/
def satisfiesLiteralEq39 (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ) : Prop :=
  ∀ i ∈ P.allSurgeries,
    (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ _k ∈ P.availRooms d,
      ∑ t ∈ P.startSlots i, x i d t) ≤ 1

lemma satisfiesLiteralEq39_def (P : IORPSProblem ι σ δ ρ) (x : ι → δ → ℕ → ℝ) :
    satisfiesLiteralEq39 P x ↔ ∀ i ∈ P.allSurgeries,
      (∑ d ∈ P.days with d ≤ P.dueDate i, ∑ _k ∈ P.availRooms d,
        ∑ t ∈ P.startSlots i, x i d t) ≤ 1 := Iff.rfl

private lemma twoRoomHospitalProblem_surgeryCost_slot1 (i : Fin 3) :
    twoRoomHospitalProblem.surgeryCost i 1 = 0 := by
  have hd : twoRoomHospitalProblem.duration i = 3 := rfl
  rw [IORPSProblem.surgeryCost_def, (by decide : twoRoomHospitalProblem.normalSlots.card = 4), hd,
    (by decide : overtimeUnits 4 3 1 = 0)]
  simp

private lemma twoRoom_active_at_slot3 (i : Fin 3) :
    (twoRoomHospitalProblem.startSlots i).filter
      (IsActiveSlot (twoRoomHospitalProblem.duration i) 3) =
      twoRoomHospitalProblem.startSlots i :=
  (by decide : ∀ j : Fin 3, (twoRoomHospitalProblem.startSlots j).filter
    (IsActiveSlot (twoRoomHospitalProblem.duration j) 3) =
      twoRoomHospitalProblem.startSlots j) i

/-- Concrete counterexample on `twoRoomHospitalProblem` refuting the literal parenthesized sign
in the `S-CG` objective and the vacuous room summation in the single-assignment constraint:
scheduling mandatory surgery `1` and elective surgery `2` on day `0` at slot `1` with
`y 0 = 2, y 1 = 0` under valid M-CG dual multipliers `(π₁ = 1800, π₂ = 500, π₃ = -50)` satisfying
`0 ≤ π₁`, `0 ≤ π₂ ≤ c^{Pos}`, and `π₃ ≤ 0` is a valid improving `S-CG` column (`IsSCGFeasible`
with `scgObjective = -200 < 0`), yet violates `satisfiesLiteralEq39` (`2 > 1`) and yields
`scgObjectiveLiteralEq38 = 600 > 0`. -/
theorem exists_literalEq38_eq39_discrepancy :
    ∃ (π₁ π₂ : Fin 3 → ℝ) (π₃ : Fin 2 → ℝ) (x : Fin 3 → Fin 2 → ℕ → ℝ) (y : Fin 2 → ℤ),
      (∀ i ∈ twoRoomHospitalProblem.mandatory, 0 ≤ π₁ i) ∧
      (∀ i ∈ twoRoomHospitalProblem.elective, 0 ≤ π₂ i) ∧
      (∀ i ∈ twoRoomHospitalProblem.elective, π₂ i ≤ twoRoomHospitalProblem.postponeCost) ∧
      (∀ d ∈ twoRoomHospitalProblem.days, π₃ d ≤ 0) ∧
      IsSCGFeasible twoRoomHospitalProblem π₁ π₂ π₃ x y ∧
      scgObjective twoRoomHospitalProblem π₁ π₂ π₃ x y < 0 ∧
      ¬ satisfiesLiteralEq39 twoRoomHospitalProblem x ∧
      0 < scgObjectiveLiteralEq38 twoRoomHospitalProblem π₁ π₂ π₃ x y := by
  let P₀ := twoRoomHospitalProblem
  let π₁ : Fin 3 → ℝ := fun _ ↦ 1800
  let π₂ : Fin 3 → ℝ := fun _ ↦ 500
  let π₃ : Fin 2 → ℝ := fun _ ↦ -50
  let x : Fin 3 → Fin 2 → ℕ → ℝ := fun i d t ↦ if (i = 1 ∨ i = 2) ∧ d = 0 ∧ t = 1 then 1 else 0
  let y : Fin 2 → ℤ := fun d ↦ if d = 0 then 2 else 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hsum_day0 : ∀ i : Fin 3,
      (∑ t ∈ ({1, 2, 3} : Finset ℕ), x i 0 t) = if i = 1 ∨ i = 2 then 1 else 0 := fun i ↦ by
    dsimp only [x]; by_cases hi : i = 1 ∨ i = 2 <;> simp [hi]
  have hsum_day1 : ∀ i : Fin 3, (∑ t ∈ ({1, 2, 3} : Finset ℕ), x i 1 t) = 0 := fun i ↦
    Finset.sum_eq_zero fun t _ ↦ by dsimp only [x]; simp [h10]
  have hm : (∑ i ∈ P₀.mandatory, π₁ i *
      (∑ d ∈ P₀.days with d ≤ P₀.dueDate i, ∑ t ∈ P₀.startSlots i, x i d t)) = 1800 := by
    change (∑ i ∈ ({0, 1} : Finset (Fin 3)), (1800 : ℝ) *
      (∑ d ∈ P₀.days with d ≤ P₀.dueDate i, ∑ t ∈ P₀.startSlots i, x i d t)) = 1800
    rw [Finset.sum_pair h01, (by decide : P₀.days.filter (· ≤ P₀.dueDate 0) = {0}),
      (by decide : P₀.days.filter (· ≤ P₀.dueDate 1) = {0}),
      Finset.sum_singleton, Finset.sum_singleton]
    change (1800 : ℝ) * (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 0 0 t) +
      (1800 : ℝ) * (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 1 0 t) = 1800
    rw [hsum_day0 0, hsum_day0 1]; norm_num [h01, h02]
  have he : (∑ i ∈ P₀.elective, π₂ i *
      (∑ d ∈ P₀.days with d ≤ P₀.dueDate i, ∑ t ∈ P₀.startSlots i, x i d t)) = 500 := by
    change (∑ i ∈ ({2} : Finset (Fin 3)), (500 : ℝ) *
      (∑ d ∈ P₀.days with d ≤ P₀.dueDate i, ∑ t ∈ P₀.startSlots i, x i d t)) = 500
    rw [Finset.sum_singleton, (by decide : P₀.days.filter (· ≤ P₀.dueDate 2) = {0, 1}),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    change (500 : ℝ) * ((∑ t ∈ ({1, 2, 3} : Finset ℕ), x 2 0 t) +
      (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 2 1 t)) = 500
    rw [hsum_day0 2, hsum_day1 2]; norm_num
  have hd : (∑ d ∈ P₀.days, π₃ d) = -100 := by
    change (∑ d ∈ ({0, 1} : Finset (Fin 2)), (-50 : ℝ)) = -100
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num
  have hobj : scgObjective P₀ π₁ π₂ π₃ x y = -200 := by
    rw [scgObjective_def]
    have hy : (∑ d ∈ P₀.days, P₀.orOpenCost * (y d : ℝ)) = 2000 := by
      change (∑ d ∈ ({0, 1} : Finset (Fin 2)), (1000 : ℝ) * (y d : ℝ)) = 2000
      rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; dsimp only [y]; norm_num
    have hsurg : (∑ i ∈ P₀.allSurgeries, ∑ d ∈ P₀.days with d ≤ P₀.dueDate i,
        ∑ t ∈ P₀.startSlots i, P₀.surgeryCost i t * x i d t) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun d _ ↦
        Finset.sum_eq_zero fun t ht ↦ by
          by_cases ht1 : t = 1
          · rw [ht1, twoRoomHospitalProblem_surgeryCost_slot1 i, zero_mul]
          · dsimp only [x]; simp [ht1]
    rw [hy, hsurg, hm, he, hd]; norm_num
  have hsum0 : ∀ (t : ℕ) (i : Fin 3), (∑ t' ∈ P₀.startSlots i with
      IsActiveSlot (P₀.duration i) t t', x i 0 t') ≤ if i = 1 ∨ i = 2 then 1 else 0 := fun t i ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ ({1, 2, 3} : Finset ℕ))
      fun _ _ _ ↦ by dsimp only [x]; split_ifs <;> norm_num).trans_eq (hsum_day0 i)
  have hfeas : IsSCGFeasible P₀ π₁ π₂ π₃ x y := by
    refine ⟨fun _ _ _ _ _ _ _ ↦ by
        dsimp only [x]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl],
      fun _ _ ↦ by dsimp only [y]; split_ifs <;> omega,
      fun d _ ↦ by
        change y d ≤ (({0, 1} : Finset (Fin 2)).card : ℤ)
        rw [(by decide : ({0, 1} : Finset (Fin 2)).card = 2)]; dsimp only [y]; split_ifs <;> omega,
      ?_, ?_, ?_, ?_, by linarith⟩
    · intro i _
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
      · rw [(by decide : P₀.days.filter (· ≤ P₀.dueDate 0) = {0}), Finset.sum_singleton]
        change (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 0 0 t) ≤ 1
        rw [hsum_day0 0]; norm_num [h01, h02]
      · rw [(by decide : P₀.days.filter (· ≤ P₀.dueDate 1) = {0}), Finset.sum_singleton]
        change (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 1 0 t) ≤ 1
        rw [hsum_day0 1]; norm_num
      · rw [(by decide : P₀.days.filter (· ≤ P₀.dueDate 2) = {0, 1}),
          Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        change (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 2 0 t) +
          (∑ t ∈ ({1, 2, 3} : Finset ℕ), x 2 1 t) ≤ 1
        rw [hsum_day0 2, hsum_day1 2]; norm_num
    · intro d hd t _
      rcases Finset.mem_insert.mp hd with rfl | hd1
      · rw [(by decide : P₀.allSurgeries.filter (fun i ↦ (0 : Fin 2) ≤ P₀.dueDate i) = {0, 1, 2}),
          Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.sum_pair h12]
        exact (add_le_add (hsum0 t 0) (add_le_add (hsum0 t 1) (hsum0 t 2))).trans
          (by dsimp only [y]; norm_num [h01, h02])
      · rw [Finset.mem_singleton.mp hd1]
        exact (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by
          dsimp only [x]; simp [h10]).trans (by dsimp only [y]; norm_num [h10])
    · intro l hl d hd t _
      rcases Finset.mem_insert.mp hd with rfl | hd1
      · rcases Finset.mem_insert.mp hl with rfl | hl1
        · rw [(by decide : (P₀.surgeonSurgeries 0).filter (0 ≤ P₀.dueDate ·) = {0, 2}),
            Finset.sum_pair h02]
          exact (add_le_add (hsum0 t 0) (hsum0 t 2)).trans (by norm_num [h01, h02])
        · rw [Finset.mem_singleton.mp hl1,
            (by decide : (P₀.surgeonSurgeries 1).filter (0 ≤ P₀.dueDate ·) = {1}),
            Finset.sum_singleton]
          exact (hsum0 t 1).trans (by norm_num)
      · rw [Finset.mem_singleton.mp hd1]
        exact (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by
          dsimp only [x]; simp [h10]).trans zero_le_one
    · intro l hl d hd
      rcases Finset.mem_insert.mp hd with rfl | hd1
      · rcases Finset.mem_insert.mp hl with rfl | hl1
        · rw [(by decide : (P₀.surgeonSurgeries 0).filter (0 ≤ P₀.dueDate ·) = {0, 2}),
            Finset.sum_pair h02]
          change (∑ t ∈ ({1, 2, 3} : Finset ℕ), (3 : ℝ) * x 0 0 t) +
            (∑ t ∈ ({1, 2, 3} : Finset ℕ), (3 : ℝ) * x 2 0 t) ≤ 3
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_day0 0, hsum_day0 2]
          norm_num [h01, h02]
        · rw [Finset.mem_singleton.mp hl1,
            (by decide : (P₀.surgeonSurgeries 1).filter (0 ≤ P₀.dueDate ·) = {1}),
            Finset.sum_singleton]
          change (∑ t ∈ ({1, 2, 3} : Finset ℕ), (3 : ℝ) * x 1 0 t) ≤ 3
          rw [← Finset.mul_sum, hsum_day0 1]; norm_num
      · rw [Finset.mem_singleton.mp hd1]
        exact (Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by
          dsimp only [x]; simp [h10]).trans (by norm_num)
  refine ⟨π₁, π₂, π₃, x, y, fun _ _ ↦ by dsimp only [π₁]; norm_num,
    fun _ _ ↦ by dsimp only [π₂]; norm_num,
    fun _ _ ↦ by change (500 : ℝ) ≤ 500; norm_num,
    fun _ _ ↦ by dsimp only [π₃]; norm_num, hfeas, by linarith, ?_, ?_⟩
  · intro h39
    have h2 := h39 2 (by decide)
    rw [(by decide : P₀.days.filter (· ≤ P₀.dueDate 2) = {0, 1}),
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at h2
    change (∑ _k ∈ ({0, 1} : Finset (Fin 2)), ∑ t ∈ ({1, 2, 3} : Finset ℕ), x 2 0 t) +
      (∑ _k ∈ ({0, 1} : Finset (Fin 2)), ∑ t ∈ ({1, 2, 3} : Finset ℕ), x 2 1 t) ≤ 1 at h2
    rw [Finset.sum_const, Finset.sum_const,
      (by decide : ({0, 1} : Finset (Fin 2)).card = 2), hsum_day0 2, hsum_day1 2] at h2
    norm_num at h2
  · have hdiff := scgObjectiveLiteralEq38_sub_scgObjective P₀ π₁ π₂ π₃ x y
    linarith

private lemma twoRoom_card_covered_le_y (p : DailyPattern twoRoomHospitalProblem) :
    ((twoRoomHospitalProblem.allSurgeries.filter
      (PatternCovers twoRoomHospitalProblem p)).card : ℝ) ≤ (p.y : ℝ) := by
  let P₀ := twoRoomHospitalProblem
  have hsub : P₀.allSurgeries.filter (PatternCovers P₀ p) ⊆
      P₀.allSurgeries.filter (fun i ↦ p.day ≤ P₀.dueDate i) := fun i hi ↦ by
    have hcov := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hcov.mem_allSurgeries, hcov.day_le_dueDate⟩
  have hterm : ∀ i ∈ P₀.allSurgeries.filter (PatternCovers P₀ p),
      (1 : ℝ) ≤ ∑ t' ∈ P₀.startSlots i with IsActiveSlot (P₀.duration i) 3 t', p.x i t' := by
    intro i hi
    have hcov := (Finset.mem_filter.mp hi).2
    rw [twoRoom_active_at_slot3 i, hcov.sum_startSlots_eq_one]
  calc ((P₀.allSurgeries.filter (PatternCovers P₀ p)).card : ℝ)
    _ = ∑ _i ∈ P₀.allSurgeries.filter (PatternCovers P₀ p), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ P₀.allSurgeries.filter (PatternCovers P₀ p),
          ∑ t' ∈ P₀.startSlots i with IsActiveSlot (P₀.duration i) 3 t', p.x i t' :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ P₀.allSurgeries with p.day ≤ P₀.dueDate i,
          ∑ t' ∈ P₀.startSlots i with IsActiveSlot (P₀.duration i) 3 t', p.x i t' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
          Finset.sum_nonneg fun t' ht' ↦ (p.binX i (Finset.mem_filter.mp hi).1
            (Finset.mem_filter.mp hi).2 t' (Finset.mem_filter.mp ht').1).nonneg
    _ ≤ (p.y : ℝ) := p.orCapacity 3 (by decide)

/-- Intended-domain non-vacuity of `mcg_global_lp_optimal_of_pricing` on `twoRoomHospitalProblem`:
with the column pool `J₀` generated by `twoRoomPMIORPSWitness` and optimal dual multipliers
`π₁ = (1000, 1000, 0)`, `π₂ = (0, 0, 500)`, `π₃ = (0, 0)`, the primal master schedule `s₀`, dual
multipliers `(π₁, π₂, π₃)`, zero duality gap (`2500 = 2500`), and global nonnegativity of
reduced costs across all `DailyPattern twoRoomHospitalProblem` all hold simultaneously. -/
theorem twoRoom_mcg_global_lp_optimal_witness :
    let P₀ := twoRoomHospitalProblem
    let J₀ := P₀.days.attach.image (fun d ↦ twoRoomPMIORPSWitness.dailyPattern d.1 d.2)
    let s₀ := twoRoomPMIORPSWitness.toMCGSchedule
    let π₁ : Fin 3 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then 1000 else 0
    let π₂ : Fin 3 → ℝ := fun i ↦ if i = 2 then 500 else 0
    let π₃ : Fin 2 → ℝ := fun _ ↦ 0
    IsMCGLPFeasible P₀ J₀ s₀.x s₀.z ∧
      IsMCGDualFeasibleOn P₀ J₀ π₁ π₂ π₃ ∧
      mcgDualObjective P₀ π₁ π₂ π₃ = mcgObjective P₀ J₀ s₀.x s₀.z ∧
      ∀ p : DailyPattern P₀, 0 ≤ reducedCost P₀ π₁ π₂ π₃ p := by
  classical
  let P₀ := twoRoomHospitalProblem
  let J₀ := P₀.days.attach.image (fun d ↦ twoRoomPMIORPSWitness.dailyPattern d.1 d.2)
  let s₀ := twoRoomPMIORPSWitness.toMCGSchedule
  let π₁ : Fin 3 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then 1000 else 0
  let π₂ : Fin 3 → ℝ := fun i ↦ if i = 2 then 500 else 0
  let π₃ : Fin 2 → ℝ := fun _ ↦ 0
  have hpricing : ∀ p : DailyPattern P₀, 0 ≤ reducedCost P₀ π₁ π₂ π₃ p := by
    intro p
    rw [reducedCost_def, patternCost_def]
    have hcost_ge : 1000 * (p.y : ℝ) ≤ P₀.orOpenCost * (p.y : ℝ) +
        ∑ i ∈ P₀.allSurgeries with p.day ≤ P₀.dueDate i,
          ∑ t ∈ P₀.startSlots i, P₀.surgeryCost i t * p.x i t := by
      have h0 : (0 : ℝ) ≤ ∑ i ∈ P₀.allSurgeries with p.day ≤ P₀.dueDate i,
          ∑ t ∈ P₀.startSlots i, P₀.surgeryCost i t * p.x i t :=
        Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun t ht ↦ by
          rw [IORPSProblem.surgeryCost_def]
          exact mul_nonneg (mul_nonneg (by change (0 : ℝ) ≤ 100; norm_num) (Nat.cast_nonneg _))
            (p.binX i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 t ht).nonneg
      have hor : P₀.orOpenCost * (p.y : ℝ) = 1000 * (p.y : ℝ) := rfl
      linarith
    have hdual_le : (∑ i ∈ P₀.mandatory with PatternCovers P₀ p i, π₁ i) +
        (∑ i ∈ P₀.elective with PatternCovers P₀ p i, π₂ i) ≤
        ((P₀.allSurgeries.filter (PatternCovers P₀ p)).card : ℝ) * 1000 := by
      have h1 : (∑ i ∈ P₀.mandatory with PatternCovers P₀ p i, π₁ i) ≤
          ∑ i ∈ P₀.mandatory with PatternCovers P₀ p i, (1000 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by dsimp only [π₁]; split_ifs <;> norm_num
      have h2 : (∑ i ∈ P₀.elective with PatternCovers P₀ p i, π₂ i) ≤
          ∑ i ∈ P₀.elective with PatternCovers P₀ p i, (1000 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by dsimp only [π₂]; split_ifs <;> norm_num
      have hunion : (P₀.allSurgeries.filter (PatternCovers P₀ p)) =
          (P₀.mandatory.filter (PatternCovers P₀ p)) ∪
            (P₀.elective.filter (PatternCovers P₀ p)) := by
        rw [IORPSProblem.allSurgeries_def, Finset.filter_union]
      have hdisj : Disjoint (P₀.mandatory.filter (PatternCovers P₀ p))
          (P₀.elective.filter (PatternCovers P₀ p)) :=
        Finset.disjoint_filter_filter P₀.disjoint_mandatory_elective
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_mul]
      rw [Finset.sum_const, nsmul_eq_mul] at h1 h2
      linarith
    have hcard := twoRoom_card_covered_le_y p
    have hpi3 : π₃ p.day = 0 := rfl
    linarith
  have hdual : IsMCGDualFeasibleOn P₀ J₀ π₁ π₂ π₃ :=
    { nonnegPi1 := fun i _ ↦ by dsimp only [π₁]; split_ifs <;> norm_num
      nonnegPi2 := fun i _ ↦ by dsimp only [π₂]; split_ifs <;> norm_num
      lePostponePi2 := fun i _ ↦ by
        change π₂ i ≤ (500 : ℝ)
        dsimp only [π₂]; split_ifs <;> norm_num
      nonposPi3 := fun _ _ ↦ le_rfl
      reducedCost_nonneg := fun p _ ↦ hpricing p }
  have hgap : mcgDualObjective P₀ π₁ π₂ π₃ = mcgObjective P₀ J₀ s₀.x s₀.z := by
    have hlhs : mcgDualObjective P₀ π₁ π₂ π₃ = 2500 := by
      rw [mcgDualObjective_def]
      change (∑ i ∈ ({0, 1} : Finset (Fin 3)), π₁ i) +
        (∑ i ∈ ({2} : Finset (Fin 3)), π₂ i) +
        (∑ d ∈ ({0, 1} : Finset (Fin 2)), π₃ d) = 2500
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
        Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      dsimp only [π₁, π₂, π₃]; norm_num
    have hrhs : mcgObjective P₀ J₀ s₀.x s₀.z = 2500 := by
      rw [← MCGSchedule.objective_def, mcgObjective_toMCGSchedule, twoRoomPMIORPSWitness_objective]
    linarith
  exact ⟨s₀.feasible.isMCGLPFeasible, hdual, hgap, hpricing⟩

end LiteralDiscrepancyAndWitness

end Papers.arxiv_2604_22977
