module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2607_13630.OFMKernel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Problem-Dependent Classical Maps, Feasibility Repair, and Contingency-Table Structure

Formalizes Section 5.4 (`subsec:multidimensional-jump-statistics`) and Appendix D
(`app:constraint-statistics-coding`) of Onah, Hadfield, and Michielsen, *Separating Geometry From
Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`), under standard Lean
axioms:

1. **Problem-dependent classical maps and empirical distributions**:
   `empiricalMapDist` ($\widehat{p}_T(\tau)$), nonnegativity, subset mass summation, unit total
   mass for $N \ge 1$, and `IsProbDist` certification.
2. **Statistic fibres and penalty-level decomposition**:
   `statisticFiber` ($L_\tau^T$), pairwise disjointness, exact decomposition of `ofmPenaltyLevel`
   into $T$-fibres whenever $H_{\mathrm{pen}}(x) = F(T(x))$
   (`penaltyLevel_eq_biUnion_statisticFiber`, `card_ofmPenaltyLevel_eq_sum_card_statisticFiber`,
   `sum_ofmPenaltyLevel_eq_sum_statisticFiber`), and the Hamming-scheme distance-class bridge
   (`hammingSphere_eq_statisticFiber`).
3. **Feasibility repair and success-probability attribution**:
   `IsFeasibilityRepair`, `rawSuccessProb` ($P_{\mathrm{raw}}(A)$), `repairedSuccessProb`
   ($P_{\mathrm{repair}}(A)$), exact infeasible-contribution attribution
   (`repairedSuccessProb_sub_rawSuccessProb`), monotonicity
   (`rawSuccessProb_le_repairedSuccessProb`), and empirical-distribution repair identities.
4. **Symbol histograms, contingency matrices, and the Hamming-distance trace identity**:
   `symbolHistogram` ($h_v(x)$), `contingencyMatrix` ($N^{(y)}_{u,v}(x)$), row-sum, column-sum,
   and total-sum identities, $d(x, y) + \mathrm{tr}(N^{(y)}(x)) = m$
   (`hammingDist_add_trace_contingencyMatrix` and subtraction forms), and factorization of
   `permPenalty` through `symbolHistogram`, `contingencyMatrix`, and `symbolHistogramFin`.
5. **Duplicate-replacement tour repair and intended-domain witness on `Fin 4 → Fin 4`**:
   `feasibleTours`, `duplicateReplacementRepair` (`isFeasibilityRepair_duplicateReplacementRepair`),
   and the $4$-city witness (`tourRef4`, `nonTour4`, `repairedTour4`).

## Main declarations

- `Papers.«arxiv-2607.13630».empiricalMapDist`,
  `Papers.«arxiv-2607.13630».sum_empiricalMapDist_eq_one`,
  `Papers.«arxiv-2607.13630».isProbDist_empiricalMapDist`.
- `Papers.«arxiv-2607.13630».statisticFiber`,
  `Papers.«arxiv-2607.13630».penaltyLevel_eq_biUnion_statisticFiber`,
  `Papers.«arxiv-2607.13630».card_ofmPenaltyLevel_eq_sum_card_statisticFiber`,
  `Papers.«arxiv-2607.13630».hammingSphere_eq_statisticFiber`.
- `Papers.«arxiv-2607.13630».IsFeasibilityRepair`,
  `Papers.«arxiv-2607.13630».rawSuccessProb`, `Papers.«arxiv-2607.13630».repairedSuccessProb`,
  `Papers.«arxiv-2607.13630».repairedSuccessProb_sub_rawSuccessProb`,
  `Papers.«arxiv-2607.13630».rawSuccessProb_le_repairedSuccessProb`.
- `Papers.«arxiv-2607.13630».symbolHistogram`, `Papers.«arxiv-2607.13630».contingencyMatrix`,
  `Papers.«arxiv-2607.13630».sum_contingencyMatrix_row`,
  `Papers.«arxiv-2607.13630».sum_contingencyMatrix_col`,
  `Papers.«arxiv-2607.13630».hammingDist_add_trace_contingencyMatrix`,
  `Papers.«arxiv-2607.13630».hammingDist_eq_sub_trace_contingencyMatrix`,
  `Papers.«arxiv-2607.13630».permPenalty_factors_through_symbolHistogram`.
- `Papers.«arxiv-2607.13630».feasibleTours`,
  `Papers.«arxiv-2607.13630».duplicateReplacementRepair`,
  `Papers.«arxiv-2607.13630».isFeasibilityRepair_duplicateReplacementRepair`,
  `Papers.«arxiv-2607.13630».tourRef4`, `Papers.«arxiv-2607.13630».nonTour4`,
  `Papers.«arxiv-2607.13630».repairedTour4`.

## Source correspondence

Formalizes `subsec:multidimensional-jump-statistics`, `eq:scheme-alignment-present`,
`app:constraint-statistics-coding`, and `eq:scheme-alignment-present2` from
`main.tex` and `app.tex` (`arXiv:2607.13630v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators Matrix
open QuantumInformation ProbabilityTheory

/-! ### 1. Problem-Dependent Classical Maps and Empirical Distributions -/

section EmpiricalMaps

/-- The empirical distribution $\widehat{p}_T(\tau) = \frac{1}{N} \sum_{j=1}^N
\mathbf{1}\{T(x^{(j)}) = \tau\}$ induced by a classical map $T : \alpha \to \tau$ on $N$
samples. -/
noncomputable def empiricalMapDist {α τ : Type*} [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (val : τ) : ℝ :=
  (1 / (N : ℝ)) * ((Finset.univ.filter fun j : Fin N ↦ T (samples j) = val).card : ℝ)

lemma empiricalMapDist_def {α τ : Type*} [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (val : τ) :
    empiricalMapDist samples T val =
      (1 / (N : ℝ)) * ((Finset.univ.filter fun j : Fin N ↦ T (samples j) = val).card : ℝ) := by
  rfl

/-- Indicator-sum formula $\widehat{p}_T(\tau) = \frac{1}{N} \sum_{j=1}^N
\mathbf{1}\{T(x^{(j)}) = \tau\}$. -/
theorem empiricalMapDist_eq_sum_ite {α τ : Type*} [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (val : τ) :
    empiricalMapDist samples T val =
      (1 / (N : ℝ)) * ∑ j : Fin N, if T (samples j) = val then (1 : ℝ) else 0 := by
  rw [empiricalMapDist_def, Finset.sum_boole]

/-- Every value of an empirical map distribution is nonnegative. -/
theorem empiricalMapDist_nonneg {α τ : Type*} [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (val : τ) :
    0 ≤ empiricalMapDist samples T val := by
  rw [empiricalMapDist_def]; positivity

/-- Summing `empiricalMapDist samples T` over a finite subset `A` counts the fraction of samples
mapped into `A`. -/
theorem sum_empiricalMapDist_mem {α τ : Type*} [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (A : Finset τ) :
    ∑ val ∈ A, empiricalMapDist samples T val =
      (1 / (N : ℝ)) * ((Finset.univ.filter fun j : Fin N ↦ T (samples j) ∈ A).card : ℝ) := by
  simp only [empiricalMapDist_def, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  have hmaps :
      ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ T (samples j) ∈ A), T (samples j) ∈ A :=
    fun _ hj ↦ (Finset.mem_filter.mp hj).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun val hval ↦ congrArg Finset.card ?_
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hEq ↦ ⟨hEq ▸ hval, hEq⟩, And.right⟩

/-- For $N \ge 1$ and finite codomain $\tau$, the empirical distribution $\widehat{p}_T$ sums to
$1$. -/
theorem sum_empiricalMapDist_eq_one {α τ : Type*} [Fintype τ] [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (hN : 1 ≤ N) :
    ∑ val : τ, empiricalMapDist samples T val = 1 := by
  rw [sum_empiricalMapDist_mem samples T Finset.univ]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact one_div_mul_cancel hNpos.ne'

/-- For $N \ge 1$ and finite codomain $\tau$, `empiricalMapDist samples T` is a probability
distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_empiricalMapDist {α τ : Type*} [Fintype τ] [DecidableEq τ] {N : ℕ}
    (samples : Fin N → α) (T : α → τ) (hN : 1 ≤ N) :
    IsProbDist (empiricalMapDist samples T) :=
  ⟨empiricalMapDist_nonneg samples T, sum_empiricalMapDist_eq_one samples T hN⟩

end EmpiricalMaps

/-! ### 2. Statistic Fibres and Penalty-Level Decomposition -/

section StatisticFibers

/-- The $T$-fibre $L_\tau^T = \{x \in \alpha : T(x) = \tau\}$ of a classical map $T : \alpha \to
\tau$ on a finite domain $\alpha$. -/
def statisticFiber {α τ : Type*} [Fintype α] [DecidableEq τ] (T : α → τ) (val : τ) :
    Finset α :=
  Finset.univ.filter fun x ↦ T x = val

lemma statisticFiber_def {α τ : Type*} [Fintype α] [DecidableEq τ] (T : α → τ) (val : τ) :
    statisticFiber T val = Finset.univ.filter fun x ↦ T x = val := by rfl

@[simp, grind =]
lemma mem_statisticFiber {α τ : Type*} [Fintype α] [DecidableEq τ] {T : α → τ} {val : τ}
    {x : α} :
    x ∈ statisticFiber T val ↔ T x = val := by simp [statisticFiber_def]

/-- Distinct $T$-fibres are pairwise disjoint. -/
theorem pairwiseDisjoint_statisticFiber {α τ : Type*} [Fintype α] [DecidableEq τ] (T : α → τ) :
    (Set.univ : Set τ).PairwiseDisjoint (statisticFiber T) := by
  intro v₁ _ v₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_statisticFiber] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- The $T$-fibres over a finite codomain $\tau$ partition `Finset.univ`. -/
theorem biUnion_statisticFiber_eq_univ {α τ : Type*} [Fintype α] [DecidableEq α]
    [Fintype τ] [DecidableEq τ] (T : α → τ) :
    (Finset.univ : Finset τ).biUnion (statisticFiber T) = Finset.univ := by
  ext x; simp

/-- Finite level set of a classical summary function $F : \tau \to \mathbb{R}$ matching level
$s \in \mathbb{R}$, encapsulating classical decidability cleanly. -/
noncomputable def statisticLevelSet {τ : Type*} [Fintype τ] (F : τ → ℝ) (s : ℝ) : Finset τ :=
  @Finset.filter τ (fun val : τ ↦ F val = s) (Classical.decPred _) Finset.univ

lemma statisticLevelSet_def {τ : Type*} [Fintype τ] (F : τ → ℝ) (s : ℝ) :
    statisticLevelSet F s =
      @Finset.filter τ (fun val : τ ↦ F val = s) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_statisticLevelSet {τ : Type*} [Fintype τ] {F : τ → ℝ} {s : ℝ} {val : τ} :
    val ∈ statisticLevelSet F s ↔ F val = s := by
  classical
  simp [statisticLevelSet_def]

/-- Whenever the penalty factors through a classical map as $H_{\mathrm{pen}}(x) = F(T(x))$,
every penalty level set $L_s$ decomposes as the disjoint union of $T$-fibres $L_\tau^T$ over
$\tau$ with $F(\tau) = s$. -/
theorem penaltyLevel_eq_biUnion_statisticFiber {m n : ℕ} {τ : Type*}
    [Fintype τ] [DecidableEq τ]
    {Epen : (Fin (m * n) → Bool) → ℝ} {T : (Fin m → Fin n) → τ} {F : τ → ℝ} {s : ℝ}
    (hfac : ∀ x : Fin m → Fin n, Epen (productOneHotBits x) = F (T x)) :
    ofmPenaltyLevel m n Epen s = (statisticLevelSet F s).biUnion (statisticFiber T) := by
  ext x
  simp only [mem_ofmPenaltyLevel, Finset.mem_biUnion, mem_statisticLevelSet, mem_statisticFiber,
    hfac x]
  exact ⟨fun h ↦ ⟨T x, h, rfl⟩, fun ⟨_, hF, hT⟩ ↦ hT ▸ hF⟩

/-- Cardinality decomposition of a penalty level set $L_s$ into the cardinalities of its
constituent $T$-fibres when $H_{\mathrm{pen}}(x) = F(T(x))$. -/
theorem card_ofmPenaltyLevel_eq_sum_card_statisticFiber {m n : ℕ} {τ : Type*}
    [Fintype τ] [DecidableEq τ]
    {Epen : (Fin (m * n) → Bool) → ℝ} {T : (Fin m → Fin n) → τ} {F : τ → ℝ} {s : ℝ}
    (hfac : ∀ x : Fin m → Fin n, Epen (productOneHotBits x) = F (T x)) :
    (ofmPenaltyLevel m n Epen s).card =
      ∑ val ∈ statisticLevelSet F s, (statisticFiber T val).card := by
  rw [penaltyLevel_eq_biUnion_statisticFiber hfac,
    Finset.card_biUnion ((pairwiseDisjoint_statisticFiber T).subset (Set.subset_univ _))]

/-- Sum decomposition over a penalty level set $L_s$ into sums over its constituent $T$-fibres
when $H_{\mathrm{pen}}(x) = F(T(x))$. -/
theorem sum_ofmPenaltyLevel_eq_sum_statisticFiber {m n : ℕ} {τ M : Type*}
    [Fintype τ] [DecidableEq τ] [AddCommMonoid M]
    {Epen : (Fin (m * n) → Bool) → ℝ} {T : (Fin m → Fin n) → τ} {F : τ → ℝ} {s : ℝ}
    (hfac : ∀ x : Fin m → Fin n, Epen (productOneHotBits x) = F (T x))
    (g : (Fin m → Fin n) → M) :
    ∑ x ∈ ofmPenaltyLevel m n Epen s, g x =
      ∑ val ∈ statisticLevelSet F s, ∑ x ∈ statisticFiber T val, g x := by
  rw [penaltyLevel_eq_biUnion_statisticFiber hfac,
    Finset.sum_biUnion ((pairwiseDisjoint_statisticFiber T).subset (Set.subset_univ _))]

/-- The Hamming sphere $S_r(y)$ of radius $r$ around $y$ is precisely the fibre of the Hamming
distance map $x \mapsto d(x, y)$ at value $r$. -/
theorem hammingSphere_eq_statisticFiber (m n : ℕ) (y : Fin m → Fin n) (r : ℕ) :
    TauCeti.hammingSphere y r = statisticFiber (fun x : Fin m → Fin n ↦ hammingDist x y) r := by
  ext x; simp [hammingDist_comm]

end StatisticFibers

/-! ### 3. Feasibility Repair and Success-Probability Attribution -/

section FeasibilityRepair

/-- A deterministic feasibility repair map $\mathcal{R} : \alpha \to \alpha$ relative to a
feasible set $\mathcal{F} \subseteq \alpha$: every configuration is mapped into $\mathcal{F}$, and
feasible configurations are left fixed. -/
def IsFeasibilityRepair {α : Type*} (feasible : Finset α) (R : α → α) : Prop :=
  (∀ x, R x ∈ feasible) ∧ (∀ x ∈ feasible, R x = x)

lemma isFeasibilityRepair_def {α : Type*} (feasible : Finset α) (R : α → α) :
    IsFeasibilityRepair feasible R = ((∀ x, R x ∈ feasible) ∧ (∀ x ∈ feasible, R x = x)) := by rfl

@[simp, grind =]
lemma isFeasibilityRepair_iff {α : Type*} {feasible : Finset α} {R : α → α} :
    IsFeasibilityRepair feasible R ↔ (∀ x, R x ∈ feasible) ∧ (∀ x ∈ feasible, R x = x) := by rfl

/-- Every feasibility repair map is idempotent: $\mathcal{R}(\mathcal{R}(x)) = \mathcal{R}(x)$. -/
theorem IsFeasibilityRepair.idempotent {α : Type*} {feasible : Finset α} {R : α → α}
    (hR : IsFeasibilityRepair feasible R) (x : α) :
    R (R x) = R x :=
  (isFeasibilityRepair_iff.mp hR).2 (R x) ((isFeasibilityRepair_iff.mp hR).1 x)

/-- The raw success probability $P_{\mathrm{raw}}(A) = \sum_{x \in A} p(x)$ of a target set
$A$. -/
def rawSuccessProb {α : Type*} (p : α → ℝ) (A : Finset α) : ℝ :=
  ∑ x ∈ A, p x

lemma rawSuccessProb_def {α : Type*} (p : α → ℝ) (A : Finset α) :
    rawSuccessProb p A = ∑ x ∈ A, p x := by rfl

/-- Nonnegativity of `rawSuccessProb` for nonnegative weights. -/
lemma rawSuccessProb_nonneg {α : Type*} {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (A : Finset α) :
    0 ≤ rawSuccessProb p A := by
  rw [rawSuccessProb_def]; exact Finset.sum_nonneg fun x _ ↦ hp x

/-- The repaired success probability $P_{\mathrm{repair}}(A) = \sum_{x : \mathcal{R}(x) \in A}
p(x)$ after applying a repair map $\mathcal{R}$. -/
def repairedSuccessProb {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (R : α → α) (A : Finset α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ R x ∈ A), p x

lemma repairedSuccessProb_def {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (R : α → α) (A : Finset α) :
    repairedSuccessProb p R A = ∑ x ∈ Finset.univ.filter (fun x ↦ R x ∈ A), p x := by rfl

/-- Nonnegativity of `repairedSuccessProb` for nonnegative weights. -/
lemma repairedSuccessProb_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (R : α → α) (A : Finset α) :
    0 ≤ repairedSuccessProb p R A := by
  rw [repairedSuccessProb_def]; exact Finset.sum_nonneg fun x _ ↦ hp x

/-- Fibre decomposition of `repairedSuccessProb`: summing $p$ over preimages of $A$ equals summing
the pushforward fibre masses over $z \in A$. -/
theorem repairedSuccessProb_eq_sum_statisticFiber {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (R : α → α) (A : Finset α) :
    repairedSuccessProb p R A = ∑ z ∈ A, ∑ x ∈ statisticFiber R z, p x := by
  rw [repairedSuccessProb_def,
    ← Finset.sum_biUnion ((pairwiseDisjoint_statisticFiber R).subset (Set.subset_univ _))]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp

/-- Exact repair-attribution identity: for any feasibility repair $\mathcal{R}$ and target subset
$A \subseteq \mathcal{F}$, the gain $P_{\mathrm{repair}}(A) - P_{\mathrm{raw}}(A)$ equals the
total probability mass of infeasible configurations repaired into $A$. -/
theorem repairedSuccessProb_sub_rawSuccessProb {α : Type*} [Fintype α] [DecidableEq α]
    {feasible A : Finset α} {R : α → α} (hR : IsFeasibilityRepair feasible R)
    (hA : A ⊆ feasible) (p : α → ℝ) :
    repairedSuccessProb p R A - rawSuccessProb p A =
      ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ feasible ∧ R x ∈ A), p x := by
  rw [isFeasibilityRepair_iff] at hR
  have hdisj : Disjoint A (Finset.univ.filter fun x ↦ x ∉ feasible ∧ R x ∈ A) :=
    Finset.disjoint_left.mpr fun x hxA hxF ↦ (Finset.mem_filter.mp hxF).2.1 (hA hxA)
  have hunion :
      Finset.univ.filter (fun x ↦ R x ∈ A) =
        A ∪ Finset.univ.filter (fun x ↦ x ∉ feasible ∧ R x ∈ A) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hxR ↦ ?_, ?_⟩
    · by_cases hxf : x ∈ feasible
      · exact Or.inl (by rwa [hR.2 x hxf] at hxR)
      · exact Or.inr ⟨hxf, hxR⟩
    · rintro (hxA | ⟨_, hxR⟩)
      · rwa [hR.2 x (hA hxA)]
      · exact hxR
  rw [repairedSuccessProb_def, rawSuccessProb_def, hunion, Finset.sum_union hdisj,
    add_sub_cancel_left]

/-- Feasibility repair never decreases success probability on any target subset $A \subseteq
\mathcal{F}$ for nonnegative weights $p$. -/
theorem rawSuccessProb_le_repairedSuccessProb {α : Type*} [Fintype α] [DecidableEq α]
    {feasible A : Finset α} {R : α → α} (hR : IsFeasibilityRepair feasible R)
    (hA : A ⊆ feasible) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) :
    rawSuccessProb p A ≤ repairedSuccessProb p R A := by
  have hdiff := repairedSuccessProb_sub_rawSuccessProb hR hA p
  have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ feasible ∧ R x ∈ A), p x :=
    Finset.sum_nonneg fun x _ ↦ hp x
  linarith

/-- Summing the post-repair empirical distribution $\widehat{p}_{\mathcal{R}}$ over a target set
$A$ yields the empirical fraction of samples whose repaired output lies in $A$. -/
theorem sum_empiricalMapDist_repair_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (samples : Fin N → α) (R : α → α) (A : Finset α) :
    ∑ z ∈ A, empiricalMapDist samples R z =
      (1 / (N : ℝ)) * ((Finset.univ.filter fun j : Fin N ↦ R (samples j) ∈ A).card : ℝ) :=
  sum_empiricalMapDist_mem samples R A

/-- Applying `repairedSuccessProb` to the raw empirical sample distribution agrees with summing
the repaired empirical distribution $\widehat{p}_{\mathcal{R}}$ over $A$. -/
theorem repairedSuccessProb_empiricalMapDist_id {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (samples : Fin N → α) (R : α → α) (A : Finset α) :
    repairedSuccessProb (empiricalMapDist samples id) R A =
      ∑ z ∈ A, empiricalMapDist samples R z := by
  rw [repairedSuccessProb_def, sum_empiricalMapDist_mem, sum_empiricalMapDist_repair_eq]
  congr 2; refine congrArg Finset.card ?_; ext j; simp

end FeasibilityRepair

/-! ### 4. Symbol Histograms, Contingency Matrices, and Hamming-Distance Trace Identity -/

section ContingencyMatrix

/-- The symbol histogram $h_v(x) = \#\{b \in [m] : x_b = v\}$ counting occurrences of symbol $v$
in $x \in [n]^m$. -/
def symbolHistogram {m n : ℕ} (x : Fin m → Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun b : Fin m ↦ x b = v).card

lemma symbolHistogram_def {m n : ℕ} (x : Fin m → Fin n) (v : Fin n) :
    symbolHistogram x v = (Finset.univ.filter fun b : Fin m ↦ x b = v).card := by rfl

/-- Every symbol-histogram count is bounded above by the word length $m$. -/
lemma symbolHistogram_le {m n : ℕ} (x : Fin m → Fin n) (v : Fin n) :
    symbolHistogram x v ≤ m := by
  simpa [symbolHistogram_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun b ↦ x b = v)

/-- The symbol histogram entries sum to the word length $m$. -/
theorem sum_symbolHistogram {m n : ℕ} (x : Fin m → Fin n) :
    ∑ v : Fin n, symbolHistogram x v = m := by
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Fin m)), x b ∈ (Finset.univ : Finset (Fin n)) :=
    fun _ _ ↦ Finset.mem_univ _
  simpa [symbolHistogram_def] using (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- The contingency / overlap matrix $N^{(y)}_{u,v}(x) = \#\{b \in [m] : y_b = u \wedge x_b = v\}$
comparing $x \in [n]^m$ against a reference configuration $y \in [n]^m$. -/
def contingencyMatrix {m n : ℕ} (y x : Fin m → Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun u v ↦ (Finset.univ.filter fun b : Fin m ↦ y b = u ∧ x b = v).card

lemma contingencyMatrix_def {m n : ℕ} (y x : Fin m → Fin n) :
    contingencyMatrix y x =
      Matrix.of fun u v ↦ (Finset.univ.filter fun b : Fin m ↦ y b = u ∧ x b = v).card := by rfl

@[simp, grind =]
lemma contingencyMatrix_apply {m n : ℕ} (y x : Fin m → Fin n) (u v : Fin n) :
    contingencyMatrix y x u v = (Finset.univ.filter fun b : Fin m ↦ y b = u ∧ x b = v).card := by
  rfl

/-- Transposing the contingency matrix swaps the reference and compared configurations. -/
theorem contingencyMatrix_transpose {m n : ℕ} (y x : Fin m → Fin n) :
    (contingencyMatrix y x)ᵀ = contingencyMatrix x y := by
  ext u v
  simp only [Matrix.transpose_apply, contingencyMatrix_apply]
  refine congrArg Finset.card ?_; ext b; simp [and_comm]

/-- Row-sum marginal identity: $\sum_{v} N^{(y)}_{u,v}(x) = h_u(y)$. -/
theorem sum_contingencyMatrix_row {m n : ℕ} (y x : Fin m → Fin n) (u : Fin n) :
    ∑ v : Fin n, contingencyMatrix y x u v = symbolHistogram y u := by
  have hmaps :
      ∀ b ∈ Finset.univ.filter (fun b : Fin m ↦ y b = u), x b ∈ (Finset.univ : Finset (Fin n)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [symbolHistogram_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [contingencyMatrix_apply]; refine congrArg Finset.card ?_; ext b; simp

/-- Column-sum marginal identity: $\sum_{u} N^{(y)}_{u,v}(x) = h_v(x)$. -/
theorem sum_contingencyMatrix_col {m n : ℕ} (y x : Fin m → Fin n) (v : Fin n) :
    ∑ u : Fin n, contingencyMatrix y x u v = symbolHistogram x v := by
  rw [← sum_contingencyMatrix_row x y v]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simpa [Matrix.transpose_apply] using congrFun (congrFun (contingencyMatrix_transpose y x) v) u

/-- Total-sum identity: $\sum_{u,v} N^{(y)}_{u,v}(x) = m$. -/
theorem sum_contingencyMatrix_total {m n : ℕ} (y x : Fin m → Fin n) :
    ∑ u : Fin n, ∑ v : Fin n, contingencyMatrix y x u v = m := by
  simp_rw [sum_contingencyMatrix_row]; exact sum_symbolHistogram y

/-- The trace of `contingencyMatrix y x` counts the coordinates where $x$ and $y$ agree. -/
theorem trace_contingencyMatrix {m n : ℕ} (y x : Fin m → Fin n) :
    (contingencyMatrix y x).trace = (Finset.univ.filter fun b : Fin m ↦ y b = x b).card := by
  have hmaps :
      ∀ b ∈ Finset.univ.filter (fun b : Fin m ↦ y b = x b),
        y b ∈ (Finset.univ : Finset (Fin n)) := fun _ _ ↦ Finset.mem_univ _
  rw [Matrix.trace, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Matrix.diag_apply, contingencyMatrix_apply]
  refine congrArg Finset.card ?_; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hy, hx⟩ ↦ ⟨hy.trans hx.symm, hy⟩, fun ⟨hyx, hy⟩ ↦ ⟨hy, hyx.symm.trans hy⟩⟩

/-- Exact Hamming-distance trace identity: $d(x, y) + \mathrm{tr}(N^{(y)}(x)) = m$. -/
theorem hammingDist_add_trace_contingencyMatrix {m n : ℕ} (y x : Fin m → Fin n) :
    hammingDist x y + (contingencyMatrix y x).trace = m := by
  rw [hammingDist, trace_contingencyMatrix]
  have heq :
      (Finset.univ.filter fun b : Fin m ↦ y b = x b) =
        (Finset.univ.filter fun b : Fin m ↦ ¬ x b ≠ y b) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, eq_comm]
  rw [heq]
  simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun b ↦ x b ≠ y b)

/-- Real-valued Hamming-distance trace identity: $d(x, y) = m - \mathrm{tr}(N^{(y)}(x))$. -/
theorem hammingDist_eq_sub_trace_contingencyMatrix {m n : ℕ} (y x : Fin m → Fin n) :
    (hammingDist x y : ℝ) = (m : ℝ) - ((contingencyMatrix y x).trace : ℝ) := by
  have h : ((hammingDist x y + (contingencyMatrix y x).trace : ℕ) : ℝ) = (m : ℝ) :=
    congrArg Nat.cast (hammingDist_add_trace_contingencyMatrix y x)
  rw [Nat.cast_add] at h; linarith

/-- Integer-valued Hamming-distance trace identity: $d(x, y) = m - \mathrm{tr}(N^{(y)}(x))$. -/
theorem hammingDist_eq_int_sub_trace_contingencyMatrix {m n : ℕ} (y x : Fin m → Fin n) :
    (hammingDist x y : ℤ) = (m : ℤ) - ((contingencyMatrix y x).trace : ℤ) := by
  have h : ((hammingDist x y + (contingencyMatrix y x).trace : ℕ) : ℤ) = (m : ℤ) :=
    congrArg Nat.cast (hammingDist_add_trace_contingencyMatrix y x)
  rw [Nat.cast_add] at h; linarith

/-- Natural-number Hamming-distance trace identity: $d(x, y) = m - \mathrm{tr}(N^{(y)}(x))$. -/
theorem hammingDist_eq_nat_sub_trace_contingencyMatrix {m n : ℕ} (y x : Fin m → Fin n) :
    hammingDist x y = m - (contingencyMatrix y x).trace := by
  have h := hammingDist_add_trace_contingencyMatrix y x; omega

/-- The permutation penalty `permPenalty` factors through `symbolHistogram`:
$H_{\mathrm{pen}}(x) = \sum_{v \in [n]} (h_v(x) - 1)^2$. -/
theorem permPenalty_factors_through_symbolHistogram (m n : ℕ) (x : Fin m → Fin n) :
    permPenalty m n (productOneHotBits x) =
      ∑ v : Fin n, ((symbolHistogram x v : ℝ) - 1) ^ 2 := by
  simp_rw [symbolHistogram_def]; exact permPenalty_productOneHotBits m n x

/-- The permutation penalty factors through the column marginals of `contingencyMatrix y x` for
any reference configuration $y \in [n]^m$. -/
theorem permPenalty_factors_through_contingencyMatrix (m n : ℕ) (y x : Fin m → Fin n) :
    permPenalty m n (productOneHotBits x) =
      ∑ v : Fin n, (((∑ u : Fin n, contingencyMatrix y x u v : ℕ) : ℝ) - 1) ^ 2 := by
  rw [permPenalty_factors_through_symbolHistogram]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [sum_contingencyMatrix_col y x v]

/-- Finite-codomain symbol histogram $T(x) \in \{0, \ldots, m\}^n$. -/
def symbolHistogramFin {m n : ℕ} (x : Fin m → Fin n) : Fin n → Fin (m + 1) :=
  fun v ↦ ⟨symbolHistogram x v, Nat.lt_succ_of_le (symbolHistogram_le x v)⟩

lemma symbolHistogramFin_def {m n : ℕ} (x : Fin m → Fin n) :
    symbolHistogramFin x =
      fun v ↦ ⟨symbolHistogram x v, Nat.lt_succ_of_le (symbolHistogram_le x v)⟩ := by rfl

lemma symbolHistogramFin_apply {m n : ℕ} (x : Fin m → Fin n) (v : Fin n) :
    symbolHistogramFin x v =
      ⟨symbolHistogram x v, Nat.lt_succ_of_le (symbolHistogram_le x v)⟩ := by rfl

@[simp, grind =]
lemma val_symbolHistogramFin_apply {m n : ℕ} (x : Fin m → Fin n) (v : Fin n) :
    (symbolHistogramFin x v : ℕ) = symbolHistogram x v := by rfl

/-- Penalty function on finite-codomain symbol histograms. -/
def histogramPenalty {m n : ℕ} (h : Fin n → Fin (m + 1)) : ℝ :=
  ∑ v : Fin n, (((h v : ℕ) : ℝ) - 1) ^ 2

lemma histogramPenalty_def {m n : ℕ} (h : Fin n → Fin (m + 1)) :
    histogramPenalty h = ∑ v : Fin n, (((h v : ℕ) : ℝ) - 1) ^ 2 := by rfl

/-- Factorization of `permPenalty` through the finite-codomain classical map
`symbolHistogramFin`. -/
theorem permPenalty_eq_histogramPenalty (m n : ℕ) (x : Fin m → Fin n) :
    permPenalty m n (productOneHotBits x) = histogramPenalty (symbolHistogramFin x) := by
  rw [histogramPenalty_def]
  simp_rw [val_symbolHistogramFin_apply]
  exact permPenalty_factors_through_symbolHistogram m n x

/-- Direct fibre decomposition of every `permPenalty` level set into pairwise disjoint
`symbolHistogramFin` fibres. -/
theorem ofmPenaltyLevel_permPenalty_eq_biUnion (m n : ℕ) (s : ℝ) :
    ofmPenaltyLevel m n (permPenalty m n) s =
      (statisticLevelSet (histogramPenalty (m := m) (n := n)) s).biUnion
        (statisticFiber (symbolHistogramFin (m := m) (n := n))) :=
  penaltyLevel_eq_biUnion_statisticFiber (permPenalty_eq_histogramPenalty m n)

end ContingencyMatrix

/-! ### 5. Tour Feasibility Repair and Concrete Intended-Domain Witness on `Fin 4 → Fin 4` -/

section ConcreteWitness

/-- The feasible set of $n$-city tours (configurations with unit symbol histogram $h_v(x) = 1$
for all $v \in \mathrm{Fin}\,n$). -/
def feasibleTours (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun x ↦ ∀ v : Fin n, symbolHistogram x v = 1

lemma feasibleTours_def (n : ℕ) :
    feasibleTours n = Finset.univ.filter fun x ↦ ∀ v : Fin n, symbolHistogram x v = 1 := by rfl

@[simp, grind =]
lemma mem_feasibleTours {n : ℕ} {x : Fin n → Fin n} :
    x ∈ feasibleTours n ↔ ∀ v : Fin n, symbolHistogram x v = 1 := by
  simp [feasibleTours_def]

/-- Membership in `feasibleTours n` is equivalent to bijectivity of $x : \mathrm{Fin}\,n \to
\mathrm{Fin}\,n$. -/
theorem mem_feasibleTours_iff_bijective {n : ℕ} {x : Fin n → Fin n} :
    x ∈ feasibleTours n ↔ Function.Bijective x := by
  rw [mem_feasibleTours]
  simp_rw [symbolHistogram_def]
  constructor
  · intro hcard
    have hsurj : Function.Surjective x := fun v ↦ by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (hcard v ▸ zero_lt_one)
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · intro hbij v
    obtain ⟨b₀, hb₀⟩ := hbij.2 v
    have hfilt : (Finset.univ.filter fun b : Fin n ↦ x b = v) = {b₀} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hb ↦ hbij.1 (hb.trans hb₀.symm), fun hb ↦ hb ▸ hb₀⟩
    rw [hfilt, Finset.card_singleton]

/-- The feasible tour set coincides with the zero-penalty level set of `permPenalty n n`. -/
theorem feasibleTours_eq_ofmPenaltyLevel_zero (n : ℕ) :
    feasibleTours n = ofmPenaltyLevel n n (permPenalty n n) 0 := by
  ext x; rw [mem_feasibleTours_iff_bijective, mem_ofmPenaltyLevel_zero_permPenalty_iff]

/-- The set of first-occurrence positions in a configuration `x : Fin n → Fin n`. -/
def firstOccPositions {n : ℕ} (x : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → x j ≠ x i

lemma firstOccPositions_def {n : ℕ} (x : Fin n → Fin n) :
    firstOccPositions x =
      Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → x j ≠ x i := by rfl

private lemma card_firstOccPositions_eq_card_image {n : ℕ} (x : Fin n → Fin n) :
    (firstOccPositions x).card = (Finset.univ.image x).card := by
  rw [firstOccPositions_def]
  refine Finset.card_bij (fun i _ ↦ x i) (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
    ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd hEq (h2 i₁ hlt)
    · rfl
    · exact absurd hEq.symm (h1 i₂ hgt)
  · intro v hv
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = v
    have hS : S.Nonempty := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hS
    have hxi₀ : x i₀ = v := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun j hji hxj ↦ ?_⟩, hxi₀⟩
    exact (not_le_of_gt hji)
      (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj.trans hxi₀⟩))

/-- The number of duplicate positions equals the number of missing symbols in `x`. -/
lemma card_compl_firstOccPositions_eq_card_compl_image {n : ℕ} (x : Fin n → Fin n) :
    (firstOccPositions x)ᶜ.card = (Finset.univ.image x)ᶜ.card := by
  rw [Finset.card_compl, Finset.card_compl, card_firstOccPositions_eq_card_image]

/-- Deterministic duplicate-replacement feasibility repair on `Fin n → Fin n`: first occurrences
of each visited symbol are preserved, while duplicate positions are replaced in canonical sorted
order by the missing symbols. -/
def duplicateReplacementRepair (n : ℕ) (x : Fin n → Fin n) : Fin n → Fin n :=
  let dup := (firstOccPositions x)ᶜ
  let miss := (Finset.univ.image x)ᶜ
  let eDup := dup.orderIsoOfFin rfl
  let eMiss := miss.orderIsoOfFin (card_compl_firstOccPositions_eq_card_compl_image x).symm
  fun i ↦
    if hi : i ∈ firstOccPositions x then
      x i
    else
      (eMiss (eDup.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1

lemma duplicateReplacementRepair_def (n : ℕ) (x : Fin n → Fin n) :
    duplicateReplacementRepair n x =
      let dup := (firstOccPositions x)ᶜ
      let miss := (Finset.univ.image x)ᶜ
      let eDup := dup.orderIsoOfFin rfl
      let eMiss := miss.orderIsoOfFin (card_compl_firstOccPositions_eq_card_compl_image x).symm
      fun i ↦
        if hi : i ∈ firstOccPositions x then x i
        else (eMiss (eDup.symm ⟨i, Finset.mem_compl.mpr hi⟩)).1 := by rfl

/-- `duplicateReplacementRepair n` is a genuine feasibility repair onto `feasibleTours n` for
every $n \in \mathbb{N}$. -/
theorem isFeasibilityRepair_duplicateReplacementRepair (n : ℕ) :
    IsFeasibilityRepair (feasibleTours n) (duplicateReplacementRepair n) := by
  rw [isFeasibilityRepair_iff]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_feasibleTours_iff_bijective]
    have hsurj : Function.Surjective (duplicateReplacementRepair n x) := by
      intro v
      by_cases hv : v ∈ Finset.univ.image x
      · let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = v
        have hS : S.Nonempty := by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ := S.min' hS
        have hxi₀ : x i₀ = v := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hi₀_first : i₀ ∈ firstOccPositions x := by
          rw [firstOccPositions_def]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun j hji hxj ↦ ?_⟩
          exact (not_le_of_gt hji)
            (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj.trans hxi₀⟩))
        exact ⟨i₀, by simp only [duplicateReplacementRepair_def, hi₀_first, ↓reduceDIte, hxi₀]⟩
      · let dup := (firstOccPositions x)ᶜ
        let miss := (Finset.univ.image x)ᶜ
        let eDup := dup.orderIsoOfFin rfl
        let eMiss := miss.orderIsoOfFin (card_compl_firstOccPositions_eq_card_compl_image x).symm
        let idx := eMiss.symm ⟨v, Finset.mem_compl.mpr hv⟩
        let i₀ : Fin n := (eDup idx).1
        have hi₀_not : i₀ ∉ firstOccPositions x := Finset.mem_compl.mp (eDup idx).2
        refine ⟨i₀, ?_⟩
        rw [duplicateReplacementRepair_def]
        dsimp only
        simp only [hi₀_not, ↓reduceDIte]
        have hsub : (⟨i₀, Finset.mem_compl.mpr hi₀_not⟩ : {a // a ∈ dup}) = eDup idx := rfl
        rw [hsub, eDup.symm_apply_apply]
        exact congrArg Subtype.val (eMiss.apply_symm_apply ⟨v, Finset.mem_compl.mpr hv⟩)
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · have hinj : Function.Injective x := (mem_feasibleTours_iff_bijective.mp hx).1
    funext i
    have hi : i ∈ firstOccPositions x := by
      rw [firstOccPositions_def]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j hji hEq ↦ (ne_of_lt hji) (hinj hEq)⟩
    simp only [duplicateReplacementRepair_def, hi, ↓reduceDIte]

/-- Concrete valid reference tour $y = (0, 1, 2, 3) \in \mathrm{Fin}\,4 \to \mathrm{Fin}\,4$. -/
def tourRef4 : Fin 4 → Fin 4 := ![0, 1, 2, 3]

lemma tourRef4_def : tourRef4 = ![0, 1, 2, 3] := by rfl

/-- Concrete infeasible non-tour $x = (0, 1, 0, 2) \in \mathrm{Fin}\,4 \to \mathrm{Fin}\,4$ with a
duplicate visit to city $0$ and missing city $3$. -/
def nonTour4 : Fin 4 → Fin 4 := ![0, 1, 0, 2]

lemma nonTour4_def : nonTour4 = ![0, 1, 0, 2] := by rfl

/-- Concrete locally repaired tour $(0, 1, 3, 2) \in \mathrm{Fin}\,4 \to \mathrm{Fin}\,4$ obtained
from `nonTour4` by replacing the duplicate city $0$ at slot $2$ with the missing city $3$. -/
def repairedTour4 : Fin 4 → Fin 4 := ![0, 1, 3, 2]

lemma repairedTour4_def : repairedTour4 = ![0, 1, 3, 2] := by rfl

/-- `tourRef4` is a valid $4$-city tour. -/
theorem tourRef4_mem_feasibleTours : tourRef4 ∈ feasibleTours 4 := by decide

/-- `nonTour4` is infeasible (not in `feasibleTours 4`). -/
theorem nonTour4_notMem_feasibleTours : nonTour4 ∉ feasibleTours 4 := by decide

/-- `repairedTour4` is a valid $4$-city tour. -/
theorem repairedTour4_mem_feasibleTours : repairedTour4 ∈ feasibleTours 4 := by decide

/-- Explicit $4 \times 4$ contingency matrix $N^{(y)}(x)$ for `tourRef4` and `nonTour4`. -/
theorem contingencyMatrix_tourRef4_nonTour4 :
    contingencyMatrix tourRef4 nonTour4 =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]] := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Exact trace $\mathrm{tr}(N^{(y)}(x)) = 2$ for `tourRef4` and `nonTour4`. -/
theorem trace_contingencyMatrix_tourRef4_nonTour4 :
    (contingencyMatrix tourRef4 nonTour4).trace = 2 := by
  rw [contingencyMatrix_tourRef4_nonTour4]; decide

/-- Exact Hamming distance $d(x, y) = 2$ between `nonTour4` and `tourRef4`. -/
theorem hammingDist_nonTour4_tourRef4 : hammingDist nonTour4 tourRef4 = 2 := by decide

/-- Exact permutation penalty $H_{\mathrm{pen}}(x) = 2$ for `nonTour4`, computed through its
symbol histogram $(2, 1, 1, 0)$. -/
theorem permPenalty_nonTour4 :
    permPenalty 4 4 (productOneHotBits nonTour4) = 2 := by
  rw [permPenalty_factors_through_symbolHistogram]
  have h0 : symbolHistogram nonTour4 0 = 2 := by decide
  have h1 : symbolHistogram nonTour4 1 = 1 := by decide
  have h2 : symbolHistogram nonTour4 2 = 1 := by decide
  have h3 : symbolHistogram nonTour4 3 = 0 := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num

/-- `duplicateReplacementRepair 4` maps `nonTour4` to `repairedTour4` at Hamming distance $1$. -/
theorem duplicateReplacementRepair_nonTour4 :
    duplicateReplacementRepair 4 nonTour4 = repairedTour4 := by
  funext i
  fin_cases i
  · decide
  · decide
  · have hmem : duplicateReplacementRepair 4 nonTour4 2 ∈ (Finset.univ.image nonTour4)ᶜ := by
      have h2 : (2 : Fin 4) ∉ firstOccPositions nonTour4 := by decide
      rw [duplicateReplacementRepair_def]
      dsimp only
      simp only [h2, ↓reduceDIte]
      exact Subtype.prop _
    have hmiss : (Finset.univ.image nonTour4)ᶜ = {3} := by decide
    rw [hmiss, Finset.mem_singleton] at hmem
    simpa [repairedTour4_def] using hmem
  · decide

/-- The local correction distance between `nonTour4` and its repaired tour is $1$. -/
theorem hammingDist_nonTour4_repairedTour4 : hammingDist nonTour4 repairedTour4 = 1 := by decide

/-- Concrete empirical repair-attribution witness: on the two-sample batch
`![tourRef4, nonTour4]` and feasible target `A = {tourRef4, repairedTour4}`, raw success
probability is $1/2$, repaired success probability is $1$, and the repair gain is $1/2$. -/
theorem empirical_repair_attribution_witness :
    let samples : Fin 2 → (Fin 4 → Fin 4) := ![tourRef4, nonTour4]
    let A : Finset (Fin 4 → Fin 4) := {tourRef4, repairedTour4}
    rawSuccessProb (empiricalMapDist samples id) A = (1 / 2 : ℝ) ∧
      repairedSuccessProb (empiricalMapDist samples id) (duplicateReplacementRepair 4) A = 1 ∧
      repairedSuccessProb (empiricalMapDist samples id) (duplicateReplacementRepair 4) A -
        rawSuccessProb (empiricalMapDist samples id) A = (1 / 2 : ℝ) := by
  intro samples A
  have hraw : rawSuccessProb (empiricalMapDist samples id) A = (1 / 2 : ℝ) := by
    rw [rawSuccessProb_def, sum_empiricalMapDist_mem]
    have hcard : (Finset.univ.filter fun j : Fin 2 ↦ id (samples j) ∈ A).card = 1 := by decide
    rw [hcard]; norm_num
  have hrep :
      repairedSuccessProb (empiricalMapDist samples id) (duplicateReplacementRepair 4) A = 1 := by
    rw [repairedSuccessProb_empiricalMapDist_id, sum_empiricalMapDist_repair_eq]
    have htour : duplicateReplacementRepair 4 tourRef4 = tourRef4 :=
      (isFeasibilityRepair_iff.mp (isFeasibilityRepair_duplicateReplacementRepair 4)).2
        tourRef4 tourRef4_mem_feasibleTours
    have hfilt :
        (Finset.univ.filter fun j : Fin 2 ↦ duplicateReplacementRepair 4 (samples j) ∈ A) =
          Finset.univ := by
      refine Finset.filter_true_of_mem fun j _ ↦ ?_
      fin_cases j
      · simp [samples, A, htour]
      · simp [samples, A, duplicateReplacementRepair_nonTour4]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; norm_num
  exact ⟨hraw, hrep, by linarith⟩

end ConcreteWitness

end Papers.arxiv_2607_13630
