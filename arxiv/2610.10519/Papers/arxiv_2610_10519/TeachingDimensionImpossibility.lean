module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.Impossibility
public import Papers.arxiv_2610_10519.TeachingDimension

/-!
# Proposition 3.2: Teaching Dimension Shared-Deletion Impossibility & Witness

This module formalizes Proposition 3.2 (`\label{pp:teaching-dimension}`, `section_impossibility.tex`
lines 224–238, `appendix_impossibility_proofs.tex` lines 244–253) and provides an unconditional
joint non-vacuity witness for Theorem 3.1
(`Papers.«arxiv-2610.10519».exists_theorem31_nonvacuous_witness`).

## Main declarations

* `Papers.«arxiv-2610.10519».minPairwiseNormDist`,
  `Papers.«arxiv-2610.10519».minPairwiseNormDist_pos`,
  `Papers.«arxiv-2610.10519».minPairwiseNormDist_le_norm_sub`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_of_hasTeachingDimensionAtMost`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_minPairwiseNormDist`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_of_isZeroOneERM`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_of_hasTeachingDimensionAtMostOn`,
  `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_minPairwiseNormDistOn`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_of_isZeroOneERMOn`:
  Proposition 3.2 (`\label{pp:teaching-dimension}`) for finite and arbitrary hypothesis classes.
* `Papers.«arxiv-2610.10519».exists_theorem31_nonvacuous_witness`: unconditional joint non-vacuity
  witness for Theorem 3.1.

## Source correspondence

* `section_impossibility.tex`:
  - `\label{pp:teaching-dimension}` (Proposition 3.2, lines 224–238).
* `appendix_impossibility_proofs.tex`:
  - Proof of Proposition 3.2 (lines 244–253).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

/-! ### 1. Proposition 3.2 — Teaching dimension shared-deletion example -/

section TeachingDimensionImpossibility

variable {X W : Type*}

/-- For $N \ge 2$, the off-diagonal set of distinct index pairs in
$\mathrm{Fin}\, N \times \mathrm{Fin}\, N$ is nonempty. -/
theorem offDiagFinset_nonempty {N : ℕ} (hN : 2 ≤ N) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [Fin.ext_iff]

/-- The minimum pairwise norm distance
$\Delta \coloneqq \min_{i \ne j} \|\iota(h_i) - \iota(h_j)\|$ between $N \ge 2$ embedded
hypotheses $\iota(h_1), \dots, \iota(h_N) \in W$ (`section_impossibility.tex` line 237). -/
noncomputable def minPairwiseNormDist [SeminormedAddCommGroup W] {N : ℕ} (hN : 2 ≤ N)
    (ι : (X → Bool) → W) (h : Fin N → (X → Bool)) : ℝ :=
  (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).inf'
    (offDiagFinset_nonempty hN) (fun p ↦ ‖ι (h p.1) - ι (h p.2)‖)

/-- Definitional unfolding of `Papers.«arxiv-2610.10519».minPairwiseNormDist`. -/
theorem minPairwiseNormDist_def [SeminormedAddCommGroup W] {N : ℕ} (hN : 2 ≤ N)
    (ι : (X → Bool) → W) (h : Fin N → (X → Bool)) :
    minPairwiseNormDist hN ι h =
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).inf'
        (offDiagFinset_nonempty hN) (fun p ↦ ‖ι (h p.1) - ι (h p.2)‖) := by
  rfl

/-- For every distinct pair $i \ne j$, `minPairwiseNormDist hN ι h ≤ ‖ι (h i) - ι (h j)‖`. -/
theorem minPairwiseNormDist_le_norm_sub [SeminormedAddCommGroup W] {N : ℕ} (hN : 2 ≤ N)
    (ι : (X → Bool) → W) (h : Fin N → (X → Bool)) {i j : Fin N} (hij : i ≠ j) :
    minPairwiseNormDist hN ι h ≤ ‖ι (h i) - ι (h j)‖ :=
  Finset.inf'_le (f := fun p : Fin N × Fin N ↦ ‖ι (h p.1) - ι (h p.2)‖)
    (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)

/-- In a `NormedAddCommGroup W`, if $\iota$ and $h$ are injective, then
$\Delta = \min_{i \ne j} \|\iota(h_i) - \iota(h_j)\| > 0$. -/
theorem minPairwiseNormDist_pos [NormedAddCommGroup W] {N : ℕ} (hN : 2 ≤ N)
    {ι : (X → Bool) → W} (hι : Function.Injective ι)
    {h : Fin N → (X → Bool)} (hh : Function.Injective h) :
    0 < minPairwiseNormDist hN ι h := by
  rw [minPairwiseNormDist_def, Finset.lt_inf'_iff]
  rintro ⟨i, j⟩ hp
  have hij : i ≠ j := (Finset.mem_filter.1 hp).2
  exact norm_sub_pos_iff.2 fun heq ↦ hij (hh (hι heq))

/-- **Proposition 3.2 (Shared-deletion example from finite teaching dimension,
`\label{pp:teaching-dimension}`)**:
let $N \ge 2$ and let $H$ be a finite hypothesis class with teaching dimension at most $\tau$.
Given $N$ distinct hypotheses $h_1, \dots, h_N \in H$ and an embedding
$\iota \colon (X \to \mathrm{Bool}) \to W$ into a seminormed space $W$ with
$\|\iota(h_i) - \iota(h_j)\| \ge \Delta > 0$ for all $i \ne j$, there exist a dataset size
$n \le \tau(\tau + 2)$, datasets $S_1, \dots, S_N$ of size $n$, and a common deletion request $U$
with $|U| \le \tau(\tau + 1)$ such that for every zero-one loss ERM `learn` over $H$ and every
$\alpha > 1$, $(S_1, \dots, S_N, U)$ is an
$(N, \tau(\tau + 1), \Delta, \|\cdot\|; 0, 0)$-shared-deletion example at size $n$ for
`deterministicLearner (ι ∘ learn)`. -/
theorem exists_isSharedDeletionExample_of_hasTeachingDimensionAtMost
    [SeminormedAddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {N : ℕ} (hN : 2 ≤ N) {H : Finset (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMost H τ)
    {ι : (X → Bool) → W} {h : Fin N → (X → Bool)}
    (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H)
    {Δ : ℝ} (hΔ : 0 < Δ) (hsep : ∀ i j : Fin N, i ≠ j → Δ ≤ ‖ι (h i) - ι (h j)‖) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ τ * (τ + 1) ∧
      n ≤ τ * (τ + 2) ∧
      ∀ (learn : Multiset (X × Bool) → (X → Bool)), IsZeroOneERM H learn →
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) ∧
        ∀ {α : ℝ}, 1 < α →
          IsSharedDeletionExample n N (τ * (τ + 1)) α Δ 0 0
            (deterministicLearner (ι ∘ learn)) S U := by
  have hN1 : 1 < N := Nat.lt_of_lt_of_le Nat.one_lt_two hN
  obtain ⟨n, S, U, hU_card, hn_le, hS_card, hUS, _, _, hERM⟩ :=
    exists_teachingDimension_collision_datasets hN1 hτ hinj hmem
  refine ⟨n, S, U, hU_card, hn_le, fun learn hlearn ↦ ?_⟩
  obtain ⟨_, hcoll, hret⟩ := hERM learn hlearn
  refine ⟨hcoll, hret, fun {α} hα ↦ ?_⟩
  refine isSharedDeletionExample_deterministicLearner hN hα hΔ (ι ∘ learn) hS_card hUS hU_card
    (fun i j ↦ by simp [Function.comp_apply, hcoll i j]) ?_
  intro i j hij
  simp only [Function.comp_apply, hret i, hret j]
  exact hsep i j hij

/-- **Proposition 3.2 with exact minimum pairwise separation
$\Delta = \min_{i \ne j} \|\iota(h_i) - \iota(h_j)\|$ (`\label{pp:teaching-dimension}`)**:
in any `NormedAddCommGroup W` with an injective embedding
$\iota \colon (X \to \mathrm{Bool}) \to W$ and $N \ge 2$ distinct hypotheses $h_1, \dots, h_N \in H$
in a finite hypothesis class $H$ of teaching dimension at most $\tau$, there exist
$n \le \tau(\tau + 2)$, datasets $S_1, \dots, S_N$ of size $n$, and a deletion request $U$ with
$|U| \le \tau(\tau + 1)$ forming an
$(N, \tau(\tau + 1), \min_{i \ne j} \|\iota(h_i) - \iota(h_j)\|, \|\cdot\|; 0, 0)$-s.d.e.
at size $n$ for every zero-one loss ERM over $H$. -/
theorem exists_isSharedDeletionExample_minPairwiseNormDist
    [NormedAddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {N : ℕ} (hN : 2 ≤ N) {H : Finset (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMost H τ)
    {ι : (X → Bool) → W} (hι : Function.Injective ι)
    {h : Fin N → (X → Bool)} (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ τ * (τ + 1) ∧
      n ≤ τ * (τ + 2) ∧
      ∀ (learn : Multiset (X × Bool) → (X → Bool)), IsZeroOneERM H learn →
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) ∧
        ∀ {α : ℝ}, 1 < α →
          IsSharedDeletionExample n N (τ * (τ + 1)) α (minPairwiseNormDist hN ι h) 0 0
            (deterministicLearner (ι ∘ learn)) S U :=
  exists_isSharedDeletionExample_of_hasTeachingDimensionAtMost hN hτ hinj hmem
    (minPairwiseNormDist_pos hN hι hinj)
    (fun _ _ hij ↦ minPairwiseNormDist_le_norm_sub hN ι h hij)

/-- Direct `AdmitsSharedDeletionExample` corollary of Proposition 3.2 for any zero-one loss ERM
`learn` over a finite hypothesis class $H$, evaluated at the exact teaching dimension
$\tau = \mathrm{teachingDimension}(H)$. -/
theorem admitsSharedDeletionExample_of_isZeroOneERM
    [NormedAddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {N : ℕ} (hN : 2 ≤ N) (H : Finset (X → Bool))
    {ι : (X → Bool) → W} (hι : Function.Injective ι)
    {h : Fin N → (X → Bool)} (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H)
    {learn : Multiset (X × Bool) → (X → Bool)} (hlearn : IsZeroOneERM H learn)
    {α : ℝ} (hα : 1 < α) :
    ∃ n ≤ teachingDimension H * (teachingDimension H + 2),
      AdmitsSharedDeletionExample n N (teachingDimension H * (teachingDimension H + 1))
        α (minPairwiseNormDist hN ι h) 0 0 (deterministicLearner (ι ∘ learn)) := by
  obtain ⟨n, S, U, _, hn_le, hERM⟩ :=
    exists_isSharedDeletionExample_minPairwiseNormDist hN
      (hasTeachingDimensionAtMost_teachingDimension H) hι hinj hmem
  exact ⟨n, hn_le, ((hERM learn hlearn).2.2 hα).admitsSharedDeletionExample⟩

/-- **Set-level Proposition 3.2 (`\label{pp:teaching-dimension}`)**:
for an arbitrary (possibly infinite) hypothesis class $H \subseteq (X \to \mathrm{Bool})$ with
`HasTeachingDimensionAtMostOn H τ`, any $N \ge 2$ distinct hypotheses $h_1, \dots, h_N \in H$,
and an embedding $\iota \colon (X \to \mathrm{Bool}) \to W$ into a seminormed space $W$ with
$\|\iota(h_i) - \iota(h_j)\| \ge \Delta > 0$ ($i \ne j$), there exist $n \le \tau(\tau + 2)$,
datasets $S_1, \dots, S_N$ of size $n$, and $U$ with $|U| \le \tau(\tau + 1)$ forming a
shared-deletion example for every zero-one loss ERM over $H$. -/
theorem exists_isSharedDeletionExample_of_hasTeachingDimensionAtMostOn
    [SeminormedAddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {N : ℕ} (hN : 2 ≤ N) {H : Set (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMostOn H τ)
    {ι : (X → Bool) → W} {h : Fin N → (X → Bool)}
    (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H)
    {Δ : ℝ} (hΔ : 0 < Δ) (hsep : ∀ i j : Fin N, i ≠ j → Δ ≤ ‖ι (h i) - ι (h j)‖) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ τ * (τ + 1) ∧
      n ≤ τ * (τ + 2) ∧
      ∀ (learn : Multiset (X × Bool) → (X → Bool)), IsZeroOneERMOn H learn →
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) ∧
        ∀ {α : ℝ}, 1 < α →
          IsSharedDeletionExample n N (τ * (τ + 1)) α Δ 0 0
            (deterministicLearner (ι ∘ learn)) S U := by
  have hN1 : 1 < N := Nat.lt_of_lt_of_le Nat.one_lt_two hN
  obtain ⟨n, S, U, hU_card, hn_le, hS_card, hUS, _, _, hERM⟩ :=
    exists_teachingDimension_collision_datasets_on hN1 hτ hinj hmem
  refine ⟨n, S, U, hU_card, hn_le, fun learn hlearn ↦ ?_⟩
  obtain ⟨_, hcoll, hret⟩ := hERM learn hlearn
  refine ⟨hcoll, hret, fun {α} hα ↦ ?_⟩
  refine isSharedDeletionExample_deterministicLearner hN hα hΔ (ι ∘ learn) hS_card hUS hU_card
    (fun i j ↦ by simp [Function.comp_apply, hcoll i j]) ?_
  intro i j hij
  simp only [Function.comp_apply, hret i, hret j]
  exact hsep i j hij

/-- **Set-level Proposition 3.2 with exact minimum pairwise separation
$\Delta = \min_{i \ne j} \|\iota(h_i) - \iota(h_j)\|$**:
arbitrary (possibly infinite) hypothesis class $H : \mathrm{Set}\, (X \to \mathrm{Bool})$ version
of `exists_isSharedDeletionExample_minPairwiseNormDist`. -/
theorem exists_isSharedDeletionExample_minPairwiseNormDistOn
    [NormedAddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {N : ℕ} (hN : 2 ≤ N) {H : Set (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMostOn H τ)
    {ι : (X → Bool) → W} (hι : Function.Injective ι)
    {h : Fin N → (X → Bool)} (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H) :
    ∃ (n : ℕ) (S : Fin N → Multiset (X × Bool)) (U : Multiset (X × Bool)),
      U.card ≤ τ * (τ + 1) ∧
      n ≤ τ * (τ + 2) ∧
      ∀ (learn : Multiset (X × Bool) → (X → Bool)), IsZeroOneERMOn H learn →
        (∀ i j : Fin N, learn (S i) = learn (S j)) ∧
        (∀ i : Fin N, learn (retainedDataset (S i) U) = h i) ∧
        ∀ {α : ℝ}, 1 < α →
          IsSharedDeletionExample n N (τ * (τ + 1)) α (minPairwiseNormDist hN ι h) 0 0
            (deterministicLearner (ι ∘ learn)) S U :=
  exists_isSharedDeletionExample_of_hasTeachingDimensionAtMostOn hN hτ hinj hmem
    (minPairwiseNormDist_pos hN hι hinj)
    (fun _ _ hij ↦ minPairwiseNormDist_le_norm_sub hN ι h hij)

/-- Direct `AdmitsSharedDeletionExample` corollary of set-level Proposition 3.2 for any zero-one
loss ERM `learn` over an arbitrary hypothesis class `H : Set (X → Bool)` satisfying
`HasTeachingDimensionAtMostOn H τ`. -/
theorem admitsSharedDeletionExample_of_isZeroOneERMOn
    [NormedAddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {N : ℕ} (hN : 2 ≤ N) {H : Set (X → Bool)} {τ : ℕ}
    (hτ : HasTeachingDimensionAtMostOn H τ)
    {ι : (X → Bool) → W} (hι : Function.Injective ι)
    {h : Fin N → (X → Bool)} (hinj : Function.Injective h) (hmem : ∀ i : Fin N, h i ∈ H)
    {learn : Multiset (X × Bool) → (X → Bool)} (hlearn : IsZeroOneERMOn H learn)
    {α : ℝ} (hα : 1 < α) :
    ∃ n ≤ τ * (τ + 2),
      AdmitsSharedDeletionExample n N (τ * (τ + 1))
        α (minPairwiseNormDist hN ι h) 0 0 (deterministicLearner (ι ∘ learn)) := by
  obtain ⟨n, S, U, _, hn_le, hERM⟩ :=
    exists_isSharedDeletionExample_minPairwiseNormDistOn hN hτ hι hinj hmem
  exact ⟨n, hn_le, ((hERM learn hlearn).2.2 hα).admitsSharedDeletionExample⟩

end TeachingDimensionImpossibility

section Theorem31Witness

/-- Unconditional joint non-vacuity witness for Theorem 3.1
(`Papers.«arxiv-2610.10519».sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample`):
exhibits a deterministic learner `learn` on `Fin 3`, a Markov unlearning kernel `unlearn` on `ℝ`,
a shared-deletion example `(S, U)` at size `n = 2`, deletion budget `m = 1`, `α = 2`, `ε = 2`,
`Δ = 10`, `κ = 0`, and constant utility bound `Γ ≡ 1 / 4` such that `learn` and `unlearn`
simultaneously satisfy `(2, 2)`-Rényi unlearning, `(‖·‖, Γ)`-utility, `IsSharedDeletionExample`,
non-empty radius set `1 ∈ sdeRadiusSet 10 0 Γ`, and the Theorem 3.1 lower bound. -/
theorem exists_theorem31_nonvacuous_witness :
    ∃ (learn : Multiset (Fin 3) → Measure ℝ)
      (unlearn : Multiset (Fin 3) → Kernel ℝ ℝ)
      (_ : ∀ D, IsProbabilityMeasure (learn D))
      (_ : ∀ D, IsMarkovKernel (unlearn D))
      (S : Fin 2 → Multiset (Fin 3)) (U : Multiset (Fin 3)) (Γ : ℝ → ℝ),
      IsRenyiUnlearningAtSize 2 1 2 2 learn unlearn ∧
      HasNormEmptyRequestUtility Γ unlearn ∧
      IsSharedDeletionExample 2 2 1 2 10 0 0 learn S U ∧
      (1 : ℝ) ∈ sdeRadiusSet 10 0 Γ ∧
      sSup (exactCollisionLowerBoundTerm 2 2 0 Γ '' sdeRadiusSet 10 0 Γ) ≤ 2 := by
  classical
  let f : Multiset (Fin 3) → ℝ := fun D ↦
    if (0 : Fin 3) ∈ D then 0 else if (1 : Fin 3) ∈ D then 0 else 10
  let learn : Multiset (Fin 3) → Measure ℝ := deterministicLearner f
  let μ0 : Measure ℝ := (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 10
  let μ10 : Measure ℝ := (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 10
  have h34_of : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h14_of : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h3414 : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
    rw [h34_of, h14_of, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact h3414⟩
  have hμ10_prob : IsProbabilityMeasure μ10 := ⟨by
    simp only [μ10, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [add_comm]; exact h3414⟩
  let κ0 : Kernel ℝ ℝ :=
    { toFun := fun w ↦
        (3 / 4 : ℝ≥0∞) • Measure.dirac w +
          (1 / 4 : ℝ≥0∞) • (if w = 0 then Measure.dirac 10 else Measure.dirac 0)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
        have h1 : Measurable fun w : ℝ ↦ ((3 / 4 : ℝ≥0∞) • Measure.dirac w) E := by
          simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
          exact Measurable.const_mul (measurable_const.indicator hE) (3 / 4 : ℝ≥0∞)
        have h2 : Measurable fun w : ℝ ↦
            ((1 / 4 : ℝ≥0∞) •
              (if w = 0 then Measure.dirac (10 : ℝ) else Measure.dirac (0 : ℝ))) E := by
          have heq : (fun w : ℝ ↦ ((1 / 4 : ℝ≥0∞) •
              (if w = 0 then Measure.dirac (10 : ℝ) else Measure.dirac (0 : ℝ))) E) =
              fun w : ℝ ↦ (1 / 4 : ℝ≥0∞) *
                if w = 0 then Measure.dirac (10 : ℝ) E else Measure.dirac (0 : ℝ) E := by
            funext w; by_cases hw : w = 0 <;> simp [hw]
          rw [heq]
          exact Measurable.const_mul
            (Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const)
            (1 / 4 : ℝ≥0∞)
        exact h1.add h2 }
  let unlearn : Multiset (Fin 3) → Kernel ℝ ℝ := fun _ ↦ κ0
  have hκ0_markov : IsMarkovKernel κ0 := ⟨fun w ↦ ⟨by
    by_cases hw : w = 0 <;>
    · simp only [κ0, Kernel.coe_mk, hw, ↓reduceIte, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
        Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
      exact h3414⟩⟩
  have hunlearn_markov : ∀ D, IsMarkovKernel (unlearn D) := fun _ ↦ hκ0_markov
  let S : Fin 2 → Multiset (Fin 3) := ![({0, 1} : Multiset (Fin 3)), ({0, 2} : Multiset (Fin 3))]
  let U : Multiset (Fin 3) := {0}
  let Γ : ℝ → ℝ := fun _ ↦ 1 / 4
  have hf_val : ∀ D : Multiset (Fin 3), f D = 0 ∨ f D = 10 := fun D ↦ by
    dsimp [f]; split_ifs <;> simp
  have hκ_out : ∀ D : Multiset (Fin 3), κ0 ∘ₘ learn D = μ0 ∨ κ0 ∘ₘ learn D = μ10 := by
    intro D
    rw [show learn D = Measure.dirac (f D) from deterministicLearner_apply f D,
      Measure.dirac_bind κ0.measurable]
    rcases hf_val D with h0 | h10
    · left; simp [κ0, μ0, h0]
    · right; simp [κ0, μ10, h10, add_comm]
  have h3_le_exp2 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 2) := by
    have hlt : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    exact (by norm_num : (3 : ℝ≥0∞) = ENNReal.ofReal 3) ▸ ENNReal.ofReal_le_ofReal hlt
  have hμ_le_01 : μ0 ≤ ENNReal.ofReal (Real.exp 2) • μ10 := by
    refine Measure.le_iff.2 fun E _ ↦ ?_
    calc
      μ0 E = (3 / 4 : ℝ≥0∞) * Measure.dirac 0 E + (1 / 4 : ℝ≥0∞) * Measure.dirac 10 E := rfl
      _ ≤ (3 : ℝ≥0∞) * ((1 / 4 : ℝ≥0∞) * Measure.dirac 0 E +
          (3 / 4 : ℝ≥0∞) * Measure.dirac 10 E) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          refine add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
          · rw [show (3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 3 / 4 by rw [mul_one_div]]
          · have h14_le : (1 / 4 : ℝ≥0∞) ≤ 3 * (3 / 4 : ℝ≥0∞) := by
              rw [show (3 : ℝ≥0∞) * (3 / 4) = 9 / 4 by
                rw [mul_div_assoc']; norm_num]
              exact ENNReal.div_le_div_right (by norm_num) _
            exact h14_le
      _ ≤ ENNReal.ofReal (Real.exp 2) * μ10 E := mul_le_mul_left h3_le_exp2 _
  have hμ_le_10 : μ10 ≤ ENNReal.ofReal (Real.exp 2) • μ0 := by
    refine Measure.le_iff.2 fun E _ ↦ ?_
    calc
      μ10 E = (1 / 4 : ℝ≥0∞) * Measure.dirac 0 E + (3 / 4 : ℝ≥0∞) * Measure.dirac 10 E := rfl
      _ ≤ (3 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * Measure.dirac 0 E +
          (1 / 4 : ℝ≥0∞) * Measure.dirac 10 E) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          refine add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
          · have h14_le : (1 / 4 : ℝ≥0∞) ≤ 3 * (3 / 4 : ℝ≥0∞) := by
              rw [show (3 : ℝ≥0∞) * (3 / 4) = 9 / 4 by
                rw [mul_div_assoc']; norm_num]
              exact ENNReal.div_le_div_right (by norm_num) _
            exact h14_le
          · rw [show (3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 3 / 4 by rw [mul_one_div]]
      _ ≤ ENNReal.ofReal (Real.exp 2) * μ0 E := mul_le_mul_left h3_le_exp2 _
  have hmax_01 : maxDiv μ0 μ10 ≤ ENNReal.ofReal 2 :=
    (maxDiv_le_ofReal_iff (by norm_num)).2 hμ_le_01
  have hmax_10 : maxDiv μ10 μ0 ≤ ENNReal.ofReal 2 :=
    (maxDiv_le_ofReal_iff (by norm_num)).2 hμ_le_10
  have hru : IsRenyiUnlearningAtSize 2 1 2 2 learn unlearn := by
    rw [isRenyiUnlearningAtSize_iff]
    intro D _ U' _ _
    have hdiv_pair : ∀ A B : Measure ℝ, (A = μ0 ∨ A = μ10) → (B = μ0 ∨ B = μ10) →
        symMaxRenyiDiv 2 A B ≤ ENNReal.ofReal 2 := by
      intro A B hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · simp [symMaxRenyiDiv_self]
      · rw [symMaxRenyiDiv_le_iff]
        exact ⟨(renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax_01),
          (renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax_10)⟩
      · rw [symMaxRenyiDiv_le_iff]
        exact ⟨(renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax_10),
          (renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax_01)⟩
      · simp [symMaxRenyiDiv_self]
    exact hdiv_pair _ _ (hκ_out D) (hκ_out (retainedDataset D U'))
  have hΓ : HasNormEmptyRequestUtility Γ unlearn := by
    rw [hasNormEmptyRequestUtility_iff, hasEmptyRequestUtility_iff]
    refine ⟨fun r _ ↦ ⟨by norm_num [Γ], by norm_num [Γ]⟩,
      fun _ _ _ _ _ ↦ le_rfl, fun w r hr ↦ ?_⟩
    dsimp [unlearn, κ0, Γ]
    have hset_meas : MeasurableSet {w' : ℝ | r < ‖w' - w‖} :=
      measurableSet_lt measurable_const
        (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
    have hw_not_mem : w ∉ {w' : ℝ | r < ‖w' - w‖} := by
      simp only [Set.mem_ofPred_eq, sub_self, norm_zero, not_lt]; exact hr
    have hdirac_w : Measure.dirac w {w' : ℝ | r < ‖w' - w‖} = 0 := by
      rw [Measure.dirac_apply' _ hset_meas, Set.indicator_of_notMem hw_not_mem]
    have hdirac_w' : Measure.dirac w {w' : ℝ | r < |w' - w|} = 0 := by
      simpa only [Real.norm_eq_abs] using hdirac_w
    rw [Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      hdirac_w', smul_eq_mul, mul_zero, zero_add]
    change (((1 / 4 : ℝ≥0∞) * (if w = 0 then Measure.dirac (10 : ℝ) else Measure.dirac (0 : ℝ))
        {w' : ℝ | r < |w' - w|}).toReal ≤ 1 / 4)
    rw [ENNReal.toReal_mul]
    have hprob_le : ((if w = 0 then Measure.dirac (10 : ℝ) else Measure.dirac (0 : ℝ))
        {w' : ℝ | r < |w' - w|}).toReal ≤ 1 := by
      let μw : Measure ℝ := if w = 0 then Measure.dirac (10 : ℝ) else Measure.dirac (0 : ℝ)
      have hμw_prob : IsProbabilityMeasure μw := by dsimp [μw]; split_ifs <;> infer_instance
      simpa [Measure.real] using
        measureReal_mono (μ := μw) (Set.subset_univ {w' : ℝ | r < |w' - w|})
    have hq_eq : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one]; norm_num
    rw [hq_eq]
    nlinarith
  have hsde : IsSharedDeletionExample 2 2 1 2 10 0 0 learn S U := by
    refine isSharedDeletionExample_deterministicLearner le_rfl one_lt_two (by norm_num) f
      (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)
      (by decide) ?_ ?_
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [S, f]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have h0 : f (retainedDataset (S 0) U) = 0 := by
          rw [retainedDataset_eq_sub]; simp [S, U, f]
        have h1 : f (retainedDataset (S 1) U) = 10 := by
          rw [retainedDataset_eq_sub]; simp [S, U, f]
        change 10 ≤ ‖f (retainedDataset (S 0) U) - f (retainedDataset (S 1) U)‖
        rw [h0, h1]
        norm_num
      · have h0 : f (retainedDataset (S 0) U) = 0 := by
          rw [retainedDataset_eq_sub]; simp [S, U, f]
        have h1 : f (retainedDataset (S 1) U) = 10 := by
          rw [retainedDataset_eq_sub]; simp [S, U, f]
        change 10 ≤ ‖f (retainedDataset (S 1) U) - f (retainedDataset (S 0) U)‖
        rw [h0, h1]
        norm_num
      · exact absurd rfl hij
  have hr1 : (1 : ℝ) ∈ sdeRadiusSet 10 0 Γ := by
    rw [mem_sdeRadiusSet]
    refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [Γ], by norm_num [Γ]⟩
  exact ⟨learn, unlearn, fun D ↦ inferInstance, hunlearn_markov, S, U, Γ, hru, hΓ, hsde, hr1,
    sSup_exactCollisionLowerBoundTerm_le_of_isSharedDeletionExample (by norm_num) hru hΓ hsde⟩

end Theorem31Witness

end Papers.arxiv_2610_10519
