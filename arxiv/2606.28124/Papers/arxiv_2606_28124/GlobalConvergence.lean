module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BorelCantelli.Conditional
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2606_28124.AlgorithmAndDescent

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Bases

/-!
# Almost-Sure Global ZCW Convergence of `RZCW-PSS`

Formalization of Lévy's conditional Borel--Cantelli lemma, measurability and factorization of
support-hitting events, uniform support separation, subsequential support stability, and
almost-sure ZCW stationarity of accumulation points (both full-support and safeguarded) from
`arXiv:2606.28124`:

1. **Lévy's conditional Borel--Cantelli**: `levy_cond_borel_cantelli`,
   `levy_cond_borel_cantelli_tendsto`, `measureReal_limsup_eq_one_of_ae_not_summable`.
2. **Measurability & factorization**: `measurableSet_activeSupport_eq`, `measurableSet_l0Norm_eq`,
   `measurable_l0Norm`, `condExp_indicator_inter_eq_mul_of_measurableSet_left`,
   `condExp_indicator_inter_ge_of_measurableSet_left`, `HasUniformCoordHitting`,
   `condEventProb_coord_hit_ge_of_hasUniformCoordHitting`, `eventually_condProb_ge_along_subseq`.
3. **Support stability**:
   `uniform_support_separation_of_tendsto`, `eventually_activeSupport_eq_of_tendsto`.
4. **Almost-sure ZCW stationarity**: countable rational-ball/denominator/support
   cover giving a single probability-one event covering all random accumulation points, proving
   `ae_zcwSubproblemMin_accumulation_of_rzcw_pss`, `ae_isZCWPoint_accumulation_of_rzcw_pss`,
   `ae_isZCWPoint_accumulation_of_pg_candidates`,
   `ae_zcwSubproblemMin_all_accumulation_of_safeguard`, and
   `ae_isZCWPoint_all_accumulation_of_safeguard`.

## Main declarations

- `Papers.arxiv_2606_28124.levy_cond_borel_cantelli`,
  `Papers.arxiv_2606_28124.levy_cond_borel_cantelli_tendsto`,
  `Papers.arxiv_2606_28124.measureReal_limsup_eq_one_of_ae_not_summable`.
- `Papers.arxiv_2606_28124.measurableSet_activeSupport_eq`,
  `Papers.arxiv_2606_28124.measurableSet_l0Norm_eq`,
  `Papers.arxiv_2606_28124.measurable_l0Norm`,
  `Papers.arxiv_2606_28124.condExp_indicator_inter_eq_mul_of_measurableSet_left`,
  `Papers.arxiv_2606_28124.condExp_indicator_inter_ge_of_measurableSet_left`,
  `Papers.arxiv_2606_28124.HasUniformCoordHitting`,
  `Papers.arxiv_2606_28124.condEventProb_coord_hit_ge_of_hasUniformCoordHitting`,
  `Papers.arxiv_2606_28124.eventually_condProb_ge_along_subseq`.
- `Papers.arxiv_2606_28124.uniform_support_separation_of_tendsto`,
  `Papers.arxiv_2606_28124.eventually_activeSupport_eq_of_tendsto`.
- `Papers.arxiv_2606_28124.ae_zcwSubproblemMin_accumulation_of_rzcw_pss`,
  `Papers.arxiv_2606_28124.ae_isZCWPoint_accumulation_of_rzcw_pss`,
  `Papers.arxiv_2606_28124.ae_isZCWPoint_accumulation_of_pg_candidates`,
  `Papers.arxiv_2606_28124.ae_zcwSubproblemMin_all_accumulation_of_safeguard`,
  `Papers.arxiv_2606_28124.ae_isZCWPoint_all_accumulation_of_safeguard`.

## Source correspondence

- Lemma 1: `levy_cond_borel_cantelli`, `levy_cond_borel_cantelli_tendsto`,
  `measureReal_limsup_eq_one_of_ae_not_summable`.
- Eq. (40), Lemma 3:
  `condExp_indicator_inter_eq_mul_of_measurableSet_left`,
  `condExp_indicator_inter_ge_of_measurableSet_left`, `HasUniformCoordHitting`,
  `condEventProb_coord_hit_ge_of_hasUniformCoordHitting`, `eventually_condProb_ge_along_subseq`.
- Proposition 1, Theorem 2:
  `uniform_support_separation_of_tendsto`, `eventually_activeSupport_eq_of_tendsto`.
- Theorem 3: `ae_zcwSubproblemMin_accumulation_of_rzcw_pss`,
  `ae_isZCWPoint_accumulation_of_rzcw_pss`, `ae_isZCWPoint_accumulation_of_pg_candidates`.
- Corollary 1:
  `ae_zcwSubproblemMin_all_accumulation_of_safeguard`,
  `ae_isZCWPoint_all_accumulation_of_safeguard`.

## Formalization Notes

Theorem 3 and Corollary 1 invoke
Lemma 2, which omits basic feasibility on full-support accumulation
points. `ae_zcwSubproblemMin_*` hold unconditionally under the explicit hypotheses, while
`ae_isZCWPoint_*` add basic feasibility (or restricted projected-gradient candidate richness).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2606_28124

/-! ### 1. Lévy's conditional Borel--Cantelli lemma -/

section LevyBorelCantelli

private lemma measurableSet_limsup_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ k] (E k)) :
    MeasurableSet (Filter.limsup E Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  by_cases hnk : n ≤ k
  · simpa only [ciSup_pos hnk] using ℱ.le k _ (hE k)
  · simp [hnk]

/-- **Lévy's conditional Borel--Cantelli lemma**, non-summability form: on a
finite measure space, if each `E k` is `ℱ k`-measurable, then almost everywhere the divergence of
`∑ k, condEventProb ℱ μ E k ω` implies `ω ∈ Filter.limsup E Filter.atTop`. -/
theorem levy_cond_borel_cantelli {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ k] (E k)) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ condEventProb ℱ μ E k ω) →
      ω ∈ Filter.limsup E Filter.atTop := by
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hE]
    with ω hiff hnsum
  exact hiff.mpr hnsum

/-- **Lévy's conditional Borel--Cantelli lemma**, partial-sum divergence form:
almost everywhere, `∑ k ∈ range N, condEventProb ℱ μ E k ω → +∞` implies
`ω ∈ Filter.limsup E Filter.atTop`. -/
theorem levy_cond_borel_cantelli_tendsto {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ k] (E k)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, condEventProb ℱ μ E k ω) atTop atTop →
      ω ∈ Filter.limsup E Filter.atTop := by
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hE,
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ E)] with ω hiff hnn hdiv
  exact hiff.mpr ((not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mpr hdiv)

/-- **Lévy's conditional Borel--Cantelli lemma**, probability-one form: on a
probability space, if `k ↦ condEventProb ℱ μ E k ω` is almost surely non-summable, then
`μ.real {ω | ω ∈ Filter.limsup E Filter.atTop} = 1`. -/
theorem measureReal_limsup_eq_one_of_ae_not_summable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet[ℱ k] (E k))
    (hdiv : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ condEventProb ℱ μ E k ω)) :
    μ.real {ω | ω ∈ Filter.limsup E Filter.atTop} = 1 := by
  have hae : ∀ᵐ ω ∂μ, ω ∈ Filter.limsup E Filter.atTop := by
    filter_upwards [levy_cond_borel_cantelli (μ := μ) hE, hdiv] with ω hle hnsum
    exact hle hnsum
  have hmeas := measurableSet_limsup_nat hE
  have hprob : μ (Filter.limsup E Filter.atTop) = 1 :=
    (prob_compl_eq_zero_iff hmeas).mp (ae_iff.mp hae)
  change μ.real (Filter.limsup E Filter.atTop) = 1
  rw [measureReal_def, hprob, ENNReal.toReal_one]

end LevyBorelCantelli

/-! ### 2. Measurability and conditional probability factorization -/

section MeasurabilityAndFactorization

/-- For any `T : Finset (Fin n)`, the exact-support locus
`{x : EuclideanSpace ℝ (Fin n) | activeSupport x = T}` is Borel measurable. -/
theorem measurableSet_activeSupport_eq {n : ℕ} (T : Finset (Fin n)) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | activeSupport x = T} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | activeSupport x = T} =
      ⋂ i : Fin n, if i ∈ T then {x : EuclideanSpace ℝ (Fin n) | x i ≠ 0} else
        {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_activeSupport_iff]
    constructor
    · intro h i
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]; exact (h i).mpr hi
      · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]
        by_contra hne; exact hi ((h i).mp hne)
    · intro h i
      have hi := h i
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte, Set.mem_ofPred_eq] at hi; exact ⟨fun _ ↦ hiT, fun _ ↦ hi⟩
      · simp only [hiT, ↓reduceIte, Set.mem_ofPred_eq] at hi
        exact ⟨fun hne ↦ absurd hi hne, fun hmem ↦ absurd hmem hiT⟩
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
    PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
  by_cases hi : i ∈ T
  · simpa [hi] using (isOpen_ne.preimage hcont).measurableSet
  · simpa [hi] using (isClosed_eq hcont continuous_const).measurableSet

/-- For any `n s : ℕ`, `{x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x = s}` is Borel
measurable. -/
theorem measurableSet_l0Norm_eq (n s : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x = s} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x = s} =
      ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T ↦ T.card = s),
        {x : EuclideanSpace ℝ (Fin n) | activeSupport x = T} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h; exact ⟨activeSupport x, by rw [card_activeSupport_eq_l0Norm, h], rfl⟩
    · rintro ⟨T, hcard, hT⟩; rw [← card_activeSupport_eq_l0Norm, hT, hcard]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun T _ ↦ measurableSet_activeSupport_eq T

/-- The $\ell_0$ cardinality functional `EuclideanSpace.l0Norm` on `EuclideanSpace ℝ (Fin n)` is
Borel measurable. -/
theorem measurable_l0Norm (n : ℕ) :
    Measurable (EuclideanSpace.l0Norm : EuclideanSpace ℝ (Fin n) → ℕ) := by
  intro S _
  have heq : (EuclideanSpace.l0Norm : EuclideanSpace ℝ (Fin n) → ℕ) ⁻¹' S =
      ⋃ s ∈ S, {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x = s} := by ext x; simp
  rw [heq]
  exact MeasurableSet.biUnion S.to_countable fun s _ ↦ measurableSet_l0Norm_eq n s

/-- **Conditional expectation pull-out**: if `B` is
`ℱ k`-measurable and `E'` is `ℱ (k + 1)`-measurable, then
`μ[(B ∩ E').indicator 1 | ℱ k] =ᵐ[μ] B.indicator 1 * μ[E'.indicator 1 | ℱ k]`. -/
theorem condExp_indicator_inter_eq_mul_of_measurableSet_left
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} {B E' : Set Ω}
    (hB : MeasurableSet[ℱ k] B) (hE' : MeasurableSet[ℱ (k + 1)] E') :
    μ[(B ∩ E').indicator (1 : Ω → ℝ) | ℱ k] =ᵐ[μ]
      B.indicator (1 : Ω → ℝ) * μ[E'.indicator (1 : Ω → ℝ) | ℱ k] := by
  have hind : (B ∩ E').indicator (1 : Ω → ℝ) =
      B.indicator (1 : Ω → ℝ) * E'.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h1 : ω ∈ B <;> by_cases h2 : ω ∈ E' <;> simp [h1, h2]
  have hE'_int : Integrable (E'.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ hE')
  have hBE_int : Integrable (B.indicator (1 : Ω → ℝ) * E'.indicator (1 : Ω → ℝ)) μ := by
    rw [← hind]
    exact (integrable_const (1 : ℝ)).indicator ((ℱ.le k _ hB).inter (ℱ.le (k + 1) _ hE'))
  have hB_sm : StronglyMeasurable[ℱ k] (B.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_one.indicator hB
  rw [hind]
  exact condExp_mul_of_stronglyMeasurable_left hB_sm hBE_int hE'_int

/-- **Conditional probability factorization lower bound**: if `B`
is `ℱ k`-measurable, `E'` is `ℱ (k + 1)`-measurable, and on `B` we have
`c ≤ μ[E'.indicator 1 | ℱ k] ω` almost everywhere, then on `B` we have
`c ≤ condEventProb ℱ μ (fun m ↦ if m = k + 1 then B ∩ E' else E') k ω` almost everywhere. -/
theorem condExp_indicator_inter_ge_of_measurableSet_left
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} {B E' : Set Ω} {c : ℝ}
    (hB : MeasurableSet[ℱ k] B) (hE' : MeasurableSet[ℱ (k + 1)] E')
    (hc : ∀ᵐ ω ∂μ, ω ∈ B → c ≤ μ[E'.indicator (1 : Ω → ℝ) | ℱ k] ω) :
    ∀ᵐ ω ∂μ, ω ∈ B →
      c ≤ condEventProb ℱ μ (fun m ↦ if m = k + 1 then B ∩ E' else E') k ω := by
  filter_upwards [condExp_indicator_inter_eq_mul_of_measurableSet_left (μ := μ) hB hE', hc]
    with ω heq hcω hωB
  have hval : condEventProb ℱ μ (fun m ↦ if m = k + 1 then B ∩ E' else E') k ω =
      μ[(B ∩ E').indicator (1 : Ω → ℝ) | ℱ k] ω := by
    simp [condEventProb_apply]
  rw [hval, heq]
  simpa [Set.indicator_of_mem hωB] using hcω hωB

/-- **Local support-hitting bound along convergent subsequences**: if a
local hitting lower bound `c₀ * condEventProb ℱ μ A k ω ≤ condEventProb ℱ μ ... k ω` holds
whenever `x (k + 1) ω ∈ N` for a neighborhood `N ∈ 𝓝 xStar`, then along any subsequence `φ` with
`StrictMono φ` and `x (φ ℓ) ω → xStar`, the bound holds for `φ ℓ - 1` (`1 ≤ φ ℓ`) for all
sufficiently large `ℓ`. -/
theorem eventually_condProb_ge_along_subseq {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {xStar : EuclideanSpace ℝ (Fin n)} {N : Set (EuclideanSpace ℝ (Fin n))}
    (hN : N ∈ 𝓝 xStar) {A : ℕ → Set Ω} {T : ℕ → Ω → Finset (Fin n)}
    {TStar : Finset (Fin n)} {c₀ : ℝ} {ω : Ω}
    (htend : Tendsto (fun ℓ ↦ x (φ ℓ) ω) atTop (𝓝 xStar))
    (hlocal : ∀ k, x (k + 1) ω ∈ N →
      c₀ * condEventProb ℱ μ A k ω ≤
        condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, 1 ≤ φ ℓ ∧
      c₀ * condEventProb ℱ μ A (φ ℓ - 1) ω ≤
        condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) (φ ℓ - 1) ω := by
  obtain ⟨ℓ₁, hℓ₁⟩ := Filter.eventually_atTop.mp (htend hN)
  refine ⟨max 1 ℓ₁, fun ℓ hℓ ↦ ?_⟩
  have h1 : 1 ≤ φ ℓ := by
    have h0lt : 0 < ℓ := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_left hℓ)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ h0lt))
  have hsucc : (φ ℓ - 1) + 1 = φ ℓ := Nat.sub_add_cancel h1
  refine ⟨h1, hlocal (φ ℓ - 1) ?_⟩
  rw [hsucc]
  exact hℓ₁ ℓ (le_of_max_le_right hℓ)

/-- **Uniform inactive-coordinate hitting condition**: in guarded
product form (avoiding `0 / 0` when activation probability or inactive support cardinality
vanishes), for every `k`, almost surely every inactive index `j ∈ inactiveSupport (x (k + 1) ω)`
satisfies `c j * condEventProb ℱ μ A k ω ≤ (inactiveSupport (x (k + 1) ω)).card *
condEventProb ℱ μ (fun m ↦ A m ∩ {ω' | jIdx m ω' = j}) k ω`. -/
@[expose, nolint defsWithUnderscore]
def HasUniformCoordHitting {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (A : ℕ → Set Ω) (jIdx : ℕ → Ω → Fin n) (c : Fin n → ℝ) : Prop :=
  (∀ j, 0 < c j ∧ c j ≤ 1) ∧
    ∀ k, ∀ᵐ ω ∂μ, ∀ j ∈ inactiveSupport (x (k + 1) ω),
      c j * condEventProb ℱ μ A k ω ≤
        ((inactiveSupport (x (k + 1) ω)).card : ℝ) *
          condEventProb ℱ μ (fun m ↦ A m ∩ {ω' | jIdx m ω' = j}) k ω
/-- Definitional unfolding of `HasUniformCoordHitting`. -/
theorem hasUniformCoordHitting_def {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (A : ℕ → Set Ω) (jIdx : ℕ → Ω → Fin n) (c : Fin n → ℝ) :
    HasUniformCoordHitting ℱ μ x A jIdx c = ((∀ j, 0 < c j ∧ c j ≤ 1) ∧
      ∀ k, ∀ᵐ ω ∂μ, ∀ j ∈ inactiveSupport (x (k + 1) ω),
        c j * condEventProb ℱ μ A k ω ≤
          ((inactiveSupport (x (k + 1) ω)).card : ℝ) *
            condEventProb ℱ μ (fun m ↦ A m ∩ {ω' | jIdx m ω' = j}) k ω) := rfl
/-- Division-form consequence of `HasUniformCoordHitting`: whenever
`j ∈ inactiveSupport (x (k + 1) ω)`, `((inactiveSupport (x (k + 1) ω)).card : ℝ)` is strictly
positive, yielding the explicit `c j / |I₀(x^{k+1})|` conditional probability lower bound (and
`c j / (n - s)` when `IsFullSupport s (x (k + 1) ω)`). -/
theorem condEventProb_coord_hit_ge_of_hasUniformCoordHitting {n s : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {A : ℕ → Set Ω} {jIdx : ℕ → Ω → Fin n}
    {c : Fin n → ℝ} (hhit : HasUniformCoordHitting ℱ μ x A jIdx c) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ j ∈ inactiveSupport (x (k + 1) ω),
      (c j / ((inactiveSupport (x (k + 1) ω)).card : ℝ)) * condEventProb ℱ μ A k ω ≤
        condEventProb ℱ μ (fun m ↦ A m ∩ {ω' | jIdx m ω' = j}) k ω ∧
      (IsFullSupport s (x (k + 1) ω) →
        s < n ∧ (c j / ((n : ℝ) - (s : ℝ))) * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun m ↦ A m ∩ {ω' | jIdx m ω' = j}) k ω) := by
  filter_upwards [hhit.2 k] with ω hω j hj
  have hcard_pos : 0 < (inactiveSupport (x (k + 1) ω)).card := Finset.card_pos.mpr ⟨j, hj⟩
  have hcard_pos_r : (0 : ℝ) < ((inactiveSupport (x (k + 1) ω)).card : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  have h1 : (c j / ((inactiveSupport (x (k + 1) ω)).card : ℝ)) * condEventProb ℱ μ A k ω ≤
      condEventProb ℱ μ (fun m ↦ A m ∩ {ω' | jIdx m ω' = j}) k ω := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcard_pos_r,
      mul_comm _ (((inactiveSupport (x (k + 1) ω)).card : ℝ))]
    exact hω j hj
  refine ⟨h1, fun hfull ↦ ?_⟩
  have hcard_eq : (inactiveSupport (x (k + 1) ω)).card = n - s := by
    rw [card_inactiveSupport_eq, isFullSupport_iff.mp hfull]
  have hsn : s < n := by omega
  have hcast : ((inactiveSupport (x (k + 1) ω)).card : ℝ) = (n : ℝ) - (s : ℝ) := by
    rw [hcard_eq, Nat.cast_sub hsn.le]
  exact ⟨hsn, hcast ▸ h1⟩

end MeasurabilityAndFactorization

/-! ### 3. Support separation and subsequential support identification -/

section SupportStability

variable {n : ℕ}

/-- **Uniform support separation along a convergent subsequence**:
along any subsequence `x (φ ℓ) → xStar`, the coordinates in `activeSupport xStar` remain uniformly
bounded away from zero for all sufficiently large `ℓ`. -/
theorem uniform_support_separation_of_tendsto {x : ℕ → EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (htend : Tendsto (fun ℓ ↦ x (φ ℓ)) atTop (𝓝 xStar)) :
    ∃ ε > 0, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ i ∈ activeSupport xStar, ε ≤ |x (φ ℓ) i| := by
  by_cases hne : (activeSupport xStar).Nonempty
  · let m : ℝ := (activeSupport xStar).inf' hne fun i ↦ |xStar i|
    have hm_pos : 0 < m := by
      obtain ⟨i, hi, hi_eq⟩ := (activeSupport xStar).exists_mem_eq_inf' hne fun j ↦ |xStar j|
      change 0 < (activeSupport xStar).inf' hne fun j ↦ |xStar j|
      rw [hi_eq, abs_pos]
      exact mem_activeSupport_iff.mp hi
    obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp htend) (m / 2) (half_pos hm_pos))
    refine ⟨m / 2, half_pos hm_pos, ℓ₀, fun ℓ hℓ i hi ↦ ?_⟩
    have hdist : ‖x (φ ℓ) - xStar‖ < m / 2 := by
      simpa only [dist_eq_norm] using hℓ₀ ℓ hℓ
    have hcoord : |x (φ ℓ) i - xStar i| < m / 2 :=
      (EuclideanSpace.abs_apply_le_pi_norm (x (φ ℓ) - xStar) i).trans_lt
        ((EuclideanSpace.pi_norm_le_norm (x (φ ℓ) - xStar)).trans_lt hdist)
    have hmi : m ≤ |xStar i| := Finset.inf'_le (fun j ↦ |xStar j|) hi
    have htri := abs_sub_abs_le_abs_sub (xStar i) (x (φ ℓ) i)
    rw [abs_sub_comm] at htri
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, 0, fun _ _ i hi ↦ absurd (hne ▸ hi) (Finset.notMem_empty i)⟩

/-- **Subsequential support stability**: if
`x k ∈ sparseSet n s` for all `k` and `x (φ ℓ) → xStar` with `IsFullSupport s xStar`, then
eventually `activeSupport (x (φ ℓ)) = activeSupport xStar` and `IsFullSupport s (x (φ ℓ))`. -/
theorem eventually_activeSupport_eq_of_tendsto {s : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_sparse : ∀ k, x k ∈ sparseSet n s) (hfull : IsFullSupport s xStar)
    (htend : Tendsto (fun ℓ ↦ x (φ ℓ)) atTop (𝓝 xStar)) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀,
      activeSupport (x (φ ℓ)) = activeSupport xStar ∧ IsFullSupport s (x (φ ℓ)) := by
  obtain ⟨ε, hε, ℓ₀, hℓ₀⟩ := uniform_support_separation_of_tendsto htend
  refine ⟨ℓ₀, fun ℓ hℓ ↦ ?_⟩
  have hsub : activeSupport xStar ⊆ activeSupport (x (φ ℓ)) := fun i hi ↦
    mem_activeSupport_iff.mpr (abs_pos.mp (lt_of_lt_of_le hε (hℓ₀ ℓ hℓ i hi)))
  have hcard : (activeSupport (x (φ ℓ))).card ≤ (activeSupport xStar).card := by
    rw [card_activeSupport_eq_l0Norm, card_activeSupport_eq_l0Norm, isFullSupport_iff.mp hfull]
    exact mem_sparseSet_iff.mp (hx_sparse (φ ℓ))
  have hsupp : activeSupport (x (φ ℓ)) = activeSupport xStar :=
    (Finset.eq_of_subset_of_card_le hsub hcard).symm
  exact ⟨hsupp, by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hsupp, card_activeSupport_eq_l0Norm,
      isFullSupport_iff.mp hfull]⟩

end SupportStability

/-! ### 4. Almost-sure ZCW stationarity -/

section GlobalConvergence

private noncomputable def ratVec {n : ℕ} (q : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (q i : ℝ)

private lemma exists_rat_ball_subset_nhds {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : N ∈ 𝓝 xStar) :
    ∃ (q : Fin n → ℚ) (r₀ : ℚ), 0 < r₀ ∧
      xStar ∈ Metric.ball (ratVec q) (r₀ : ℝ) ∧
      Metric.ball (ratVec q) (r₀ : ℝ) ⊆ N := by
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_rat_btwn (half_pos hρ_pos)
  have hr₀_q : (0 : ℚ) < r₀ := Rat.cast_pos.mp hr₀_pos
  let δ : ℝ := (r₀ : ℝ) / (2 * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  choose q hq_gt hq_lt using fun i : Fin n ↦
    exists_rat_btwn (show xStar i - δ < xStar i + δ by linarith)
  have hdist : dist xStar (ratVec q) ≤ (r₀ : ℝ) / 2 := by
    rw [dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ i : Fin n, (xStar i - ratVec q i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
      have habs : |xStar i - ratVec q i| ≤ δ := by
        change |xStar i - (q i : ℝ)| ≤ δ
        exact abs_le.mpr ⟨by linarith [hq_lt i], by linarith [hq_gt i]⟩
      rw [← sq_abs (xStar i - ratVec q i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin n, (xStar i - ratVec q i) ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ = ((n : ℝ) / ((n : ℝ) + 1) ^ 2) * ((r₀ : ℝ) / 2) ^ 2 := by dsimp [δ]; field_simp
      _ ≤ 1 * ((r₀ : ℝ) / 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
          exact (div_le_one hn1).mpr (by nlinarith)
      _ = ((r₀ : ℝ) / 2) ^ 2 := one_mul _
  refine ⟨q, r₀, hr₀_q, Metric.mem_ball.mpr (by linarith), fun y hy ↦ hρ_sub ?_⟩
  have hy' : dist y (ratVec q) < (r₀ : ℝ) := Metric.mem_ball.mp hy
  rw [Metric.mem_ball]
  calc dist y xStar
      ≤ dist y (ratVec q) + dist (ratVec q) xStar := dist_triangle _ _ _
    _ = dist y (ratVec q) + dist xStar (ratVec q) := by rw [dist_comm (ratVec q) xStar]
    _ < (r₀ : ℝ) + (r₀ : ℝ) / 2 := by linarith
    _ < ρ := by linarith

private lemma ae_frequently_hit_all_tuples {n s : ℕ}
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {A : ℕ → Set Ω}
    {T : ℕ → Ω → Finset (Fin n)} {p_inj : ℝ}
    (hx_meas : ∀ k, Measurable[ℱ k] (x (k + 1)))
    (hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)))
    (hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀})
    (hp_inj : 0 < p_inj)
    (hact_lb : ∀ k, ∀ᵐ ω ∂μ, IsFullSupport s (x (k + 1) ω) → p_inj ≤ condEventProb ℱ μ A k ω) :
    ∀ᵐ ω ∂μ, ∀ (TStar : Finset (Fin n)) (q : Fin n → ℚ) (r₀ : ℚ) (m : ℕ), 0 < r₀ →
      (∃ᶠ k in atTop,
        x (k + 1) ω ∈ Metric.ball (ratVec q) (r₀ : ℝ) ∧ IsFullSupport s (x (k + 1) ω) ∧
        ((1 : ℝ) / ((m : ℝ) + 1)) * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω) →
      ∃ᶠ k in atTop,
        x (k + 1) ω ∈ Metric.ball (ratVec q) (r₀ : ℝ) ∧ IsFullSupport s (x (k + 1) ω) ∧
        ω ∈ A (k + 1) ∧ T (k + 1) ω = TStar := by
  simp only [ae_all_iff]
  intro TStar q r₀ m _
  let G : ℕ → Set Ω := fun k ↦
    {ω | x (k + 1) ω ∈ Metric.ball (ratVec q) (r₀ : ℝ) ∧ IsFullSupport s (x (k + 1) ω) ∧
      ((1 : ℝ) / ((m : ℝ) + 1)) * condEventProb ℱ μ A k ω ≤
        condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω}
  let F : ℕ → Set Ω := fun k ↦
    match k with
    | 0 => ∅
    | k + 1 => G k ∩ (A (k + 1) ∩ {ω | T (k + 1) ω = TStar})
  have hG_meas : ∀ k, MeasurableSet[ℱ k] (G k) := fun k ↦ by
    let instFk : MeasurableSpace Ω := ℱ k
    have h1 : MeasurableSet[ℱ k] {ω | x (k + 1) ω ∈ Metric.ball (ratVec q) (r₀ : ℝ)} :=
      Metric.isOpen_ball.measurableSet.preimage (hx_meas k)
    have h2 : MeasurableSet[ℱ k] {ω | IsFullSupport s (x (k + 1) ω)} :=
      (measurableSet_l0Norm_eq n s).preimage (hx_meas k)
    have hA_m := (stronglyMeasurable_condEventProb ℱ μ A k).measurable
    have hAT_m :=
      (stronglyMeasurable_condEventProb ℱ μ
        (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k).measurable
    have h3 : MeasurableSet[ℱ k]
        {ω | ((1 : ℝ) / ((m : ℝ) + 1)) * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω} :=
      measurableSet_le (measurable_const.mul hA_m) hAT_m
    exact h1.inter (h2.inter h3)
  have hF_meas : ∀ k, MeasurableSet[ℱ k] (F k) := fun k ↦ by
    cases k with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ k =>
      exact (ℱ.mono (Nat.le_succ k) _ (hG_meas k)).inter ((hA_meas k).inter (hT_meas k TStar))
  have hcond_lb : ∀ k, ∀ᵐ ω ∂μ, ω ∈ G k →
      p_inj / ((m : ℝ) + 1) ≤ condEventProb ℱ μ F k ω := fun k ↦ by
    let E' : Set Ω := A (k + 1) ∩ {ω | T (k + 1) ω = TStar}
    have hE'_meas : MeasurableSet[ℱ (k + 1)] E' := (hA_meas k).inter (hT_meas k TStar)
    have hG_lb : ∀ᵐ ω ∂μ, ω ∈ G k →
        p_inj / ((m : ℝ) + 1) ≤ μ[E'.indicator (1 : Ω → ℝ) | ℱ k] ω := by
      filter_upwards [hact_lb k] with ω hact hωG
      have hAp : p_inj ≤ condEventProb ℱ μ A k ω := hact hωG.2.1
      have hhm : 0 ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      calc p_inj / ((m : ℝ) + 1)
          = ((1 : ℝ) / ((m : ℝ) + 1)) * p_inj := by ring
        _ ≤ ((1 : ℝ) / ((m : ℝ) + 1)) * condEventProb ℱ μ A k ω :=
            mul_le_mul_of_nonneg_left hAp hhm
        _ ≤ condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω := hωG.2.2
        _ = μ[E'.indicator (1 : Ω → ℝ) | ℱ k] ω := by rw [condEventProb_apply]
    filter_upwards [condExp_indicator_inter_ge_of_measurableSet_left (μ := μ)
      (hG_meas k) hE'_meas hG_lb] with ω hle hωG
    simpa [F, E', condEventProb_apply] using hle hωG
  filter_upwards [ae_all_iff.mpr hcond_lb, levy_cond_borel_cantelli (μ := μ) hF_meas]
    with ω hlb hlevy
  intro hfreqG
  have hnsum : ¬ Summable (fun k ↦ condEventProb ℱ μ F k ω) := by
    intro hsum
    have hpos : 0 < p_inj / ((m : ℝ) + 1) := by positivity
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hsum.tendsto_atTop_zero (Iio_mem_nhds hpos))
    obtain ⟨k, hk, hωGk⟩ := Filter.frequently_atTop.mp hfreqG K
    exact absurd (hlb k hωGk) (not_le_of_gt (hK k hk))
  have hlim : ω ∈ Filter.limsup F Filter.atTop := hlevy hnsum
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hlim
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨k, hk, hFk⟩ := hlim (N + 1)
  cases k with
  | zero => omega
  | succ k' => exact ⟨k', by omega, hFk.1.1, hFk.1.2.1, hFk.2.1, hFk.2.2⟩

/-- **Almost-sure ZCW restricted-subproblem optimality**:
under sublevel boundedness, local Lipschitz gradient, and subproblem accuracy
(Assumptions 1–3), full-support activation lower bound
Eq. (21), local support-hitting lower bound Eq. (25), and restricted
ZCW subproblem solvability and insertion with `\varepsilon_T^k \to 0`, almost surely every
full-support accumulation point `x*` minimizes `f` over `liftedFixedSupport C T*` for every ZCW
super support `T*` of `x*`. -/
theorem ae_zcwSubproblemMin_accumulation_of_rzcw_pss
    {n s : ℕ} {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hlip : LipschitzGradOnBounded C f g)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {cand : ℕ → Ω → Set (EuclideanSpace ℝ (Fin n))}
    {ξ : ℕ → Ω → ℝ} {A : ℕ → Set Ω} {T : ℕ → Ω → Finset (Fin n)}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εT : ℕ → Ω → ℝ} {p_inj : ℝ}
    (hx_meas : ∀ k, Measurable[ℱ k] (x (k + 1)))
    (hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)))
    (hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀})
    (hbdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (feasibleSublevel C s f (x 0 ω)))
    (hx_feas : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ C ∩ sparseSet n s)
    (hcand_fin : ∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite) (hx_mem : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ cand k ω)
    (hx_next : ∀ᵐ ω ∂μ, ∀ k, x (k + 1) ω ∈ cand k ω)
    (hacc : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ candMin f (cand k ω) + ξ k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ f (x k ω))
    (hξ : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) ∨
      ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ω ≤ η * candGap f (x k ω) (cand k ω))
    (hp_inj : 0 < p_inj)
    (hact_lb : ∀ k, ∀ᵐ ω ∂μ, IsFullSupport s (x (k + 1) ω) → p_inj ≤ condEventProb ℱ μ A k ω)
    (hhit : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      (∃ z ∈ liftedFixedSupport C TStar, f z < f xStar) →
      ∃ N ∈ 𝓝 xStar, ∃ c₀ > 0, ∀ k, x (k + 1) ω ∈ N → IsFullSupport s (x (k + 1) ω) →
        c₀ * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω)
    (hsolve : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
        IsMinOn f (liftedFixedSupport C (T (k + 1) ω)) zMin)
    (hr_cand : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      r (k + 1) ω ∈ cand (k + 1) ω ∧
      f (r (k + 1) ω) ≤ candMin f (liftedFixedSupport C (T (k + 1) ω)) + εT (k + 1) ω)
    (hεT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ εT k ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      ∀ y ∈ liftedFixedSupport C TStar, f xStar ≤ f y := by
  have hae_A_nn : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ condEventProb ℱ μ A k ω :=
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ A)
  have hae_tuples := ae_frequently_hit_all_tuples hx_meas hA_meas hT_meas hp_inj hact_lb
  filter_upwards [hbdd, hx_feas, hcand_fin, hx_mem, hx_next, hacc, hmono, hξ, hhit, hsolve,
    hr_cand, hεT, hae_A_nn, hae_tuples] with
    ω hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω hhitω hsolveω
    hr_candω hεTω hA_nnω htuplesω
  intro xStar hclust hfull TStar hTStar y hy
  by_contra hlt
  push Not at hlt
  set δ₀ : ℝ := (f xStar - f y) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hlt)
  obtain ⟨N₁, hN₁, hdec⟩ := uniform_descent_on_support hlip.continuous.continuousAt hδ₀
    (show f y ≤ f xStar - 2 * δ₀ by dsimp [δ₀]; linarith)
  obtain ⟨N₂, hN₂, c₀, hc₀, hlocal⟩ := hhitω xStar hclust hfull TStar hTStar ⟨y, hy, hlt⟩
  obtain ⟨q, r₀, hr₀, hball_mem, hball_sub⟩ :=
    exists_rat_ball_subset_nhds xStar (Filter.inter_mem hN₁ hN₂)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc₀
  have h1m : (1 : ℝ) / ((m : ℝ) + 1) ≤ c₀ := hm.le
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hclust.tendsto_subseq
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_activeSupport_eq_of_tendsto
    (fun k ↦ (hx_feasω k).2) hfull hφ_tend
  obtain ⟨ℓ₁, hℓ₁⟩ := Filter.eventually_atTop.mp (hφ_tend (Metric.isOpen_ball.mem_nhds hball_mem))
  have hfreqG : ∃ᶠ k in atTop,
      x (k + 1) ω ∈ Metric.ball (ratVec q) (r₀ : ℝ) ∧ IsFullSupport s (x (k + 1) ω) ∧
      ((1 : ℝ) / ((m : ℝ) + 1)) * condEventProb ℱ μ A k ω ≤
        condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω := by
    rw [Filter.frequently_atTop]
    intro N
    let ℓ := max (max ℓ₀ ℓ₁) (N + 1)
    have hφ_ge : N + 1 ≤ φ ℓ := (le_max_right (max ℓ₀ ℓ₁) (N + 1)).trans (hφ_mono.id_le ℓ)
    have h1 : 1 ≤ φ ℓ := by omega
    have hsucc : (φ ℓ - 1) + 1 = φ ℓ := Nat.sub_add_cancel h1
    refine ⟨φ ℓ - 1, by omega, ?_, ?_, ?_⟩
    · rw [hsucc]; exact hℓ₁ ℓ ((le_max_right ℓ₀ ℓ₁).trans (le_max_left _ _))
    · rw [hsucc]; exact (hℓ₀ ℓ ((le_max_left ℓ₀ ℓ₁).trans (le_max_left _ _))).2
    · have hmem12 : x ((φ ℓ - 1) + 1) ω ∈ N₁ ∩ N₂ :=
        hball_sub (by rw [hsucc]; exact hℓ₁ ℓ ((le_max_right ℓ₀ ℓ₁).trans (le_max_left _ _)))
      have hfull_k : IsFullSupport s (x ((φ ℓ - 1) + 1) ω) := by
        rw [hsucc]; exact (hℓ₀ ℓ ((le_max_left ℓ₀ ℓ₁).trans (le_max_left _ _))).2
      exact (mul_le_mul_of_nonneg_right h1m (hA_nnω (φ ℓ - 1))).trans
        (hlocal (φ ℓ - 1) hmem12.2 hfull_k)
  have hfreqF := htuplesω TStar q r₀ m hr₀ hfreqG
  obtain ⟨_, _, htend_Δ, _, htend_ξ⟩ := tendsto_obj_and_deltas_of_subproblemAccuracy
    hC.isClosed hlip.continuous hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω
  have htend_Δ1 : Tendsto (fun k ↦ f (x (k + 1) ω) - f (x (k + 2) ω)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_assoc] using htend_Δ.comp (tendsto_add_atTop_nat 1)
  have htend_ξ1 : Tendsto (fun k ↦ ξ (k + 1) ω) atTop (𝓝 0) :=
    htend_ξ.comp (tendsto_add_atTop_nat 1)
  have htend_ε1 : Tendsto (fun k ↦ εT (k + 1) ω) atTop (𝓝 0) :=
    hεTω.comp (tendsto_add_atTop_nat 1)
  have hpos3 : (0 : ℝ) < δ₀ / 3 := by positivity
  have hev_small : ∀ᶠ k in atTop,
      f (x (k + 1) ω) - f (x (k + 2) ω) < δ₀ / 3 ∧ ξ (k + 1) ω < δ₀ / 3 ∧
      εT (k + 1) ω < δ₀ / 3 :=
    (htend_Δ1.eventually (Iio_mem_nhds hpos3)).and
      ((htend_ξ1.eventually (Iio_mem_nhds hpos3)).and (htend_ε1.eventually (Iio_mem_nhds hpos3)))
  obtain ⟨k, ⟨hΔ_lt, hξ_lt, hε_lt⟩, hball_k, hfull_k, hAk, hTk⟩ :=
    (hev_small.and_frequently hfreqF).exists
  obtain ⟨zMin, _, hzMin⟩ := hsolveω k hAk hfull_k
  have hbdd_T : BddBelow (f '' liftedFixedSupport C TStar) := by
    rw [← hTk]; exact ⟨f zMin, by rintro _ ⟨z, hz, rfl⟩; exact hzMin hz⟩
  have hcand_T : candMin f (liftedFixedSupport C TStar) ≤ f y := csInf_le hbdd_T ⟨y, hy, rfl⟩
  obtain ⟨hr_mem, hr_le⟩ := hr_candω k hAk hfull_k
  have hr_le' : f (r (k + 1) ω) ≤ f y + εT (k + 1) ω := by rw [hTk] at hr_le; linarith
  have hacc_k : f (x (k + 2) ω) ≤ f (r (k + 1) ω) + ξ (k + 1) ω :=
    (haccω (k + 1)).trans (add_le_add (candMin_le f (hcand_finω (k + 1)) hr_mem) le_rfl)
  have hdec_k : f y ≤ f (x (k + 1) ω) - δ₀ := hdec _ (hball_sub hball_k).1
  linarith

/-- **Almost-sure ZCW stationarity of `RZCW-PSS`**: adding basic
feasibility at full-support accumulation points yields almost-sure `IsZCWPoint` stationarity. -/
theorem ae_isZCWPoint_accumulation_of_rzcw_pss
    {n s : ℕ} {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hlip : LipschitzGradOnBounded C f g)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {cand : ℕ → Ω → Set (EuclideanSpace ℝ (Fin n))}
    {ξ : ℕ → Ω → ℝ} {A : ℕ → Set Ω} {T : ℕ → Ω → Finset (Fin n)}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εT : ℕ → Ω → ℝ} {p_inj : ℝ}
    (hx_meas : ∀ k, Measurable[ℱ k] (x (k + 1)))
    (hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)))
    (hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀})
    (hbdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (feasibleSublevel C s f (x 0 ω)))
    (hx_feas : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ C ∩ sparseSet n s)
    (hcand_fin : ∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite) (hx_mem : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ cand k ω)
    (hx_next : ∀ᵐ ω ∂μ, ∀ k, x (k + 1) ω ∈ cand k ω)
    (hacc : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ candMin f (cand k ω) + ξ k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ f (x k ω))
    (hξ : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) ∨
      ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ω ≤ η * candGap f (x k ω) (cand k ω))
    (hp_inj : 0 < p_inj)
    (hact_lb : ∀ k, ∀ᵐ ω ∂μ, IsFullSupport s (x (k + 1) ω) → p_inj ≤ condEventProb ℱ μ A k ω)
    (hhit : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      (∃ z ∈ liftedFixedSupport C TStar, f z < f xStar) →
      ∃ N ∈ 𝓝 xStar, ∃ c₀ > 0, ∀ k, x (k + 1) ω ∈ N → IsFullSupport s (x (k + 1) ω) →
        c₀ * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω)
    (hsolve : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
        IsMinOn f (liftedFixedSupport C (T (k + 1) ω)) zMin)
    (hr_cand : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      r (k + 1) ω ∈ cand (k + 1) ω ∧
      f (r (k + 1) ω) ≤ candMin f (liftedFixedSupport C (T (k + 1) ω)) + εT (k + 1) ω)
    (hεT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ εT k ω) atTop (𝓝 0))
    (hbf : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      IsBasicFeasible C s g xStar) :
    ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      IsZCWPoint kind C s f g xStar := by
  filter_upwards [ae_zcwSubproblemMin_accumulation_of_rzcw_pss hC hlip hx_meas hA_meas hT_meas
    hbdd hx_feas hcand_fin hx_mem hx_next hacc hmono hξ hp_inj hact_lb hhit hsolve hr_cand hεT,
    hbf] with ω hmin hbfω xStar hclust hfull
  exact ⟨hbfω xStar hclust hfull, hmin xStar hclust hfull⟩

/-- **Restricted projected-gradient corollary for Theorem 3**: when `cand k ω`
eventually dominates (or contains) a single adaptive restricted projected-gradient step
`activeSupportPGTrial C (L k ω) g (x k ω)` chosen with `L₀ ≤ L k ω` by backtracking
majorization and `g` is continuous on `C`, basic feasibility follows via
`isBasicFeasible_of_pg_candidate_cluster_of_lipschitzGradOnBounded`, yielding almost-sure
`IsZCWPoint` stationarity at every full-support accumulation point. -/
theorem ae_isZCWPoint_accumulation_of_pg_candidates
    {n s : ℕ} {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hlip : LipschitzGradOnBounded C f g)
    (hg_cont : ∀ z ∈ C, ContinuousAt g z)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {cand : ℕ → Ω → Set (EuclideanSpace ℝ (Fin n))}
    {ξ : ℕ → Ω → ℝ} {A : ℕ → Set Ω} {T : ℕ → Ω → Finset (Fin n)}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εT : ℕ → Ω → ℝ} {L : ℕ → Ω → ℝ} {p_inj L₀ : ℝ}
    (hx_meas : ∀ k, Measurable[ℱ k] (x (k + 1)))
    (hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)))
    (hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀})
    (hbdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (feasibleSublevel C s f (x 0 ω)))
    (hx_feas : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ C ∩ sparseSet n s)
    (hcand_fin : ∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite) (hx_mem : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ cand k ω)
    (hx_next : ∀ᵐ ω ∂μ, ∀ k, x (k + 1) ω ∈ cand k ω)
    (hacc : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ candMin f (cand k ω) + ξ k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ f (x k ω))
    (hξ : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) ∨
      ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ω ≤ η * candGap f (x k ω) (cand k ω))
    (hp_inj : 0 < p_inj)
    (hact_lb : ∀ k, ∀ᵐ ω ∂μ, IsFullSupport s (x (k + 1) ω) → p_inj ≤ condEventProb ℱ μ A k ω)
    (hhit : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      (∃ z ∈ liftedFixedSupport C TStar, f z < f xStar) →
      ∃ N ∈ 𝓝 xStar, ∃ c₀ > 0, ∀ k, x (k + 1) ω ∈ N → IsFullSupport s (x (k + 1) ω) →
        c₀ * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω)
    (hsolve : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
        IsMinOn f (liftedFixedSupport C (T (k + 1) ω)) zMin)
    (hr_cand : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      r (k + 1) ω ∈ cand (k + 1) ω ∧
      f (r (k + 1) ω) ≤ candMin f (liftedFixedSupport C (T (k + 1) ω)) + εT (k + 1) ω)
    (hεT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ εT k ω) atTop (𝓝 0)) (hL₀ : 0 < L₀)
    (hL_ge : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, L₀ ≤ L k ω)
    (htrial : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∃ z ∈ cand k ω,
      f z ≤ f (activeSupportPGTrial C (L k ω) g (x k ω)))
    (hmaj : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
      let pg := activeSupportPGTrial C (L k ω) g (x k ω)
      f pg ≤ f (x k ω) + ⟪g (x k ω), pg - x k ω⟫_ℝ + (L k ω / 2) * ‖pg - x k ω‖ ^ 2)
    (hbacktrack : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, L₀ < L k ω →
      ∃ L' ≥ L₀, L k ω ≤ 2 * L' ∧
        let pg' := activeSupportPGTrial C L' g (x k ω)
        f (x k ω) + ⟪g (x k ω), pg' - x k ω⟫_ℝ + (L' / 2) * ‖pg' - x k ω‖ ^ 2 < f pg') :
    ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      IsZCWPoint kind C s f g xStar := by
  have hbf : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      IsBasicFeasible C s g xStar := by
    filter_upwards [hbdd, hx_feas, hcand_fin, hx_mem, hx_next, hacc, hmono, hξ,
      hL_ge, htrial, hmaj, hbacktrack] with
      ω hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω
      hL_geω htrialω hmajω hbacktrackω xStar hclust hfull
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hclust.tendsto_subseq
    have hφ_tend' : Tendsto (fun ℓ ↦ x (φ ℓ) ω) atTop (𝓝 xStar) := hφ_tend
    have hxStar_C : xStar ∈ C := hC.isClosed.mem_of_tendsto hφ_tend'
      (Eventually.of_forall fun ℓ ↦ (hx_feasω (φ ℓ)).1)
    obtain ⟨_, _, _, htend_gap, _⟩ := tendsto_obj_and_deltas_of_subproblemAccuracy
      hC.isClosed hlip.continuous hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω
    have htend_gap' : Tendsto (fun ℓ ↦ candGap f (x (φ ℓ) ω) (cand (φ ℓ) ω)) atTop (𝓝 0) :=
      htend_gap.comp hφ_mono.tendsto_atTop
    exact isBasicFeasible_of_pg_candidate_cluster_of_lipschitzGradOnBounded
      (x := fun k ↦ x k ω) (Ω := fun k ↦ cand k ω) (φ := φ) (L := fun k ↦ L k ω)
      hC.isClosed hC.convex hlip (hg_cont xStar hxStar_C) hx_feasω hfull hφ_tend'
      (Eventually.of_forall fun ℓ ↦ hcand_finω (φ ℓ)) htend_gap' hL₀
      (hφ_mono.tendsto_atTop.eventually hL_geω)
      (hφ_mono.tendsto_atTop.eventually htrialω)
      (hφ_mono.tendsto_atTop.eventually hmajω)
      (hφ_mono.tendsto_atTop.eventually hbacktrackω)
  exact ae_isZCWPoint_accumulation_of_rzcw_pss hC hlip hx_meas hA_meas hT_meas hbdd hx_feas
    hcand_fin hx_mem hx_next hacc hmono hξ hp_inj hact_lb hhit hsolve hr_cand hεT hbf

/-- **All-accumulation restricted ZCW optimality under the safeguard**: adding `0 < α`, `0 <
δ_supp`, full-support
`α`-initialization, and safeguard admissibility (`x (k + 1) ω ∈ safeguardAdmissible ...`) upgrades
`ae_zcwSubproblemMin_accumulation_of_rzcw_pss` to all accumulation points almost surely. -/
theorem ae_zcwSubproblemMin_all_accumulation_of_safeguard
    {n s : ℕ} {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hlip : LipschitzGradOnBounded C f g)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {cand : ℕ → Ω → Set (EuclideanSpace ℝ (Fin n))}
    {ξ : ℕ → Ω → ℝ} {A : ℕ → Set Ω} {T : ℕ → Ω → Finset (Fin n)}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εT : ℕ → Ω → ℝ} {p_inj α δ_supp : ℝ}
    (hx_meas : ∀ k, Measurable[ℱ k] (x (k + 1)))
    (hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)))
    (hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀})
    (hbdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (feasibleSublevel C s f (x 0 ω)))
    (hx_feas : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ C ∩ sparseSet n s)
    (hcand_fin : ∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite) (hx_mem : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ cand k ω)
    (hacc : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ candMin f (cand k ω) + ξ k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ f (x k ω))
    (hξ : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) ∨
      ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ω ≤ η * candGap f (x k ω) (cand k ω))
    (hp_inj : 0 < p_inj)
    (hact_lb : ∀ k, ∀ᵐ ω ∂μ, IsFullSupport s (x (k + 1) ω) → p_inj ≤ condEventProb ℱ μ A k ω)
    (hhit : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      (∃ z ∈ liftedFixedSupport C TStar, f z < f xStar) →
      ∃ N ∈ 𝓝 xStar, ∃ c₀ > 0, ∀ k, x (k + 1) ω ∈ N → IsFullSupport s (x (k + 1) ω) →
        c₀ * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω)
    (hsolve : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
        IsMinOn f (liftedFixedSupport C (T (k + 1) ω)) zMin)
    (hr_cand : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      r (k + 1) ω ∈ cand (k + 1) ω ∧
      f (r (k + 1) ω) ≤ candMin f (liftedFixedSupport C (T (k + 1) ω)) + εT (k + 1) ω)
    (hεT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ εT k ω) atTop (𝓝 0))
    (hα : 0 < α) (hδ_supp : 0 < δ_supp) (hfull0 : ∀ᵐ ω ∂μ, IsFullSupport s (x 0 ω))
    (halpha0 : ∀ᵐ ω ∂μ, ∀ i ∈ activeSupport (x 0 ω), α ≤ |x 0 ω i|)
    (hsafe : ∀ᵐ ω ∂μ, ∀ k,
      x (k + 1) ω ∈ safeguardAdmissible s f (x k ω) (cand k ω) α δ_supp) :
    ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      ∀ y ∈ liftedFixedSupport C TStar, f xStar ≤ f y := by
  have hx_next : ∀ᵐ ω ∂μ, ∀ k, x (k + 1) ω ∈ cand k ω := by
    filter_upwards [hsafe] with ω h k; exact (h k).1
  filter_upwards [ae_zcwSubproblemMin_accumulation_of_rzcw_pss hC hlip hx_meas hA_meas hT_meas
    hbdd hx_feas hcand_fin hx_mem hx_next hacc hmono hξ hp_inj hact_lb hhit hsolve hr_cand hεT,
    hbdd, hx_feas, hcand_fin, hx_mem, hx_next, hacc, hmono, hξ, hfull0, halpha0, hsafe] with
    ω hmin hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω hfull0ω halpha0ω hsafeω
    xStar hclust
  obtain ⟨hx_sub, _, _, _, _⟩ := tendsto_obj_and_deltas_of_subproblemAccuracy
    hC.isClosed hlip.continuous hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω
  obtain ⟨_, _, _, _, hstab⟩ := eventual_fullSupport_stabilization_of_safeguard hx_sub
    (bddBelow_feasibleSublevel hC.isClosed s hlip.continuous hbddω)
    hmonoω hα hδ_supp hfull0ω halpha0ω hsafeω
  exact hmin xStar hclust (hstab xStar hclust).2

/-- **Almost-sure ZCW stationarity of all accumulation points under the safeguard**: combining
`eventual_fullSupport_stabilization_of_safeguard` with `ae_isZCWPoint_accumulation_of_rzcw_pss`,
almost surely every accumulation point is a ZCW stationary point (`IsZCWPoint`). -/
theorem ae_isZCWPoint_all_accumulation_of_safeguard
    {n s : ℕ} {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hlip : LipschitzGradOnBounded C f g)
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {cand : ℕ → Ω → Set (EuclideanSpace ℝ (Fin n))}
    {ξ : ℕ → Ω → ℝ} {A : ℕ → Set Ω} {T : ℕ → Ω → Finset (Fin n)}
    {r : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εT : ℕ → Ω → ℝ} {p_inj α δ_supp : ℝ}
    (hx_meas : ∀ k, Measurable[ℱ k] (x (k + 1)))
    (hA_meas : ∀ k, MeasurableSet[ℱ (k + 1)] (A (k + 1)))
    (hT_meas : ∀ k T₀, MeasurableSet[ℱ (k + 1)] {ω | T (k + 1) ω = T₀})
    (hbdd : ∀ᵐ ω ∂μ, Bornology.IsBounded (feasibleSublevel C s f (x 0 ω)))
    (hx_feas : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ C ∩ sparseSet n s)
    (hcand_fin : ∀ᵐ ω ∂μ, ∀ k, (cand k ω).Finite) (hx_mem : ∀ᵐ ω ∂μ, ∀ k, x k ω ∈ cand k ω)
    (hacc : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ candMin f (cand k ω) + ξ k ω)
    (hmono : ∀ᵐ ω ∂μ, ∀ k, f (x (k + 1) ω) ≤ f (x k ω))
    (hξ : ∀ᵐ ω ∂μ, Summable (fun k ↦ ξ k ω) ∨
      ∃ η ∈ Ioo (0 : ℝ) 1, ∀ k, ξ k ω ≤ η * candGap f (x k ω) (cand k ω))
    (hp_inj : 0 < p_inj)
    (hact_lb : ∀ k, ∀ᵐ ω ∂μ, IsFullSupport s (x (k + 1) ω) → p_inj ≤ condEventProb ℱ μ A k ω)
    (hhit : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      ∀ TStar : Finset (Fin n), IsZCWSuperSupport kind s g xStar TStar →
      (∃ z ∈ liftedFixedSupport C TStar, f z < f xStar) →
      ∃ N ∈ 𝓝 xStar, ∃ c₀ > 0, ∀ k, x (k + 1) ω ∈ N → IsFullSupport s (x (k + 1) ω) →
        c₀ * condEventProb ℱ μ A k ω ≤
          condEventProb ℱ μ (fun j ↦ A j ∩ {ω' | T j ω' = TStar}) k ω)
    (hsolve : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      ∃ zMin ∈ liftedFixedSupport C (T (k + 1) ω),
        IsMinOn f (liftedFixedSupport C (T (k + 1) ω)) zMin)
    (hr_cand : ∀ᵐ ω ∂μ, ∀ k, ω ∈ A (k + 1) → IsFullSupport s (x (k + 1) ω) →
      r (k + 1) ω ∈ cand (k + 1) ω ∧
      f (r (k + 1) ω) ≤ candMin f (liftedFixedSupport C (T (k + 1) ω)) + εT (k + 1) ω)
    (hεT : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ εT k ω) atTop (𝓝 0))
    (hα : 0 < α) (hδ_supp : 0 < δ_supp) (hfull0 : ∀ᵐ ω ∂μ, IsFullSupport s (x 0 ω))
    (halpha0 : ∀ᵐ ω ∂μ, ∀ i ∈ activeSupport (x 0 ω), α ≤ |x 0 ω i|)
    (hsafe : ∀ᵐ ω ∂μ, ∀ k,
      x (k + 1) ω ∈ safeguardAdmissible s f (x k ω) (cand k ω) α δ_supp)
    (hbf : ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) → IsFullSupport s xStar →
      IsBasicFeasible C s g xStar) :
    ∀ᵐ ω ∂μ, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ x k ω) →
      IsZCWPoint kind C s f g xStar := by
  have hx_next : ∀ᵐ ω ∂μ, ∀ k, x (k + 1) ω ∈ cand k ω := by
    filter_upwards [hsafe] with ω h k; exact (h k).1
  filter_upwards [ae_isZCWPoint_accumulation_of_rzcw_pss hC hlip hx_meas hA_meas hT_meas
    hbdd hx_feas hcand_fin hx_mem hx_next hacc hmono hξ hp_inj hact_lb hhit hsolve hr_cand hεT
    hbf, hbdd, hx_feas, hcand_fin, hx_mem, hx_next, hacc, hmono, hξ, hfull0, halpha0, hsafe] with
    ω hzcw hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω hfull0ω halpha0ω hsafeω
    xStar hclust
  obtain ⟨hx_sub, _, _, _, _⟩ := tendsto_obj_and_deltas_of_subproblemAccuracy
    hC.isClosed hlip.continuous hbddω hx_feasω hcand_finω hx_memω hx_nextω haccω hmonoω hξω
  obtain ⟨_, _, _, _, hstab⟩ := eventual_fullSupport_stabilization_of_safeguard hx_sub
    (bddBelow_feasibleSublevel hC.isClosed s hlip.continuous hbddω)
    hmonoω hα hδ_supp hfull0ω halpha0ω hsafeω
  exact hzcw xStar hclust (hstab xStar hclust).2

end GlobalConvergence

end Papers.arxiv_2606_28124
