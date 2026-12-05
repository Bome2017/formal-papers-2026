module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.PowersetBoltzmann

/-!
# Unified Thinned Poisson Proposal Framework for Powerset Boltzmann Samplers

This module formalizes the general Poisson thinning reduction underlying Section 3 Proposition 7
and Section 5 of Jean C.
Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`).

Given a combinatorial class `(A, N)` with finite level sets, a size-proposal probability measure
`μN : Measure ℕ`, an upper Poisson loop rate `lamBar : ℝ≥0`, and an acceptance probability profile
`acc : ℕ → ℝ` taking values in `[0, 1]`, each iteration of the thinned sampler draws an outcome in
`Option A` (`some ℓ` for an accepted element `ℓ ∈ 𝒜_n` chosen uniformly in its level set, or `none`
when rejected) with probability mass `thinnedIterPMF N μN acc`. Whenever the thinning balance
identity `(lamBar : ℝ) * thinnedIterPMF N μN acc (some ℓ) = Real.log (1 + z ^ N ℓ)` holds for every
`ℓ : A`:
* the number of accepted loop iterations `thinnedAcceptedCount` follows the Poisson distribution of
  rate `powersetLogGenFun N z = ln C(z)`;
* the union of accepted elements `thinnedOutputFinset` follows the exact powerset Boltzmann
  distribution `powersetBoltzmannPMF N z γ = z ^ N(γ) / C(z)` on `Finset A`.

## Main declarations

* `Papers.arxiv_2601_09508.combCountingSeq_pos_of_finite`,
  `Papers.arxiv_2601_09508.summable_comp_size_iff`,
  `Papers.arxiv_2601_09508.tsum_comp_size_eq_tsum_combCountingSeq`:
  level-set fiber summation identities for combinatorial classes with finite level sets.
* `Papers.arxiv_2601_09508.thinnedIterPMF`,
  `Papers.arxiv_2601_09508.thinnedSamplerMeasure`,
  `Papers.arxiv_2601_09508.thinnedAcceptedCount`,
  `Papers.arxiv_2601_09508.thinnedOutputFinset`:
  single-iteration `Option A` proposal distribution, canonical product occupancy measure, accepted
  iteration count, and realized finite subset of a thinned sampler.
* `Papers.arxiv_2601_09508.IsOccupancyModel.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.hasLaw_thinnedAcceptedCount`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.hasLaw_thinnedAcceptedCount_powersetLogGenFun`:
  general thinned powerset Boltzmann distribution theorem and Poisson thinning law for the accepted
  iteration count.

## Source correspondence

* Section 3, proof of Proposition 7 (, `main.tex`, lines 235–237) and Section 5
  thinning template (`main.tex`, lines 399–484) ↔ `thinnedIterPMF`, `thinnedSamplerMeasure`,
  `thinnedAcceptedCount`, `thinnedOutputFinset`,
  `IsOccupancyModel.hasLaw_thinnedAcceptedCount_powersetLogGenFun`,
  `IsOccupancyModel.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2601_09508

/-! ### Level-set summation and acceptance-ratio helpers -/

section Helpers

variable {A : Type*}

private lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

/-- For `0 ≤ x`, the ratio `Real.log (1 + x) / x` lies in `[0, 1]`. -/
theorem log_one_add_div_self_mem_Icc {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) / x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hx, ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (div_le_one hx_pos).mpr (log_one_add_le_self hx)

/-- If the level set `combLevelSet N (N ℓ)` is finite, then `0 < combCountingSeq N (N ℓ)`. -/
theorem combCountingSeq_pos_of_finite (N : A → ℕ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite) (ℓ : A) :
    0 < combCountingSeq N (N ℓ) := by
  rw [combCountingSeq_def]
  exact (Set.ncard_pos (hfin (N ℓ))).mpr ⟨ℓ, by simp⟩

private lemma finite_fiber_of_combLevelSet (N : A → ℕ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite) (n : ℕ) : Finite {ℓ : A // N ℓ = n} :=
  ((combLevelSet_def N n ▸ hfin n : ({ℓ : A | N ℓ = n} : Set A).Finite)).to_subtype

/-- On each finite level-set fiber `{ℓ : A // N ℓ = n}`, summing `w ∘ N` gives `a_n * w n`. -/
theorem tsum_fiber_combCountingSeq (N : A → ℕ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite) (w : ℕ → ℝ) (n : ℕ) :
    (∑' x : {ℓ : A // N ℓ = n}, w (N x.1)) = (combCountingSeq N n : ℝ) * w n := by
  have : Finite {ℓ : A // N ℓ = n} := finite_fiber_of_combLevelSet N hfin n
  cases nonempty_fintype {ℓ : A // N ℓ = n}
  rw [tsum_fintype, show (∑ x : {ℓ : A // N ℓ = n}, w (N x.1)) =
    ∑ _x : {ℓ : A // N ℓ = n}, w n from Finset.sum_congr rfl fun x _ ↦ by rw [x.2],
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [combCountingSeq_def, combLevelSet_def, Set.ncard_def, ← ENat.card_coe_set_eq,
    ENat.card_eq_coe_natCard, ENat.toNat_natCast, Nat.card_eq_fintype_card]
  rfl

/-- For `w ≥ 0` and finite level sets, `∑' ℓ, w (N ℓ)` is summable if and only if
`∑' n, a_n * w n` is summable. -/
theorem summable_comp_size_iff (N : A → ℕ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite) {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 ≤ w n) :
    Summable (fun ℓ : A ↦ w (N ℓ)) ↔
      Summable (fun n : ℕ ↦ (combCountingSeq N n : ℝ) * w n) := by
  rw [← (Equiv.sigmaFiberEquiv N).summable_iff]
  change Summable (fun p : Σ n : ℕ, {ℓ : A // N ℓ = n} ↦ w (N ((Equiv.sigmaFiberEquiv N) p))) ↔ _
  rw [summable_sigma_of_nonneg (fun p ↦ hw (N ((Equiv.sigmaFiberEquiv N) p)))]
  have hfib : ∀ n : ℕ, Summable (fun x : {ℓ : A // N ℓ = n} ↦ w (N x.1)) := fun n ↦ by
    have := finite_fiber_of_combLevelSet N hfin n
    exact Summable.of_finite
  simp only [Equiv.sigmaFiberEquiv_apply, hfib, forall_const, true_and,
    tsum_fiber_combCountingSeq N hfin w]

/-- For `w ≥ 0` and finite level sets, `∑' ℓ, w (N ℓ) = ∑' n, a_n * w n`. -/
theorem tsum_comp_size_eq_tsum_combCountingSeq (N : A → ℕ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite) {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 ≤ w n) :
    (∑' ℓ : A, w (N ℓ)) = ∑' n : ℕ, (combCountingSeq N n : ℝ) * w n := by
  by_cases hsum : Summable (fun ℓ : A ↦ w (N ℓ))
  · have hsum_sigma : Summable (fun p : Σ n : ℕ, {ℓ : A // N ℓ = n} ↦
        w (N ((Equiv.sigmaFiberEquiv N) p))) :=
      (Equiv.sigmaFiberEquiv N).summable_iff.mpr hsum
    have hsum_fiber : ∀ n : ℕ,
        Summable (fun x : {ℓ : A // N ℓ = n} ↦ w (N ((Equiv.sigmaFiberEquiv N) ⟨n, x⟩))) :=
      fun n ↦ by
        have := finite_fiber_of_combLevelSet N hfin n
        exact Summable.of_finite
    rw [← (Equiv.sigmaFiberEquiv N).tsum_eq, hsum_sigma.tsum_sigma' hsum_fiber]
    exact tsum_congr fun n ↦ by
      simpa only [Equiv.sigmaFiberEquiv_apply] using tsum_fiber_combCountingSeq N hfin w n
  · have hsum_n : ¬ Summable (fun n : ℕ ↦ (combCountingSeq N n : ℝ) * w n) := by
      rwa [← summable_comp_size_iff N hfin hw]
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum_n]

/-- If `(combCountingSeq N n : ℝ) ≤ B n` for all `n`, `0 ≤ z`, and `∑' n, B n * z ^ n` has sum `S`,
then `∑' ℓ, Real.log (1 + z ^ N ℓ)` is summable and `powersetLogGenFun N z ≤ S`. -/
theorem summable_and_powersetLogGenFun_le_of_hasSum_bound (N : A → ℕ) {B : ℕ → ℝ}
    {z S : ℝ} (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hbound : ∀ n : ℕ, (combCountingSeq N n : ℝ) ≤ B n) (hz0 : 0 ≤ z)
    (hB : HasSum (fun n : ℕ ↦ B n * z ^ n) S) :
    Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) ∧ powersetLogGenFun N z ≤ S := by
  have hw : ∀ n : ℕ, 0 ≤ Real.log (1 + z ^ n) := fun n ↦
    Real.log_nonneg (by linarith [pow_nonneg hz0 n])
  have hle : ∀ n : ℕ, (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n) ≤ B n * z ^ n := fun n ↦
    calc
      (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n)
          ≤ B n * Real.log (1 + z ^ n) := mul_le_mul_of_nonneg_right (hbound n) (hw n)
      _ ≤ B n * z ^ n := mul_le_mul_of_nonneg_left (log_one_add_le_self (pow_nonneg hz0 n))
          (le_trans (Nat.cast_nonneg _) (hbound n))
  have hsum_n : Summable (fun n : ℕ ↦ (combCountingSeq N n : ℝ) * Real.log (1 + z ^ n)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hw n)) hle hB.summable
  have hsum_A : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) :=
    (summable_comp_size_iff N hfin hw).mpr hsum_n
  refine ⟨hsum_A, ?_⟩
  rw [powersetLogGenFun_eq_tsum_combCountingSeq N hfin hsum_A, ← hB.tsum_eq]
  exact hsum_n.tsum_le_tsum hle hB.summable

end Helpers

/-! ### Unified thinned Poisson proposal framework on `Option A` -/

section ThinnedProposal

variable {Ω A : Type*}

/-- The single-iteration probability mass function on `Option A` of a thinned powerset sampler with
size proposal law `μN : Measure ℕ` and acceptance probability `acc : ℕ → ℝ`. -/
def thinnedIterPMF (N : A → ℕ) (μN : Measure ℕ) (acc : ℕ → ℝ) : Option A → ℝ
  | some ℓ => μN.real {N ℓ} * acc (N ℓ) / (combCountingSeq N (N ℓ) : ℝ)
  | none => 1 - ∑' ℓ : A, (μN.real {N ℓ} * acc (N ℓ) / (combCountingSeq N (N ℓ) : ℝ))

@[simp, grind =]
theorem thinnedIterPMF_some (N : A → ℕ) (μN : Measure ℕ) (acc : ℕ → ℝ) (ℓ : A) :
    thinnedIterPMF N μN acc (some ℓ) =
      μN.real {N ℓ} * acc (N ℓ) / (combCountingSeq N (N ℓ) : ℝ) := (rfl)

@[simp, grind =]
theorem thinnedIterPMF_none (N : A → ℕ) (μN : Measure ℕ) (acc : ℕ → ℝ) :
    thinnedIterPMF N μN acc none =
      1 - ∑' ℓ : A, (μN.real {N ℓ} * acc (N ℓ) / (combCountingSeq N (N ℓ) : ℝ)) := (rfl)

/-- Elements in the same level set `N ℓ₁ = N ℓ₂` have identical single-iteration selection
probability under `thinnedIterPMF`. -/
theorem thinnedIterPMF_some_eq_of_size_eq (N : A → ℕ) (μN : Measure ℕ) (acc : ℕ → ℝ)
    {ℓ₁ ℓ₂ : A} (hN : N ℓ₁ = N ℓ₂) :
    thinnedIterPMF N μN acc (some ℓ₁) = thinnedIterPMF N μN acc (some ℓ₂) := by simp [hN]

/-- When `μN` is a probability measure on `ℕ`, level sets are finite, and `0 ≤ acc n ≤ 1`, the
accepted element probabilities `thinnedIterPMF N μN acc (some ℓ)` are summable over `ℓ : A`. -/
theorem summable_thinnedIterPMF_some (N : A → ℕ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    Summable (fun ℓ : A ↦ thinnedIterPMF N μN acc (some ℓ)) := by
  have hw : ∀ n : ℕ, 0 ≤ μN.real {n} * acc n / (combCountingSeq N n : ℝ) := fun n ↦
    div_nonneg (mul_nonneg measureReal_nonneg (hacc_nonneg n)) (Nat.cast_nonneg _)
  rw [show (fun ℓ : A ↦ thinnedIterPMF N μN acc (some ℓ)) =
      fun ℓ : A ↦ (fun n ↦ μN.real {n} * acc n / (combCountingSeq N n : ℝ)) (N ℓ) from rfl,
    summable_comp_size_iff N hfin hw]
  have hsum_μ : Summable (fun n : ℕ ↦ μN.real {n}) := by
    simpa [TauCeti.Probability.pgf_one] using
      (TauCeti.Probability.hasSum_pgf μN (t := 1) (by norm_num)).summable
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hw n)) (fun n ↦ ?_)
    hsum_μ
  by_cases h0 : combCountingSeq N n = 0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact measureReal_nonneg
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
    exact mul_le_of_le_one_right measureReal_nonneg (hacc_le_one n)

/-- When `combCountingSeq N n = 0 → acc n = 0`, the total single-iteration acceptance probability
`∑' ℓ : A, thinnedIterPMF N μN acc (some ℓ)` equals `∑' n : ℕ, μN.real {n} * acc n`. -/
theorem tsum_thinnedIterPMF_some_eq (N : A → ℕ) (μN : Measure ℕ)
    (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n)
    (hacc_zero : ∀ n : ℕ, combCountingSeq N n = 0 → acc n = 0) :
    (∑' ℓ : A, thinnedIterPMF N μN acc (some ℓ)) = ∑' n : ℕ, μN.real {n} * acc n := by
  have hw : ∀ n : ℕ, 0 ≤ μN.real {n} * acc n / (combCountingSeq N n : ℝ) := fun n ↦
    div_nonneg (mul_nonneg measureReal_nonneg (hacc_nonneg n)) (Nat.cast_nonneg _)
  rw [show (fun ℓ : A ↦ thinnedIterPMF N μN acc (some ℓ)) =
      fun ℓ : A ↦ (fun n ↦ μN.real {n} * acc n / (combCountingSeq N n : ℝ)) (N ℓ) from rfl,
    tsum_comp_size_eq_tsum_combCountingSeq N hfin hw]
  refine tsum_congr fun n ↦ ?_
  by_cases h0 : combCountingSeq N n = 0
  · rw [h0, hacc_zero n h0]
    ring
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)

/-- The total single-iteration acceptance probability `∑' ℓ : A, thinnedIterPMF N μN acc (some ℓ)`
is at most `1`. -/
theorem tsum_thinnedIterPMF_some_le_one (N : A → ℕ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    (∑' ℓ : A, thinnedIterPMF N μN acc (some ℓ)) ≤ 1 := by
  have hw : ∀ n : ℕ, 0 ≤ μN.real {n} * acc n / (combCountingSeq N n : ℝ) := fun n ↦
    div_nonneg (mul_nonneg measureReal_nonneg (hacc_nonneg n)) (Nat.cast_nonneg _)
  rw [show (fun ℓ : A ↦ thinnedIterPMF N μN acc (some ℓ)) =
      fun ℓ : A ↦ (fun n ↦ μN.real {n} * acc n / (combCountingSeq N n : ℝ)) (N ℓ) from rfl,
    tsum_comp_size_eq_tsum_combCountingSeq N hfin hw]
  have hsum_μ : HasSum (fun n : ℕ ↦ μN.real {n}) 1 := by
    simpa [TauCeti.Probability.pgf_one, probReal_univ] using
      TauCeti.Probability.hasSum_pgf μN (t := 1) (by norm_num)
  have hle : ∀ n : ℕ,
      (combCountingSeq N n : ℝ) * (μN.real {n} * acc n / (combCountingSeq N n : ℝ)) ≤
        μN.real {n} := fun n ↦ by
    by_cases h0 : combCountingSeq N n = 0
    · rw [h0, Nat.cast_zero, zero_mul]
      exact measureReal_nonneg
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
      exact mul_le_of_le_one_right measureReal_nonneg (hacc_le_one n)
  have hsum_lhs : Summable (fun n : ℕ ↦ (combCountingSeq N n : ℝ) *
      (μN.real {n} * acc n / (combCountingSeq N n : ℝ))) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hw n)) hle hsum_μ.summable
  rw [← hsum_μ.tsum_eq]
  exact hsum_lhs.tsum_le_tsum hle hsum_μ.summable

/-- Under `0 ≤ acc n ≤ 1`, `thinnedIterPMF N μN acc` is nonnegative on `Option A`. -/
theorem thinnedIterPMF_nonneg (N : A → ℕ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) (x : Option A) :
    0 ≤ thinnedIterPMF N μN acc x := by
  cases x with
  | none =>
    change 0 ≤ 1 - ∑' ℓ : A, thinnedIterPMF N μN acc (some ℓ)
    exact sub_nonneg.mpr (tsum_thinnedIterPMF_some_le_one N μN acc hfin hacc_nonneg hacc_le_one)
  | some ℓ =>
    rw [thinnedIterPMF_some]
    exact div_nonneg (mul_nonneg measureReal_nonneg (hacc_nonneg (N ℓ))) (Nat.cast_nonneg _)

private lemma hasSum_option_of_hasSum_some {g : Option A → ℝ} {s : ℝ}
    (h : HasSum (fun a : A ↦ g (some a)) s) : HasSum g (g none + s) := by
  let g₂ : Option A → ℝ := fun x ↦ Option.casesOn x 0 (fun a ↦ g (some a))
  have hg₂ : HasSum g₂ s := by
    refine ((Option.some_injective A).hasSum_iff ?_).mp h
    intro x hx
    cases x with
    | none => rfl
    | some a => exact (hx ⟨a, rfl⟩).elim
  convert (hasSum_ite_eq (none : Option A) (g none)).add hg₂ using 1
  funext x
  cases x <;> simp [g₂]

/-- Under `0 ≤ acc n ≤ 1`, `thinnedIterPMF N μN acc` sums to `1` over `Option A`. -/
theorem hasSum_thinnedIterPMF (N : A → ℕ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    HasSum (thinnedIterPMF N μN acc) 1 := by
  have hopt := hasSum_option_of_hasSum_some
    (summable_thinnedIterPMF_some N μN acc hfin hacc_nonneg hacc_le_one).hasSum
  simp only [thinnedIterPMF_none, thinnedIterPMF_some, sub_add_cancel] at hopt
  exact hopt

/-- Canonical probability measure on `OccupancySpace (Option A)` realizing a thinned Poisson
sampler with upper loop rate `lamBar`, size proposal `μN`, and acceptance probability `acc`. -/
def thinnedSamplerMeasure (N : A → ℕ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (lamBar : ℝ≥0) (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    Measure (OccupancySpace (Option A)) :=
  occupancyModelMeasure (poissonMeasure lamBar) (thinnedIterPMF N μN acc)
    (thinnedIterPMF_nonneg N μN acc hfin hacc_nonneg hacc_le_one)
    (hasSum_thinnedIterPMF N μN acc hfin hacc_nonneg hacc_le_one)

theorem thinnedSamplerMeasure_def (N : A → ℕ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (lamBar : ℝ≥0) (acc : ℕ → ℝ) (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    thinnedSamplerMeasure N μN lamBar acc hfin hacc_nonneg hacc_le_one =
      occupancyModelMeasure (poissonMeasure lamBar) (thinnedIterPMF N μN acc)
        (thinnedIterPMF_nonneg N μN acc hfin hacc_nonneg hacc_le_one)
        (hasSum_thinnedIterPMF N μN acc hfin hacc_nonneg hacc_le_one) := (rfl)

/-- `thinnedSamplerMeasure` is a probability measure on `OccupancySpace (Option A)`. -/
instance isProbabilityMeasure_thinnedSamplerMeasure (N : A → ℕ) (μN : Measure ℕ)
    [IsProbabilityMeasure μN] (lamBar : ℝ≥0) (acc : ℕ → ℝ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    IsProbabilityMeasure (thinnedSamplerMeasure N μN lamBar acc hfin hacc_nonneg hacc_le_one) := by
  rw [thinnedSamplerMeasure_def]; infer_instance

/-- `thinnedSamplerMeasure` satisfies `IsOccupancyModel` with law `thinnedIterPMF N μN acc`. -/
theorem isOccupancyModel_thinnedSamplerMeasure (N : A → ℕ) (μN : Measure ℕ)
    [IsProbabilityMeasure μN] (lamBar : ℝ≥0) (acc : ℕ → ℝ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    IsOccupancyModel Prod.fst (fun k (ω : OccupancySpace (Option A)) ↦ (ω.2 k).val)
      (thinnedIterPMF N μN acc)
      (thinnedSamplerMeasure N μN lamBar acc hfin hacc_nonneg hacc_le_one) :=
  isOccupancyModel_occupancyModelMeasure _ _ _ _

/-- Under `thinnedSamplerMeasure`, the total loop count `Prod.fst` has law `Poiss(lamBar)`. -/
theorem hasLaw_fst_thinnedSamplerMeasure (N : A → ℕ) (μN : Measure ℕ)
    [IsProbabilityMeasure μN] (lamBar : ℝ≥0) (acc : ℕ → ℝ)
    (hfin : ∀ n : ℕ, (combLevelSet N n).Finite)
    (hacc_nonneg : ∀ n : ℕ, 0 ≤ acc n) (hacc_le_one : ∀ n : ℕ, acc n ≤ 1) :
    HasLaw Prod.fst (poissonMeasure lamBar)
      (thinnedSamplerMeasure N μN lamBar acc hfin hacc_nonneg hacc_le_one) :=
  hasLaw_fst_occupancyModelMeasure _ _ _ _

/-! ### Accepted iteration count and output finite subset of a thinned sampler -/

/-- The number of accepted iterations `#{k < M(ω) | (Y_k(ω)).isSome}` among the first `M(ω)` loop
iterations of a thinned sampler. -/
def thinnedAcceptedCount (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range (M ω), if (Y k ω).isSome then 1 else 0

theorem thinnedAcceptedCount_def (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ω : Ω) :
    thinnedAcceptedCount M Y ω =
      ∑ k ∈ Finset.range (M ω), if (Y k ω).isSome then 1 else 0 := (rfl)

/-- The number of accepted iterations plus the multiplicity of `none` equals `M(ω)`. -/
theorem thinnedAcceptedCount_add_occupancyMult_none (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ω : Ω) :
    thinnedAcceptedCount M Y ω + occupancyMult M Y none ω = M ω := by
  classical
  rw [thinnedAcceptedCount_def, occupancyMult_def, ← Finset.sum_add_distrib]
  have h1 : (∑ k ∈ Finset.range (M ω),
      ((if (Y k ω).isSome then 1 else 0) + (if Y k ω = none then 1 else 0))) =
      ∑ _k ∈ Finset.range (M ω), 1 :=
    Finset.sum_congr rfl fun k _ ↦ by cases Y k ω <;> rfl
  rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The output finite subset `ν'(ω) : Finset A` accumulated by the `for` loop of a thinned sampler,
consisting of all elements `ℓ : A` produced in accepted iterations `k < M(ω)`. -/
def thinnedOutputFinset (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ω : Ω) : Finset A := by
  classical
  exact (occupancyFinset M Y ω).biUnion Option.toFinset

theorem thinnedOutputFinset_def [DecidableEq A] (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ω : Ω) :
    thinnedOutputFinset M Y ω = (occupancyFinset M Y ω).biUnion Option.toFinset := by
  ext ℓ; simp [thinnedOutputFinset]

@[simp, grind =]
theorem mem_thinnedOutputFinset_iff (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ℓ : A) (ω : Ω) :
    ℓ ∈ thinnedOutputFinset M Y ω ↔ some ℓ ∈ occupancyFinset M Y ω := by
  classical
  simp [thinnedOutputFinset]

/-- `ℓ ∈ thinnedOutputFinset M Y ω` if and only if some iteration `k < M(ω)` outputs `some ℓ`. -/
theorem mem_thinnedOutputFinset_iff_exists (M : Ω → ℕ) (Y : ℕ → Ω → Option A) (ℓ : A) (ω : Ω) :
    ℓ ∈ thinnedOutputFinset M Y ω ↔ ∃ k < M ω, Y k ω = some ℓ := by
  rw [mem_thinnedOutputFinset_iff, mem_occupancyFinset_iff, occupancyMult_ne_zero_iff]

/-- `thinnedOutputFinset M Y ω ⊆ T` if and only if
`occupancyFinset M Y ω ⊆ insert none (T.image some)`. -/
theorem thinnedOutputFinset_subset_iff [DecidableEq A] (M : Ω → ℕ) (Y : ℕ → Ω → Option A)
    (T : Finset A) (ω : Ω) :
    thinnedOutputFinset M Y ω ⊆ T ↔
      occupancyFinset M Y ω ⊆ insert none (T.image some) := by
  constructor
  · intro h x hx
    cases x with
    | none => exact Finset.mem_insert_self none _
    | some ℓ =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨ℓ, h ((mem_thinnedOutputFinset_iff M Y ℓ ω).mpr hx), rfl⟩)
  · intro h ℓ hℓ
    rcases Finset.mem_insert.mp (h ((mem_thinnedOutputFinset_iff M Y ℓ ω).mp hℓ)) with hnone | hmem
    · cases hnone
    · rcases Finset.mem_image.mp hmem with ⟨ℓ', hℓ'T, hEq⟩
      cases hEq
      exact hℓ'T

private def rejectedFinset (Y : ℕ → Ω → Option A) (m : ℕ) (ω : Ω) : Finset (Fin m) :=
  Finset.univ.filter (fun k : Fin m ↦ Y k.1 ω = none)

private lemma card_rejectedFinset_eq_occupancyMult_none {M : Ω → ℕ} {Y : ℕ → Ω → Option A}
    {m : ℕ} {ω : Ω} (hM : M ω = m) :
    (rejectedFinset Y m ω).card = occupancyMult M Y none ω := by
  classical
  rw [occupancyMult_def, hM, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole]
  rfl

variable [MeasurableSpace Ω] {M : Ω → ℕ} {Y : ℕ → Ω → Option A} {g : Option A → ℝ} {P : Measure Ω}

/-- In any occupancy model over `Option A`, `thinnedAcceptedCount M Y` is measurable. -/
theorem IsOccupancyModel.measurable_thinnedAcceptedCount (h : IsOccupancyModel M Y g P) :
    Measurable (thinnedAcceptedCount M Y) := by
  have hEq : thinnedAcceptedCount M Y = fun ω ↦ M ω - occupancyMult M Y none ω := by
    funext ω
    have hadd := thinnedAcceptedCount_add_occupancyMult_none M Y ω
    omega
  rw [hEq]
  exact h.measurable_M.sub (h.measurable_occupancyMult none)

/-- In any occupancy model over `Option A`, `{ω | thinnedOutputFinset M Y ω ⊆ T}` is measurable. -/
theorem IsOccupancyModel.measurableSet_thinnedOutputFinset_subset (h : IsOccupancyModel M Y g P)
    (T : Finset A) : MeasurableSet {ω | thinnedOutputFinset M Y ω ⊆ T} := by
  classical
  have hEq : {ω | thinnedOutputFinset M Y ω ⊆ T} =
      {ω | occupancyFinset M Y ω ⊆ insert none (T.image some)} :=
    Set.ext fun ω ↦ thinnedOutputFinset_subset_iff M Y T ω
  rw [hEq]
  exact h.measurableSet_subset_finset (insert none (T.image some))

/-- In any occupancy model over `Option A`, `{ω | thinnedOutputFinset M Y ω = γ}` is measurable. -/
theorem IsOccupancyModel.measurableSet_thinnedOutputFinset_eq (h : IsOccupancyModel M Y g P)
    (γ : Finset A) : MeasurableSet {ω | thinnedOutputFinset M Y ω = γ} := by
  have hEq : {ω | thinnedOutputFinset M Y ω = γ} =
      {ω | thinnedOutputFinset M Y ω ⊆ γ} ∩
        ⋂ ℓ ∈ γ, {ω | occupancyMult M Y (some ℓ) ω ≠ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      mem_thinnedOutputFinset_iff, mem_occupancyFinset_iff, Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  exact (h.measurableSet_thinnedOutputFinset_subset γ).inter
    (γ.measurableSet_biInter fun ℓ _ ↦
      (h.measurable_occupancyMult (some ℓ) (measurableSet_singleton 0)).compl)

/-- Subset-containment probability: `ℙ(ν' ⊆ T) = G_M(g(none) + ∑ ℓ ∈ T, g(some ℓ))`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_subset (h : IsOccupancyModel M Y g P)
    (T : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω ⊆ T} =
      TauCeti.Probability.pgf M P (g none + ∑ ℓ ∈ T, g (some ℓ)) := by
  classical
  have hEq : {ω | thinnedOutputFinset M Y ω ⊆ T} =
      {ω | occupancyFinset M Y ω ⊆ insert none (T.image some)} :=
    Set.ext fun ω ↦ thinnedOutputFinset_subset_iff M Y T ω
  rw [hEq, h.prob_subset_finset (insert none (T.image some)),
    Finset.sum_insert (by simp : (none : Option A) ∉ T.image some),
    Finset.sum_image (fun _ _ _ _ hEq ↦ Option.some.inj hEq)]

/-- Inclusion-exclusion formula for `ℙ(thinnedOutputFinset M Y = γ)` via the probability-generating
function of `M`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_eq (h : IsOccupancyModel M Y g P)
    (γ : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω = γ} =
      ∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
        TauCeti.Probability.pgf M P (g none + ∑ ℓ ∈ T, g (some ℓ)) := by
  classical
  have := h.isProbabilityMeasure
  have hind_eq : P.real {ω | thinnedOutputFinset M Y ω = γ} =
      ∫ ω, ({ω' | thinnedOutputFinset M Y ω' = γ}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_indicator_one (h.measurableSet_thinnedOutputFinset_eq γ)).symm
  have hind_sub (T : Finset A) : P.real {ω | thinnedOutputFinset M Y ω ⊆ T} =
      ∫ ω, ({ω' | thinnedOutputFinset M Y ω' ⊆ T}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_indicator_one (h.measurableSet_thinnedOutputFinset_subset T)).symm
  have hpt (ω : Ω) :
      {ω' | thinnedOutputFinset M Y ω' = γ}.indicator (fun _ ↦ (1 : ℝ)) ω =
        ∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
          ({ω' | thinnedOutputFinset M Y ω' ⊆ T}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact ite_finset_eq_sum_powerset_subset (thinnedOutputFinset M Y ω) γ
  rw [hind_eq]
  simp_rw [hpt]
  rw [integral_finsetSum γ.powerset fun T _ ↦
    ((integrable_const (1 : ℝ)).indicator
      (h.measurableSet_thinnedOutputFinset_subset T)).const_mul _]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [integral_const_mul, ← hind_sub T, h.prob_thinnedOutputFinset_subset T]

/-- Under `∀ ℓ, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)`, the logarithmic generating
series has `HasSum` equal to `(lamBar : ℝ) * (1 - g none)`. -/
theorem IsOccupancyModel.hasSum_log_powerset_of_thinned_rate (h : IsOccupancyModel M Y g P)
    (N : A → ℕ) {lamBar : ℝ≥0} {z : ℝ}
    (hrate : ∀ ℓ : A, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)) :
    HasSum (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) ((lamBar : ℝ) * (1 - g none)) := by
  have h1 : Summable (fun ℓ : A ↦ g (some ℓ)) :=
    h.hasSum_freq.summable.comp_injective (Option.some_injective A)
  have huniq := h.hasSum_freq.unique (hasSum_option_of_hasSum_some h1.hasSum)
  have hval : (∑' ℓ : A, g (some ℓ)) = 1 - g none := by linarith
  have hmul := (hval ▸ h1.hasSum).mul_left (lamBar : ℝ)
  rwa [show (fun i : A ↦ (lamBar : ℝ) * g (some i)) =
    fun ℓ ↦ Real.log (1 + z ^ N ℓ) from funext hrate] at hmul

/-- Under `∀ ℓ, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)`,
`powersetLogGenFun N z = (lamBar : ℝ) * (1 - g none)`. -/
theorem IsOccupancyModel.powersetLogGenFun_eq_of_thinned_rate (h : IsOccupancyModel M Y g P)
    (N : A → ℕ) {lamBar : ℝ≥0} {z : ℝ}
    (hrate : ∀ ℓ : A, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)) :
    powersetLogGenFun N z = (lamBar : ℝ) * (1 - g none) := by
  rw [powersetLogGenFun_def]
  exact (h.hasSum_log_powerset_of_thinned_rate N hrate).tsum_eq

/-- In any occupancy model `IsOccupancyModel M Y g P` over `Option A` with `M ~ Poiss(lamBar)` and
`0 ≤ z`, if `∀ ℓ : A, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)`, then
`thinnedOutputFinset M Y` follows the powerset Boltzmann distribution `powersetBoltzmannPMF N z` on
`Finset A`. -/
theorem IsOccupancyModel.prob_thinnedOutputFinset_eq_powersetBoltzmannPMF
    (h : IsOccupancyModel M Y g P) (N : A → ℕ) {lamBar : ℝ≥0} {z : ℝ} (hz : 0 ≤ z)
    (hM : HasLaw M (poissonMeasure lamBar) P)
    (hrate : ∀ ℓ : A, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)) (γ : Finset A) :
    P.real {ω | thinnedOutputFinset M Y ω = γ} = powersetBoltzmannPMF N z γ := by
  classical
  have hlog_eq := h.powersetLogGenFun_eq_of_thinned_rate N hrate
  rw [h.prob_thinnedOutputFinset_eq γ]
  have hterm (T : Finset A) :
      TauCeti.Probability.pgf M P (g none + ∑ ℓ ∈ T, g (some ℓ)) =
        (∏ ℓ ∈ T, (1 + z ^ N ℓ)) / powersetGenFun N z := by
    rw [TauCeti.Probability.HasLaw.pgf_eq hM, TauCeti.Probability.pgf_poissonMeasure]
    have hsum_T : (lamBar : ℝ) * (∑ ℓ ∈ T, g (some ℓ)) = ∑ ℓ ∈ T, Real.log (1 + z ^ N ℓ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hrate ℓ
    have harg : (lamBar : ℝ) * (g none + (∑ ℓ ∈ T, g (some ℓ)) - 1) =
        (∑ ℓ ∈ T, Real.log (1 + z ^ N ℓ)) - powersetLogGenFun N z := by linarith
    rw [harg, Real.exp_sub, Real.exp_sum, ← powersetGenFun_def]
    congr 1
    exact Finset.prod_congr rfl fun ℓ _ ↦ Real.exp_log (by linarith [pow_nonneg hz (N ℓ)])
  simp_rw [hterm]
  have hsum_alg :
      (∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
          ((∏ ℓ ∈ T, (1 + z ^ N ℓ)) / powersetGenFun N z)) =
        (∑ T ∈ γ.powerset, (∏ ℓ ∈ T, (1 + z ^ N ℓ)) * ∏ ℓ ∈ γ \ T, (-1 : ℝ)) /
          powersetGenFun N z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hT]
    ring
  rw [hsum_alg, ← Finset.prod_add (fun ℓ : A ↦ 1 + z ^ N ℓ) (fun _ : A ↦ (-1 : ℝ)) γ]
  have hnum : (∏ ℓ ∈ γ, ((1 + z ^ N ℓ) + (-1 : ℝ))) = z ^ powersetSize N γ := by
    simp_rw [add_neg_cancel_comm, powersetSize_def, Finset.prod_pow_eq_pow_sum]
  rw [hnum, powersetBoltzmannPMF_def]

/-! ### Poisson thinning law for `thinnedAcceptedCount` -/

private lemma IsOccupancyModel.measurableSet_rejectedFinset_subset
    (h : IsOccupancyModel M Y g P) (m : ℕ) (T : Finset (Fin m)) :
    MeasurableSet ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω ⊆ T}) := by
  have hEq : ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω ⊆ T}) =
      {ω | M ω = m} ∩ ⋂ k ∈ Tᶜ, {ω | Y k.1 ω ≠ none} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.subset_iff, rejectedFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Finset.mem_compl]
    exact ⟨fun ⟨hm, hT⟩ ↦ ⟨hm, fun k hk hY ↦ hk (hT hY)⟩,
      fun ⟨hm, hT⟩ ↦ ⟨hm, fun k hY ↦ Classical.byContradiction fun hk ↦ hT k hk hY⟩⟩
  rw [hEq]
  exact (h.measurable_M (measurableSet_singleton m)).inter
    (Tᶜ.measurableSet_biInter fun k _ ↦ (h.measurableSet_X_eq k.1 none).compl)

private lemma IsOccupancyModel.prob_M_and_rejectedFinset_subset
    (h : IsOccupancyModel M Y g P) (m : ℕ) (T : Finset (Fin m)) :
    P.real ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω ⊆ T}) =
      P.real {ω | M ω = m} * (1 - g none) ^ (m - T.card) := by
  let S : Fin m → Finset (Option A) := fun k ↦ if k ∈ T then ∅ else {none}
  have hEq : ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω ⊆ T}) =
      {ω | M ω = m} ∩ {ω | ∀ k : Fin m, Y k.1 ω ∉ S k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.subset_iff, rejectedFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, S]
    refine ⟨fun ⟨hm, hT⟩ ↦ ⟨hm, fun k ↦ ?_⟩, fun ⟨hm, hS⟩ ↦ ⟨hm, fun k hY ↦ ?_⟩⟩
    · by_cases hk : k ∈ T
      · simp only [hk, ↓reduceIte, Finset.notMem_empty, not_false_eq_true]
      · simp only [hk, ↓reduceIte, Finset.mem_singleton]
        exact fun hY ↦ hk (hT hY)
    · by_contra hk
      have hkS := hS k
      simp [hk, hY] at hkS
  rw [hEq, h.prob_M_and_avoid m S]
  congr 1
  have hprod : (∏ k : Fin m, (1 - ∑ x ∈ S k, g x)) = ∏ k ∈ Tᶜ, (1 - g none) := by
    rw [← Finset.prod_subset (Finset.subset_univ Tᶜ)]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_compl] at hk
      simp [S, hk]
    · intro k _ hk
      rw [Finset.mem_compl, Classical.not_not] at hk
      simp [S, hk]
  rw [hprod, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

private lemma IsOccupancyModel.measurableSet_rejectedFinset_eq
    (h : IsOccupancyModel M Y g P) (m : ℕ) (J : Finset (Fin m)) :
    MeasurableSet ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω = J}) := by
  have hEq : ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω = J}) =
      ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω ⊆ J}) ∩ ⋂ k ∈ J, {ω | Y k.1 ω = none} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      rejectedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter]
    tauto
  rw [hEq]
  exact (h.measurableSet_rejectedFinset_subset m J).inter
    (J.measurableSet_biInter fun k _ ↦ h.measurableSet_X_eq k.1 none)

private lemma IsOccupancyModel.prob_M_and_rejectedFinset_eq
    (h : IsOccupancyModel M Y g P) (m : ℕ) (J : Finset (Fin m)) :
    P.real ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω = J}) =
      P.real {ω | M ω = m} * (1 - g none) ^ (m - J.card) * (g none) ^ J.card := by
  have := h.isProbabilityMeasure
  have hind_eq : P.real ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω = J}) =
      ∫ ω, (({ω' | M ω' = m} ∩
        {ω' | rejectedFinset Y m ω' = J}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_indicator_one (h.measurableSet_rejectedFinset_eq m J)).symm
  have hind_sub (T : Finset (Fin m)) :
      P.real ({ω | M ω = m} ∩ {ω | rejectedFinset Y m ω ⊆ T}) =
        ∫ ω, (({ω' | M ω' = m} ∩
          {ω' | rejectedFinset Y m ω' ⊆ T}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
    (integral_indicator_one (h.measurableSet_rejectedFinset_subset m T)).symm
  have hpt (ω : Ω) :
      ({ω' | M ω' = m} ∩ {ω' | rejectedFinset Y m ω' = J}).indicator (fun _ ↦ (1 : ℝ)) ω =
        ∑ T ∈ J.powerset, (-1 : ℝ) ^ (J.card - T.card) *
          (({ω' | M ω' = m} ∩
            {ω' | rejectedFinset Y m ω' ⊆ T}).indicator (fun _ ↦ (1 : ℝ)) ω) := by
    by_cases hm : M ω = m
    · simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hm, true_and]
      exact ite_finset_eq_sum_powerset_subset (rejectedFinset Y m ω) J
    · rw [Set.indicator_of_notMem (by simp [hm])]
      refine (Finset.sum_eq_zero fun T _ ↦ ?_).symm
      rw [Set.indicator_of_notMem (by simp [hm]), mul_zero]
  rw [hind_eq]
  simp_rw [hpt]
  rw [integral_finsetSum J.powerset fun T _ ↦
    ((integrable_const (1 : ℝ)).indicator
      (h.measurableSet_rejectedFinset_subset m T)).const_mul _]
  have hsum_eq :
      (∑ T ∈ J.powerset,
          ∫ ω, (-1 : ℝ) ^ (J.card - T.card) *
            (({ω' | M ω' = m} ∩
              {ω' | rejectedFinset Y m ω' ⊆ T}).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P) =
        P.real {ω | M ω = m} * (1 - g none) ^ (m - J.card) *
          ∑ T ∈ J.powerset, (∏ _k ∈ T, (1 : ℝ)) * ∏ _k ∈ J \ T, (-(1 - g none)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    have hT_le_J : T.card ≤ J.card := Finset.card_le_card hT
    have hJ_le_m : J.card ≤ m := by simpa using J.card_le_univ
    rw [integral_const_mul, ← hind_sub T, h.prob_M_and_rejectedFinset_subset m T,
      Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hT, show m - T.card = (m - J.card) + (J.card - T.card) by omega,
      pow_add, ← neg_one_mul (1 - g none), mul_pow]
    ring
  rw [hsum_eq, ← Finset.prod_add (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin m ↦ -(1 - g none)) J,
    Finset.prod_const]
  ring

private lemma IsOccupancyModel.prob_M_and_thinnedAcceptedCount_eq
    (h : IsOccupancyModel M Y g P) (r j : ℕ) :
    P.real ({ω | M ω = j + r} ∩ {ω | thinnedAcceptedCount M Y ω = r}) =
      P.real {ω | M ω = j + r} *
        (((j + r).choose j : ℝ) * (1 - g none) ^ r * (g none) ^ j) := by
  have := h.isProbabilityMeasure
  let U : Finset (Finset (Fin (j + r))) := (Finset.univ : Finset (Fin (j + r))).powersetCard j
  have hdecomp : ({ω | M ω = j + r} ∩ {ω | thinnedAcceptedCount M Y ω = r}) =
      ⋃ J ∈ U, ({ω | M ω = j + r} ∩ {ω | rejectedFinset Y (j + r) ω = J}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, U, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨hm, hr⟩ ↦ ⟨rejectedFinset Y (j + r) ω, ?_, hm, rfl⟩,
      fun ⟨J, hJcard, hm, hJ⟩ ↦ ⟨hm, ?_⟩⟩
    · rw [card_rejectedFinset_eq_occupancyMult_none hm]
      have hadd := thinnedAcceptedCount_add_occupancyMult_none M Y ω
      omega
    · have hcard : occupancyMult M Y none ω = j := by
        rw [← card_rejectedFinset_eq_occupancyMult_none hm, hJ, hJcard]
      have hadd := thinnedAcceptedCount_add_occupancyMult_none M Y ω
      omega
  have hdisj : Set.Pairwise (U : Set (Finset (Fin (j + r))))
      (fun J₁ J₂ ↦ Disjoint ({ω | M ω = j + r} ∩ {ω | rejectedFinset Y (j + r) ω = J₁})
        ({ω | M ω = j + r} ∩ {ω | rejectedFinset Y (j + r) ω = J₂})) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hdecomp, measureReal_biUnion_finset hdisj
    (fun J _ ↦ h.measurableSet_rejectedFinset_eq (j + r) J)]
  have hsum : (∑ J ∈ U, P.real ({ω | M ω = j + r} ∩ {ω | rejectedFinset Y (j + r) ω = J})) =
      ∑ _J ∈ U, (P.real {ω | M ω = j + r} * (1 - g none) ^ r * (g none) ^ j) :=
    Finset.sum_congr rfl fun J hJ ↦ by
      rw [Finset.mem_powersetCard] at hJ
      rw [h.prob_M_and_rejectedFinset_eq (j + r) J, hJ.2, Nat.add_sub_cancel_left]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- In any occupancy model `IsOccupancyModel M Y g P` over `Option A` with `M ~ Poiss(lamBar)`, the
number of accepted iterations `thinnedAcceptedCount M Y` follows the Poisson distribution of thinned
rate `((lamBar : ℝ) * (1 - g none)).toNNReal`. -/
theorem IsOccupancyModel.hasLaw_thinnedAcceptedCount (h : IsOccupancyModel M Y g P)
    {lamBar : ℝ≥0} (hM : HasLaw M (poissonMeasure lamBar) P) :
    HasLaw (thinnedAcceptedCount M Y)
      (poissonMeasure ((lamBar : ℝ) * (1 - g none)).toNNReal) P := by
  have := h.isProbabilityMeasure
  let q : ℝ := 1 - g none
  have hq_nonneg : 0 ≤ q := by dsimp [q]; linarith [h.freq_le_one none]
  have hcoe : (((lamBar : ℝ) * q).toNNReal : ℝ) = (lamBar : ℝ) * q :=
    Real.coe_toNNReal _ (mul_nonneg lamBar.coe_nonneg hq_nonneg)
  refine ⟨h.measurable_thinnedAcceptedCount.aemeasurable, Measure.ext_of_singleton fun r ↦ ?_⟩
  rw [Measure.map_apply h.measurable_thinnedAcceptedCount (measurableSet_singleton r),
    poissonMeasure_singleton, hcoe, ← ENNReal.ofReal_toReal (measure_ne_top P _),
    ← measureReal_def]
  congr 1
  let A_j : ℕ → Set Ω := fun j ↦ {ω | M ω = j + r} ∩ {ω | thinnedAcceptedCount M Y ω = r}
  have hdecomp : (thinnedAcceptedCount M Y ⁻¹' {r}) = ⋃ j : ℕ, A_j j := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, A_j]
    refine ⟨fun hr ↦ ?_, fun ⟨_, _, hr⟩ ↦ hr⟩
    have hadd := thinnedAcceptedCount_add_occupancyMult_none M Y ω
    exact ⟨M ω - r, (Nat.sub_add_cancel (by omega)).symm, hr⟩
  have hmeas_Aj : ∀ j : ℕ, MeasurableSet (A_j j) := fun j ↦
    (h.measurable_M (measurableSet_singleton (j + r))).inter
      (h.measurable_thinnedAcceptedCount (measurableSet_singleton r))
  have hdisj_Aj : Pairwise (fun j₁ j₂ : ℕ ↦ Disjoint (A_j j₁) (A_j j₂)) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Nat.add_right_cancel (h₁.1.symm.trans h₂.1))
  rw [hdecomp, measureReal_def, measure_iUnion hdisj_Aj hmeas_Aj,
    ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top P (A_j j)]
  simp_rw [← measureReal_def, A_j, h.prob_M_and_thinnedAcceptedCount_eq r]
  have hM_prob (m : ℕ) :
      P.real {ω | M ω = m} = Real.exp (-(lamBar : ℝ)) * (lamBar : ℝ) ^ m / (m ! : ℝ) := by
    have hmap : P.real {ω | M ω = m} = (P.map M).real {m} := by
      simp only [measureReal_def]; rw [Measure.map_apply h.measurable_M (measurableSet_singleton m)]
      rfl
    rw [hmap, hM.map_eq, poissonMeasure_real_singleton]
  simp_rw [hM_prob]
  have hterm_eq :
      (fun j : ℕ ↦ Real.exp (-(lamBar : ℝ)) * (lamBar : ℝ) ^ (j + r) / ((j + r)! : ℝ) *
          (((j + r).choose j : ℝ) * q ^ r * (g none) ^ j)) =
      fun j : ℕ ↦ (Real.exp (-(lamBar : ℝ)) * ((lamBar : ℝ) * q) ^ r / (r ! : ℝ)) *
          (((lamBar : ℝ) * g none) ^ j / (j ! : ℝ)) := by
    funext j
    have hchoose : ((j + r).choose j : ℝ) * (j ! : ℝ) * (r ! : ℝ) = ((j + r)! : ℝ) := by
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j r))
    have hch_ne : ((j + r).choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right j r)).ne'
    have hfac_j : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfac_r : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [← hchoose, pow_add, mul_pow, mul_pow]; field_simp
  rw [hterm_eq, tsum_mul_left,
    show (∑' j : ℕ, ((lamBar : ℝ) * g none) ^ j / (j ! : ℝ)) = Real.exp ((lamBar : ℝ) * g none) by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp ((lamBar : ℝ) * g none)).tsum_eq]
  have hexp_comb : Real.exp (-(lamBar : ℝ)) * Real.exp ((lamBar : ℝ) * g none) =
      Real.exp (-((lamBar : ℝ) * q)) := by
    rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  calc
    Real.exp (-(lamBar : ℝ)) * ((lamBar : ℝ) * q) ^ r / (r ! : ℝ) *
        Real.exp ((lamBar : ℝ) * g none)
        = (Real.exp (-(lamBar : ℝ)) * Real.exp ((lamBar : ℝ) * g none)) *
            ((lamBar : ℝ) * q) ^ r / (r ! : ℝ) := by ring
    _ = Real.exp (-((lamBar : ℝ) * q)) * ((lamBar : ℝ) * q) ^ r / (r ! : ℝ) := by rw [hexp_comb]

/-- Under `∀ ℓ, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)`, `thinnedAcceptedCount M Y`
follows `poissonMeasure (powersetLogGenFun N z).toNNReal`. -/
theorem IsOccupancyModel.hasLaw_thinnedAcceptedCount_powersetLogGenFun
    (h : IsOccupancyModel M Y g P) (N : A → ℕ) {lamBar : ℝ≥0} {z : ℝ}
    (hM : HasLaw M (poissonMeasure lamBar) P)
    (hrate : ∀ ℓ : A, (lamBar : ℝ) * g (some ℓ) = Real.log (1 + z ^ N ℓ)) :
    HasLaw (thinnedAcceptedCount M Y)
      (poissonMeasure (powersetLogGenFun N z).toNNReal) P := by
  rw [h.powersetLogGenFun_eq_of_thinned_rate N hrate]
  exact h.hasLaw_thinnedAcceptedCount hM

end ThinnedProposal

end Papers.arxiv_2601_09508
