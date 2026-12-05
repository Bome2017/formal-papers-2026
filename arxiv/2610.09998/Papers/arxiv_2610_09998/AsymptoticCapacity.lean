module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_09998.GlobalCapacity
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Asymptotic Independence of the Error Tolerance (Remark 14)

This module formalizes Section III.B (Remark 14) and the corresponding proof in Appendix A of
H. Bodur, F. Walter, and A. Wachter-Zeh, *"Probabilistic GC-Constraints for Composite DNA"*
(`arXiv:2610.09998v1`):

1. **Expected GC fraction and Poisson binomial moments**: `expectedGCFraction`, symmetry
   `expectedGCFraction_uniformAlphabetBinDist`, exact mean `mean_typeGCCountMeasure`, and
   variance bound `variance_typeGCCountMeasure_le`.
2. **Chebyshev inclusion and exclusion**: `mem_allowedTypeSet_of_chebyshev_margin`,
   `not_mem_allowedTypeSet_of_expectedGCFraction_lt`, and
   `not_mem_allowedTypeSet_of_expectedGCFraction_gt`.
3. **Asymptotic capacity optimization and rounding**: `feasibleBinDists`,
   `asymptoticGlobalGCCapacity`, `twoPointBinDist`, `roundToCompositionType`,
   `isCompositionType_roundToCompositionType`, `roundToCompositionType_zero_ge`,
   `tendsto_empiricalBinDist_roundToCompositionType`, and `exists_convexComb_binRateObjective_gt`.
4. **Remark 14**: `eventually_allowedTypeSet_nonempty`, `tendsto_maxAllowedTypeRate_of_eps_pos`,
   `tendsto_global_capacity_of_eps_pos`, `globalGCCapacity_eq_asymptoticGlobalGCCapacity`,
   `asymptoticGlobalGCCapacity_eq_logb_card_of_half_mem`,
   `tendsto_global_capacity_unconstrained_of_half_mem`, and
   `globalGCCapacity_eq_logb_card_of_half_mem`.

## Source correspondence

* Section III.B & Appendix A:
  * Remark 14: `expectedGCFraction`,
    `expectedGCFraction_uniformAlphabetBinDist`, `mean_typeGCCountMeasure`,
    `variance_typeGCCountMeasure_le`, `mem_allowedTypeSet_of_chebyshev_margin`,
    `not_mem_allowedTypeSet_of_expectedGCFraction_lt`,
    `not_mem_allowedTypeSet_of_expectedGCFraction_gt`, `asymptoticGlobalGCCapacity`,
    `tendsto_global_capacity_of_eps_pos`, `globalGCCapacity_eq_asymptoticGlobalGCCapacity`,
    `asymptoticGlobalGCCapacity_eq_logb_card_of_half_mem`,
    `tendsto_global_capacity_unconstrained_of_half_mem`,
    `globalGCCapacity_eq_logb_card_of_half_mem`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_09998

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Nat ProbabilityTheory Topology unitInterval

/-! ### 1. Expected GC Fraction and Poisson Binomial Moments -/

/-- The expected GC fraction $\mu(\mathbf{p}) = \sum_{i=0}^k p_i \frac{i}{k}$ of a sequence with
bin probability distribution $\mathbf{p}$. -/
noncomputable def expectedGCFraction (k : ℕ) (p : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), p i * (binProbUnit k i : ℝ)

/-- Definitional formula for `expectedGCFraction`. -/
theorem expectedGCFraction_def (k : ℕ) (p : Fin (k + 1) → ℝ) :
    expectedGCFraction k p = ∑ i : Fin (k + 1), p i * (binProbUnit k i : ℝ) := by rfl

/-- The expected GC fraction $\mu(\mathbf{p})$ is continuous on $\mathbb{R}^{k+1}$. -/
theorem continuous_expectedGCFraction (k : ℕ) : Continuous (expectedGCFraction k) := by
  have h : expectedGCFraction k = fun p ↦ ∑ i : Fin (k + 1), p i * (binProbUnit k i : ℝ) :=
    funext (expectedGCFraction_def k)
  rw [h]; fun_prop

/-- The expected GC fraction $\mu(\mathbf{p})$ is affine in $\mathbf{p}$. -/
theorem expectedGCFraction_affine (k : ℕ) (a b : ℝ) (p q : Fin (k + 1) → ℝ) :
    expectedGCFraction k (fun i ↦ a * p i + b * q i) =
      a * expectedGCFraction k p + b * expectedGCFraction k q := by
  simp only [expectedGCFraction_def, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For any valid bin probability distribution $\mathbf{p}$, $\mu(\mathbf{p}) \ge 0$. -/
theorem expectedGCFraction_nonneg {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    0 ≤ expectedGCFraction k p :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.nonneg i) (unitInterval.nonneg _)

/-- For any valid bin probability distribution $\mathbf{p}$, $\mu(\mathbf{p}) \le 1$. -/
theorem expectedGCFraction_le_one {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) :
    expectedGCFraction k p ≤ 1 := by
  rw [expectedGCFraction_def, ← hp.sum_eq_one]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hp.nonneg i) (unitInterval.le_one _)

/-- **Symmetry of the Unconstrained Optimal Bin Distribution (Remark 14)**:
since $|\mathcal{B}_i| = |\mathcal{B}_{k - i}|$, the uniform-alphabet bin distribution satisfies
$\mu(\mathbf{p}^*) = 1/2$ for every $k > 0$. -/
theorem expectedGCFraction_uniformAlphabetBinDist {k : ℕ} (hk : 0 < k) :
    expectedGCFraction k (uniformAlphabetBinDist k) = 1 / 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hrev_dist : ∀ i : Fin (k + 1),
      uniformAlphabetBinDist k (Fin.rev i) = uniformAlphabetBinDist k i := fun i ↦ by
    simp only [uniformAlphabetBinDist_def, card_probabilityBin_rev]
  have hrev_prob : ∀ i : Fin (k + 1),
      (binProbUnit k i : ℝ) + (binProbUnit k (Fin.rev i) : ℝ) = 1 := fun i ↦ by
    have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
    have hval : (Fin.rev i).1 = k - i.1 := by rw [Fin.val_rev]; omega
    rw [coe_binProbUnit, coe_binProbUnit, hval, Nat.cast_sub hi, ← add_div, add_sub_cancel,
      div_self hk_ne]
  have hsum_rev : expectedGCFraction k (uniformAlphabetBinDist k) =
      ∑ i : Fin (k + 1), uniformAlphabetBinDist k i * (binProbUnit k (Fin.rev i) : ℝ) := by
    rw [expectedGCFraction_def, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.revPerm_apply, hrev_dist]
  have htwo : 2 * expectedGCFraction k (uniformAlphabetBinDist k) = 1 := by
    calc
      2 * expectedGCFraction k (uniformAlphabetBinDist k)
        = (∑ i : Fin (k + 1), uniformAlphabetBinDist k i * (binProbUnit k i : ℝ)) +
            ∑ i : Fin (k + 1), uniformAlphabetBinDist k i * (binProbUnit k (Fin.rev i) : ℝ) := by
          rw [two_mul, ← hsum_rev, expectedGCFraction_def]
      _ = ∑ i : Fin (k + 1), uniformAlphabetBinDist k i *
            ((binProbUnit k i : ℝ) + (binProbUnit k (Fin.rev i) : ℝ)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := by
          simp only [hrev_prob, mul_one, (isBinDistribution_uniformAlphabetBinDist k).sum_eq_one]
  linarith

private lemma sum_comp_binIndex_eq_sum_type {k n : ℕ} {t : Fin (k + 1) → ℕ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ typeClass t) (f : Fin (k + 1) → ℝ) :
    ∑ j : Fin n, f (S j).binIndex = ∑ i : Fin (k + 1), (t i : ℝ) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin n ↦ (S j).binIndex) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hSt : seqType S = t := mem_typeClass.mp hS
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (S j).binIndex = i), f (S j).binIndex
      = ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ (S j).binIndex = i), f i :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    _ = (t i : ℝ) * f i := by rw [Finset.sum_const, nsmul_eq_mul, ← seqType_def, hSt]

/-- For any valid length-$n$ composition type $\mathbf{t}$, the mean of $Y_{\mathbf{t}}$ equals
$\sum_{i=0}^k t_i \frac{i}{k}$. -/
theorem mean_typeGCCountMeasure_eq_sum {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    ∫ x : ℝ, x ∂(typeGCCountMeasure t).map (Nat.cast : ℕ → ℝ) =
      ∑ i : Fin (k + 1), (t i : ℝ) * (binProbUnit k i : ℝ) := by
  obtain ⟨S, hS⟩ := typeClass_nonempty ht
  rw [← gcCountMeasure_eq_typeGCCountMeasure hS, gcCountMeasure_def,
    integral_id_map_cast_poissonBinomialMeasure]
  simp only [CompositeSymbol.gcProbUnit_eq_binProbUnit]
  exact sum_comp_binIndex_eq_sum_type hS (fun i ↦ (binProbUnit k i : ℝ))

/-- **Mean of $Y_{\mathbf{t}}$ (Appendix A, Proof of Remark 14)**:
for $n > 0$ and valid $\mathbf{t}$, $\mathbb{E}[Y_{\mathbf{t}}] = n \mu(\mathbf{p}_{\mathbf{t}})$.
-/
theorem mean_typeGCCountMeasure {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    ∫ x : ℝ, x ∂(typeGCCountMeasure t).map (Nat.cast : ℕ → ℝ) =
      (n : ℝ) * expectedGCFraction k (empiricalBinDist n t) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mean_typeGCCountMeasure_eq_sum ht, expectedGCFraction_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [empiricalBinDist_def, ← mul_assoc, mul_div_cancel₀ _ hn_ne]

/-- For any valid length-$n$ composition type $\mathbf{t}$, the variance of $Y_{\mathbf{t}}$ equals
$\sum_{i=0}^k t_i \frac{i}{k}\left(1 - \frac{i}{k}\right)$. -/
theorem variance_typeGCCountMeasure_eq_sum {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    variance id ((typeGCCountMeasure t).map (Nat.cast : ℕ → ℝ)) =
      ∑ i : Fin (k + 1), (t i : ℝ) * ((binProbUnit k i : ℝ) * (1 - (binProbUnit k i : ℝ))) := by
  obtain ⟨S, hS⟩ := typeClass_nonempty ht
  rw [← gcCountMeasure_eq_typeGCCountMeasure hS, gcCountMeasure_def,
    variance_id_map_cast_poissonBinomialMeasure]
  simp only [CompositeSymbol.gcProbUnit_eq_binProbUnit]
  exact sum_comp_binIndex_eq_sum_type hS
    (fun i ↦ (binProbUnit k i : ℝ) * (1 - (binProbUnit k i : ℝ)))

/-- **Variance Bound for $Y_{\mathbf{t}}$ (Appendix A, Proof of Remark 14)**:
for any valid length-$n$ composition type $\mathbf{t}$,
$\mathrm{Var}(Y_{\mathbf{t}}) \le n / 4$. -/
theorem variance_typeGCCountMeasure_le {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) :
    variance id ((typeGCCountMeasure t).map (Nat.cast : ℕ → ℝ)) ≤ (n : ℝ) / 4 := by
  rw [variance_typeGCCountMeasure_eq_sum ht]
  have hquad : ∀ q : ℝ, q * (1 - q) ≤ 1 / 4 := fun q ↦ by linarith [sq_nonneg (q - 1 / 2)]
  calc
    ∑ i : Fin (k + 1), (t i : ℝ) * ((binProbUnit k i : ℝ) * (1 - (binProbUnit k i : ℝ)))
      ≤ ∑ i : Fin (k + 1), (t i : ℝ) * (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hquad _) (Nat.cast_nonneg _)
    _ = (n : ℝ) / 4 := by
          rw [← Finset.sum_mul]
          have hsum : (∑ i : Fin (k + 1), (t i : ℝ)) = (n : ℝ) := by exact_mod_cast ht
          rw [hsum]; ring

/-! ### 2. Chebyshev Inclusion and Exclusion Bounds -/

private lemma typeGCCountMeasure_real_abs_sub_ge_le {k n : ℕ} (hn : 0 < n) {t : Fin (k + 1) → ℕ}
    (ht : IsCompositionType k n t) {c : ℝ} (hc : 0 < c) :
    (typeGCCountMeasure t).real
        {y : ℕ | c ≤ |(y : ℝ) - (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)|} ≤
      (n : ℝ) / (4 * c ^ 2) := by
  obtain ⟨S, hS⟩ := typeClass_nonempty ht
  let μ : Measure ℝ := (typeGCCountMeasure t).map (Nat.cast : ℕ → ℝ)
  have hMemLp : MemLp (id : ℝ → ℝ) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    dsimp [μ]; rw [← gcCountMeasure_eq_typeGCCountMeasure hS, gcCountMeasure_def]
    exact integrable_map_cast_poissonBinomialMeasure (fun x : ℝ ↦ x ^ 2) _
  have hcheb := meas_ge_le_variance_div_sq hMemLp hc
  have hmean : μ[id] = (n : ℝ) * expectedGCFraction k (empiricalBinDist n t) :=
    mean_typeGCCountMeasure hn ht
  have hset :
      {y : ℕ | c ≤ |(y : ℝ) - (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)|} =
        (Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | c ≤ |id x - μ[id]|} := by
    ext y
    change c ≤ |(y : ℝ) - (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)| ↔
      c ≤ |id (y : ℝ) - μ[id]|
    rw [hmean, id]
  have hmeas_set : MeasurableSet {x : ℝ | c ≤ |id x - μ[id]|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  rw [hset, ← map_measureReal_apply Measurable.of_discrete hmeas_set, measureReal_def]
  have htoReal : (μ {x : ℝ | c ≤ |id x - μ[id]|}).toReal ≤ variance id μ / c ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))] at h1
  refine htoReal.trans ?_
  calc
    variance id μ / c ^ 2 ≤ ((n : ℝ) / 4) / c ^ 2 :=
      div_le_div_of_nonneg_right (variance_typeGCCountMeasure_le ht) (sq_nonneg c)
    _ = (n : ℝ) / (4 * c ^ 2) := by ring

/-- **Chebyshev Inclusion in $\mathcal{P}_\epsilon$ (Appendix A, Proof of Remark 14)**:
for $n > 0$ and $\epsilon > 0$, every valid composition type $\mathbf{t}$ with
$\alpha + \frac{1}{2\sqrt{n\epsilon}} \le \mu(\mathbf{p}_{\mathbf{t}}) \le
\beta - \frac{1}{2\sqrt{n\epsilon}}$ belongs to $\mathcal{P}_\epsilon$. -/
theorem mem_allowedTypeSet_of_chebyshev_margin {k n : ℕ} {α β ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t)
    (hα : α + 1 / (2 * Real.sqrt ((n : ℝ) * ε)) ≤ expectedGCFraction k (empiricalBinDist n t))
    (hβ : expectedGCFraction k (empiricalBinDist n t) ≤ β - 1 / (2 * Real.sqrt ((n : ℝ) * ε))) :
    t ∈ allowedTypeSet k n α β ε := by
  rw [mem_allowedTypeSet]; refine ⟨ht, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * ε) := Real.sqrt_pos.mpr (mul_pos hn_pos hε)
  let c : ℝ := (n : ℝ) / (2 * Real.sqrt ((n : ℝ) * ε))
  have hc_pos : 0 < c := div_pos hn_pos (mul_pos zero_lt_two hsqrt_pos)
  let m : ℝ := (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)
  have hm_low : (n : ℝ) * α + c ≤ m := by
    have hmul := mul_le_mul_of_nonneg_left hα hn_pos.le; dsimp [c, m] at hmul ⊢
    linarith [show (n : ℝ) * (α + 1 / (2 * Real.sqrt ((n : ℝ) * ε))) =
      (n : ℝ) * α + (n : ℝ) / (2 * Real.sqrt ((n : ℝ) * ε)) by ring]
  have hm_high : m + c ≤ (n : ℝ) * β := by
    have hmul := mul_le_mul_of_nonneg_left hβ hn_pos.le; dsimp [c, m] at hmul ⊢
    linarith [show (n : ℝ) * (β - 1 / (2 * Real.sqrt ((n : ℝ) * ε))) =
      (n : ℝ) * β - (n : ℝ) / (2 * Real.sqrt ((n : ℝ) * ε)) by ring]
  have hdisj : Disjoint {y : ℕ | (y : ℝ) < (n : ℝ) * α} {y : ℕ | (n : ℝ) * β < (y : ℝ)} := by
    rw [Set.disjoint_left]; intro y hy₁ hy₂; simp only [Set.mem_ofPred_eq] at hy₁ hy₂; linarith
  have hsub : {y : ℕ | (y : ℝ) < (n : ℝ) * α} ∪ {y : ℕ | (n : ℝ) * β < (y : ℝ)} ⊆
      {y : ℕ | c ≤ |(y : ℝ) - m|} := by
    intro y hy; simp only [Set.mem_union, Set.mem_ofPred_eq] at hy ⊢; rcases hy with hy | hy
    · exact (by linarith : c ≤ m - (y : ℝ)).trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
    · exact (by linarith : c ≤ (y : ℝ) - m).trans (le_abs_self _)
  rw [typeGCViolationProb_def, ← measureReal_union hdisj MeasurableSet.of_discrete]
  refine (measureReal_mono hsub).trans
    ((typeGCCountMeasure_real_abs_sub_ge_le hn ht hc_pos).trans ?_)
  have hc_sq : 4 * c ^ 2 = (n : ℝ) / ε := by
    dsimp [c]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hn_pos hε).le]; field_simp; ring
  rw [hc_sq, div_div_cancel₀ hn_pos.ne']

private lemma chebyshev_div_lt_one_sub {n : ℕ} {ε δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hε : ε < 1)
    (hn_large : 1 / (4 * δ ^ 2 * (1 - ε)) < (n : ℝ)) :
    (n : ℝ) / (4 * ((n : ℝ) * δ) ^ 2) < 1 - ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (n : ℝ) / (4 * ((n : ℝ) * δ) ^ 2) = 1 / (4 * δ ^ 2 * (n : ℝ)) := by field_simp
  rw [h1, div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ (by positivity : 0 < 4 * δ ^ 2 * (1 - ε))).mp hn_large]

/-- **Chebyshev Lower Exclusion from $\mathcal{P}_\epsilon$ (Appendix A, Proof of Remark 14)**:
for fixed $\delta > 0$, $\epsilon < 1$, and $n > \frac{1}{4\delta^2 (1 - \epsilon)}$, no valid
type with $\mu(\mathbf{p}_{\mathbf{t}}) < \alpha - \delta$ belongs to $\mathcal{P}_\epsilon$. -/
theorem not_mem_allowedTypeSet_of_expectedGCFraction_lt {k n : ℕ} {α β ε δ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hε : ε < 1) {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t)
    (hn_large : 1 / (4 * δ ^ 2 * (1 - ε)) < (n : ℝ))
    (hμ : expectedGCFraction k (empiricalBinDist n t) < α - δ) :
    t ∉ allowedTypeSet k n α β ε := by
  rw [mem_allowedTypeSet, not_and]; intro _; apply not_le.mpr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_lt_mul_of_pos_left hμ hn_pos
  have hsub : {y : ℕ | (y : ℝ) < (n : ℝ) * α}ᶜ ⊆
      {y : ℕ | (n : ℝ) * δ ≤ |(y : ℝ) - (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)|} :=
    fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy ⊢
      exact (by linarith :
        (n : ℝ) * δ ≤ (y : ℝ) - (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)).trans
        (le_abs_self _)
  have hcompl_le : (typeGCCountMeasure t).real {y : ℕ | (y : ℝ) < (n : ℝ) * α}ᶜ < 1 - ε :=
    ((measureReal_mono hsub).trans
      (typeGCCountMeasure_real_abs_sub_ge_le hn ht (mul_pos hn_pos hδ))).trans_lt
      (chebyshev_div_lt_one_sub hn hδ hε hn_large)
  have hprob := probReal_compl_eq_one_sub (μ := typeGCCountMeasure t)
    (s := {y : ℕ | (y : ℝ) < (n : ℝ) * α}) MeasurableSet.of_discrete
  have hhigh_nonneg : 0 ≤ (typeGCCountMeasure t).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} :=
    measureReal_nonneg
  rw [typeGCViolationProb_def]; linarith

/-- **Chebyshev Upper Exclusion from $\mathcal{P}_\epsilon$ (Appendix A, Proof of Remark 14)**:
for fixed $\delta > 0$, $\epsilon < 1$, and $n > \frac{1}{4\delta^2 (1 - \epsilon)}$, no valid
type with $\mu(\mathbf{p}_{\mathbf{t}}) > \beta + \delta$ belongs to $\mathcal{P}_\epsilon$. -/
theorem not_mem_allowedTypeSet_of_expectedGCFraction_gt {k n : ℕ} {α β ε δ : ℝ} (hn : 0 < n)
    (hδ : 0 < δ) (hε : ε < 1) {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t)
    (hn_large : 1 / (4 * δ ^ 2 * (1 - ε)) < (n : ℝ))
    (hμ : β + δ < expectedGCFraction k (empiricalBinDist n t)) :
    t ∉ allowedTypeSet k n α β ε := by
  rw [mem_allowedTypeSet, not_and]; intro _; apply not_le.mpr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_lt_mul_of_pos_left hμ hn_pos
  have hsub : {y : ℕ | (n : ℝ) * β < (y : ℝ)}ᶜ ⊆
      {y : ℕ | (n : ℝ) * δ ≤ |(y : ℝ) - (n : ℝ) * expectedGCFraction k (empiricalBinDist n t)|} :=
    fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy ⊢
      exact (by linarith :
        (n : ℝ) * δ ≤ (n : ℝ) * expectedGCFraction k (empiricalBinDist n t) - (y : ℝ)).trans
        (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  have hcompl_le : (typeGCCountMeasure t).real {y : ℕ | (n : ℝ) * β < (y : ℝ)}ᶜ < 1 - ε :=
    ((measureReal_mono hsub).trans
      (typeGCCountMeasure_real_abs_sub_ge_le hn ht (mul_pos hn_pos hδ))).trans_lt
      (chebyshev_div_lt_one_sub hn hδ hε hn_large)
  have hprob := probReal_compl_eq_one_sub (μ := typeGCCountMeasure t)
    (s := {y : ℕ | (n : ℝ) * β < (y : ℝ)}) MeasurableSet.of_discrete
  have hlow_nonneg : 0 ≤ (typeGCCountMeasure t).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} :=
    measureReal_nonneg
  rw [typeGCViolationProb_def]; linarith

/-! ### 3. Feasible Bin Distributions, Rounding, and Asymptotic Capacity (Remark 14) -/

/-- The set of feasible bin probability distributions $\mathbf{p}$ satisfying
$\alpha \le \mu(\mathbf{p}) \le \beta$. -/
def feasibleBinDists (k : ℕ) (α β : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {p : Fin (k + 1) → ℝ |
    IsBinDistribution k p ∧ α ≤ expectedGCFraction k p ∧ expectedGCFraction k p ≤ β}

/-- Definitional expansion of `feasibleBinDists`. -/
theorem feasibleBinDists_def (k : ℕ) (α β : ℝ) :
    feasibleBinDists k α β =
      {p : Fin (k + 1) → ℝ |
        IsBinDistribution k p ∧ α ≤ expectedGCFraction k p ∧ expectedGCFraction k p ≤ β} := by rfl

@[simp]
theorem mem_feasibleBinDists {k : ℕ} {α β : ℝ} {p : Fin (k + 1) → ℝ} :
    p ∈ feasibleBinDists k α β ↔
      IsBinDistribution k p ∧ α ≤ expectedGCFraction k p ∧ expectedGCFraction k p ≤ β := by rfl

/-- The asymptotic global GC capacity value
$\sup_{\mathbf{p} : \alpha \le \mu(\mathbf{p}) \le \beta}
\left(H(\mathbf{p}) + \sum_{i=0}^k p_i \log_2 |\mathcal{B}_i|\right)$ from Remark 14. -/
noncomputable def asymptoticGlobalGCCapacity (k : ℕ) (α β : ℝ) : ℝ :=
  sSup (binRateObjective k '' feasibleBinDists k α β)

/-- Definitional formula for `asymptoticGlobalGCCapacity`. -/
theorem asymptoticGlobalGCCapacity_def (k : ℕ) (α β : ℝ) :
    asymptoticGlobalGCCapacity k α β =
      sSup (binRateObjective k ''
        {p : Fin (k + 1) → ℝ |
          IsBinDistribution k p ∧ α ≤ expectedGCFraction k p ∧ expectedGCFraction k p ≤ β}) := by
  rfl

/-- The two-point bin distribution placing mass $1 - \gamma$ on the pure-AT bin $\mathcal{B}_0$
and mass $\gamma$ on the pure-GC bin $\mathcal{B}_k$. -/
def twoPointBinDist (k : ℕ) (γ : ℝ) (i : Fin (k + 1)) : ℝ :=
  (1 - γ) * (if i = 0 then 1 else 0) + γ * (if i = Fin.last k then 1 else 0)

/-- Definitional formula for `twoPointBinDist`. -/
theorem twoPointBinDist_def (k : ℕ) (γ : ℝ) (i : Fin (k + 1)) :
    twoPointBinDist k γ i =
      (1 - γ) * (if i = 0 then 1 else 0) + γ * (if i = Fin.last k then 1 else 0) := by rfl

@[simp]
theorem twoPointBinDist_apply (k : ℕ) (γ : ℝ) (i : Fin (k + 1)) :
    twoPointBinDist k γ i =
      (1 - γ) * (if i = 0 then 1 else 0) + γ * (if i = Fin.last k then 1 else 0) := by rfl

/-- For any $\gamma \in [0, 1]$, `twoPointBinDist k γ` is a valid bin probability distribution. -/
theorem isBinDistribution_twoPointBinDist {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    IsBinDistribution k (twoPointBinDist k γ) := by
  rw [isBinDistribution_iff]
  refine ⟨fun i ↦ by rw [twoPointBinDist_def]; split_ifs <;> linarith, ?_⟩
  simp only [twoPointBinDist_def, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- For $k > 0$, the expected GC fraction of `twoPointBinDist k γ` equals $\gamma$. -/
theorem expectedGCFraction_twoPointBinDist {k : ℕ} (hk : 0 < k) (γ : ℝ) :
    expectedGCFraction k (twoPointBinDist k γ) = γ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [expectedGCFraction_def, twoPointBinDist_def, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, coe_binProbUnit, Fin.val_zero, Nat.cast_zero, zero_div, mul_zero,
    zero_add, Fin.val_last, div_self hk_ne, mul_one]

/-- For $k > 0$ and $0 \le \alpha \le \beta \le 1$, `feasibleBinDists k α β` is nonempty. -/
theorem feasibleBinDists_nonempty {k : ℕ} (hk : 0 < k) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) : (feasibleBinDists k α β).Nonempty := by
  refine ⟨twoPointBinDist k ((α + β) / 2), ?_⟩
  rw [mem_feasibleBinDists, expectedGCFraction_twoPointBinDist hk]
  exact ⟨isBinDistribution_twoPointBinDist (by linarith) (by linarith), by linarith, by linarith⟩

private lemma isClosed_isBinDistribution (k : ℕ) :
    IsClosed {p : Fin (k + 1) → ℝ | IsBinDistribution k p} := by
  have h : {p : Fin (k + 1) → ℝ | IsBinDistribution k p} =
      (⋂ i : Fin (k + 1), {p : Fin (k + 1) → ℝ | 0 ≤ p i}) ∩
        {p : Fin (k + 1) → ℝ | ∑ i : Fin (k + 1), p i = 1} := by
    ext p; simp [isBinDistribution_iff]
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

private lemma isCompact_isBinDistribution (k : ℕ) :
    IsCompact {p : Fin (k + 1) → ℝ | IsBinDistribution k p} :=
  (isCompact_univ_pi fun _ : Fin (k + 1) ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_isBinDistribution k) fun _ hp i _ ↦ ⟨hp.nonneg i, hp.le_one i⟩

/-- The set `feasibleBinDists k α β` of feasible bin distributions is compact. -/
theorem isCompact_feasibleBinDists (k : ℕ) (α β : ℝ) : IsCompact (feasibleBinDists k α β) := by
  refine (isCompact_isBinDistribution k).of_isClosed_subset ?_ (fun _ hp ↦ hp.1)
  have h : feasibleBinDists k α β =
      {p : Fin (k + 1) → ℝ | IsBinDistribution k p} ∩
        ({p : Fin (k + 1) → ℝ | α ≤ expectedGCFraction k p} ∩
          {p : Fin (k + 1) → ℝ | expectedGCFraction k p ≤ β}) := by
    ext p; simp [mem_feasibleBinDists, and_assoc]
  rw [h]
  exact (isClosed_isBinDistribution k).inter
    ((isClosed_le continuous_const (continuous_expectedGCFraction k)).inter
      (isClosed_le (continuous_expectedGCFraction k) continuous_const))

/-- Every $\mathbf{p} \in \mathrm{feasibleBinDists}(k, \alpha, \beta)$ satisfies
$F(\mathbf{p}) \le \mathrm{asymptoticGlobalGCCapacity}(k, \alpha, \beta)$. -/
theorem binRateObjective_le_asymptoticGlobalGCCapacity {k : ℕ} {α β : ℝ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ feasibleBinDists k α β) :
    binRateObjective k p ≤ asymptoticGlobalGCCapacity k α β :=
  le_csSup ((isCompact_feasibleBinDists k α β).image (continuous_binRateObjective k)).bddAbove
    (Set.mem_image_of_mem _ hp)

/-- For $k > 0$ and $0 \le \alpha \le \beta \le 1$, there exists a feasible bin distribution
$\mathbf{p}^* \in \mathrm{feasibleBinDists}(k, \alpha, \beta)$ attaining
$F(\mathbf{p}^*) = \mathrm{asymptoticGlobalGCCapacity}(k, \alpha, \beta)$. -/
theorem exists_mem_feasibleBinDists_eq_asymptoticGlobalGCCapacity {k : ℕ} (hk : 0 < k) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ∃ p ∈ feasibleBinDists k α β, binRateObjective k p = asymptoticGlobalGCCapacity k α β :=
  ((isCompact_feasibleBinDists k α β).image (continuous_binRateObjective k)).sSup_mem
    ((feasibleBinDists_nonempty hk hα hαβ hβ).image _)

private lemma isBinDistribution_convexComb {k : ℕ} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {p q : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) (hq : IsBinDistribution k q) :
    IsBinDistribution k (fun i ↦ (1 - θ) * p i + θ * q i) := by
  rw [isBinDistribution_iff]
  refine ⟨fun i ↦
    add_nonneg (mul_nonneg (by linarith) (hp.nonneg i)) (mul_nonneg hθ₀ (hq.nonneg i)), ?_⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one]; ring

private lemma dist_convexComb_lt {k : ℕ} {θ r : ℝ} (hθ₀ : 0 < θ) (hθr : θ < r)
    {p q : Fin (k + 1) → ℝ} (hp : IsBinDistribution k p) (hq : IsBinDistribution k q) :
    dist (fun i ↦ (1 - θ) * p i + θ * q i) p < r := by
  rw [dist_pi_lt_iff (hθ₀.trans hθr)]; intro i
  rw [Real.dist_eq, show (1 - θ) * p i + θ * q i - p i = θ * (q i - p i) by ring, abs_mul,
    abs_of_pos hθ₀]
  have habs : |q i - p i| ≤ 1 := abs_le.mpr
    ⟨by linarith [hq.nonneg i, hp.le_one i], by linarith [hq.le_one i, hp.nonneg i]⟩
  exact (mul_le_of_le_one_right hθ₀.le habs).trans_lt hθr

/-- Rounding a bin probability distribution $\mathbf{q}$ to a length-$n$ composition type by taking
floors on bins $i \neq 0$ and assigning the remainder to bin $0$. -/
noncomputable def roundToCompositionType {k : ℕ} (n : ℕ) (q : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : ℕ :=
  if i = 0 then n - ∑ j ∈ Finset.univ.erase 0, ⌊(n : ℝ) * q j⌋₊ else ⌊(n : ℝ) * q i⌋₊

/-- Definitional formula for `roundToCompositionType`. -/
theorem roundToCompositionType_def {k : ℕ} (n : ℕ) (q : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    roundToCompositionType n q i =
      if i = 0 then n - ∑ j ∈ Finset.univ.erase 0, ⌊(n : ℝ) * q j⌋₊ else ⌊(n : ℝ) * q i⌋₊ := by rfl

private lemma sum_erase_zero_floor_le {k : ℕ} (n : ℕ) {q : Fin (k + 1) → ℝ}
    (hq : IsBinDistribution k q) :
    ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ⌊(n : ℝ) * q j⌋₊ ≤ n := by
  have hreal :
      ((∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ⌊(n : ℝ) * q j⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast
    calc
      ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (⌊(n : ℝ) * q j⌋₊ : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (n : ℝ) * q j :=
          Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hq.nonneg j))
      _ ≤ ∑ j : Fin (k + 1), (n : ℝ) * q j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg n) (hq.nonneg j)
      _ = (n : ℝ) := by rw [← Finset.mul_sum, hq.sum_eq_one, mul_one]
  exact_mod_cast hreal

/-- Rounding any valid bin distribution $\mathbf{q}$ produces a valid length-$n$ composition
type. -/
theorem isCompositionType_roundToCompositionType {k n : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : IsBinDistribution k q) :
    IsCompositionType k n (roundToCompositionType n q) := by
  rw [isCompositionType_iff, ← Finset.add_sum_erase Finset.univ (roundToCompositionType n q)
    (Finset.mem_univ 0)]
  have herase :
      ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), roundToCompositionType n q j =
        ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ⌊(n : ℝ) * q j⌋₊ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [roundToCompositionType_def, Finset.ne_of_mem_erase hj]
  have h0 : roundToCompositionType n q 0 =
      n - ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ⌊(n : ℝ) * q j⌋₊ := by
    simp [roundToCompositionType_def]
  rw [h0, herase, Nat.sub_add_cancel (sum_erase_zero_floor_le n hq)]

/-- The bin-$0$ count of `roundToCompositionType n q` is always at least $n q_0$. -/
theorem roundToCompositionType_zero_ge {k n : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : IsBinDistribution k q) :
    (n : ℝ) * q 0 ≤ (roundToCompositionType n q 0 : ℝ) := by
  have hle := sum_erase_zero_floor_le n hq
  have hcast : (roundToCompositionType n q 0 : ℝ) =
      (n : ℝ) - ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (⌊(n : ℝ) * q j⌋₊ : ℝ) := by
    simp only [roundToCompositionType_def, ↓reduceIte, Nat.cast_sub hle, Nat.cast_sum]
  have hsum := Finset.add_sum_erase Finset.univ q (Finset.mem_univ 0)
  rw [hq.sum_eq_one] at hsum
  have hmul : (n : ℝ) * (q 0 + ∑ j ∈ Finset.univ.erase 0, q j) = (n : ℝ) * 1 := by rw [hsum]
  rw [mul_add, Finset.mul_sum, mul_one] at hmul
  have hsum_le :
      ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (⌊(n : ℝ) * q j⌋₊ : ℝ) ≤
        ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (n : ℝ) * q j :=
    Finset.sum_le_sum fun j _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hq.nonneg j))
  linarith

private lemma abs_roundToCompositionType_sub_le {k n : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : IsBinDistribution k q) (i : Fin (k + 1)) :
    |(roundToCompositionType n q i : ℝ) - (n : ℝ) * q i| ≤ (k + 1 : ℝ) := by
  have hfloor : ∀ j : Fin (k + 1), |(⌊(n : ℝ) * q j⌋₊ : ℝ) - (n : ℝ) * q j| ≤ 1 := fun j ↦
    abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) * q j)],
      by linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hq.nonneg j))]⟩
  by_cases hi : i = 0
  · subst hi
    have h0 : (roundToCompositionType n q 0 : ℝ) - (n : ℝ) * q 0 =
        - ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ((⌊(n : ℝ) * q j⌋₊ : ℝ) - (n : ℝ) * q j) := by
      have hle := sum_erase_zero_floor_le n hq
      have hcast : (roundToCompositionType n q 0 : ℝ) =
          (n : ℝ) - ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (⌊(n : ℝ) * q j⌋₊ : ℝ) := by
        simp only [roundToCompositionType_def, ↓reduceIte, Nat.cast_sub hle, Nat.cast_sum]
      have hsum := Finset.add_sum_erase Finset.univ q (Finset.mem_univ 0)
      rw [hq.sum_eq_one] at hsum
      have hmul : (n : ℝ) * (q 0 + ∑ j ∈ Finset.univ.erase 0, q j) = (n : ℝ) * 1 := by rw [hsum]
      rw [mul_add, Finset.mul_sum, mul_one] at hmul; rw [hcast, Finset.sum_sub_distrib]; linarith
    rw [h0, abs_neg]
    calc
      |∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ((⌊(n : ℝ) * q j⌋₊ : ℝ) - (n : ℝ) * q j)|
        ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)),
            |(⌊(n : ℝ) * q j⌋₊ : ℝ) - (n : ℝ) * q j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase (0 : Fin (k + 1)), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hfloor j
      _ ≤ (k + 1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : (Finset.univ.erase (0 : Fin (k + 1))).card ≤ k + 1 := by
              have h := Finset.card_le_univ (Finset.univ.erase (0 : Fin (k + 1)))
              simpa only [Fintype.card_fin] using h
            exact_mod_cast hcard
  · simp only [roundToCompositionType_def, hi, ↓reduceIte]
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith [hfloor i]

/-- The empirical bin distributions of `roundToCompositionType n q` converge to $\mathbf{q}$ as
$n \to \infty$. -/
theorem tendsto_empiricalBinDist_roundToCompositionType {k : ℕ} {q : Fin (k + 1) → ℝ}
    (hq : IsBinDistribution k q) :
    Tendsto (fun n : ℕ ↦ empiricalBinDist n (roundToCompositionType n q)) atTop (nhds q) := by
  rw [tendsto_pi_nhds]; intro i
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (k + 1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_eq_abs, empiricalBinDist_def,
    show (roundToCompositionType n q i : ℝ) / (n : ℝ) - q i =
      ((roundToCompositionType n q i : ℝ) - (n : ℝ) * q i) / (n : ℝ) by
        rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne'], abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (abs_roundToCompositionType_sub_le hq i) hn_pos.le

private lemma tendsto_inv_two_mul_sqrt_mul_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ 1 / (2 * Real.sqrt ((n : ℝ) * ε))) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * ε)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hε)
  have h2 := h1.inv_tendsto_atTop.const_mul (2 : ℝ)⁻¹; rw [mul_zero] at h2
  refine h2.congr fun n ↦ ?_; dsimp; rw [one_div, mul_inv]

private lemma eventually_roundToCompositionType_mem_allowedTypeSet {k : ℕ} {α β ε : ℝ}
    (hε : 0 < ε) {q : Fin (k + 1) → ℝ} (hq : IsBinDistribution k q)
    (hlow : α < expectedGCFraction k q) (hhigh : expectedGCFraction k q < β) :
    ∀ᶠ n : ℕ in atTop, roundToCompositionType n q ∈ allowedTypeSet k n α β ε := by
  let γ : ℝ := min (expectedGCFraction k q - α) (β - expectedGCFraction k q) / 2
  have hγ_pos : 0 < γ := half_pos (lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh))
  have hγ_low : α + γ < expectedGCFraction k q := by
    have : γ ≤ (expectedGCFraction k q - α) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have hγ_high : expectedGCFraction k q < β - γ := by
    have : γ ≤ (β - expectedGCFraction k q) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith
  have hμ_tendsto :
      Tendsto (fun n : ℕ ↦ expectedGCFraction k (empiricalBinDist n (roundToCompositionType n q)))
        atTop (nhds (expectedGCFraction k q)) :=
    ((continuous_expectedGCFraction k).tendsto q).comp
      (tendsto_empiricalBinDist_roundToCompositionType hq)
  filter_upwards [eventually_gt_atTop 0, hμ_tendsto.eventually (eventually_gt_nhds hγ_low),
    hμ_tendsto.eventually (eventually_lt_nhds hγ_high),
    (tendsto_inv_two_mul_sqrt_mul_atTop hε).eventually (eventually_lt_nhds hγ_pos)]
    with n hn hμ_low hμ_high hm
  exact mem_allowedTypeSet_of_chebyshev_margin hn hε (isCompositionType_roundToCompositionType hq)
    (by linarith) (by linarith)

private lemma exists_delta_binRateObjective_lt {k : ℕ} (hk : 0 < k) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) {c : ℝ} (hc : asymptoticGlobalGCCapacity k α β < c) :
    ∃ δ > 0, ∀ p : Fin (k + 1) → ℝ, IsBinDistribution k p →
      α - δ ≤ expectedGCFraction k p → expectedGCFraction k p ≤ β + δ →
      binRateObjective k p < c := by
  let η : ℝ := c - asymptoticGlobalGCCapacity k α β; have hη : 0 < η := sub_pos.mpr hc
  let Δ : Set (Fin (k + 1) → ℝ) := {p : Fin (k + 1) → ℝ | IsBinDistribution k p}
  have huc : UniformContinuousOn (binRateObjective k) Δ :=
    (isCompact_isBinDistribution k).uniformContinuousOn_of_continuous
      (continuous_binRateObjective k).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc; obtain ⟨r, hr_pos, hr⟩ := huc η hη
  let θ : ℝ := min (r / 2) (1 / 2); have hθ_pos : 0 < θ := lt_min (half_pos hr_pos) one_half_pos
  have hθ_lt_r : θ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_right _ _; have h1θ_pos : 0 < 1 - θ := by linarith
  let δ : ℝ := (θ / (1 - θ)) * ((β - α) / 2)
  have hδ_pos : 0 < δ := mul_pos (div_pos hθ_pos h1θ_pos) (by linarith)
  refine ⟨δ, hδ_pos, fun p hp hlow hhigh ↦ ?_⟩
  let p_mid : Fin (k + 1) → ℝ := twoPointBinDist k ((α + β) / 2)
  have hp_mid : IsBinDistribution k p_mid :=
    isBinDistribution_twoPointBinDist (by linarith) (by linarith)
  let q : Fin (k + 1) → ℝ := fun i ↦ (1 - θ) * p i + θ * p_mid i
  have hq_dist : IsBinDistribution k q :=
    isBinDistribution_convexComb hθ_pos.le (by linarith) hp hp_mid
  have hδ_rel : (1 - θ) * δ = θ * ((β - α) / 2) := by
    dsimp [δ]; rw [← mul_assoc, mul_div_cancel₀ _ h1θ_pos.ne']
  have hq_feas : q ∈ feasibleBinDists k α β := by
    rw [mem_feasibleBinDists, expectedGCFraction_affine, expectedGCFraction_twoPointBinDist hk]
    have h1 := mul_le_mul_of_nonneg_left hlow h1θ_pos.le
    have h2 := mul_le_mul_of_nonneg_left hhigh h1θ_pos.le
    exact ⟨hq_dist, by linarith, by linarith⟩
  have hclose : dist (binRateObjective k q) (binRateObjective k p) < η :=
    hr q hq_dist p hp (dist_convexComb_lt hθ_pos hθ_lt_r hp hp_mid)
  rw [Real.dist_eq] at hclose
  have hq_le := binRateObjective_le_asymptoticGlobalGCCapacity hq_feas
  dsimp [η] at hclose; linarith [(abs_lt.mp hclose).1]

/-- For any two valid bin distributions $\mathbf{p}^*$, $\mathbf{p}_{\mathrm{mid}}$ and any strict
lower bound $c < F(\mathbf{p}^*)$, there exists $\theta \in (0, 1)$ such that the convex
combination $(1 - \theta)\mathbf{p}^* + \theta \mathbf{p}_{\mathrm{mid}}$ is a valid bin
distribution with $c < F((1 - \theta)\mathbf{p}^* + \theta \mathbf{p}_{\mathrm{mid}})$. -/
theorem exists_convexComb_binRateObjective_gt {k : ℕ} {p_star p_mid : Fin (k + 1) → ℝ}
    (hp_star : IsBinDistribution k p_star) (hp_mid : IsBinDistribution k p_mid) {c : ℝ}
    (hc : c < binRateObjective k p_star) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      IsBinDistribution k (fun i ↦ (1 - θ) * p_star i + θ * p_mid i) ∧
      c < binRateObjective k (fun i ↦ (1 - θ) * p_star i + θ * p_mid i) := by
  let η : ℝ := binRateObjective k p_star - c; have hη : 0 < η := sub_pos.mpr hc
  have hcont_at : ContinuousAt (binRateObjective k) p_star :=
    (continuous_binRateObjective k).continuousAt
  rw [Metric.continuousAt_iff] at hcont_at; obtain ⟨r, hr_pos, hr⟩ := hcont_at (η / 2) (half_pos hη)
  let θ : ℝ := min (r / 2) (1 / 2); have hθ_pos : 0 < θ := lt_min (half_pos hr_pos) one_half_pos
  have hθ_lt_r : θ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_right _ _
  have hclose := hr (dist_convexComb_lt hθ_pos hθ_lt_r hp_star hp_mid)
  rw [Real.dist_eq] at hclose; dsimp [η] at hclose
  exact ⟨θ, hθ_pos, by linarith,
    isBinDistribution_convexComb hθ_pos.le (by linarith) hp_star hp_mid,
    by linarith [(abs_lt.mp hclose).1]⟩

/-- For $k > 0$, $0 \le \alpha < \beta \le 1$, and $\epsilon > 0$, $\mathcal{P}_\epsilon$ is
eventually nonempty as $n \to \infty$. -/
theorem eventually_allowedTypeSet_nonempty {k : ℕ} (hk : 0 < k) {α β ε : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (allowedTypeSet k n α β ε).Nonempty := by
  let p_mid : Fin (k + 1) → ℝ := twoPointBinDist k ((α + β) / 2)
  have hp_mid : IsBinDistribution k p_mid :=
    isBinDistribution_twoPointBinDist (by linarith) (by linarith)
  have hμ_mid : expectedGCFraction k p_mid = (α + β) / 2 := expectedGCFraction_twoPointBinDist hk _
  filter_upwards [eventually_roundToCompositionType_mem_allowedTypeSet (α := α) (β := β) hε hp_mid
    (by rw [hμ_mid]; linarith) (by rw [hμ_mid]; linarith)] with n hn
  exact ⟨_, hn⟩

/-- **Remark 14 (Asymptotic Convergence of Maximum Allowed Type Rate)**:
for $k > 0$, $0 \le \alpha < \beta \le 1$, and $\epsilon \in (0, 1)$,
$F^*_n \to \mathrm{asymptoticGlobalGCCapacity}(k, \alpha, \beta)$ as $n \to \infty$. -/
theorem tendsto_maxAllowedTypeRate_of_eps_pos {k : ℕ} (hk : 0 < k) {α β ε : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n : ℕ ↦ maxAllowedTypeRate k n α β ε) atTop
      (nhds (asymptoticGlobalGCCapacity k α β)) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨p_star, hp_star_feas, hp_star_eq⟩ :=
      exists_mem_feasibleBinDists_eq_asymptoticGlobalGCCapacity hk hα hαβ.le hβ
    rw [mem_feasibleBinDists] at hp_star_feas
    let p_mid : Fin (k + 1) → ℝ := twoPointBinDist k ((α + β) / 2)
    have hp_mid : IsBinDistribution k p_mid :=
      isBinDistribution_twoPointBinDist (by linarith) (by linarith)
    obtain ⟨θ, hθ_pos, hθ_lt, hq_dist, hF_q⟩ :=
      exists_convexComb_binRateObjective_gt hp_star_feas.1 hp_mid (hp_star_eq.symm ▸ hc)
    let q : Fin (k + 1) → ℝ := fun i ↦ (1 - θ) * p_star i + θ * p_mid i
    have hμ_q : expectedGCFraction k q =
        (1 - θ) * expectedGCFraction k p_star + θ * ((α + β) / 2) := by
      rw [expectedGCFraction_affine, expectedGCFraction_twoPointBinDist hk]
    have hμ_low : α < expectedGCFraction k q := by
      rw [hμ_q]
      have := mul_le_mul_of_nonneg_left hp_star_feas.2.1 (by linarith : 0 ≤ 1 - θ)
      have : θ * α < θ * ((α + β) / 2) := mul_lt_mul_of_pos_left (by linarith) hθ_pos
      linarith
    have hμ_high : expectedGCFraction k q < β := by
      rw [hμ_q]
      have := mul_le_mul_of_nonneg_left hp_star_feas.2.2 (by linarith : 0 ≤ 1 - θ)
      have : θ * ((α + β) / 2) < θ * β := mul_lt_mul_of_pos_left (by linarith) hθ_pos
      linarith
    have hF_tendsto :
        Tendsto (fun n : ℕ ↦ typeRateObjective k n (roundToCompositionType n q)) atTop
          (nhds (binRateObjective k q)) := by
      simp only [typeRateObjective_def]
      exact ((continuous_binRateObjective k).tendsto q).comp
        (tendsto_empiricalBinDist_roundToCompositionType hq_dist)
    filter_upwards [eventually_roundToCompositionType_mem_allowedTypeSet hε₀ hq_dist hμ_low hμ_high,
      hF_tendsto.eventually (eventually_gt_nhds hF_q)] with n hmem hF_n
    exact hF_n.trans_le (typeRateObjective_le_maxAllowedTypeRate hmem)
  · obtain ⟨δ, hδ_pos, hδ_bound⟩ := exists_delta_binRateObjective_lt hk hα hαβ hβ hc
    filter_upwards [eventually_gt_atTop 0, eventually_allowedTypeSet_nonempty hk hα hαβ hβ hε₀,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / (4 * δ ^ 2 * (1 - ε))))]
      with n hn_pos hne_n hexcl_n
    obtain ⟨t_max, ht_max_mem, ht_max_eq⟩ := exists_mem_allowedTypeSet_eq_maxAllowedTypeRate hne_n
    have ht_max_type : IsCompositionType k n t_max := (mem_allowedTypeSet.mp ht_max_mem).1
    have hμ_t_low : α - δ ≤ expectedGCFraction k (empiricalBinDist n t_max) := by
      by_contra! hlt
      exact not_mem_allowedTypeSet_of_expectedGCFraction_lt hn_pos hδ_pos hε₁ ht_max_type hexcl_n
        hlt ht_max_mem
    have hμ_t_high : expectedGCFraction k (empiricalBinDist n t_max) ≤ β + δ := by
      by_contra! hgt
      exact not_mem_allowedTypeSet_of_expectedGCFraction_gt hn_pos hδ_pos hε₁ ht_max_type hexcl_n
        hgt ht_max_mem
    rw [← ht_max_eq, typeRateObjective_def]
    exact hδ_bound (empiricalBinDist n t_max)
      (isBinDistribution_empiricalBinDist hn_pos ht_max_type) hμ_t_low hμ_t_high

/-- **Remark 14 (Asymptotic Independence of $\epsilon \in (0, 1)$)**:
for $k > 0$, $0 \le \alpha < \beta \le 1$, and any fixed $\epsilon \in (0, 1)$, the global
$\epsilon$-probabilistic GC capacity exists and equals
$\max_{\mathbf{p} : \alpha \le \mu(\mathbf{p}) \le \beta} F(\mathbf{p})$. -/
theorem tendsto_global_capacity_of_eps_pos {k : ℕ} (hk : 0 < k) {α β ε : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε)
      (asymptoticGlobalGCCapacity k α β) :=
  (hasConstrainedCapacity_validGlobalGCSeqs_iff_tendsto_maxAllowedTypeRate
    (eventually_allowedTypeSet_nonempty hk hα hαβ hβ hε₀)).mpr
    (tendsto_maxAllowedTypeRate_of_eps_pos hk hα hαβ hβ hε₀ hε₁)

/-- **Remark 14 (Global Probabilistic GC Capacity Formula for $\epsilon \in (0, 1)$)**:
$C_{\text{global-GC}}(\epsilon) = \mathrm{asymptoticGlobalGCCapacity}(k, \alpha, \beta)$ is
independent of $\epsilon \in (0, 1)$. -/
theorem globalGCCapacity_eq_asymptoticGlobalGCCapacity {k : ℕ} (hk : 0 < k) {α β ε : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    globalGCCapacity k α β ε = asymptoticGlobalGCCapacity k α β :=
  (tendsto_global_capacity_of_eps_pos hk hα hαβ hβ hε₀ hε₁).globalGCCapacity_eq

/-- **Remark 14 (Unconstrained Capacity Attainment when $\alpha \le 1/2 \le \beta$)**:
whenever $\alpha \le 1/2 \le \beta$ and $k > 0$, the asymptotic global GC capacity equals the
unconstrained alphabet rate $\log_2 |\mathcal{A}_k|$. -/
theorem asymptoticGlobalGCCapacity_eq_logb_card_of_half_mem {k : ℕ} (hk : 0 < k) {α β : ℝ}
    (hα : α ≤ 1 / 2) (hβ : 1 / 2 ≤ β) :
    asymptoticGlobalGCCapacity k α β = Real.logb 2 ((compositeAlphabet k).card : ℝ) := by
  have hfeas : uniformAlphabetBinDist k ∈ feasibleBinDists k α β := by
    rw [mem_feasibleBinDists, expectedGCFraction_uniformAlphabetBinDist hk]
    exact ⟨isBinDistribution_uniformAlphabetBinDist k, hα, hβ⟩
  apply le_antisymm
  · rw [asymptoticGlobalGCCapacity]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hfeas⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact binRateObjective_le_logb_card hp.1
  · rw [← binRateObjective_uniformAlphabetBinDist k]
    exact binRateObjective_le_asymptoticGlobalGCCapacity hfeas

/-- **Remark 14 (Unconstrained Global Probabilistic GC Capacity)**:
for $k > 0$, $0 \le \alpha \le 1/2 \le \beta \le 1$ with $\alpha < \beta$, and
$\epsilon \in (0, 1)$, the constrained capacity equals $\log_2 |\mathcal{A}_k|$. -/
theorem tendsto_global_capacity_unconstrained_of_half_mem {k : ℕ} (hk : 0 < k) {α β ε : ℝ}
    (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2) (hβ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hαβ : α < β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    HasConstrainedCapacity (fun n ↦ validGlobalGCSeqs k n α β ε)
      (Real.logb 2 ((compositeAlphabet k).card : ℝ)) := by
  rw [← asymptoticGlobalGCCapacity_eq_logb_card_of_half_mem hk hα hβ]
  exact tendsto_global_capacity_of_eps_pos hk hα₀ hαβ hβ₁ hε₀ hε₁

/-- **Remark 14 (Unconstrained Global Probabilistic GC Capacity Value)**:
under the hypotheses of `tendsto_global_capacity_unconstrained_of_half_mem`,
$C_{\text{global-GC}}(\epsilon) = \log_2 |\mathcal{A}_k|$. -/
theorem globalGCCapacity_eq_logb_card_of_half_mem {k : ℕ} (hk : 0 < k) {α β ε : ℝ}
    (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2) (hβ : 1 / 2 ≤ β) (hβ₁ : β ≤ 1) (hαβ : α < β)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    globalGCCapacity k α β ε = Real.logb 2 ((compositeAlphabet k).card : ℝ) :=
  (tendsto_global_capacity_unconstrained_of_half_mem hk hα₀ hα hβ hβ₁ hαβ hε₀
    hε₁).globalGCCapacity_eq

end Papers.arxiv_2610_09998
end
