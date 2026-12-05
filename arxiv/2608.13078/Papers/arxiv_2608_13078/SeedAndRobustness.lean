module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Dey, I. Cherkaoui, "Deterministic
   Johnson--Lindenstrauss Projections from Pisot $β$-Transformations for Zero-Knowledge Private
   Routing", arXiv:2608.13078 (v1), https://arxiv.org/abs/2608.13078v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13078.Moments
public import Papers.arxiv_2608_13078.PisotExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Public Seed Existence and Certifiable Robustness Radius

This module formalizes Theorem 1 (`\label{thm:seed}`, "Existence of a valid public seed") and
Proposition 1 (`\label{prop:rob}`, "Certifiable robustness radius") of I. Dey and I. Cherkaoui,
*Deterministic Johnson--Lindenstrauss Projections from Pisot $\beta$-Transformations for
Zero-Knowledge Private Routing* (`arXiv:2608.13078v1`), together with non-degenerate joint
non-vacuity instantiations under standard Lean axioms.

## Main results

* **Pairwise centroid distortion reduction**: `pairDistortion_iff_abs_sqNormEstimator_unitDiff_le`,
  `hasPairwiseDistortion_iff_upperCentroidPairs`, and `two_mul_card_upperCentroidPairs_mul_le`.
* **Theorem 1**:
  - Part (a) dimension-free regime (`thm_seed_part_a`, `exists_good_public_seed`): wired directly
    to Lemma 1 (`abs_expectation_sqNormEstimator_sub_one_le_biasBound`) and Lemma 2
    (`lem_var_dimension_free`) under `HasSpectralGapDecay` and `HasSummableFourthCumulants`.
  - Part (a) elementary sup-norm regime (`thm_seed_part_a_sup_norm`,
    `exists_good_public_seed_sup_norm`, `exists_good_public_seed_betaMap`): wired directly to
    Lemma 1 and `lem_var_sup_norm`, with an unconditional specialization to `Dynamics.betaMap β`
    and `coordObservable (Dynamics.parryMeasure β)` for every $\beta > 1$.
  - Part (b) conditional Bernstein regime (`thm_seed_part_b`, `thm_seed_part_b_of_log_div`,
    `exists_good_public_seed_of_bernstein`): wired directly to Lemma 1 for the bias bound under an
    explicit Bernstein tail bound on unit directions.
* **Proposition 1**: `prop_rob_gap_bound`,
  `robustnessRadius_ge_of_hasPairwiseDistortion`, `norm_map_perturbation_lt_half_gap`,
  `prop_rob_query_margin`, `prop_rob_voronoi_margin`, `prop_rob`, and the arbitrary-query Voronoi
  boundary counterexample `not_prop_rob_arbitrary_query`.
* **Joint non-vacuity verification**: `pisot_two_joint_nonvacuity` (on `Dynamics.betaMap 2`,
  `Dynamics.parryMeasure 2`, and `coordObservable (Dynamics.parryMeasure 2)`) and
  `thm_seed_part_b_joint_nonvacuity` (proving the full Bernstein tail bound via the
  Perron--Frobenius MGF for the Rademacher observable under `Dynamics.betaMap 2`).
-/

public section

namespace Papers.arxiv_2608_13078

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Reduction of Pairwise Centroid Distortion to $\binom{N}{2}$ Unit Difference Vectors -/

private lemma unitDiff_swap {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    unitDiff v u = -unitDiff u v := by
  rw [unitDiff_def, unitDiff_def, norm_sub_rev, ← neg_sub u v, smul_neg]

private lemma smul_unitDiff {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} (huv : u ≠ v) :
    ‖u - v‖ • unitDiff u v = u - v := by
  have hnorm : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
  rw [unitDiff_def, smul_smul, mul_inv_cancel₀ hnorm, one_smul]

/-- For distinct centroids $c_i \ne c_j$, the $(1 \pm \varepsilon)$ squared-distance preservation
bound on $c_i - c_j$ under `pisotProjectionCLM` is equivalent to
$|S(u_{ij})(x_0) - 1| \le \varepsilon$ for $u_{ij} = (c_i - c_j) / \|c_i - c_j\|_2$. -/
theorem pairDistortion_iff_abs_sqNormEstimator_unitDiff_le
    (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) {N : ℕ}
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (x₀ ε : ℝ) {i j : Fin N}
    (hij : c i ≠ c j) :
    ((1 - ε) * ‖c i - c j‖ ^ 2 ≤ ‖pisotProjectionCLM T ψ g m d x₀ (c i - c j)‖ ^ 2 ∧
      ‖pisotProjectionCLM T ψ g m d x₀ (c i - c j)‖ ^ 2 ≤ (1 + ε) * ‖c i - c j‖ ^ 2) ↔
      |sqNormEstimator T ψ g m d (unitDiff (c i) (c j)) x₀ - 1| ≤ ε := by
  have hpos : 0 < ‖c i - c j‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hij))
  have hscale : ‖pisotProjectionCLM T ψ g m d x₀ (c i - c j)‖ ^ 2 =
      sqNormEstimator T ψ g m d (unitDiff (c i) (c j)) x₀ * ‖c i - c j‖ ^ 2 := by
    rw [norm_sq_pisotProjectionCLM_eq_sqNormEstimator]
    conv_lhs => rw [← smul_unitDiff hij]
    rw [sqNormEstimator_smul, mul_comm]
  rw [hscale, mul_le_mul_iff_left₀ hpos, mul_le_mul_iff_left₀ hpos, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Pairwise $(1 \pm \varepsilon)$ distortion on all $N^2$ ordered centroid pairs holds if and only
if $|S(u_{ij})(x_0) - 1| \le \varepsilon$ holds for all strictly ordered pairs $(i, j)$ with
$i < j$ and $c_i \ne c_j$. -/
theorem hasPairwiseDistortion_iff_upperCentroidPairs
    (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) {N : ℕ}
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (x₀ ε : ℝ) :
    HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε ↔
      ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
        |sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x₀ - 1| ≤ ε := by
  rw [hasPairwiseDistortion_iff]
  refine ⟨fun h p hp hne ↦
    (pairDistortion_iff_abs_sqNormEstimator_unitDiff_le T ψ g m d c x₀ ε hne).mp (h p.1 p.2),
    fun h i j ↦ ?_⟩
  by_cases hcij : c i = c j
  · simp [hcij]
  · rw [pairDistortion_iff_abs_sqNormEstimator_unitDiff_le T ψ g m d c x₀ ε hcij]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h (i, j) (mem_upperCentroidPairs.mpr hij) hcij
    · exact (hcij rfl).elim
    · rw [show sqNormEstimator T ψ g m d (unitDiff (c i) (c j)) x₀ =
        sqNormEstimator T ψ g m d (unitDiff (c j) (c i)) x₀ by
        rw [unitDiff_swap (c j) (c i), sqNormEstimator_neg]]
      exact h (j, i) (mem_upperCentroidPairs.mpr hji) (Ne.symm hcij)

/-- Verification cost bound for checking a candidate public seed across all $\binom{N}{2}$ pairs
of projected centroids in $\mathbb{R}^m$: $2 \binom{N}{2} m \le N^2 m$. -/
theorem two_mul_card_upperCentroidPairs_mul_le (N m : ℕ) :
    2 * ((upperCentroidPairs N).card * m) ≤ N ^ 2 * m := by
  calc 2 * ((upperCentroidPairs N).card * m)
      = (2 * (upperCentroidPairs N).card) * m := by ring
    _ ≤ N ^ 2 * m := Nat.mul_le_mul_right m (two_mul_card_upperCentroidPairs_le N)

/-! ### Theorem 1: Public Seed Existence -/

private lemma abs_sqNormEstimator_sub_one_le (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) {b : ℝ}
    (hbias : |(∫ x, sqNormEstimator T ψ g m d u x ∂μ) - 1| ≤ b) (x₀ : ℝ) :
    |sqNormEstimator T ψ g m d u x₀ - 1| ≤
      |sqNormEstimator T ψ g m d u x₀ - ∫ x, sqNormEstimator T ψ g m d u x ∂μ| + b := by
  have htri : |sqNormEstimator T ψ g m d u x₀ - 1| ≤
      |sqNormEstimator T ψ g m d u x₀ - ∫ x, sqNormEstimator T ψ g m d u x ∂μ| +
        |(∫ x, sqNormEstimator T ψ g m d u x ∂μ) - 1| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (sqNormEstimator T ψ g m d u x₀ - ∫ x, sqNormEstimator T ψ g m d u x ∂μ)
        ((∫ x, sqNormEstimator T ψ g m d u x ∂μ) - 1)
  linarith

private lemma half_lt_abs_sqNormEstimator_sub_integral (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) {b ε x₀ : ℝ}
    (hbias : |(∫ x, sqNormEstimator T ψ g m d u x ∂μ) - 1| ≤ b)
    (hb : b ≤ ε / 2) (hfail : ε < |sqNormEstimator T ψ g m d u x₀ - 1|) :
    ε / 2 < |sqNormEstimator T ψ g m d u x₀ - ∫ x, sqNormEstimator T ψ g m d u x ∂μ| := by
  linarith [abs_sqNormEstimator_sub_one_le T ψ g m d u μ hbias x₀]

private lemma measureReal_pair_fail_le_chebyshev (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {b ε V₀ : ℝ} (hS_mem : MemLp (sqNormEstimator T ψ g m d u) 2 μ)
    (hm : 0 < m) (hε : 0 < ε)
    (hbias : |(∫ x, sqNormEstimator T ψ g m d u x ∂μ) - 1| ≤ b)
    (hb : b ≤ ε / 2)
    (hvar : variance (sqNormEstimator T ψ g m d u) μ ≤ V₀ / (m : ℝ)) :
    μ.real {x₀ | ε < |sqNormEstimator T ψ g m d u x₀ - 1|} ≤
      4 * V₀ / ((m : ℝ) * ε ^ 2) := by
  let S := sqNormEstimator T ψ g m d u
  have hmono : μ.real {x₀ | ε < |S x₀ - 1|} ≤ μ.real {x₀ | ε / 2 ≤ |S x₀ - ∫ x, S x ∂μ|} :=
    measureReal_mono (fun x₀ hx₀ ↦
      (half_lt_abs_sqNormEstimator_sub_integral T ψ g m d u μ hbias hb hx₀).le)
      (measure_ne_top μ _)
  have hcheb_real : μ.real {x₀ | ε / 2 ≤ |S x₀ - ∫ x, S x ∂μ|} ≤ variance S μ / (ε / 2) ^ 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq (X := S) hS_mem (half_pos hε))).trans
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S μ) (sq_nonneg _))).le
  have hbound : variance S μ / (ε / 2) ^ 2 ≤ 4 * V₀ / ((m : ℝ) * ε ^ 2) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hε0 : ε ≠ 0 := hε.ne'
    exact (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq (by field_simp; ring)
  exact hmono.trans (hcheb_real.trans hbound)

private lemma measureReal_bad_seeds_le_of_pair_bound (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) {N : ℕ}
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε q : ℝ} (hq : 0 ≤ q)
    (hpair : ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
      μ.real {x₀ | ε < |sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x₀ - 1|} ≤ q) :
    μ.real {x₀ | ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} ≤
      (N : ℝ) ^ 2 * (q / 2) := by
  classical
  let P : Finset (Fin N × Fin N) := (upperCentroidPairs N).filter fun p ↦ c p.1 ≠ c p.2
  let badPair : Fin N × Fin N → Set ℝ := fun p ↦
    {x₀ | ε < |sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x₀ - 1|}
  have hsub : {x₀ | ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} ⊆
      ⋃ p ∈ P, badPair p := fun x₀ hx₀ ↦ by
    change ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε at hx₀
    rw [hasPairwiseDistortion_iff_upperCentroidPairs] at hx₀
    push Not at hx₀
    rcases hx₀ with ⟨p, hp, hne, hlt⟩
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩, hlt⟩
  have htwo : 2 * (P.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _)).trans
      (two_mul_card_upperCentroidPairs_le N)
  calc μ.real {x₀ | ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε}
      ≤ ∑ p ∈ P, μ.real (badPair p) :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le P badPair)
    _ ≤ ∑ _p ∈ P, q := Finset.sum_le_sum fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpU, hne⟩
        exact hpair p hpU hne
    _ = (2 * (P.card : ℝ)) * (q / 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (N : ℝ) ^ 2 * (q / 2) := mul_le_mul_of_nonneg_right htwo (by positivity)

private lemma measureReal_bad_seeds_le_chebyshev (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) {N : ℕ}
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C θ ε V₀ : ℝ} (hm : 0 < m) (hε : 0 < ε) (hV₀ : 0 ≤ V₀)
    (hb : biasBound C θ g ≤ ε / 2)
    (hS_mem : ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
      MemLp (sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2))) 2 μ)
    (hbias : ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
      |(∫ x, sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x ∂μ) - 1| ≤
        biasBound C θ g)
    (hvar : ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
      variance (sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2))) μ ≤ V₀ / (m : ℝ)) :
    μ.real {x₀ | ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} ≤
      2 * V₀ * (N : ℝ) ^ 2 / ((m : ℝ) * ε ^ 2) :=
  (measureReal_bad_seeds_le_of_pair_bound T ψ g m d c μ (by positivity) fun p hpU hne ↦
    measureReal_pair_fail_le_chebyshev T ψ g m d (unitDiff (c p.1) (c p.2)) μ
      (hS_mem p hpU hne) hm hε (hbias p hpU hne) hb (hvar p hpU hne)).trans_eq (by ring)

private lemma measureReal_bad_seeds_le_bernstein (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) {N : ℕ}
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {C θ ε cB V₁ : ℝ} (hb : biasBound C θ g ≤ ε / 2)
    (hbias : ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
      |(∫ x, sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x ∂μ) - 1| ≤
        biasBound C θ g)
    (hbern : ∀ p ∈ upperCentroidPairs N, c p.1 ≠ c p.2 →
      μ.real {x₀ | ε / 2 < |sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x₀ -
        ∫ x, sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x ∂μ|} ≤
        2 * Real.exp (-cB * (m : ℝ) * (ε / 2) ^ 2 / V₁)) :
    μ.real {x₀ | ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} ≤
      (N : ℝ) ^ 2 * Real.exp (-cB * (m : ℝ) * ε ^ 2 / (4 * V₁)) :=
  (measureReal_bad_seeds_le_of_pair_bound T ψ g m d c μ
    (q := 2 * Real.exp (-cB * (m : ℝ) * ε ^ 2 / (4 * V₁))) (by positivity) fun p hpU hne ↦ by
    have hsub :
        {x₀ | ε < |sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x₀ - 1|} ⊆
          {x₀ | ε / 2 < |sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x₀ -
            ∫ x, sqNormEstimator T ψ g m d (unitDiff (c p.1) (c p.2)) x ∂μ|} :=
      fun x₀ hx₀ ↦ half_lt_abs_sqNormEstimator_sub_integral T ψ g m d
        (unitDiff (c p.1) (c p.2)) μ (hbias p hpU hne) hb hx₀
    have hexp : -cB * (m : ℝ) * (ε / 2) ^ 2 / V₁ = -cB * (m : ℝ) * ε ^ 2 / (4 * V₁) := by ring
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hexp ▸ hbern p hpU hne)).trans_eq
    (by ring)

private lemma one_sub_measureReal_compl_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : Set ℝ) :
    1 - μ.real sᶜ ≤ μ.real s := by
  have h1 : 1 = μ.real (s ∪ sᶜ) := by rw [Set.union_compl_self, probReal_univ]
  have hle : μ.real (s ∪ sᶜ) ≤ μ.real s + μ.real sᶜ := measureReal_union_le s sᶜ
  linarith

private lemma exists_mem_of_measureReal_pos {μ : Measure ℝ} {s : Set ℝ} (h : 0 < μ.real s) :
    ∃ x₀ : ℝ, x₀ ∈ s := by
  by_contra hne
  have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hne ⟨x, hx⟩
  rw [hemp, measureReal_empty] at h
  exact lt_irrefl 0 h

private lemma supNormVarianceConst_nonneg {B C₄ θ₄ : ℝ} {g d : ℕ}
    (hC₄ : 0 ≤ C₄) (hθ0 : 0 ≤ θ₄) (hθ1 : θ₄ < 1) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    0 ≤ supNormVarianceConst B C₄ θ₄ g d := by
  rw [supNormVarianceConst_def]
  have hpow : θ₄ ^ (g * d) < 1 := pow_lt_one₀ hθ0 hθ1 (Nat.mul_pos (by omega) (by omega)).ne'
  have hden : 0 < 1 - θ₄ ^ (g * d) := sub_pos.mpr hpow
  positivity

private lemma chebyshev_good_measure_of_bad {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Set ℝ} {V₀ N ε δ : ℝ} {m : ℕ} (hm : 0 < m) (hε : 0 < ε) (hδ : 0 < δ)
    (hbad : μ.real sᶜ ≤ 2 * V₀ * N ^ 2 / ((m : ℝ) * ε ^ 2))
    (hm_bound : 2 * V₀ * N ^ 2 / (δ * ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hbad_le_δ : 2 * V₀ * N ^ 2 / ((m : ℝ) * ε ^ 2) ≤ δ := by
    rw [div_le_iff₀ (mul_pos hm_pos hε2_pos)]
    linarith [(div_le_iff₀ (mul_pos hδ hε2_pos)).mp hm_bound]
  linarith [one_sub_measureReal_compl_le μ s]

/-- **Theorem 1 (a) — Dimension-free regime**: under spectral-gap
autocorrelation decay (`HasSpectralGapDecay`) and uniformly summable fourth cumulants
(`HasSummableFourthCumulants`), if $b(g) \le \varepsilon / 2$ and
$m \ge 2 V_0 N^2 / (\delta \varepsilon^2)$ with $V_0 = 2(1 + b(g))^2 + K_4$, then the set of
public seeds $x_0$ yielding $(1 \pm \varepsilon)$ distortion on all centroid pairs has
$\mu$-measure at least $1 - \delta$. -/
theorem thm_seed_part_a {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ K₄ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    (hcum : HasSummableFourthCumulants T μ ψ K₄)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hε : 0 < ε) (hδ : 0 < δ)
    (hb : biasBound C θ g ≤ ε / 2)
    (hm_bound : 2 * dimFreeVarianceConst C θ K₄ g * (N : ℝ) ^ 2 / (δ * ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} :=
  chebyshev_good_measure_of_bad hm hε hδ
    (measureReal_bad_seeds_le_chebyshev T ψ g m d c μ hm hε
      (dimFreeVarianceConst_nonneg hcum.nonneg_K₄) hb
      (fun _ _ _ ↦ memLp_sqNormEstimator_of_bdd hT hψ hB g m d _)
      (fun _ _ hne ↦ abs_expectation_sqNormEstimator_sub_one_le_biasBound hT hψ hB hsg hg hm
        (norm_unitDiff hne))
      (fun _ _ hne ↦ lem_var_dimension_free hT hψ hB hsg hcum hg hm (norm_unitDiff hne)))
    hm_bound

/-- **Existence of a valid public seed (Theorem 1 (a), dimension-free regime)**:
under the hypotheses of `thm_seed_part_a` with $\delta \in (0, 1)$, there exists a public seed
$x_0 \in \mathbb{R}$ preserving all pairwise centroid distances to within $(1 \pm \varepsilon)$. -/
theorem exists_good_public_seed {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ K₄ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    (hcum : HasSummableFourthCumulants T μ ψ K₄)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb : biasBound C θ g ≤ ε / 2)
    (hm_bound : 2 * dimFreeVarianceConst C θ K₄ g * (N : ℝ) ^ 2 / (δ * ε ^ 2) ≤ (m : ℝ)) :
    ∃ x₀ : ℝ, HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε :=
  exists_mem_of_measureReal_pos
    (by linarith [thm_seed_part_a hT hψ hB hsg hcum c hg hm hε hδ0 hb hm_bound])

/-- **Theorem 1 (a) — Elementary sup-norm regime**: under spectral-gap
autocorrelation decay (`HasSpectralGapDecay`) and four-point correlation decay
(`HasFourPointDecay`), if $b(g) \le \varepsilon / 2$ and
$m \ge 2 V_0^{\mathrm{sup}} N^2 / (\delta \varepsilon^2)$, then the set of valid public seeds has
$\mu$-measure at least $1 - \delta$. -/
theorem thm_seed_part_a_sup_norm {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ C₄ θ₄ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    (h4 : HasFourPointDecay T μ ψ C₄ θ₄)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hd : 1 ≤ d) (hε : 0 < ε) (hδ : 0 < δ)
    (hb : biasBound C θ g ≤ ε / 2)
    (hm_bound : 2 * supNormVarianceConst B C₄ θ₄ g d * (N : ℝ) ^ 2 / (δ * ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} :=
  chebyshev_good_measure_of_bad hm hε hδ
    (measureReal_bad_seeds_le_chebyshev T ψ g m d c μ hm hε
      (supNormVarianceConst_nonneg h4.nonneg_C₄ h4.nonneg_θ h4.θ_lt_one hg hd) hb
      (fun _ _ _ ↦ memLp_sqNormEstimator_of_bdd hT hψ hB g m d _)
      (fun _ _ hne ↦ abs_expectation_sqNormEstimator_sub_one_le_biasBound hT hψ hB hsg hg hm
        (norm_unitDiff hne))
      (fun _ _ hne ↦ lem_var_sup_norm hT hψ hB h4 hg hm hd (norm_unitDiff hne)))
    hm_bound

/-- **Existence of a valid public seed (Theorem 1 (a), sup-norm regime)**:
under the hypotheses of `thm_seed_part_a_sup_norm` with $\delta \in (0, 1)$, there exists a public
seed $x_0$ preserving all pairwise centroid distances to within $(1 \pm \varepsilon)$. -/
theorem exists_good_public_seed_sup_norm {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ C₄ θ₄ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    (h4 : HasFourPointDecay T μ ψ C₄ θ₄)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hd : 1 ≤ d) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hb : biasBound C θ g ≤ ε / 2)
    (hm_bound : 2 * supNormVarianceConst B C₄ θ₄ g d * (N : ℝ) ^ 2 / (δ * ε ^ 2) ≤ (m : ℝ)) :
    ∃ x₀ : ℝ, HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε :=
  exists_mem_of_measureReal_pos
    (by linarith [thm_seed_part_a_sup_norm hT hψ hB hsg h4 c hg hm hd hε hδ0 hb hm_bound])

/-- **Unconditional $\beta$-transformation specialization of Theorem 1 (a)**: for every
$\beta > 1$, every finite centroid family $c : \mathrm{Fin}\,N \to \mathbb{R}^d$ ($d \ge 1$), and
every $\varepsilon > 0$ and $\delta \in (0, 1)$, there exist sampling gap $g \ge 1$ and projection
dimension $m > 0$ such that the `Dynamics.parryMeasure β`-measure of valid public seeds is at least
$1 - \delta$, and in particular a valid public seed $x_0$ exists. -/
theorem exists_good_public_seed_betaMap {β : ℝ} (hβ : 1 < β) {d N : ℕ} (hd : 1 ≤ d)
    (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (g m : ℕ), 1 ≤ g ∧ 0 < m ∧
      1 - δ ≤ (Dynamics.parryMeasure β).real
        {x₀ | HasPairwiseDistortion
          (pisotProjectionCLM (Dynamics.betaMap β)
            (coordObservable (Dynamics.parryMeasure β)) g m d x₀) c ε} ∧
      ∃ x₀ : ℝ, HasPairwiseDistortion
        (pisotProjectionCLM (Dynamics.betaMap β)
          (coordObservable (Dynamics.parryMeasure β)) g m d x₀) c ε := by
  have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ
  have hT := Dynamics.measurePreserving_betaMap_parryMeasure hβ
  have hψ := measurable_coordObservable (Dynamics.parryMeasure β)
  have hB := ae_abs_coordObservable_parryMeasure_le hβ
  obtain ⟨C, θ, hC, hθ0, hθ1, hsg⟩ := exists_hasSpectralGapDecay_betaMap_coordObservable hβ
  obtain ⟨C₄, θ₄, _, _, _, h4⟩ := exists_hasFourPointDecay_betaMap_coordObservable hβ
  have hg_exists : ∃ g : ℕ, 1 ≤ g ∧ biasBound C θ g ≤ ε / 2 := by
    rcases hθ0.eq_or_lt with rfl | hθ_pos
    · exact ⟨1, le_rfl, by rw [biasBound_def]; norm_num; linarith⟩
    · obtain ⟨g₀, hg₀⟩ := exists_nat_gt (Real.log ((4 * C + ε) / ε) / Real.log (1 / θ))
      refine ⟨max 1 g₀, le_max_left 1 g₀,
        biasBound_le_half_eps_of_gap hC hθ_pos hθ1 hε (le_max_left 1 g₀)
          (hg₀.le.trans (by exact_mod_cast le_max_right 1 g₀))⟩
  obtain ⟨g, hg, hb⟩ := hg_exists
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt
    (2 * supNormVarianceConst (1 / coordStdDev (Dynamics.parryMeasure β)) C₄ θ₄ g d *
      (N : ℝ) ^ 2 / (δ * ε ^ 2))
  let m : ℕ := max 1 m₀
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m₀)
  have hmeas := thm_seed_part_a_sup_norm hT hψ hB hsg h4 c hg hm hd hε hδ0 hb
    (hm₀.le.trans (by exact_mod_cast le_max_right 1 m₀))
  exact ⟨g, m, hg, hm, hmeas, exists_mem_of_measureReal_pos (by linarith)⟩

/-- **Theorem 1 (b)**: under spectral-gap autocorrelation decay and a
Bernstein tail bound $\mu(|S(u) - \mathbb{E}S(u)| > t) \le 2 \exp(-c_B m t^2 / V_1)$ on unit
vectors $u$, if $b(g) \le \varepsilon / 2$ and
$m \ge 4 V_1 \log(N^2 / \delta) / (c_B \varepsilon^2)$, then the valid public seeds have
$\mu$-measure at least $1 - \delta$. -/
theorem thm_seed_part_b {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ cB V₁ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hN : 1 ≤ N)
    (hε : 0 < ε) (hδ : 0 < δ) (hcB : 0 < cB) (hV₁ : 0 < V₁)
    (hb : biasBound C θ g ≤ ε / 2)
    (hbern : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {x₀ | t < |sqNormEstimator T ψ g m d u x₀ -
        ∫ x, sqNormEstimator T ψ g m d u x ∂μ|} ≤
        2 * Real.exp (-cB * (m : ℝ) * t ^ 2 / V₁))
    (hm_bound : 4 * V₁ * Real.log ((N : ℝ) ^ 2 / δ) / (cB * ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} := by
  have hbad := measureReal_bad_seeds_le_bernstein T ψ g m d c μ hb
    (fun _ _ hne ↦ abs_expectation_sqNormEstimator_sub_one_le_biasBound hT hψ hB hsg hg hm
      (norm_unitDiff hne))
    (fun p _ hne ↦ hbern (unitDiff (c p.1) (c p.2)) (norm_unitDiff hne) (ε / 2) (half_pos hε))
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hexp_le : -cB * (m : ℝ) * ε ^ 2 / (4 * V₁) ≤ Real.log (δ / (N : ℝ) ^ 2) := by
    rw [show Real.log (δ / (N : ℝ) ^ 2) = -Real.log ((N : ℝ) ^ 2 / δ) by
      rw [← Real.log_inv, inv_div], div_le_iff₀ (by positivity : 0 < 4 * V₁)]
    linarith [(div_le_iff₀ (mul_pos hcB hε2_pos)).mp hm_bound]
  have hbad_le_δ : (N : ℝ) ^ 2 * Real.exp (-cB * (m : ℝ) * ε ^ 2 / (4 * V₁)) ≤ δ := by
    calc (N : ℝ) ^ 2 * Real.exp (-cB * (m : ℝ) * ε ^ 2 / (4 * V₁))
        ≤ (N : ℝ) ^ 2 * Real.exp (Real.log (δ / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hN2_pos.le
      _ = δ := by rw [Real.exp_log (div_pos hδ hN2_pos), mul_div_cancel₀ δ hN2_pos.ne']
  have hcompl :
      {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε}ᶜ =
        {x₀ | ¬ HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} := rfl
  have hgood := one_sub_measureReal_compl_le μ
    {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε}
  rw [hcompl] at hgood
  linarith

/-- Corollary of `thm_seed_part_b` in the $O(V_1 \varepsilon^{-2} \log(N / \delta))$ form:
when $\delta \in (0, 1)$, $m \ge 8 V_1 \log(N / \delta) / (c_B \varepsilon^2)$ implies seed
measure at least $1 - \delta$. -/
theorem thm_seed_part_b_of_log_div {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ cB V₁ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hN : 1 ≤ N)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcB : 0 < cB) (hV₁ : 0 < V₁)
    (hb : biasBound C θ g ≤ ε / 2)
    (hbern : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {x₀ | t < |sqNormEstimator T ψ g m d u x₀ -
        ∫ x, sqNormEstimator T ψ g m d u x ∂μ|} ≤
        2 * Real.exp (-cB * (m : ℝ) * t ^ 2 / V₁))
    (hm_bound : 8 * V₁ * Real.log ((N : ℝ) / δ) / (cB * ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε} := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
  have hquot_le : (N : ℝ) ^ 2 / δ ≤ ((N : ℝ) / δ) ^ 2 := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hN2_pos.le
    calc δ⁻¹ = δ⁻¹ * 1 := (mul_one _).symm
      _ ≤ δ⁻¹ * δ⁻¹ := mul_le_mul_of_nonneg_left ((one_le_inv₀ hδ0).mpr hδ1.le)
          (inv_nonneg.mpr hδ0.le)
      _ = (δ ^ 2)⁻¹ := by rw [sq, mul_inv]
  have hlog_le : Real.log ((N : ℝ) ^ 2 / δ) ≤ 2 * Real.log ((N : ℝ) / δ) :=
    (Real.log_le_log (div_pos hN2_pos hδ0) hquot_le).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  exact thm_seed_part_b hT hψ hB hsg c hg hm hN hε hδ0 hcB hV₁ hb hbern
    ((div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans hm_bound)

/-- **Existence of a valid public seed under the Bernstein tail bound (Theorem 1 (b))**. -/
theorem exists_good_public_seed_of_bernstein {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    {g m d N : ℕ} (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε δ cB V₁ : ℝ}
    (hg : 1 ≤ g) (hm : 0 < m) (hN : 1 ≤ N)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hcB : 0 < cB) (hV₁ : 0 < V₁)
    (hb : biasBound C θ g ≤ ε / 2)
    (hbern : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {x₀ | t < |sqNormEstimator T ψ g m d u x₀ -
        ∫ x, sqNormEstimator T ψ g m d u x ∂μ|} ≤
        2 * Real.exp (-cB * (m : ℝ) * t ^ 2 / V₁))
    (hm_bound : 8 * V₁ * Real.log ((N : ℝ) / δ) / (cB * ε ^ 2) ≤ (m : ℝ)) :
    ∃ x₀ : ℝ, HasPairwiseDistortion (pisotProjectionCLM T ψ g m d x₀) c ε := by
  have hmeas :=
    thm_seed_part_b_of_log_div hT hψ hB hsg c hg hm hN hε hδ0 hδ1 hcB hV₁ hb hbern hm_bound
  exact exists_mem_of_measureReal_pos (by linarith)

/-! ### Proposition 1: Certifiable Robustness Radius -/

/-- Under $(1 \pm \varepsilon)$ pairwise distortion with $\varepsilon \le 1$, the minimum
projected inter-centroid distance satisfies
$\min_{i \ne j}\|\Phi(c_i - c_j)\|_2 \ge \sqrt{1 - \varepsilon}\min_{i \ne j}\|c_i - c_j\|_2$. -/
theorem prop_rob_gap_bound {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hdist : HasPairwiseDistortion Φ c ε) (hε : ε ≤ 1) :
    Real.sqrt (1 - ε) * minInterCentroidGap c ≤ minInterCentroidGap (Φ ∘ c) := by
  rw [minInterCentroidGap_def c, minInterCentroidGap_def (Φ ∘ c)]
  split_ifs with hne
  · refine Finset.le_inf' hne _ fun p hp ↦ ?_
    have hstep1 := mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun q : Fin N × Fin N ↦ ‖c q.1 - c q.2‖) hp) (Real.sqrt_nonneg (1 - ε))
    have hsqrt_le : Real.sqrt (1 - ε) * ‖c p.1 - c p.2‖ ≤ ‖Φ (c p.1) - Φ (c p.2)‖ := by
      rw [show Real.sqrt (1 - ε) * ‖c p.1 - c p.2‖ = Real.sqrt ((1 - ε) * ‖c p.1 - c p.2‖ ^ 2) by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (norm_nonneg _)],
        show ‖Φ (c p.1) - Φ (c p.2)‖ = Real.sqrt (‖Φ (c p.1 - c p.2)‖ ^ 2) by
          rw [← map_sub, Real.sqrt_sq (norm_nonneg _)]]
      exact Real.sqrt_le_sqrt (hasPairwiseDistortion_iff.mp hdist p.1 p.2).1
    exact hstep1.trans hsqrt_le
  · simp

/-- Under $(1 \pm \varepsilon)$ pairwise distortion with $\varepsilon \le 1$, the certifiable
robustness radius satisfies
$\rho(\Phi, c) \ge
\sqrt{1 - \varepsilon}\min_{i \ne j}\|c_i - c_j\|_2 / (2\|\Phi\|_{\mathrm{op}})$. -/
theorem robustnessRadius_ge_of_hasPairwiseDistortion {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hdist : HasPairwiseDistortion Φ c ε) (hε : ε ≤ 1) :
    Real.sqrt (1 - ε) * minInterCentroidGap c / (2 * ‖Φ‖) ≤ robustnessRadius Φ c := by
  rw [robustnessRadius_def]
  exact div_le_div_of_nonneg_right (prop_rob_gap_bound Φ c hdist hε) (by positivity)

private lemma opNorm_mul_lt_half_gap {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) {η : EuclideanSpace ℝ (Fin d)}
    (hη : ‖η‖ < robustnessRadius Φ c) :
    ‖Φ‖ * ‖η‖ < minInterCentroidGap (Φ ∘ c) / 2 := by
  have hΦ : 0 < ‖Φ‖ := by
    by_contra hle
    have h0 : ‖Φ‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg Φ)
    rw [robustnessRadius_def, h0, mul_zero, div_zero] at hη
    exact not_lt.mpr (norm_nonneg η) hη
  rw [robustnessRadius_def] at hη
  calc ‖Φ‖ * ‖η‖ < ‖Φ‖ * (minInterCentroidGap (Φ ∘ c) / (2 * ‖Φ‖)) :=
        mul_lt_mul_of_pos_left hη hΦ
    _ = minInterCentroidGap (Φ ∘ c) / 2 := by have hΦ0 : ‖Φ‖ ≠ 0 := hΦ.ne'; field_simp

/-- If $\|\eta\|_2 < \rho(\Phi, c)$, then the projected perturbation moves by strictly less than
half the minimum projected inter-centroid gap:
$\|\Phi(\eta)\|_2 < \frac{1}{2}\min_{i \ne j}\|\Phi(c_i - c_j)\|_2$. -/
theorem norm_map_perturbation_lt_half_gap {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) {η : EuclideanSpace ℝ (Fin d)}
    (hη : ‖η‖ < robustnessRadius Φ c) :
    ‖Φ η‖ < minInterCentroidGap (Φ ∘ c) / 2 :=
  (Φ.le_opNorm η).trans_lt (opNorm_mul_lt_half_gap Φ c hη)

/-- Voronoi-margin perturbation stability for an arbitrary query $v \in \mathbb{R}^d$: if
$\|\Phi(v) - \Phi(c_k)\|_2 + \|\Phi\|_{\mathrm{op}}\|\eta\|_2 <
\frac{1}{2}\min_{i \ne j}\|\Phi(c_i - c_j)\|_2$, then $v + \eta$ remains strictly closer in the
projected space to $c_k$ than to any other centroid $c_j$ ($j \ne k$). -/
theorem prop_rob_query_margin {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d))
    (v η : EuclideanSpace ℝ (Fin d)) (k : Fin N)
    (hmargin : ‖Φ v - Φ (c k)‖ + ‖Φ‖ * ‖η‖ < minInterCentroidGap (Φ ∘ c) / 2)
    {j : Fin N} (hjk : j ≠ k) :
    ‖Φ (v + η) - Φ (c k)‖ < ‖Φ (v + η) - Φ (c j)‖ := by
  have hnear : ‖Φ (v + η) - Φ (c k)‖ < minInterCentroidGap (Φ ∘ c) / 2 := by
    have hsplit : Φ (v + η) - Φ (c k) = (Φ v - Φ (c k)) + Φ η := by rw [map_add]; abel
    calc ‖Φ (v + η) - Φ (c k)‖ = ‖(Φ v - Φ (c k)) + Φ η‖ := by rw [hsplit]
      _ ≤ ‖Φ v - Φ (c k)‖ + ‖Φ η‖ := norm_add_le _ _
      _ ≤ ‖Φ v - Φ (c k)‖ + ‖Φ‖ * ‖η‖ := add_le_add_right (Φ.le_opNorm η) _
      _ < minInterCentroidGap (Φ ∘ c) / 2 := hmargin
  have hgap : minInterCentroidGap (Φ ∘ c) ≤ ‖Φ (c k) - Φ (c j)‖ :=
    minInterCentroidGap_le_of_ne (Φ ∘ c) (Ne.symm hjk)
  have htri : ‖Φ (c k) - Φ (c j)‖ ≤ ‖Φ (v + η) - Φ (c k)‖ + ‖Φ (v + η) - Φ (c j)‖ := by
    have hsplit : Φ (c k) - Φ (c j) = (Φ (c k) - Φ (v + η)) + (Φ (v + η) - Φ (c j)) := by abel
    rw [hsplit, norm_sub_rev (Φ (v + η)) (Φ (c k))]
    exact norm_add_le _ _
  linarith

/-- Sharp Voronoi-margin stability for an arbitrary query $v \in \mathbb{R}^d$: if
$2 \|\Phi\|_{\mathrm{op}} \|\eta\|_2 < \|\Phi(v) - \Phi(c_j)\|_2 - \|\Phi(v) - \Phi(c_k)\|_2$,
then $v + \eta$ remains strictly closer in the projected space to $c_k$ than to $c_j$. -/
theorem prop_rob_voronoi_margin {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d))
    (v η : EuclideanSpace ℝ (Fin d)) {k j : Fin N}
    (hmargin : 2 * ‖Φ‖ * ‖η‖ < ‖Φ v - Φ (c j)‖ - ‖Φ v - Φ (c k)‖) :
    ‖Φ (v + η) - Φ (c k)‖ < ‖Φ (v + η) - Φ (c j)‖ := by
  have hk : ‖Φ (v + η) - Φ (c k)‖ ≤ ‖Φ v - Φ (c k)‖ + ‖Φ‖ * ‖η‖ := by
    rw [show Φ (v + η) - Φ (c k) = (Φ v - Φ (c k)) + Φ η by rw [map_add]; abel]
    exact (norm_add_le _ _).trans (add_le_add_right (Φ.le_opNorm η) _)
  have hj : ‖Φ v - Φ (c j)‖ ≤ ‖Φ (v + η) - Φ (c j)‖ + ‖Φ‖ * ‖η‖ := by
    rw [show Φ v - Φ (c j) = (Φ (v + η) - Φ (c j)) - Φ η by rw [map_add]; abel]
    exact (norm_sub_le _ _).trans (add_le_add_right (Φ.le_opNorm η) _)
  linarith

/-- **Proposition 1 (Certifiable robustness radius)**:
(1) For any perturbation $\eta \in \mathbb{R}^d$ with $\|\eta\|_2 < \rho(\Phi, c)$, the perturbed
centroid query $c_k + \eta$ remains strictly closer under $\Phi$ to $\Phi(c_k)$ than to $\Phi(c_j)$
for every $j \ne k$.
(2) Whenever $\Phi$ satisfies $(1 \pm \varepsilon)$ pairwise distortion on $C$ with
$\varepsilon \le 1$, the minimum projected inter-centroid gap is at least
$\sqrt{1 - \varepsilon}\min_{i \ne j}\|c_i - c_j\|_2$. -/
theorem prop_rob {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hdist : HasPairwiseDistortion Φ c ε) (hε : ε ≤ 1) :
    (∀ (η : EuclideanSpace ℝ (Fin d)), ‖η‖ < robustnessRadius Φ c →
      ∀ (k j : Fin N), j ≠ k → ‖Φ (c k + η) - Φ (c k)‖ < ‖Φ (c k + η) - Φ (c j)‖) ∧
    Real.sqrt (1 - ε) * minInterCentroidGap c ≤ minInterCentroidGap (Φ ∘ c) :=
  ⟨fun η hη k _ hjk ↦ prop_rob_query_margin Φ c (c k) η k
      (by rw [sub_self, norm_zero, zero_add]; exact opNorm_mul_lt_half_gap Φ c hη) hjk,
    prop_rob_gap_bound Φ c hdist hε⟩

/-- Counterexample showing that Proposition 1 does not extend unconditionally
to arbitrary queries $v$ near a Voronoi boundary: under $\Phi = \mathrm{id}$ on $\mathbb{R}^2$ with
$c_0 = 0$, $c_1 = e_0$, $v = \frac{2}{5} e_0$, and $\eta = \frac{1}{5} e_0$, we have
$\|\eta\|_2 = 1/5 < 1/2 = \rho(\Phi, c)$ and $v$ is closer to $c_0$, yet $v + \eta$ switches
nearest centroid to $c_1$. -/
theorem not_prop_rob_arbitrary_query :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (v η : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      HasPairwiseDistortion Φ c ε ∧
      ‖Φ v - Φ (c 0)‖ < ‖Φ v - Φ (c 1)‖ ∧
      ‖η‖ < robustnessRadius Φ c ∧
      ‖Φ (v + η) - Φ (c 1)‖ < ‖Φ (v + η) - Φ (c 0)‖ := by
  let Φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, e₀]
  let v : EuclideanSpace ℝ (Fin 2) := (2 / 5 : ℝ) • e₀
  let η : EuclideanSpace ℝ (Fin 2) := (1 / 5 : ℝ) • e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have hgap : minInterCentroidGap (Φ ∘ c) = 1 := by
    have hne : (offDiagCentroidPairs 2).Nonempty := offDiagCentroidPairs_nonempty (by decide)
    rw [minInterCentroidGap_of_nonempty (Φ ∘ c) hne]
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun p hp ↦ ?_)
    · have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ offDiagCentroidPairs 2 :=
        mem_offDiagCentroidPairs.mpr (by decide)
      exact (Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦ ‖(Φ ∘ c) p.1 - (Φ ∘ c) p.2‖) h01).trans_eq
        (by simp [Φ, c, he₀])
    · rw [mem_offDiagCentroidPairs] at hp
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp_all [Φ, c]
  have hrad : robustnessRadius Φ c = 1 / 2 := by
    rw [robustnessRadius_def, hgap, ContinuousLinearMap.norm_id]; norm_num
  refine ⟨Φ, c, v, η, 1 / 4, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hasPairwiseDistortion_iff]
    intro i j
    have hnn : 0 ≤ ‖c i - c j‖ ^ 2 := sq_nonneg _
    simp only [Φ, ContinuousLinearMap.id_apply]
    exact ⟨by linarith, by linarith⟩
  · simp only [Φ, ContinuousLinearMap.id_apply, c, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    rw [show (2 / 5 : ℝ) • e₀ - e₀ = (-(3 / 5 : ℝ)) • e₀ by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ e₀, ← add_smul]; norm_num,
      norm_smul, norm_smul, he₀]
    norm_num
  · rw [hrad]; simp only [η, norm_smul, he₀]; norm_num
  · simp only [Φ, ContinuousLinearMap.id_apply, c, v, η, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    rw [show (2 / 5 : ℝ) • e₀ + (1 / 5 : ℝ) • e₀ = (3 / 5 : ℝ) • e₀ by rw [← add_smul]; norm_num,
      show (3 / 5 : ℝ) • e₀ - e₀ = (-(2 / 5 : ℝ)) • e₀ by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ e₀, ← add_smul]; norm_num,
      norm_smul, norm_smul, he₀]
    norm_num

/-! ### Joint Non-Vacuity Verification on Genuine Pisot $\beta$-Transformation Carriers -/

/-- Joint non-vacuity of the full Pisot $\beta$-transformation pipeline (Lemma 1, Lemma 2,
Theorem 1 (a), and Proposition 1) on $\beta = 2$, $T_2 = \mathrm{Dynamics.betaMap}\,2$,
$\mu_2 = \mathrm{Dynamics.parryMeasure}\,2$, the exact paper coordinate observable
$\psi = \mathrm{coordObservable}\,\mu_2$, and distinct centroids $c_0 = 0, c_1 = e_0$. -/
theorem pisot_two_joint_nonvacuity :
    let T := Dynamics.betaMap (2 : ℝ)
    let μ := Dynamics.parryMeasure (2 : ℝ)
    let ψ := coordObservable μ
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 (1 : ℝ)]
    TauCeti.IsPisot (2 : ℝ) ∧
      Dynamics.IsBetaNumber (2 : ℝ) ∧
      HasSpectralGapDecay T μ ψ 1 (1 / 2) ∧
      HasFourPointDecay T μ ψ (16 / 5) (1 / 2) ∧
      HasSummableFourthCumulants T μ ψ (3072 / 35) ∧
      biasBound 1 (1 / 2) 4 ≤ (1 / 2) / 2 ∧
      ∃ x₀ : ℝ, HasPairwiseDistortion (pisotProjectionCLM T ψ 4 10000 2 x₀) c (1 / 2) ∧
        0 < minInterCentroidGap (pisotProjectionCLM T ψ 4 10000 2 x₀ ∘ c) := by
  dsimp only
  let T := Dynamics.betaMap (2 : ℝ)
  let μ := Dynamics.parryMeasure (2 : ℝ)
  let ψ := coordObservable μ
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 (1 : ℝ)]
  have hβ2 : (1 : ℝ) < 2 := by norm_num
  have : IsProbabilityMeasure μ := Dynamics.isProbabilityMeasure_parryMeasure hβ2
  have hb : biasBound 1 (1 / 2) 4 ≤ (1 / 2) / 2 := by rw [biasBound_def]; norm_num
  have hm_bound :
      2 * dimFreeVarianceConst 1 (1 / 2) (3072 / 35) 4 * (2 : ℝ) ^ 2 /
        ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) ≤ (10000 : ℝ) := by
    rw [dimFreeVarianceConst_def, biasBound_def]; norm_num
  obtain ⟨x₀, hx₀⟩ := exists_good_public_seed measurePreserving_betaMap_two
    (measurable_coordObservable μ) (ae_abs_coordObservable_parryMeasure_le hβ2)
    hasSpectralGapDecay_betaMap_two_coordObservable
    hasSummableFourthCumulants_betaMap_two_coordObservable c
    (g := 4) (m := 10000) (ε := 1 / 2) (δ := 1 / 2)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) hb hm_bound
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [c, EuclideanSpace.single] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [c, EuclideanSpace.single] at h0
    · rfl
  have hproj_gap_pos : 0 < minInterCentroidGap (pisotProjectionCLM T ψ 4 10000 2 x₀ ∘ c) := by
    have hlb := prop_rob_gap_bound (pisotProjectionCLM T ψ 4 10000 2 x₀) c hx₀ (by norm_num)
    have hpos := mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 2))
      (minInterCentroidGap_pos (by decide) hc_inj)
    linarith
  exact ⟨isPisot_two, isBetaNumber_two, hasSpectralGapDecay_betaMap_two_coordObservable,
    hasFourPointDecay_betaMap_two_coordObservable,
    hasSummableFourthCumulants_betaMap_two_coordObservable, hb, ⟨x₀, hx₀, hproj_gap_pos⟩⟩

/-! ### Joint Non-Vacuity Verification of Theorem 1 (b) via Exact Rademacher MGF -/

private noncomputable def rademacherObs (x : ℝ) : ℝ :=
  if x < 1 / 2 then (-1 : ℝ) else 1

private lemma measurable_rademacherObs : Measurable rademacherObs :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma abs_rademacherObs_le_one (x : ℝ) : |rademacherObs x| ≤ 1 := by
  unfold rademacherObs; split_ifs <;> norm_num

private lemma rademacherObs_sq (x : ℝ) : rademacherObs x ^ 2 = 1 := by
  unfold rademacherObs; split_ifs <;> norm_num

private lemma perronFrobeniusBeta_two_apply' (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    PaperLib.Dynamics.perronFrobeniusBeta 2 f x =
      (1 / 2 : ℝ) * (f (x / 2) + f ((x + 1) / 2)) := by
  rw [PaperLib.Dynamics.perronFrobeniusBeta_apply,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      if (x + (k : ℝ)) / 2 < 1 then (1 / 2 : ℝ) * f ((x + (k : ℝ)) / 2) else 0),
    show Nat.ceil (2 : ℝ) = 2 by exact_mod_cast Nat.ceil_natCast 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : x / 2 < 1 := by linarith [hx.2]
  have h1 : (x + (1 : ℝ)) / 2 < 1 := by linarith [hx.2]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, h0, h1, ↓reduceIte]
  ring

private lemma perronFrobeniusBeta_two_iterate_rademacherObs (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (PaperLib.Dynamics.perronFrobeniusBeta 2)^[k + 1] rademacherObs x = 0 := by
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_one, perronFrobeniusBeta_two_apply' _ hx]
    have h0 : x / 2 < 1 / 2 := by linarith [hx.2]
    have h1 : ¬ (x + 1) / 2 < 1 / 2 := by linarith [hx.1]
    simp only [rademacherObs, h0, h1, ↓reduceIte]; ring
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      PaperLib.Dynamics.perronFrobeniusBeta_congr_Ico
        (by norm_num : (1 : ℝ) < 2) (fun _ hy ↦ ih hy) hx,
      perronFrobeniusBeta_two_apply' _ hx]
    ring

private lemma hasSpectralGapDecay_betaMap_two_rademacherObs :
    HasSpectralGapDecay (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
      rademacherObs 1 0 := by
  have hβ2 : (1 : ℝ) < 2 := by norm_num
  have : IsProbabilityMeasure (Dynamics.parryMeasure (2 : ℝ)) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ2
  have hzero : autocorrelation (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
      rademacherObs 0 = 1 := by
    rw [autocorrelation_zero]
    simp [rademacherObs_sq]
  have hpos (k : ℕ) :
      autocorrelation (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
        rademacherObs (k + 1) = 0 := by
    rw [autocorrelation_def, parryMeasure_two_eq]
    have hint : IntegrableOn rademacherObs (Set.Ico (0 : ℝ) 1) volume := by
      change Integrable rademacherObs (volume.restrict (Set.Ico (0 : ℝ) 1))
      rw [← parryMeasure_two_eq]
      exact Integrable.of_bound measurable_rademacherObs.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_rademacherObs_le_one x)
    rw [PaperLib.Dynamics.setIntegral_mul_comp_betaMap_iterate
      hβ2 hint measurable_rademacherObs
      (fun x _ ↦ abs_rademacherObs_le_one x) (k + 1),
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        rw [perronFrobeniusBeta_two_iterate_rademacherObs k hx, zero_mul],
      integral_zero]
  refine ⟨by norm_num, le_rfl, by norm_num, hzero, fun k ↦ ?_⟩
  cases k with
  | zero => simp [hzero]
  | succ k => simp [hpos k]

private noncomputable def rademacherPairProd (i : ℕ) (x : ℝ) : ℝ :=
  rademacherObs (((Dynamics.betaMap (2 : ℝ))^[2 * i]) x) *
    rademacherObs (((Dynamics.betaMap (2 : ℝ))^[2 * i + 1]) x)

private lemma measurable_rademacherPairProd (i : ℕ) : Measurable (rademacherPairProd i) :=
  (measurable_rademacherObs.comp ((Dynamics.measurable_betaMap 2).iterate (2 * i))).mul
    (measurable_rademacherObs.comp ((Dynamics.measurable_betaMap 2).iterate (2 * i + 1)))

private lemma abs_rademacherPairProd_le_one (i : ℕ) (x : ℝ) : |rademacherPairProd i x| ≤ 1 := by
  unfold rademacherPairProd
  rw [abs_mul]
  exact (mul_le_mul (abs_rademacherObs_le_one _) (abs_rademacherObs_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma rademacherPairProd_succ (i : ℕ) (x : ℝ) :
    rademacherPairProd (i + 1) x = rademacherPairProd i (((Dynamics.betaMap (2 : ℝ))^[2]) x) := by
  unfold rademacherPairProd
  simp only [← Function.iterate_add_apply, show 2 * (i + 1) = 2 * i + 2 by ring,
    show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]

private lemma perronFrobeniusBeta_two_exp_rademacherPairProd (a : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    PaperLib.Dynamics.perronFrobeniusBeta 2
      (fun y ↦ Real.exp (a * rademacherPairProd 0 y)) x = Real.cosh a := by
  rw [perronFrobeniusBeta_two_apply' _ hx]
  have hT0 : Dynamics.betaMap (2 : ℝ) (x / 2) = x := by
    rw [Dynamics.betaMap_apply, show (2 : ℝ) * (x / 2) = x by ring]; exact Int.fract_eq_self.mpr hx
  have hT1 : Dynamics.betaMap (2 : ℝ) ((x + 1) / 2) = x := by
    rw [Dynamics.betaMap_apply, show (2 : ℝ) * ((x + 1) / 2) = x + 1 by ring, Int.fract_add_one]
    exact Int.fract_eq_self.mpr hx
  have h0 : x / 2 < 1 / 2 := by linarith [hx.2]
  have h1 : ¬ (x + 1) / 2 < 1 / 2 := by linarith [hx.1]
  have hZ0 : rademacherPairProd 0 (x / 2) = -rademacherObs x := by
    unfold rademacherPairProd
    simp only [mul_zero, zero_add, Function.iterate_zero, id_eq, Function.iterate_one, hT0]
    simp only [rademacherObs, h0, ↓reduceIte]; ring
  have hZ1 : rademacherPairProd 0 ((x + 1) / 2) = rademacherObs x := by
    unfold rademacherPairProd
    simp only [mul_zero, zero_add, Function.iterate_zero, id_eq, Function.iterate_one, hT1]
    simp only [rademacherObs, h1, ↓reduceIte]; ring
  rw [hZ0, hZ1, Real.cosh_eq]
  unfold rademacherObs
  split_ifs <;> ring_nf

private lemma setIntegral_exp_sum_rademacherPairProd (a : ℝ) (n : ℕ) :
    (∫ x in Set.Ico (0 : ℝ) 1,
        Real.exp (a * ∑ i ∈ Finset.range n, rademacherPairProd i x)) =
      (Real.cosh a) ^ n := by
  have hβ2 : (1 : ℝ) < 2 := by norm_num
  have : IsProbabilityMeasure (Dynamics.parryMeasure (2 : ℝ)) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ2
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, pow_zero]
    rw [← parryMeasure_two_eq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  | succ n ih =>
    let f : ℝ → ℝ := fun y ↦ Real.exp (a * rademacherPairProd 0 y)
    let g : ℝ → ℝ := fun y ↦ Real.exp (a * ∑ i ∈ Finset.range n, rademacherPairProd i y)
    have hsplit :
        (fun x ↦ Real.exp (a * ∑ i ∈ Finset.range (n + 1), rademacherPairProd i x)) =
          fun x ↦ f x * g (((Dynamics.betaMap (2 : ℝ))^[2]) x) := by
      ext x
      rw [Finset.sum_range_succ', add_comm, mul_add, Real.exp_add]
      simp only [f, g, rademacherPairProd_succ]
    have hf_meas : Measurable f :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_rademacherPairProd 0))
    have hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume := by
      change Integrable f (volume.restrict (Set.Ico (0 : ℝ) 1))
      rw [← parryMeasure_two_eq]
      refine Integrable.of_bound hf_meas.aestronglyMeasurable (Real.exp |a|)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_rademacherPairProd_le_one 0 x) (abs_nonneg a)).trans_eq
        (mul_one _)
    have hg_meas : Measurable g := Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_rademacherPairProd i))
    have hg_bd : ∀ x ∈ Set.Ico (0 : ℝ) 1, |g x| ≤ Real.exp ((n : ℝ) * |a|) := fun x _ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      have hsum_abs : |∑ i ∈ Finset.range n, rademacherPairProd i x| ≤ (n : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ abs_rademacherPairProd_le_one i x).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg a)).trans_eq (mul_comm _ _)
    rw [hsplit, PaperLib.Dynamics.setIntegral_mul_comp_betaMap_iterate
      hβ2 hf_int hg_meas hg_bd 2]
    have hpf2 : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        (PaperLib.Dynamics.perronFrobeniusBeta 2)^[2] f x = Real.cosh a := fun x hx ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        PaperLib.Dynamics.perronFrobeniusBeta_congr_Ico hβ2
          (fun _ hy ↦ perronFrobeniusBeta_two_exp_rademacherPairProd a hy) hx,
        perronFrobeniusBeta_two_apply' _ hx]
      ring
    rw [setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by rw [hpf2 x hx],
      integral_const_mul, ih, pow_succ']

private lemma rademacher_sqNormEstimator_sub_one {m : ℕ} (hm : 0 < m)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (x : ℝ) :
    sqNormEstimator (Dynamics.betaMap (2 : ℝ)) rademacherObs 1 m 2 u x - 1 =
      (2 * u 0 * u 1 / (m : ℝ)) * ∑ i ∈ Finset.range m, rademacherPairProd i x := by
  have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hrow (i : Fin m) :
      rowEnergy (Dynamics.betaMap (2 : ℝ)) rademacherObs 1 m 2 u i x =
        1 + (2 * u 0 * u 1) * rademacherPairProd i.1 x := by
    rw [rowEnergy_apply, Fin.sum_univ_two]
    simp only [pisotMatrix_apply, Fin.val_zero, Fin.val_one, add_zero, mul_one]
    have h1 := rademacherObs_sq (((Dynamics.betaMap (2 : ℝ))^[i.1 * 2]) x)
    have h2 := rademacherObs_sq (((Dynamics.betaMap (2 : ℝ))^[i.1 * 2 + 1]) x)
    unfold rademacherPairProd
    rw [← Nat.mul_comm i.1 2]
    nlinarith [hnorm, h1, h2]
  rw [sqNormEstimator_def]
  have hsum :
      (∑ i : Fin m, rowEnergy (Dynamics.betaMap (2 : ℝ)) rademacherObs 1 m 2 u i x) =
        (m : ℝ) + (2 * u 0 * u 1) * ∑ i ∈ Finset.range m, rademacherPairProd i x := by
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one,
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ rademacherPairProd i x)]
  rw [hsum]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp; ring

private lemma rademacher_one_sided_tail {m : ℕ} (hm : 0 < m) {γ t : ℝ}
    (hγ : |γ| ≤ 1) (ht : 0 < t) :
    (Dynamics.parryMeasure (2 : ℝ)).real
        {x | t < (γ / (m : ℝ)) * ∑ i ∈ Finset.range m, rademacherPairProd i x} ≤
      Real.exp (-(1 / 2 : ℝ) * (m : ℝ) * t ^ 2) := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hemp :
        {x : ℝ | t < (0 / (m : ℝ)) * ∑ i ∈ Finset.range m, rademacherPairProd i x} = ∅ := by
      ext x
      simp only [zero_div, zero_mul, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ht.le
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · let μ := Dynamics.parryMeasure (2 : ℝ)
    have : IsProbabilityMeasure μ :=
      Dynamics.isProbabilityMeasure_parryMeasure (by norm_num : (1 : ℝ) < 2)
    let S : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range m, rademacherPairProd i x
    let E : Set ℝ := {x | t < (γ / (m : ℝ)) * S x}
    let a : ℝ := t / γ
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ0
    have hγ2_le : γ ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg γ) hγ 2
    have hS_meas : Measurable S :=
      Finset.measurable_sum _ fun i _ ↦ measurable_rademacherPairProd i
    have hE_meas : MeasurableSet E :=
      measurableSet_lt measurable_const (measurable_const.mul hS_meas)
    have hmgf : (∫ x, Real.exp (a * S x) ∂μ) ≤ Real.exp ((m : ℝ) * a ^ 2 / 2) := by
      rw [show (∫ x, Real.exp (a * S x) ∂μ) = (Real.cosh a) ^ m by
        simpa [μ, S, parryMeasure_two_eq] using setIntegral_exp_sum_rademacherPairProd a m]
      exact (pow_le_pow_left₀ (Real.cosh_pos a).le (Real.cosh_le_exp_half_sq a) m).trans_eq
        (by rw [← Real.exp_nat_mul]; ring_nf)
    have hexp_int : Integrable (fun x ↦ Real.exp (a * S x)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
        (Real.exp ((m : ℝ) * |a|)) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      have hS_abs : |S x| ≤ (m : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ abs_rademacherPairProd_le_one i x).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hS_abs (abs_nonneg a)).trans_eq (mul_comm _ _)
    have hmarkov : Real.exp ((m : ℝ) * t ^ 2 / γ ^ 2) * μ.real E ≤ ∫ x, Real.exp (a * S x) ∂μ := by
      calc Real.exp ((m : ℝ) * t ^ 2 / γ ^ 2) * μ.real E
          = ∫ _ in E, Real.exp ((m : ℝ) * t ^ 2 / γ ^ 2) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in E, Real.exp (a * S x) ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ E))
              hexp_int.integrableOn hE_meas fun x hx ↦ Real.exp_le_exp.mpr (by
                have hscale : a * S x = ((m : ℝ) * t / γ ^ 2) * ((γ / (m : ℝ)) * S x) := by
                  dsimp [a]; field_simp [hγ0, hm_pos.ne']
                have hmul := mul_le_mul_of_nonneg_left (le_of_lt hx) (by positivity :
                  0 ≤ (m : ℝ) * t / γ ^ 2)
                rw [← hscale] at hmul
                linarith [show (m : ℝ) * t / γ ^ 2 * t = (m : ℝ) * t ^ 2 / γ ^ 2 by ring])
        _ ≤ ∫ x, Real.exp (a * S x) ∂μ :=
            setIntegral_le_integral hexp_int
              (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hdiv : μ.real E ≤ Real.exp ((m : ℝ) * a ^ 2 / 2 - (m : ℝ) * t ^ 2 / γ ^ 2) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov.trans hmgf
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    rw [show (m : ℝ) * a ^ 2 / 2 - (m : ℝ) * t ^ 2 / γ ^ 2 =
        -(1 / 2 : ℝ) * (m : ℝ) * t ^ 2 / γ ^ 2 by dsimp [a]; field_simp [hγ0]; ring]
    have hinv_ge : (1 / 2 : ℝ) * (m : ℝ) * t ^ 2 ≤ (1 / 2 : ℝ) * (m : ℝ) * t ^ 2 / γ ^ 2 := by
      rw [le_div_iff₀ hγ2_pos]
      exact (mul_le_mul_of_nonneg_left hγ2_le (by positivity)).trans_eq (mul_one _)
    rw [neg_mul, neg_mul, neg_div]
    linarith

private lemma log_two_le_bound : Real.log (2 : ℝ) ≤ 319 / 420 := by
  have hprod : (2 : ℝ) = (5 / 4 : ℝ) * (6 / 5) * (7 / 6) * (8 / 7) := by norm_num
  rw [hprod, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 6),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]

/-- Joint non-vacuity of Theorem 1 (b) (`thm_seed_part_b_of_log_div` and
`exists_good_public_seed_of_bernstein`) on $\beta = 2$, $T_2 = \mathrm{Dynamics.betaMap}\,2$,
$\mu_2 = \mathrm{Dynamics.parryMeasure}\,2$, the Rademacher observable
$\psi(x) = \mathbf{1}_{x \ge 1/2} - \mathbf{1}_{x < 1/2}$, gap $g = 1$, dimension $d = 2$,
$m = 100$, and distinct centroids $c_0 = 0, c_1 = e_0$. -/
theorem thm_seed_part_b_joint_nonvacuity :
    let T := Dynamics.betaMap (2 : ℝ)
    let μ := Dynamics.parryMeasure (2 : ℝ)
    let ψ : ℝ → ℝ := fun x ↦ if x < 1 / 2 then (-1 : ℝ) else 1
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 (1 : ℝ)]
    HasSpectralGapDecay T μ ψ 1 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ t : ℝ, 0 < t →
        μ.real {x₀ | t < |sqNormEstimator T ψ 1 100 2 u x₀ -
          ∫ x, sqNormEstimator T ψ 1 100 2 u x ∂μ|} ≤
          2 * Real.exp (-(1 / 2 : ℝ) * (100 : ℝ) * t ^ 2 / 1)) ∧
      1 - (1 / 2 : ℝ) ≤
        μ.real {x₀ | HasPairwiseDistortion (pisotProjectionCLM T ψ 1 100 2 x₀) c (1 / 2)} ∧
      ∃ x₀ : ℝ, HasPairwiseDistortion (pisotProjectionCLM T ψ 1 100 2 x₀) c (1 / 2) := by
  dsimp only
  let T := Dynamics.betaMap (2 : ℝ)
  let μ := Dynamics.parryMeasure (2 : ℝ)
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 (1 : ℝ)]
  have hβ2 : (1 : ℝ) < 2 := by norm_num
  have : IsProbabilityMeasure μ := Dynamics.isProbabilityMeasure_parryMeasure hβ2
  have hT : MeasurePreserving T μ μ := measurePreserving_betaMap_two
  have hψ : Measurable rademacherObs := measurable_rademacherObs
  have hB : ∀ᵐ x ∂μ, |rademacherObs x| ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall abs_rademacherObs_le_one
  have hsg := hasSpectralGapDecay_betaMap_two_rademacherObs
  have hb : biasBound 1 0 1 ≤ (1 / 2 : ℝ) / 2 := by rw [biasBound_def]; norm_num
  have hbern : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ∀ t : ℝ, 0 < t →
      μ.real {x₀ | t < |sqNormEstimator T rademacherObs 1 100 2 u x₀ -
        ∫ x, sqNormEstimator T rademacherObs 1 100 2 u x ∂μ|} ≤
        2 * Real.exp (-(1 / 2 : ℝ) * (100 : ℝ) * t ^ 2 / 1) := by
    intro u hu t ht
    have hmean : (∫ x, sqNormEstimator T rademacherObs 1 100 2 u x ∂μ) = 1 := by
      have h1 := abs_expectation_sqNormEstimator_sub_one_le_biasBound hT hψ hB hsg
        (g := 1) (m := 100) (by decide) (by decide) hu
      have hb0 : biasBound 1 0 1 = 0 := by rw [biasBound_def]; norm_num
      rw [hb0] at h1
      linarith [abs_nonpos_iff.mp h1]
    rw [hmean]
    have hα_le : |2 * u 0 * u 1| ≤ 1 := by
      have hnorm : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u
        rw [hu, one_pow, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (|u 0| - |u 1|), sq_abs (u 0), sq_abs (u 1), hnorm]
    let S : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range 100, rademacherPairProd i x
    have hsub :
        {x₀ | t < |sqNormEstimator T rademacherObs 1 100 2 u x₀ - 1|} ⊆
          {x₀ | t < (2 * u 0 * u 1 / (100 : ℝ)) * S x₀} ∪
            {x₀ | t < (-(2 * u 0 * u 1) / (100 : ℝ)) * S x₀} := fun x₀ hx₀ ↦ by
      change t < |sqNormEstimator T rademacherObs 1 100 2 u x₀ - 1| at hx₀
      rw [rademacher_sqNormEstimator_sub_one (by decide) hu x₀, lt_abs] at hx₀
      rcases hx₀ with hpos | hneg
      · exact Or.inl hpos
      · exact Or.inr (by simpa [neg_div, neg_mul] using hneg)
    have hunion := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have htail1 := rademacher_one_sided_tail (m := 100) (by decide) hα_le ht
    have htail2 := rademacher_one_sided_tail (m := 100) (by decide)
      (by rw [abs_neg]; exact hα_le) ht
    rw [div_one]
    linarith
  have hm_bound :
      8 * (1 : ℝ) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) /
        ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) ≤ (100 : ℝ) := by
    have hlog4 : Real.log ((2 : ℝ) / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
      rw [show (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
        Nat.cast_ofNat]
    have hval : 8 * (1 : ℝ) * (2 * Real.log 2) / ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) =
        128 * Real.log 2 := by ring
    rw [hlog4, hval]
    linarith [log_two_le_bound]
  have hmeas := thm_seed_part_b_of_log_div hT hψ hB hsg c (g := 1) (m := 100)
    (ε := 1 / 2) (δ := 1 / 2) (cB := 1 / 2) (V₁ := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb hbern hm_bound
  have hex := exists_good_public_seed_of_bernstein hT hψ hB hsg c (g := 1) (m := 100)
    (ε := 1 / 2) (δ := 1 / 2) (cB := 1 / 2) (V₁ := 1)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb hbern hm_bound
  exact ⟨hsg, hbern, hmeas, hex⟩

end Papers.arxiv_2608_13078
