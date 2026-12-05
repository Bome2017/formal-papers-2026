module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.Complexity

/-!
# Random Walk Benchmark, Degree-Variance Bound, and Complexity Power-Law Scaling

Formalization of the Figure 6.1 5-vertex random-walk benchmark (Section 6.2.4), Section 6.3, and
the Appendix of `arXiv:2605.12536v1`:

1. **Block-permutative $O(\sqrt{N})$ sweet-spot regime** (`\label{6.2.3}`,
   `6_complexity.tex:241-242`): `sweetSpotMatrix` and `sweetSpotStationary` on
   `Fin k × Fin k` ($N = k^2$), proving stochasticity, stationarity, exact Shannon entropy,
   stationary mutual information, and $\sqrt{N} \le \mathrm{Perp}(\pi) \le 2 e \sqrt{N}$.
2. **The 5-vertex Figure 6.1 benchmark**: exact Generic Random Walk (GRW)
   and Maximum-Entropy Random Walk (MERW) transition matrices, Perron–Frobenius eigenvalue
   $\lambda = 2 + \sqrt{2}$ and normalized eigenvector, stationary distributions, hub-to-leaf
   localization inequality $5 < 6 < 6 + 4\sqrt{2}$, and strict positivity of the MERW MaxCal
   deviation $\psi(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) > 0$.
3. **Degree-variance bound and power-law scaling**: Bhatia–Davis
   maximal degree-variance inequality $\sigma^2 \le \sigma_m^2 = (m - 1)(N - m)$ with binary
   $\{1, N\}$-support equality characterization, the $m = N / 5$ extremal regime
   $\sigma_m^2 = \frac{4N(N - 5)}{25}$, power-law normalization $(\hat{N}_0 / N)^A = B$,
   multi-node linear growth $\hat{\psi}_{\max}(M^n) = a n + b$, and
   explicit adjacency-matrix star-graph models `loopedStarAdj` ($d \in \{1, N\}$, mean degree
   $m_0 = 2 - 1 / N$, closed-form Perron–Frobenius MERW with $0 < \psi_{\mathrm{MERW}} \le
   2 \log N$) and `looplessStarAdj` ($K_{1, N-1}$, mean degree $2 - 2 / N$).

## Main declarations

- `Papers.arxiv_2605_12536.sweetSpotMatrix`, `Papers.arxiv_2605_12536.sweetSpotStationary`,
  `Papers.arxiv_2605_12536.sweetSpot_entropy_and_perplexity`.
- `Papers.arxiv_2605_12536.fig6AdjMatrix`, `Papers.arxiv_2605_12536.fig6Eigenvalue`,
  `Papers.arxiv_2605_12536.fig6RawEigenvector`, `Papers.arxiv_2605_12536.fig6Eigenvector`,
  `Papers.arxiv_2605_12536.merwMatrix_fig6`, `Papers.arxiv_2605_12536.merwStationary_fig6`,
  `Papers.arxiv_2605_12536.fig6_localization_ratio_gt`,
  `Papers.arxiv_2605_12536.stochasticInfo_merw_fig6_pos`.
- `Papers.arxiv_2605_12536.degreeMean`, `Papers.arxiv_2605_12536.degreeVariance`,
  `Papers.arxiv_2605_12536.maxDegreeVariance`,
  `Papers.arxiv_2605_12536.degreeVariance_le_maxDegreeVariance`,
  `Papers.arxiv_2605_12536.degreeVariance_eq_maxDegreeVariance_iff`,
  `Papers.arxiv_2605_12536.extremalBinaryDegreeDist`,
  `Papers.arxiv_2605_12536.powerLaw_normalization_iff`,
  `Papers.arxiv_2605_12536.psiMaxModel`, `Papers.arxiv_2605_12536.psiMaxModel_pow`,
  `Papers.arxiv_2605_12536.looplessStarAdj`,
  `Papers.arxiv_2605_12536.looplessStarAdj_mean_degree`,
  `Papers.arxiv_2605_12536.loopedStarAdj`,
  `Papers.arxiv_2605_12536.loopedStarAdj_mean_degree`,
  `Papers.arxiv_2605_12536.loopedStarEigenvalue`,
  `Papers.arxiv_2605_12536.loopedStarEigenvector`,
  `Papers.arxiv_2605_12536.loopedStarMerw_stochasticInfo_bounds`,
  `Papers.arxiv_2605_12536.neg_log_mul_lt_zero_of_one_lt`.

## Source correspondence

Corresponds to `arXiv:2605.12536v1`:
- Chapter 6 (`6-complexity/6_complexity.tex`): `\label{6.2.3}` (sweet-spot block family),
  `\label{6.4}`.
- Appendix (`appendix/app.tex`): `\label{app}`,
  `\label{measure_stats}`.

## Formalization notes

See `Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean` for the Section 6.2.4 Figure 6.1 discrepancies
(`6_complexity.tex:295` `$d(5) = 4$` vs `5` and `:386`
`$\pi_{\mathrm{GRW}}(5) / \pi_{\mathrm{GRW}}(1) = 6$` vs `5`) and the Section 6.4 star-graph
`$O(-\log N)$` sign discrepancy (`6_complexity.tex:703`, vs positive
`$0 < \psi_{\mathrm{MERW}} \le 2\log N$` on `loopedStarAdj`).
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section SweetSpotPermutative

/-- Block-permutative sweet-spot transition matrix on `Fin k × Fin k` ($N = k^2$,
`6_complexity.tex:241-242`): rows $(a, b)$ place weight $1 - \epsilon$ on the cyclic successor
$(0, b + 1)$ inside the $k$-state core block $a' = 0$ and exit uniformly with total weight
$\epsilon$ across the $k(k - 1)$ exterior states $a' \ne 0$. -/
def sweetSpotMatrix (k : ℕ) [NeZero k] (ε : ℝ) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  fun (_, b) (a', b') ↦
    if a' = 0 then (if b' = b + 1 then 1 - ε else 0) else ε / ((k : ℝ) * ((k : ℝ) - 1))

/-- Unfolding lemma for `sweetSpotMatrix`. -/
lemma sweetSpotMatrix_def (k : ℕ) [NeZero k] (ε : ℝ) :
    sweetSpotMatrix k ε = fun (_, b) (a', b') ↦
      if a' = 0 then (if b' = b + 1 then 1 - ε else 0)
      else ε / ((k : ℝ) * ((k : ℝ) - 1)) := by rfl

/-- Stationary distribution $\pi(a, b)$ of `sweetSpotMatrix k ε`, placing mass $1 - \epsilon$
uniformly on the $k$ core states $a = 0$ and mass $\epsilon$ uniformly on the $k(k - 1)$
exterior states $a \ne 0$. -/
def sweetSpotStationary (k : ℕ) [NeZero k] (ε : ℝ) (x : Fin k × Fin k) : ℝ :=
  if x.1 = 0 then (1 - ε) / (k : ℝ) else ε / ((k : ℝ) * ((k : ℝ) - 1))

/-- Unfolding lemma for `sweetSpotStationary`. -/
lemma sweetSpotStationary_def (k : ℕ) [NeZero k] (ε : ℝ) (x : Fin k × Fin k) :
    sweetSpotStationary k ε x =
      if x.1 = 0 then (1 - ε) / (k : ℝ) else ε / ((k : ℝ) * ((k : ℝ) - 1)) := by rfl

/-- Every row of `sweetSpotMatrix k ε` is a permutation of row `(0, 0)`. -/
theorem isPermutativeMatrix_sweetSpotMatrix (k : ℕ) [NeZero k] (ε : ℝ) :
    IsPermutativeMatrix (sweetSpotMatrix k ε) (sweetSpotMatrix k ε (0, 0)) := fun ⟨_, b⟩ ↦ by
  refine ⟨Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.subRight b), funext fun ⟨a', b'⟩ ↦ ?_⟩
  simp only [sweetSpotMatrix_def, Function.comp_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.subRight_apply, Prod.map_apply]
  congr 1
  simp only [sub_eq_iff_eq_add, zero_add, add_comm]

/-- For $k \ge 2$ and $0 < \epsilon < 1$, `sweetSpotMatrix k ε` is row-stochastic. -/
theorem isStochasticMatrix_sweetSpotMatrix {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    have : NeZero k := ⟨by omega⟩
    IsStochasticMatrix (sweetSpotMatrix k ε) := by
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := (mul_pos hkpos hk1).ne'
  refine (isPermutativeMatrix_sweetSpotMatrix k ε).isStochasticMatrix ?_
  rw [isProbDist_iff]
  refine ⟨fun ⟨a', b'⟩ ↦ ?_, ?_⟩
  · dsimp [sweetSpotMatrix]
    split_ifs <;> positivity
  · rw [Fintype.sum_prod_type]
    have hsplit : ∀ a' : Fin k,
        (∑ b' : Fin k, sweetSpotMatrix k ε (0, 0) (a', b')) =
          if a' = 0 then 1 - ε else ε / ((k : ℝ) - 1) := fun a' ↦ by
      by_cases ha : a' = 0
      · simp [sweetSpotMatrix, ha]
      · simp [sweetSpotMatrix, ha, Finset.sum_const, nsmul_eq_mul]
        field_simp [hkpos.ne', hk1.ne']
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
    simp only [ite_true]
    have hrest :
        ∑ a' ∈ Finset.univ.erase (0 : Fin k), (if a' = 0 then 1 - ε else ε / ((k : ℝ) - 1)) =
          ε := by
      have hconst : ∀ a' ∈ Finset.univ.erase (0 : Fin k),
          (if a' = 0 then 1 - ε else ε / ((k : ℝ) - 1)) = ε / ((k : ℝ) - 1) := fun a' ha' ↦ by
        simp [Finset.ne_of_mem_erase ha']
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      exact mul_div_cancel₀ ε hk1.ne'
    rw [hrest]
    ring

/-- For $k \ge 2$ and $0 < \epsilon < 1$, `sweetSpotStationary k ε` is a probability
distribution on `Fin k × Fin k`. -/
theorem isProbDist_sweetSpotStationary {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    have : NeZero k := ⟨by omega⟩
    IsProbDist (sweetSpotStationary k ε) := by
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [isProbDist_iff]
  refine ⟨fun ⟨a, b⟩ ↦ ?_, ?_⟩
  · dsimp [sweetSpotStationary]
    split_ifs <;> positivity
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Fin k,
        (∑ b : Fin k, sweetSpotStationary k ε (a, b)) =
          if a = 0 then 1 - ε else ε / ((k : ℝ) - 1) := fun a ↦ by
      by_cases ha : a = 0
      · simp [sweetSpotStationary, ha, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ hkpos.ne']
      · simp [sweetSpotStationary, ha, Finset.sum_const, nsmul_eq_mul]
        field_simp [hkpos.ne', hk1.ne']
    simp_rw [hrow]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
    simp only [ite_true]
    have hrest :
        ∑ a ∈ Finset.univ.erase (0 : Fin k), (if a = 0 then 1 - ε else ε / ((k : ℝ) - 1)) =
          ε := by
      have hconst : ∀ a ∈ Finset.univ.erase (0 : Fin k),
          (if a = 0 then 1 - ε else ε / ((k : ℝ) - 1)) = ε / ((k : ℝ) - 1) := fun a ha ↦ by
        simp [Finset.ne_of_mem_erase ha]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      exact mul_div_cancel₀ ε hk1.ne'
    rw [hrest]
    ring

/-- `sweetSpotStationary k ε` is stationary for `sweetSpotMatrix k ε`. -/
theorem isStationaryMeasure_sweetSpotMatrix {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    have : NeZero k := ⟨by omega⟩
    IsStationaryMeasure (sweetSpotMatrix k ε) (sweetSpotStationary k ε) := by
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpi := isProbDist_sweetSpotStationary hk hε0 hε1
  rw [isStationaryMeasure_iff, ← outputMarginal_eq_vecMul]
  ext ⟨a', b'⟩
  rw [outputMarginal_apply, Fintype.sum_prod_type]
  by_cases ha' : a' = 0
  · subst ha'
    have hcol : ∀ b : Fin k,
        (∑ a : Fin k, sweetSpotStationary k ε (a, b) * sweetSpotMatrix k ε (a, b) (0, b')) =
          if b' = b + 1 then (1 - ε) / (k : ℝ) else 0 := fun b ↦ by
      by_cases hb : b' = b + 1
      · have htot : (∑ a : Fin k, sweetSpotStationary k ε (a, b)) = (1 : ℝ) / (k : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k))]
          have h0 : sweetSpotStationary k ε (0, b) = (1 - ε) / (k : ℝ) := by
            simp [sweetSpotStationary]
          have hrest :
              ∑ a ∈ Finset.univ.erase (0 : Fin k), sweetSpotStationary k ε (a, b) =
                ε / (k : ℝ) := by
            have hconst : ∀ a ∈ Finset.univ.erase (0 : Fin k),
                sweetSpotStationary k ε (a, b) = ε / ((k : ℝ) * ((k : ℝ) - 1)) := fun a ha ↦ by
              simp [sweetSpotStationary, Finset.ne_of_mem_erase ha]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            field_simp [hkpos.ne', hk1.ne']
          rw [h0, hrest]
          ring
        have hmat : ∀ a : Fin k, sweetSpotMatrix k ε (a, b) (0, b') = 1 - ε := fun _ ↦ by
          simp [sweetSpotMatrix, hb]
        simp_rw [eq_true hb, ite_true, hmat, ← Finset.sum_mul, htot]
        ring
      · simp [sweetSpotMatrix, hb]
    rw [Finset.sum_comm]
    simp_rw [hcol]
    have huniv :
        (∑ b : Fin k, if b' = b + 1 then (1 - ε) / (k : ℝ) else 0) = (1 - ε) / (k : ℝ) := by
      rw [Fintype.sum_eq_single (b' - 1) (fun b hb ↦ ?_)]
      · simp
      · have hne : b' ≠ b + 1 := fun h ↦ hb (by simp [h])
        simp [hne]
    rw [huniv]
    simp [sweetSpotStationary]
  · have hmat : ∀ (a b : Fin k),
        sweetSpotMatrix k ε (a, b) (a', b') = ε / ((k : ℝ) * ((k : ℝ) - 1)) := fun _ _ ↦ by
      simp [sweetSpotMatrix, ha']
    simp_rw [hmat, ← Finset.sum_mul, ← Fintype.sum_prod_type, hpi.sum_eq_one, one_mul]
    simp [sweetSpotStationary, ha']

/-- Exact Shannon entropy, stationary mutual information, and $\Theta(\sqrt{N})$ perplexity
bounds for the $k$-block sweet-spot regime on $N = k^2$ states (`6_complexity.tex:241-242`):
$\mathcal{H}(\pi) = \frac{1}{2}\log N + \epsilon \log(k - 1) + H_2(\epsilon)$,
$i(\pi) = \frac{1 - \epsilon}{2} \log N$, and at $\epsilon = (\log k + 2)^{-1}$,
$\sqrt{N} \le \mathrm{Perp}(\pi) \le 2 e \sqrt{N}$. -/
theorem sweetSpot_entropy_and_perplexity {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    have : NeZero k := ⟨by omega⟩
    let N : ℝ := (Fintype.card (Fin k × Fin k) : ℝ)
    let h2 : ℝ := -(1 - ε) * Real.log (1 - ε) - ε * Real.log ε
    finiteShannonEntropy (sweetSpotStationary k ε) =
        (1 / 2) * Real.log N + ε * Real.log ((k : ℝ) - 1) + h2 ∧
      stationaryMutualInfo (sweetSpotStationary k ε) (sweetSpotMatrix k ε) =
        ((1 - ε) / 2) * Real.log N ∧
      Real.sqrt N ≤ perplexity (sweetSpotStationary k ε) ∧
      (ε * Real.log ((k : ℝ) - 1) ≤ 1 →
        perplexity (sweetSpotStationary k ε) ≤ 2 * Real.exp 1 * Real.sqrt N) := by
  have : NeZero k := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hN_eq : (Fintype.card (Fin k × Fin k) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]
  have hlogN : (1 / 2) * Real.log (Fintype.card (Fin k × Fin k)) = Real.log k := by
    rw [hN_eq, Real.log_pow, Nat.cast_ofNat]
    ring
  have hH :
      finiteShannonEntropy (sweetSpotStationary k ε) =
        Real.log k + ε * Real.log ((k : ℝ) - 1) +
          (-(1 - ε) * Real.log (1 - ε) - ε * Real.log ε) := by
    rw [finiteShannonEntropy_def, Fintype.sum_prod_type]
    have hrow0 :
        -(∑ b : Fin k, sweetSpotStationary k ε (0, b) *
          Real.log (sweetSpotStationary k ε (0, b))) =
          (1 - ε) * Real.log k - (1 - ε) * Real.log (1 - ε) := by
      simp_rw [sweetSpotStationary_def, ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_div_cancel₀ _ hkpos.ne', Real.log_div (by linarith) hkpos.ne']
      ring
    have hrow_ne : ∀ a : Fin k, a ≠ 0 →
        -(∑ b : Fin k, sweetSpotStationary k ε (a, b) *
          Real.log (sweetSpotStationary k ε (a, b))) =
          (ε / ((k : ℝ) - 1)) * (Real.log k + Real.log ((k : ℝ) - 1) - Real.log ε) :=
      fun a ha ↦ by
        simp_rw [sweetSpotStationary_def, eq_false ha, ite_false, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        have hmul : (k : ℝ) * (ε / ((k : ℝ) * ((k : ℝ) - 1))) = ε / ((k : ℝ) - 1) := by
          field_simp [hkpos.ne', hk1.ne']
        rw [← mul_assoc, hmul, Real.log_div hε0.ne' (mul_pos hkpos hk1).ne',
          Real.log_mul hkpos.ne' hk1.ne']
        ring
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k)), neg_add]
    have hneg_zero :
        -(∑ b : Fin k, sweetSpotStationary k ε (0, b) *
          Real.log (sweetSpotStationary k ε (0, b))) =
          (1 - ε) * Real.log k - (1 - ε) * Real.log (1 - ε) := hrow0
    have hneg_rest :
        -(∑ a ∈ Finset.univ.erase (0 : Fin k),
            ∑ b : Fin k, sweetSpotStationary k ε (a, b) *
              Real.log (sweetSpotStationary k ε (a, b))) =
          ε * (Real.log k + Real.log ((k : ℝ) - 1) - Real.log ε) := by
      rw [← Finset.sum_neg_distrib]
      have hconst : ∀ a ∈ Finset.univ.erase (0 : Fin k),
          -(∑ b : Fin k, sweetSpotStationary k ε (a, b) *
            Real.log (sweetSpotStationary k ε (a, b))) =
            (ε / ((k : ℝ) - 1)) * (Real.log k + Real.log ((k : ℝ) - 1) - Real.log ε) :=
        fun a ha ↦ hrow_ne a (Finset.ne_of_mem_erase ha)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ← mul_assoc, mul_div_cancel₀ _ hk1.ne']
    rw [hneg_zero, hneg_rest]
    ring
  have hh0 :
      finiteShannonEntropy (sweetSpotMatrix k ε (0, 0)) =
        ε * (Real.log k + Real.log ((k : ℝ) - 1)) -
          (1 - ε) * Real.log (1 - ε) - ε * Real.log ε := by
    rw [finiteShannonEntropy_def, Fintype.sum_prod_type,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k)), neg_add]
    have hz0 :
        -(∑ b' : Fin k, sweetSpotMatrix k ε (0, 0) (0, b') *
          Real.log (sweetSpotMatrix k ε (0, 0) (0, b'))) =
          -(1 - ε) * Real.log (1 - ε) := by
      rw [Fintype.sum_eq_single (1 : Fin k) (fun b' hb' ↦ by simp [sweetSpotMatrix, hb'])]
      simp [sweetSpotMatrix]
      ring
    have hz_rest :
        -(∑ a' ∈ Finset.univ.erase (0 : Fin k),
            ∑ b' : Fin k, sweetSpotMatrix k ε (0, 0) (a', b') *
              Real.log (sweetSpotMatrix k ε (0, 0) (a', b'))) =
          ε * (Real.log k + Real.log ((k : ℝ) - 1)) - ε * Real.log ε := by
      rw [← Finset.sum_neg_distrib]
      have hconst : ∀ a' ∈ Finset.univ.erase (0 : Fin k),
          -(∑ b' : Fin k, sweetSpotMatrix k ε (0, 0) (a', b') *
            Real.log (sweetSpotMatrix k ε (0, 0) (a', b'))) =
            (ε / ((k : ℝ) - 1)) * (Real.log k + Real.log ((k : ℝ) - 1) - Real.log ε) :=
        fun a' ha' ↦ by
          have ha0 : a' ≠ 0 := Finset.ne_of_mem_erase ha'
          simp_rw [sweetSpotMatrix_def, eq_false ha0, ite_false, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
          have hmul : (k : ℝ) * (ε / ((k : ℝ) * ((k : ℝ) - 1))) = ε / ((k : ℝ) - 1) := by
            field_simp [hkpos.ne', hk1.ne']
          rw [← mul_assoc, hmul, Real.log_div hε0.ne' (mul_pos hkpos hk1).ne',
            Real.log_mul hkpos.ne' hk1.ne']
          ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ← mul_assoc, mul_div_cancel₀ _ hk1.ne']
      ring
    rw [hz0, hz_rest]
    ring
  have hcond :
      condPathEntropy (sweetSpotStationary k ε) (sweetSpotMatrix k ε) =
        ε * (Real.log k + Real.log ((k : ℝ) - 1)) -
          (1 - ε) * Real.log (1 - ε) - ε * Real.log ε := by
    rw [(isPermutativeMatrix_sweetSpotMatrix k ε).condPathEntropy_eq
      (isProbDist_sweetSpotStationary hk hε0 hε1), hh0]
  have hh2_nonneg : 0 ≤ -(1 - ε) * Real.log (1 - ε) - ε * Real.log ε := by
    have h1 : Real.log (1 - ε) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have h2 : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1.le
    nlinarith
  have hh2_le : -(1 - ε) * Real.log (1 - ε) - ε * Real.log ε ≤ Real.log 2 := by
    let p : Bool → ℝ := fun b ↦ if b then 1 - ε else ε
    have hp : IsProbDist p := by
      rw [isProbDist_iff]
      refine ⟨fun b ↦ by cases b <;> dsimp [p] <;> linarith, ?_⟩
      simp [p]
    have hle := finiteShannonEntropy_le_log_card hp
    rw [finiteShannonEntropy_def, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at hle
    simp only [p, ite_true, ite_false, Bool.false_eq_true] at hle
    linarith
  have hsqrt : Real.sqrt (Fintype.card (Fin k × Fin k)) = k := by
    rw [hN_eq, Real.sqrt_sq hkpos.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hH, hlogN]
  · rw [stationaryMutualInfo_def, hH, hcond, hN_eq, Real.log_pow, Nat.cast_ofNat]
    ring
  · rw [hsqrt, perplexity_def, hH]
    have hexp_ge : Real.log k ≤ Real.log k + ε * Real.log ((k : ℝ) - 1) +
        (-(1 - ε) * Real.log (1 - ε) - ε * Real.log ε) := by
      have hlog1 : 0 ≤ Real.log ((k : ℝ) - 1) := Real.log_nonneg hk1_ge
      nlinarith
    calc (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log hkpos).symm
      _ ≤ Real.exp (Real.log k + ε * Real.log ((k : ℝ) - 1) +
          (-(1 - ε) * Real.log (1 - ε) - ε * Real.log ε)) := Real.exp_le_exp.mpr hexp_ge
  · intro hbound
    rw [hsqrt, perplexity_def, hH]
    have hexp_le : Real.log k + ε * Real.log ((k : ℝ) - 1) +
        (-(1 - ε) * Real.log (1 - ε) - ε * Real.log ε) ≤
        Real.log 2 + 1 + Real.log k := by
      linarith
    calc Real.exp (Real.log k + ε * Real.log ((k : ℝ) - 1) +
          (-(1 - ε) * Real.log (1 - ε) - ε * Real.log ε))
        ≤ Real.exp (Real.log 2 + 1 + Real.log k) := Real.exp_le_exp.mpr hexp_le
      _ = 2 * Real.exp 1 * k := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hkpos]

end SweetSpotPermutative

/-! ### 5. The 5-Vertex Figure 6.1 Benchmark Graph -/

section Figure6Benchmark

/-- The $5 \times 5$ adjacency matrix $\bm{A}$ of the benchmark graph in Figure 6.1
(`\label{randomWalk}`, `6_complexity.tex:288-294`, with `Fin 5` states `0, 1, 2, 3, 4`
corresponding to paper labels `1, 2, 3, 4, 5`). -/
def fig6AdjMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
    ![0, 1, 1, 0, 1], ![1, 1, 1, 1, 1]]

/-- Unfolding lemma for `fig6AdjMatrix`. -/
lemma fig6AdjMatrix_def :
    fig6AdjMatrix = Matrix.of ![![0, 0, 0, 0, 1], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
      ![0, 1, 1, 0, 1], ![1, 1, 1, 1, 1]] := by rfl

/-- The Figure 6.1 adjacency matrix $\bm{A}$ is symmetric. -/
theorem fig6AdjMatrix_isSymm : fig6AdjMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Every entry of `fig6AdjMatrix` is in $\{0, 1\}$. -/
theorem fig6AdjMatrix_zero_or_one (i j : Fin 5) :
    fig6AdjMatrix i j = 0 ∨ fig6AdjMatrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [fig6AdjMatrix]

/-- Every entry of `fig6AdjMatrix` is nonnegative. -/
theorem fig6AdjMatrix_nonneg (i j : Fin 5) : 0 ≤ fig6AdjMatrix i j :=
  adj_nonneg_of_zero_or_one fig6AdjMatrix_zero_or_one i j

/-- Vertex degrees of the Figure 6.1 graph are $(1, 3, 3, 3, 5)$ (`6_complexity.tex:393`). -/
theorem adjDegree_fig6AdjMatrix : adjDegree fig6AdjMatrix = ![1, 3, 3, 3, 5] := by
  ext i; fin_cases i <;> norm_num [adjDegree_def, Fin.sum_univ_five, fig6AdjMatrix]

/-- Every vertex of the Figure 6.1 graph has strictly positive degree. -/
theorem adjDegree_fig6AdjMatrix_pos (i : Fin 5) : 0 < adjDegree fig6AdjMatrix i := by
  rw [adjDegree_fig6AdjMatrix]; fin_cases i <;> norm_num

/-- Total degree of the Figure 6.1 graph equals $15$. -/
theorem sum_adjDegree_fig6AdjMatrix : ∑ i : Fin 5, adjDegree fig6AdjMatrix i = 15 := by
  rw [adjDegree_fig6AdjMatrix]; norm_num [Fin.sum_univ_five]

/-- Exact entries of the Generic Random Walk matrix $\bm{P}_{\mathrm{GRW}}$ on Figure 6.1
(`6_complexity.tex:302-310`). -/
theorem grwMatrix_fig6AdjMatrix :
    grwMatrix fig6AdjMatrix = Matrix.of ![
      ![0, 0, 0, 0, 1],
      ![0, 0, 1 / 3, 1 / 3, 1 / 3],
      ![0, 1 / 3, 0, 1 / 3, 1 / 3],
      ![0, 1 / 3, 1 / 3, 0, 1 / 3],
      ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]] := by
  ext i j
  rw [grwMatrix_apply, adjDegree_fig6AdjMatrix]
  fin_cases i <;> fin_cases j <;> norm_num [fig6AdjMatrix]

/-- Exact entries of the GRW stationary distribution $\pi_{\mathrm{GRW}} =
\frac{1}{15}(1, 3, 3, 3, 5)$ on Figure 6.1 (`6_complexity.tex:313-323`). -/
theorem grwStationary_fig6AdjMatrix :
    grwStationary fig6AdjMatrix = ![1 / 15, 3 / 15, 3 / 15, 3 / 15, 5 / 15] := by
  ext i
  rw [grwStationary_apply, sum_adjDegree_fig6AdjMatrix, adjDegree_fig6AdjMatrix]
  fin_cases i <;> norm_num

/-- Exact state conditional perplexities $\mathrm{PP}_{\mathrm{GRW}} = (1, 3, 3, 3, 5)$ on
Figure 6.1 (`6_complexity.tex:393-400`). -/
theorem stateCondPerplexity_grw_fig6AdjMatrix :
    stateCondPerplexity (grwMatrix fig6AdjMatrix) = ![1, 3, 3, 3, 5] := by
  ext i
  rw [stateCondPerplexity_grwMatrix fig6AdjMatrix_zero_or_one adjDegree_fig6AdjMatrix_pos i,
    adjDegree_fig6AdjMatrix]

/-- The GRW on Figure 6.1 produces zero MaxCal deviation:
$\psi(\pi_{\mathrm{GRW}}, \bm{P}_{\mathrm{GRW}}) = 0$ (`6_complexity.tex:329`). -/
theorem stochasticInfo_grw_fig6AdjMatrix :
    stochasticInfo (grwStationary fig6AdjMatrix) (grwMatrix fig6AdjMatrix) = 0 :=
  stochasticInfo_grwStationary fig6AdjMatrix_zero_or_one adjDegree_fig6AdjMatrix_pos

/-- Principal Perron–Frobenius eigenvalue $\lambda = 2 + \sqrt{2}$ of `fig6AdjMatrix`. -/
def fig6Eigenvalue : ℝ := 2 + Real.sqrt 2

/-- Unfolding lemma for `fig6Eigenvalue`. -/
lemma fig6Eigenvalue_def : fig6Eigenvalue = 2 + Real.sqrt 2 := by rfl

/-- The Perron–Frobenius eigenvalue $\lambda = 2 + \sqrt{2}$ is strictly positive. -/
theorem fig6Eigenvalue_pos : 0 < fig6Eigenvalue := by rw [fig6Eigenvalue_def]; positivity

/-- Unnormalized Perron–Frobenius eigenvector $(1, 1 + \sqrt{2}, 1 + \sqrt{2}, 1 + \sqrt{2},
2 + \sqrt{2})$ of `fig6AdjMatrix`. -/
def fig6RawEigenvector : Fin 5 → ℝ :=
  ![1, 1 + Real.sqrt 2, 1 + Real.sqrt 2, 1 + Real.sqrt 2, 2 + Real.sqrt 2]

/-- Unfolding lemma for `fig6RawEigenvector`. -/
lemma fig6RawEigenvector_def :
    fig6RawEigenvector =
      ![1, 1 + Real.sqrt 2, 1 + Real.sqrt 2, 1 + Real.sqrt 2, 2 + Real.sqrt 2] := by rfl

/-- Every coordinate of `fig6RawEigenvector` is strictly positive. -/
theorem fig6RawEigenvector_pos (i : Fin 5) : 0 < fig6RawEigenvector i := by
  fin_cases i <;> (dsimp [fig6RawEigenvector]; positivity)

/-- Squared $\ell^2$ norm of `fig6RawEigenvector` equals $16 + 10 \sqrt{2}$
(`6_complexity.tex:375`). -/
theorem sum_sq_fig6RawEigenvector :
    ∑ i : Fin 5, (fig6RawEigenvector i) ^ 2 = 16 + 10 * Real.sqrt 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_five]; dsimp [fig6RawEigenvector]
  linear_combination 4 * hsq2

/-- Exact eigenvector equation $\bm{A} v_{\mathrm{raw}} = (2 + \sqrt{2}) v_{\mathrm{raw}}$ for
`fig6AdjMatrix`. -/
theorem mul_fig6RawEigenvector (i : Fin 5) :
    ∑ j : Fin 5, fig6AdjMatrix i j * fig6RawEigenvector j =
      fig6Eigenvalue * fig6RawEigenvector i := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  all_goals norm_num [Fin.sum_univ_five, fig6AdjMatrix, fig6RawEigenvector, fig6Eigenvalue]
  all_goals nlinarith [hsq2]

/-- Normalized Perron–Frobenius eigenvector $v = v_{\mathrm{raw}} / \sqrt{16 + 10\sqrt{2}}$ of
`fig6AdjMatrix`. -/
def fig6Eigenvector (i : Fin 5) : ℝ :=
  fig6RawEigenvector i / Real.sqrt (16 + 10 * Real.sqrt 2)

/-- Unfolding lemma for `fig6Eigenvector`. -/
lemma fig6Eigenvector_def (i : Fin 5) :
    fig6Eigenvector i = fig6RawEigenvector i / Real.sqrt (16 + 10 * Real.sqrt 2) := by rfl

private lemma fig6NormConst_pos : 0 < 16 + 10 * Real.sqrt 2 := by positivity

/-- Every coordinate of `fig6Eigenvector` is strictly positive. -/
theorem fig6Eigenvector_pos (i : Fin 5) : 0 < fig6Eigenvector i :=
  div_pos (fig6RawEigenvector_pos i) (Real.sqrt_pos.mpr fig6NormConst_pos)

/-- The normalized eigenvector `fig6Eigenvector` has unit $\ell^2$ norm:
$\sum_{i=0}^4 v_i^2 = 1$. -/
theorem sum_sq_fig6Eigenvector : ∑ i : Fin 5, (fig6Eigenvector i) ^ 2 = 1 := by
  simp_rw [fig6Eigenvector_def, div_pow, ← Finset.sum_div, sum_sq_fig6RawEigenvector,
    Real.sq_sqrt fig6NormConst_pos.le, div_self fig6NormConst_pos.ne']

/-- Exact eigenvector equation $\bm{A} v = (2 + \sqrt{2}) v$ for the normalized Perron–Frobenius
eigenvector `fig6Eigenvector`. -/
theorem mul_fig6Eigenvector (i : Fin 5) :
    ∑ j : Fin 5, fig6AdjMatrix i j * fig6Eigenvector j =
      fig6Eigenvalue * fig6Eigenvector i := by
  simp_rw [fig6Eigenvector_def, ← mul_div_assoc, ← Finset.sum_div, mul_fig6RawEigenvector i]

/-- Exact closed-form entries of the MERW transition matrix $\bm{P}_{\mathrm{MERW}}$ on Figure 6.1
(`6_complexity.tex:358-367`). -/
theorem merwMatrix_fig6 :
    merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector =
      Matrix.of fun i j ↦ ((2 - Real.sqrt 2) / 4) *
        (![
          ![0, 0, 0, 0, 4 + 2 * Real.sqrt 2],
          ![0, 0, 2, 2, 2 * Real.sqrt 2],
          ![0, 2, 0, 2, 2 * Real.sqrt 2],
          ![0, 2, 2, 0, 2 * Real.sqrt 2],
          ![2 - Real.sqrt 2, Real.sqrt 2, Real.sqrt 2, Real.sqrt 2, 2]
        ] i j) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  have hsq4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq2]; norm_num
  have hnorm : Real.sqrt (16 + 10 * Real.sqrt 2) ≠ 0 :=
    (Real.sqrt_pos.mpr fig6NormConst_pos).ne'
  have hlam : 2 + Real.sqrt 2 ≠ 0 := fig6Eigenvalue_pos.ne'
  have h12 : (1 : ℝ) + Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  rw [merwMatrix_apply, Matrix.of_apply, fig6Eigenvector_def, fig6Eigenvector_def,
    div_div_div_cancel_right₀ hnorm]
  fin_cases i <;> fin_cases j
  all_goals norm_num [fig6AdjMatrix, fig6Eigenvalue, fig6RawEigenvector]
  all_goals
    field_simp [hlam, h12]
    ring_nf
    simp only [hsq2, hsq3, hsq4]
    ring

/-- Exact closed-form entries of the MERW stationary distribution
$\pi_{\mathrm{MERW}} = \frac{1}{16 + 10\sqrt{2}} (1, 3 + 2\sqrt{2}, 3 + 2\sqrt{2}, 3 + 2\sqrt{2},
6 + 4\sqrt{2})$ on Figure 6.1 (`6_complexity.tex:370-383`). -/
theorem merwStationary_fig6 (i : Fin 5) :
    merwStationary fig6Eigenvector i =
      (![1, 3 + 2 * Real.sqrt 2, 3 + 2 * Real.sqrt 2, 3 + 2 * Real.sqrt 2,
        6 + 4 * Real.sqrt 2] i) / (16 + 10 * Real.sqrt 2) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [merwStationary_apply, fig6Eigenvector_def, div_pow, Real.sq_sqrt fig6NormConst_pos.le]
  congr 1
  fin_cases i <;> (dsimp [fig6RawEigenvector]; nlinarith [hsq2])

/-- Hub-to-leaf stationary probability ratio for MERW on Figure 6.1:
$\pi_{\mathrm{MERW}}(4) / \pi_{\mathrm{MERW}}(0) = 6 + 4\sqrt{2}$ (`6_complexity.tex:386`). -/
theorem merwStationary_fig6_ratio_four_zero :
    merwStationary fig6Eigenvector 4 / merwStationary fig6Eigenvector 0 =
      6 + 4 * Real.sqrt 2 := by
  have hnorm : (16 : ℝ) + 10 * Real.sqrt 2 ≠ 0 := fig6NormConst_pos.ne'
  rw [merwStationary_fig6 4, merwStationary_fig6 0, div_div_div_cancel_right₀ hnorm]
  norm_num

/-- Hub-to-leaf stationary probability ratio for GRW on Figure 6.1:
$\pi_{\mathrm{GRW}}(4) / \pi_{\mathrm{GRW}}(0) = 5$. -/
theorem grwStationary_fig6_ratio_four_zero :
    grwStationary fig6AdjMatrix 4 / grwStationary fig6AdjMatrix 0 = 5 := by
  rw [grwStationary_fig6AdjMatrix]; norm_num

/-- **MERW localization inequality on Figure 6.1** (`6_complexity.tex:386`): the hub-to-leaf
occupancy ratio strictly increases under MERW relative to GRW:
$\frac{\pi_{\mathrm{GRW}}(4)}{\pi_{\mathrm{GRW}}(0)} = 5 < 6 < 6 + 4\sqrt{2} =
\frac{\pi_{\mathrm{MERW}}(4)}{\pi_{\mathrm{MERW}}(0)}$. -/
theorem fig6_localization_ratio_gt :
    grwStationary fig6AdjMatrix 4 / grwStationary fig6AdjMatrix 0 < 6 ∧
      6 < merwStationary fig6Eigenvector 4 / merwStationary fig6Eigenvector 0 := by
  rw [grwStationary_fig6_ratio_four_zero, merwStationary_fig6_ratio_four_zero]
  refine ⟨by norm_num, ?_⟩
  have hpos : 0 < Real.sqrt 2 := by positivity
  linarith

/-- State $0$ of the Figure 6.1 MERW has deterministic transition row `![0, 0, 0, 0, 1]`, hence
zero row conditional entropy and unit conditional perplexity
$\mathrm{PP}_{\mathrm{MERW}}(0) = 1$ (`6_complexity.tex:407`). -/
theorem stateCondPerplexity_merw_fig6_zero :
    stateCondPerplexity (merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector) 0 = 1 := by
  have hrow : merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector 0 =
      Pi.single (4 : Fin 5) (1 : ℝ) := by
    ext j
    have hlam : 2 + Real.sqrt 2 ≠ 0 := fig6Eigenvalue_pos.ne'
    have hnorm : Real.sqrt (16 + 10 * Real.sqrt 2) ≠ 0 :=
      (Real.sqrt_pos.mpr fig6NormConst_pos).ne'
    rw [merwMatrix_apply, fig6Eigenvector_def, fig6Eigenvector_def,
      div_div_div_cancel_right₀ hnorm]
    fin_cases j <;> simp [fig6AdjMatrix, fig6Eigenvalue, fig6RawEigenvector, hlam]
  rw [stateCondPerplexity_def, rowCondEntropy_def, hrow, finiteShannonEntropy_pi_single,
    Real.exp_zero]

/-- On Figure 6.1, the MERW stationary distribution $\pi_{\mathrm{MERW}}$ does not coincide with
the MaxCal input marginal $\mu(\bm{P}_{\mathrm{MERW}})$ (`6_complexity.tex:451`). -/
theorem merwStationary_fig6_ne_maxCalInputDist :
    merwStationary fig6Eigenvector ≠
      maxCalInputDist (merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector) := by
  intro heq
  let P := merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_merwMatrix fig6AdjMatrix_nonneg fig6Eigenvalue_pos fig6Eigenvector_pos
      mul_fig6Eigenvector
  have hPP1 : stateCondPerplexity P 1 ≤ 5 := by
    have hle := rowCondEntropy_le_log_card hP 1
    rw [Fintype.card_fin, Nat.cast_ofNat] at hle
    calc stateCondPerplexity P 1 = Real.exp (rowCondEntropy P 1) := rfl
      _ ≤ Real.exp (Real.log 5) := Real.exp_le_exp.mpr hle
      _ = 5 := Real.exp_log (by norm_num)
  have hrat_mu : maxCalInputDist P 1 / maxCalInputDist P 0 ≤ 5 := by
    have hκ : maxCalPartition P ≠ 0 := (maxCalPartition_pos P).ne'
    rw [maxCalInputDist_eq_stateCondPerplexity_div, maxCalInputDist_eq_stateCondPerplexity_div,
      div_div_div_cancel_right₀ hκ, stateCondPerplexity_merw_fig6_zero, div_one]
    exact hPP1
  have hrat_pi : 5 < merwStationary fig6Eigenvector 1 / merwStationary fig6Eigenvector 0 := by
    have hnorm : (16 : ℝ) + 10 * Real.sqrt 2 ≠ 0 := fig6NormConst_pos.ne'
    rw [merwStationary_fig6 1, merwStationary_fig6 0, div_div_div_cancel_right₀ hnorm]
    have hsqrt2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp; linarith
  rw [heq] at hrat_pi
  exact not_le.mpr hrat_pi hrat_mu

/-- **Strict positivity of MERW MaxCal deviation on Figure 6.1**:
$\psi(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) > 0$. -/
theorem stochasticInfo_merw_fig6_pos :
    0 < stochasticInfo (merwStationary fig6Eigenvector)
      (merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector) := by
  have hπ : IsProbDist (merwStationary fig6Eigenvector) :=
    isProbDist_merwStationary sum_sq_fig6Eigenvector
  have hP : IsStochasticMatrix (merwMatrix fig6AdjMatrix fig6Eigenvalue fig6Eigenvector) :=
    isStochasticMatrix_merwMatrix fig6AdjMatrix_nonneg fig6Eigenvalue_pos fig6Eigenvector_pos
      mul_fig6Eigenvector
  refine lt_of_le_of_ne (stochasticInfo_nonneg hπ hP) fun hzero ↦ ?_
  exact merwStationary_fig6_ne_maxCalInputDist ((stochasticInfo_eq_zero_iff hπ hP).mp hzero.symm)

end Figure6Benchmark

/-! ### 6. Degree-Variance Bound, Extremal Binary Regime, and Power-Law Scaling -/

section EmpiricalScalingAndVarianceBound

variable {X : Type*} [Fintype X]

/-- Expected degree $m = \mathbb{E}_p[d] = \sum_{x \in X} p(x) d(x)$ of a degree function
$d : X \to \mathbb{R}$ under probability distribution $p$ (`6_complexity.tex:481`,
`appendix/app.tex:27`). -/
def degreeMean (p d : X → ℝ) : ℝ := ∑ x : X, p x * d x

/-- Unfolding lemma for `degreeMean`. -/
lemma degreeMean_def (p d : X → ℝ) : degreeMean p d = ∑ x : X, p x * d x := by rfl

/-- Degree variance $\sigma^2 = \sum_{x \in X} p(x) (d(x) - m)^2$ under probability distribution
$p$ (`6_complexity.tex:482`, `appendix/app.tex:27`). -/
def degreeVariance (p d : X → ℝ) : ℝ := ∑ x : X, p x * (d x - degreeMean p d) ^ 2

/-- Unfolding lemma for `degreeVariance`. -/
lemma degreeVariance_def (p d : X → ℝ) :
    degreeVariance p d = ∑ x : X, p x * (d x - degreeMean p d) ^ 2 := by rfl

/-- Degree variance is nonnegative whenever $p \ge 0$. -/
theorem degreeVariance_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (d : X → ℝ) :
    0 ≤ degreeVariance p d :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x) (sq_nonneg _)

/-- Second-moment identity $\sum_{x \in X} p(x) d(x)^2 = m^2 + \sigma^2$ for a probability
distribution $p$ (`appendix/app.tex:27`). -/
theorem sum_mul_sq_eq_degreeMean_sq_add_degreeVariance {p : X → ℝ} (hp : IsProbDist p)
    (d : X → ℝ) :
    ∑ x : X, p x * (d x) ^ 2 = (degreeMean p d) ^ 2 + degreeVariance p d := by
  have hexpand : ∀ x : X,
      p x * (d x - degreeMean p d) ^ 2 =
        p x * (d x) ^ 2 - 2 * degreeMean p d * (p x * d x) +
          (degreeMean p d) ^ 2 * p x := fun x ↦ by ring
  rw [degreeVariance_def]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← degreeMean_def, hp.sum_eq_one]; ring

/-- The maximal degree-variance envelope $\sigma_m^2 = (m - 1)(N - m)$ for degrees bounded in
$[1, N]$ with mean $m$ (`6_complexity.tex:482`). -/
def maxDegreeVariance (N m : ℝ) : ℝ := (m - 1) * (N - m)

/-- Unfolding lemma for `maxDegreeVariance`. -/
lemma maxDegreeVariance_def (N m : ℝ) : maxDegreeVariance N m = (m - 1) * (N - m) := by rfl

/-- Exact Bhatia–Davis variance deficit identity: for any probability distribution $p$ and degree
vector $d : X \to \mathbb{R}$,
$\sigma_m^2 - \sigma^2 = \sum_{x \in X} p(x) (d(x) - 1)(N - d(x))$. -/
theorem maxDegreeVariance_sub_degreeVariance {p : X → ℝ} (hp : IsProbDist p) (d : X → ℝ)
    (N : ℝ) :
    maxDegreeVariance N (degreeMean p d) - degreeVariance p d =
      ∑ x : X, p x * (d x - 1) * (N - d x) := by
  have hpt : ∀ x : X,
      p x * (d x - 1) * (N - d x) =
        (N + 1) * (p x * d x) - p x * (d x) ^ 2 - N * p x := fun x ↦ by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← degreeMean_def, sum_mul_sq_eq_degreeMean_sq_add_degreeVariance hp d, hp.sum_eq_one,
    maxDegreeVariance_def]; ring

/-- **Bhatia–Davis maximal degree-variance bound** (`6_complexity.tex:482, 613`): for any
probability distribution $p$ over degrees $d : X \to \mathbb{R}$ satisfying $1 \le d(x) \le N$,
the degree variance is bounded above by $\sigma_m^2 = (m - 1)(N - m)$:
$\sigma^2 \le (m - 1)(N - m)$. -/
theorem degreeVariance_le_maxDegreeVariance {p : X → ℝ} (hp : IsProbDist p) {d : X → ℝ} {N : ℝ}
    (hd : ∀ x : X, 1 ≤ d x ∧ d x ≤ N) :
    degreeVariance p d ≤ maxDegreeVariance N (degreeMean p d) := by
  rw [← sub_nonneg, maxDegreeVariance_sub_degreeVariance hp d N]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (mul_nonneg (hp.nonneg x) (sub_nonneg.mpr (hd x).1)) (sub_nonneg.mpr (hd x).2)

/-- **Extremal binary-support characterization of maximal degree variance**
(`6_complexity.tex:613`): for a probability distribution $p$ over degrees $1 \le d(x) \le N$,
$\sigma^2 = (m - 1)(N - m)$ holds if and only if $p$ is supported entirely on states with extremal
degrees $d(x) \in \{1, N\}$. -/
theorem degreeVariance_eq_maxDegreeVariance_iff {p : X → ℝ} (hp : IsProbDist p) {d : X → ℝ}
    {N : ℝ} (hd : ∀ x : X, 1 ≤ d x ∧ d x ≤ N) :
    degreeVariance p d = maxDegreeVariance N (degreeMean p d) ↔
      ∀ x : X, p x = 0 ∨ d x = 1 ∨ d x = N := by
  have hiff :
      degreeVariance p d = maxDegreeVariance N (degreeMean p d) ↔
        maxDegreeVariance N (degreeMean p d) - degreeVariance p d = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff, maxDegreeVariance_sub_degreeVariance hp d N,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (mul_nonneg (hp.nonneg x) (sub_nonneg.mpr (hd x).1)) (sub_nonneg.mpr (hd x).2)]
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx := h x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hx with h1 | h2
    · rcases mul_eq_zero.mp h1 with hp0 | hd1
      · exact Or.inl hp0
      · exact Or.inr (Or.inl (sub_eq_zero.mp hd1))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2).symm)
  · rcases h x with hp0 | hd1 | hdN <;> simp [*]

/-- At the empirical peak mean degree $m = N / 5$, the maximal degree-variance envelope evaluates
to $\sigma_{N/5}^2 = \frac{4N(N - 5)}{25}$ (`6_complexity.tex:613`). -/
theorem maxDegreeVariance_div_five (N : ℝ) :
    maxDegreeVariance N (N / 5) = 4 * N * (N - 5) / 25 := by
  rw [maxDegreeVariance_def]; ring

/-- Binary $\{1, N\}$ degree distribution $p = \bigl(\frac{4N}{5(N-1)}, \frac{N-5}{5(N-1)}\bigr)$
on `Fin 2` attaining mean $m = N / 5$ and maximal degree variance
$\sigma_{N/5}^2 = \frac{4N(N - 5)}{25}$ for $N \ge 5$ (`6_complexity.tex:613`). -/
def extremalBinaryDegreeDist (N : ℝ) : Fin 2 → ℝ :=
  ![4 * N / (5 * (N - 1)), (N - 5) / (5 * (N - 1))]

/-- Unfolding lemma for `extremalBinaryDegreeDist`. -/
lemma extremalBinaryDegreeDist_def (N : ℝ) :
    extremalBinaryDegreeDist N = ![4 * N / (5 * (N - 1)), (N - 5) / (5 * (N - 1))] := by rfl

/-- For $N \ge 5$, `extremalBinaryDegreeDist N` is a valid probability distribution on `Fin 2` with
mean degree $N / 5$, maximal variance $\frac{4N(N - 5)}{25}$, and asymptotic weights
$p(1) - \frac{4}{5} = \frac{4}{5(N - 1)}$ and $p(N) - \frac{1}{5} = -\frac{4}{5(N - 1)}$
(`6_complexity.tex:613`). -/
theorem extremalBinaryDegreeDist_properties {N : ℝ} (hN : 5 ≤ N) :
    IsProbDist (extremalBinaryDegreeDist N) ∧
      degreeMean (extremalBinaryDegreeDist N) ![1, N] = N / 5 ∧
      degreeVariance (extremalBinaryDegreeDist N) ![1, N] = 4 * N * (N - 5) / 25 ∧
      extremalBinaryDegreeDist N 0 - 4 / 5 = 4 / (5 * (N - 1)) ∧
      extremalBinaryDegreeDist N 1 - 1 / 5 = -4 / (5 * (N - 1)) := by
  have hN1 : N - 1 ≠ 0 := by linarith
  have hp : IsProbDist (extremalBinaryDegreeDist N) := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp [extremalBinaryDegreeDist]
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg (by linarith) (by linarith)
    · rw [Fin.sum_univ_two]; dsimp [extremalBinaryDegreeDist]; field_simp [hN1]; ring
  have hmean : degreeMean (extremalBinaryDegreeDist N) ![1, N] = N / 5 := by
    rw [degreeMean_def, Fin.sum_univ_two]; dsimp [extremalBinaryDegreeDist]; field_simp [hN1]; ring
  have hvar : degreeVariance (extremalBinaryDegreeDist N) ![1, N] = 4 * N * (N - 5) / 25 := by
    have hd : ∀ i : Fin 2, 1 ≤ (![1, N] : Fin 2 → ℝ) i ∧ (![1, N] : Fin 2 → ℝ) i ≤ N := by
      intro i; fin_cases i <;> simp <;> linarith
    have heq : degreeVariance (extremalBinaryDegreeDist N) ![1, N] =
        maxDegreeVariance N (degreeMean (extremalBinaryDegreeDist N) ![1, N]) := by
      rw [degreeVariance_eq_maxDegreeVariance_iff hp hd]
      intro i; fin_cases i <;> simp
    rw [heq, hmean, maxDegreeVariance_div_five]
  refine ⟨hp, hmean, hvar, ?_, ?_⟩
  · dsimp [extremalBinaryDegreeDist]; field_simp [hN1]; ring
  · dsimp [extremalBinaryDegreeDist]; field_simp [hN1]; ring

/-- **Power-law normalization identity** (`\label{power_law}`, `6_complexity.tex:570`): for path
space shrinkage $\Delta_0 > 0$, scaling exponent $A \ne 0$, state space size $N > 0$, and
normalized effective size $\hat{N}_0 = \Delta_0^{1/A}$,
$\Delta_0 = B N^A \iff (\hat{N}_0 / N)^A = B$. -/
theorem powerLaw_normalization_iff {Δ₀ A B N : ℝ} (hΔ₀ : 0 < Δ₀) (hA : A ≠ 0) (hN : 0 < N) :
    Δ₀ = B * N ^ A ↔ (Δ₀ ^ (1 / A) / N) ^ A = B := by
  have hNA : N ^ A ≠ 0 := (Real.rpow_pos_of_pos hN A).ne'
  rw [Real.div_rpow (Real.rpow_nonneg hΔ₀.le (1 / A)) hN.le A,
    ← Real.rpow_mul hΔ₀.le, one_div_mul_cancel hA, Real.rpow_one, div_eq_iff hNA]

/-- Exponential form of the power-law normalization identity (`\label{power_law}`,
`6_complexity.tex:566-576`) for $\Delta_0 = e^{\hat{\psi}_{\max}}$:
$e^{\hat{\psi}_{\max}} = B N^A \iff \bigl((e^{\hat{\psi}_{\max}})^{1/A} / N\bigr)^A = B$. -/
theorem exp_psiMax_powerLaw_iff {psiMax A B N : ℝ} (hA : A ≠ 0) (hN : 0 < N) :
    Real.exp psiMax = B * N ^ A ↔ ((Real.exp psiMax) ^ (1 / A) / N) ^ A = B :=
  powerLaw_normalization_iff (Real.exp_pos psiMax) hA hN

/-- Logarithmic regression model $\hat{\psi}_{\max}(N) = A \log N + \log B$ for maximal MaxCal
deviation as a function of state space size $N$ (`6_complexity.tex:566, 603-604`, Table 6.1). -/
def psiMaxModel (A B N : ℝ) : ℝ := A * Real.log N + Real.log B

/-- Unfolding lemma for `psiMaxModel`. -/
lemma psiMaxModel_def (A B N : ℝ) : psiMaxModel A B N = A * Real.log N + Real.log B := by rfl

/-- Exponentiating `psiMaxModel A B N` yields the power law
$e^{\hat{\psi}_{\max}(N)} = B N^A$ for $B > 0$ and $N > 0$ (`6_complexity.tex:566`). -/
theorem exp_psiMaxModel {A B N : ℝ} (hB : 0 < B) (hN : 0 < N) :
    Real.exp (psiMaxModel A B N) = B * N ^ A := by
  rw [psiMaxModel_def, Real.exp_add, Real.exp_log hB, mul_comm A (Real.log N), Real.exp_mul,
    Real.exp_log hN, mul_comm]

/-- **Multi-node linear scaling identity** (`6_complexity.tex:580-581`): on a joint state space of
size $N = M^n$ over $n$ nodes of alphabet size $M > 0$ with scaling constant $B > 0$, the
logarithmic model scales linearly with the number of nodes $n$:
$\hat{\psi}_{\max}(M^n) = a n + b$ with slope $a = A \log M$ and intercept $b = \log B$. -/
theorem psiMaxModel_pow {A B M : ℝ} (hB : 0 < B) (hM : 0 < M) (n : ℕ) :
    psiMaxModel A B (M ^ n) = (A * Real.log M) * (n : ℝ) + Real.log B := by
  have h1 : Real.exp (psiMaxModel A B (M ^ n)) = B * (M ^ n) ^ A :=
    exp_psiMaxModel hB (pow_pos hM n)
  rw [← Real.log_exp (psiMaxModel A B (M ^ n)), h1,
    Real.log_mul hB.ne' (Real.rpow_pos_of_pos (pow_pos hM n) A).ne',
    Real.log_rpow (pow_pos hM n), Real.log_pow]
  ring

/-- Adjacency matrix of the simple (loopless) undirected star graph $K_{1, N-1}$ on `Fin N`, with
hub vertex `0` adjacent to every non-hub vertex `j ≠ 0` (`6_complexity.tex:702-704`). -/
def looplessStarAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0) then 1 else 0

/-- Symmetry of `looplessStarAdj N`. -/
lemma looplessStarAdj_isSymm (N : ℕ) : (looplessStarAdj N).IsSymm := by
  ext i j
  dsimp [looplessStarAdj]
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]

/-- Binary $\{0, 1\}$-valued entries of `looplessStarAdj N`. -/
lemma looplessStarAdj_zero_or_one (N : ℕ) (i j : Fin N) :
    looplessStarAdj N i j = 0 ∨ looplessStarAdj N i j = 1 := by
  dsimp [looplessStarAdj]
  split_ifs <;> simp

/-- Every vertex in `looplessStarAdj N` is loopless. -/
lemma looplessStarAdj_diag (N : ℕ) (i : Fin N) : looplessStarAdj N i i = 0 := by
  dsimp [looplessStarAdj]
  split_ifs with h
  · rcases h with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact absurd h0 hne
  · rfl

/-- Hub vertex degree $d(0) = N - 1$ of `looplessStarAdj N` for $N \ge 1$. -/
lemma adjDegree_looplessStarAdj_zero {N : ℕ} (hN : 1 ≤ N) :
    adjDegree (looplessStarAdj N) ⟨0, hN⟩ = (N : ℝ) - 1 := by
  rw [adjDegree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
  have h0 : looplessStarAdj N ⟨0, hN⟩ ⟨0, hN⟩ = 0 := looplessStarAdj_diag N _
  have hrest : ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), looplessStarAdj N ⟨0, hN⟩ j =
      ∑ _ ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), (1 : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
      simp [looplessStarAdj, hj0]
  rw [h0, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]

/-- Leaf vertex degree $d(i) = 1$ ($i \ne 0$) of `looplessStarAdj N`. -/
lemma adjDegree_looplessStarAdj_ne_zero {N : ℕ} {i : Fin N} (hi : i.1 ≠ 0) :
    adjDegree (looplessStarAdj N) i = 1 := by
  have h0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  rw [adjDegree_def]
  have hterm : ∀ j : Fin N, looplessStarAdj N i j = if j = ⟨0, h0⟩ then 1 else 0 := fun j ↦ by
    dsimp [looplessStarAdj]
    by_cases hj : j.1 = 0
    · have hjeq : j = ⟨0, h0⟩ := Fin.ext hj
      simp [hi, hjeq]
    · have hjne : j ≠ ⟨0, h0⟩ := fun h ↦ hj (congrArg Fin.val h)
      simp [hi, hj, hjne]
  simp_rw [hterm]
  simp

/-- Positivity of all vertex degrees in `looplessStarAdj N` for $N \ge 2$. -/
lemma adjDegree_looplessStarAdj_pos {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    0 < adjDegree (looplessStarAdj N) i := by
  by_cases hi : i.1 = 0
  · have h1 : 1 ≤ N := by omega
    have hieq : i = ⟨0, h1⟩ := Fin.ext hi
    rw [hieq, adjDegree_looplessStarAdj_zero h1]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · rw [adjDegree_looplessStarAdj_ne_zero hi]
    norm_num

/-- Simple (loopless) undirected $N$-node star graph $K_{1, N-1}$ mean degree
$\frac{1}{N}\sum_{i=0}^{N-1} d(i) = 2 - \frac{2}{N}$ for $N \ge 2$. -/
theorem looplessStarAdj_mean_degree {N : ℕ} (hN : 2 ≤ N) :
    (∑ i : Fin N, adjDegree (looplessStarAdj N) i) / (N : ℝ) = 2 - 2 / (N : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum : ∑ i : Fin N, adjDegree (looplessStarAdj N) i = 2 * ((N : ℝ) - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (adjDegree (looplessStarAdj N))
      (Finset.mem_univ (⟨0, hN1⟩ : Fin N)), adjDegree_looplessStarAdj_zero hN1]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hN1⟩ : Fin N), adjDegree (looplessStarAdj N) i =
        ((N : ℝ) - 1) := by
      have heq : ∀ i ∈ Finset.univ.erase (⟨0, hN1⟩ : Fin N),
          adjDegree (looplessStarAdj N) i = 1 := fun i hi ↦
        adjDegree_looplessStarAdj_ne_zero fun h0 ↦
          Finset.ne_of_mem_erase hi (Fin.ext h0)
      rw [Finset.sum_congr rfl heq, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub hN1, Nat.cast_one]
    rw [hrest]
    ring
  rw [hsum]
  field_simp [hNpos.ne']

/-- Adjacency matrix of the undirected hub-looped $N$-state star graph (`6_complexity.tex:482,
503, 613, 701-704`) realizing binary degrees $d \in \{1, N\}$: hub vertex `0` has a self-loop
and edges to every vertex, while each leaf `i ≠ 0` connects only to `0`. -/
def loopedStarAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i.1 = 0 ∨ j.1 = 0 then 1 else 0

/-- Unfolding lemma for `loopedStarAdj`. -/
lemma loopedStarAdj_def (N : ℕ) :
    loopedStarAdj N = fun i j ↦ if i.1 = 0 ∨ j.1 = 0 then 1 else 0 := by rfl

/-- Symmetry of `loopedStarAdj N`. -/
theorem loopedStarAdj_isSymm (N : ℕ) : (loopedStarAdj N).IsSymm := by
  ext i j
  dsimp [loopedStarAdj]
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]

/-- Binary $\{0, 1\}$-valued entries of `loopedStarAdj N`. -/
theorem loopedStarAdj_zero_or_one (N : ℕ) (i j : Fin N) :
    loopedStarAdj N i j = 0 ∨ loopedStarAdj N i j = 1 := by
  dsimp [loopedStarAdj]
  split_ifs <;> simp

/-- Nonnegativity of `loopedStarAdj N`. -/
theorem loopedStarAdj_nonneg (N : ℕ) (i j : Fin N) : 0 ≤ loopedStarAdj N i j :=
  adj_nonneg_of_zero_or_one (loopedStarAdj_zero_or_one N) i j

/-- Hub vertex degree $d(0) = N$ in `loopedStarAdj N` for $N \ge 1$. -/
theorem adjDegree_loopedStarAdj_zero {N : ℕ} (hN : 1 ≤ N) :
    adjDegree (loopedStarAdj N) ⟨0, hN⟩ = (N : ℝ) := by
  rw [adjDegree_def]
  have hpt : ∀ j : Fin N, loopedStarAdj N ⟨0, hN⟩ j = 1 := fun j ↦ by simp [loopedStarAdj]
  simp [hpt]

/-- Leaf vertex degree $d(i) = 1$ ($i \ne 0$) in `loopedStarAdj N`. -/
theorem adjDegree_loopedStarAdj_ne_zero {N : ℕ} {i : Fin N} (hi : i.1 ≠ 0) :
    adjDegree (loopedStarAdj N) i = 1 := by
  have h0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  rw [adjDegree_def]
  have hterm : ∀ j : Fin N, loopedStarAdj N i j = if j = ⟨0, h0⟩ then 1 else 0 := fun j ↦ by
    by_cases hj : j.1 = 0
    · have hjeq : j = ⟨0, h0⟩ := Fin.ext hj
      simp [loopedStarAdj, hi, hjeq]
    · have hjne : j ≠ ⟨0, h0⟩ := fun h ↦ hj (congrArg Fin.val h)
      simp [loopedStarAdj, hi, hj, hjne]
  simp_rw [hterm]
  simp

/-- Positivity of all vertex degrees in `loopedStarAdj N` for $N \ge 1$. -/
theorem adjDegree_loopedStarAdj_pos {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    0 < adjDegree (loopedStarAdj N) i := by
  by_cases hi : i.1 = 0
  · have hieq : i = ⟨0, hN⟩ := Fin.ext hi
    rw [hieq, adjDegree_loopedStarAdj_zero hN]
    exact_mod_cast hN
  · rw [adjDegree_loopedStarAdj_ne_zero hi]
    norm_num

/-- Every vertex of `loopedStarAdj N` satisfies the $\{1, N\}$ degree dichotomy of
`6_complexity.tex:482, 613, 701`. -/
theorem loopedStarAdj_degree_dichotomy {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    adjDegree (loopedStarAdj N) i = 1 ∨ adjDegree (loopedStarAdj N) i = (N : ℝ) := by
  by_cases hi : i.1 = 0
  · exact Or.inr (by rw [show i = ⟨0, hN⟩ from Fin.ext hi, adjDegree_loopedStarAdj_zero hN])
  · exact Or.inl (adjDegree_loopedStarAdj_ne_zero hi)

/-- **Hub-looped star-graph mean degree formula** (`6_complexity.tex:702-704`):
$m_0 = \frac{1}{N} \sum_{i=0}^{N-1} d(i) = 2 - \frac{1}{N}$ for `loopedStarAdj N` ($N \ge 1$). -/
theorem loopedStarAdj_mean_degree {N : ℕ} (hN : 1 ≤ N) :
    (∑ i : Fin N, adjDegree (loopedStarAdj N) i) / (N : ℝ) = 2 - 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum : ∑ i : Fin N, adjDegree (loopedStarAdj N) i = 2 * (N : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ (adjDegree (loopedStarAdj N))
      (Finset.mem_univ (⟨0, hN⟩ : Fin N)), adjDegree_loopedStarAdj_zero hN]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), adjDegree (loopedStarAdj N) i =
        ((N : ℝ) - 1) := by
      have heq : ∀ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
          adjDegree (loopedStarAdj N) i = 1 := fun i hi ↦
        adjDegree_loopedStarAdj_ne_zero fun h0 ↦
          Finset.ne_of_mem_erase hi (Fin.ext h0)
      rw [Finset.sum_congr rfl heq, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub hN, Nat.cast_one]
    rw [hrest]
    ring
  rw [hsum]
  field_simp [hNpos.ne']

/-- Generic Random Walk MaxCal deviation vanishes identically on `loopedStarAdj N` for
$N \ge 1$. -/
theorem stochasticInfo_grw_loopedStarAdj {N : ℕ} (hN : 1 ≤ N) :
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    stochasticInfo (grwStationary (loopedStarAdj N)) (grwMatrix (loopedStarAdj N)) = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact stochasticInfo_grwStationary (loopedStarAdj_zero_or_one N) (adjDegree_loopedStarAdj_pos hN)

/-- Principal Perron–Frobenius eigenvalue $\lambda_N = \frac{1 + \sqrt{4N - 3}}{2}$ of
`loopedStarAdj N`, solving $\lambda_N^2 = \lambda_N + (N - 1)$ (`6_complexity.tex:702-704`). -/
def loopedStarEigenvalue (N : ℕ) : ℝ :=
  (1 + Real.sqrt (4 * (N : ℝ) - 3)) / 2

/-- Unfolding lemma for `loopedStarEigenvalue`. -/
lemma loopedStarEigenvalue_def (N : ℕ) :
    loopedStarEigenvalue N = (1 + Real.sqrt (4 * (N : ℝ) - 3)) / 2 := by rfl

/-- For $N \ge 2$, the Perron–Frobenius eigenvalue $\lambda_N$ satisfies $1 < \lambda_N$. -/
theorem one_lt_loopedStarEigenvalue {N : ℕ} (hN : 2 ≤ N) : 1 < loopedStarEigenvalue N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlt : 1 < Real.sqrt (4 * (N : ℝ) - 3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [loopedStarEigenvalue_def]
  linarith

/-- For $N \ge 2$, `0 < loopedStarEigenvalue N`. -/
theorem loopedStarEigenvalue_pos {N : ℕ} (hN : 2 ≤ N) : 0 < loopedStarEigenvalue N :=
  lt_trans zero_lt_one (one_lt_loopedStarEigenvalue hN)

/-- Quadratic Perron–Frobenius characteristic equation $\lambda_N^2 = \lambda_N + (N - 1)$
for `loopedStarAdj N` ($N \ge 2$). -/
theorem loopedStarEigenvalue_sq {N : ℕ} (hN : 2 ≤ N) :
    (loopedStarEigenvalue N) ^ 2 = loopedStarEigenvalue N + ((N : ℝ) - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : (Real.sqrt (4 * (N : ℝ) - 3)) ^ 2 = 4 * (N : ℝ) - 3 := Real.sq_sqrt (by linarith)
  rw [loopedStarEigenvalue_def]
  linear_combination hsq / 4

/-- Unnormalized Perron–Frobenius eigenvector $v_{\mathrm{raw}}(0) = \lambda_N$,
$v_{\mathrm{raw}}(i) = 1$ ($i \ne 0$) of `loopedStarAdj N`. -/
def loopedStarRawEigenvector (N : ℕ) (i : Fin N) : ℝ :=
  if i.1 = 0 then loopedStarEigenvalue N else 1

/-- Unfolding lemma for `loopedStarRawEigenvector`. -/
lemma loopedStarRawEigenvector_def (N : ℕ) (i : Fin N) :
    loopedStarRawEigenvector N i = if i.1 = 0 then loopedStarEigenvalue N else 1 := by rfl

/-- Unit $\ell^2$-normalized Perron–Frobenius eigenvector of `loopedStarAdj N`. -/
def loopedStarEigenvector (N : ℕ) (i : Fin N) : ℝ :=
  loopedStarRawEigenvector N i / Real.sqrt ((loopedStarEigenvalue N) ^ 2 + ((N : ℝ) - 1))

/-- Unfolding lemma for `loopedStarEigenvector`. -/
lemma loopedStarEigenvector_def (N : ℕ) (i : Fin N) :
    loopedStarEigenvector N i =
      loopedStarRawEigenvector N i /
        Real.sqrt ((loopedStarEigenvalue N) ^ 2 + ((N : ℝ) - 1)) := by rfl

private lemma loopedStarNormConst_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < (loopedStarEigenvalue N) ^ 2 + ((N : ℝ) - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlam := loopedStarEigenvalue_pos hN
  have hsq : 0 < (loopedStarEigenvalue N) ^ 2 := pow_pos hlam 2
  linarith

/-- Positivity of `loopedStarEigenvector N` for $N \ge 2$. -/
theorem loopedStarEigenvector_pos {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    0 < loopedStarEigenvector N i := by
  have hlam := loopedStarEigenvalue_pos hN
  have hraw : 0 < loopedStarRawEigenvector N i := by
    rw [loopedStarRawEigenvector_def]
    split_ifs <;> positivity
  exact div_pos hraw (Real.sqrt_pos.mpr (loopedStarNormConst_pos hN))

/-- Unit $\ell^2$ normalization $\sum_{i=0}^{N-1} v_N(i)^2 = 1$ for $N \ge 2$. -/
theorem sum_sq_loopedStarEigenvector {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin N, (loopedStarEigenvector N i) ^ 2 = 1 := by
  have h1 : 1 ≤ N := by omega
  have hnorm_pos := loopedStarNormConst_pos hN
  have hraw_sum :
      (∑ i : Fin N, (loopedStarRawEigenvector N i) ^ 2) =
        (loopedStarEigenvalue N) ^ 2 + ((N : ℝ) - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (loopedStarRawEigenvector N i) ^ 2)
      (Finset.mem_univ (⟨0, h1⟩ : Fin N))]
    have h0 : (loopedStarRawEigenvector N ⟨0, h1⟩) ^ 2 = (loopedStarEigenvalue N) ^ 2 := by
      simp [loopedStarRawEigenvector_def]
    have hrest :
        ∑ i ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N), (loopedStarRawEigenvector N i) ^ 2 =
          ((N : ℝ) - 1) := by
      have heq : ∀ i ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N),
          (loopedStarRawEigenvector N i) ^ 2 = 1 := fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
        simp [loopedStarRawEigenvector_def, hne]
      rw [Finset.sum_congr rfl heq, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub h1, Nat.cast_one]
    rw [h0, hrest]
  simp_rw [loopedStarEigenvector_def, div_pow, ← Finset.sum_div, hraw_sum,
    Real.sq_sqrt hnorm_pos.le, div_self hnorm_pos.ne']

/-- Exact Perron–Frobenius eigenvector equation
$\sum_j \bm{A}_N(i, j) v_N(j) = \lambda_N v_N(i)$ for `loopedStarAdj N` ($N \ge 2$). -/
theorem mul_loopedStarEigenvector {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ∑ j : Fin N, loopedStarAdj N i j * loopedStarEigenvector N j =
      loopedStarEigenvalue N * loopedStarEigenvector N i := by
  have h1 : 1 ≤ N := by omega
  have hraw :
      ∑ j : Fin N, loopedStarAdj N i j * loopedStarRawEigenvector N j =
        loopedStarEigenvalue N * loopedStarRawEigenvector N i := by
    by_cases hi : i.1 = 0
    · have hieq : i = ⟨0, h1⟩ := Fin.ext hi
      have hsum :
          ∑ j : Fin N, loopedStarAdj N i j * loopedStarRawEigenvector N j =
            loopedStarEigenvalue N + ((N : ℝ) - 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h1⟩ : Fin N))]
        have h0 : loopedStarAdj N i ⟨0, h1⟩ * loopedStarRawEigenvector N ⟨0, h1⟩ =
            loopedStarEigenvalue N := by
          simp [loopedStarAdj, loopedStarRawEigenvector_def, hi]
        have hrest :
            ∑ j ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N),
              loopedStarAdj N i j * loopedStarRawEigenvector N j = (N : ℝ) - 1 := by
          have heq : ∀ j ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N),
              loopedStarAdj N i j * loopedStarRawEigenvector N j = 1 := fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
            simp [loopedStarAdj, loopedStarRawEigenvector_def, hi, hj0]
          rw [Finset.sum_congr rfl heq, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_sub h1, Nat.cast_one]
        rw [h0, hrest]
      rw [hsum, loopedStarRawEigenvector_def]
      simp [hi, ← loopedStarEigenvalue_sq hN, sq]
    · have hpt : ∀ j : Fin N,
          loopedStarAdj N i j * loopedStarRawEigenvector N j =
            if j = ⟨0, h1⟩ then loopedStarEigenvalue N else 0 := fun j ↦ by
        by_cases hj : j.1 = 0
        · have hjeq : j = ⟨0, h1⟩ := Fin.ext hj
          simp [loopedStarAdj, loopedStarRawEigenvector_def, hi, hjeq]
        · have hjne : j ≠ ⟨0, h1⟩ := fun h ↦ hj (congrArg Fin.val h)
          simp [loopedStarAdj, loopedStarRawEigenvector_def, hi, hj, hjne]
      simp_rw [hpt]
      simp [loopedStarRawEigenvector_def, hi]
  simp_rw [loopedStarEigenvector_def, ← mul_div_assoc, ← Finset.sum_div, hraw]

/-- Closed-form hub conditional entropy
$h(\bm{P}_{\mathrm{MERW}})(0) = (2 - 1 / \lambda_N) \log \lambda_N$ on `loopedStarAdj N`
($N \ge 2$). -/
theorem loopedStarMerw_rowCondEntropy_zero {N : ℕ} (hN : 2 ≤ N) :
    let h1 : 1 ≤ N := by omega
    let lam := loopedStarEigenvalue N
    let P := merwMatrix (loopedStarAdj N) lam (loopedStarEigenvector N)
    rowCondEntropy P ⟨0, h1⟩ = (2 - 1 / lam) * Real.log lam := by
  intro h1 lam P
  have hlam : 0 < lam := loopedStarEigenvalue_pos hN
  have hnorm : Real.sqrt (lam ^ 2 + ((N : ℝ) - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (loopedStarNormConst_pos hN)).ne'
  have hp0 : P ⟨0, h1⟩ ⟨0, h1⟩ = 1 / lam := by
    have hv0 : loopedStarEigenvector N ⟨0, h1⟩ ≠ 0 := (loopedStarEigenvector_pos hN _).ne'
    simp [P, merwMatrix_apply, loopedStarAdj, div_self hv0]
  have hpj : ∀ j : Fin N, j ≠ ⟨0, h1⟩ → P ⟨0, h1⟩ j = 1 / lam ^ 2 := fun j hj ↦ by
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [show P ⟨0, h1⟩ j = (loopedStarAdj N ⟨0, h1⟩ j / lam) *
        (loopedStarEigenvector N j / loopedStarEigenvector N ⟨0, h1⟩) from rfl,
      show loopedStarAdj N ⟨0, h1⟩ j = 1 by simp [loopedStarAdj],
      loopedStarEigenvector_def, loopedStarEigenvector_def, div_div_div_cancel_right₀ hnorm,
      loopedStarRawEigenvector_def, loopedStarRawEigenvector_def]
    simp [hj0, lam]
    ring
  rw [rowCondEntropy_def, finiteShannonEntropy_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h1⟩ : Fin N)), neg_add]
  have ht0 : -(P ⟨0, h1⟩ ⟨0, h1⟩ * Real.log (P ⟨0, h1⟩ ⟨0, h1⟩)) =
      (1 / lam) * Real.log lam := by
    rw [hp0, one_div, Real.log_inv]
    ring
  have htrest :
      -(∑ j ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N), P ⟨0, h1⟩ j * Real.log (P ⟨0, h1⟩ j)) =
        ((N : ℝ) - 1) * (2 / lam ^ 2) * Real.log lam := by
    rw [← Finset.sum_neg_distrib]
    have hconst : ∀ j ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N),
        -(P ⟨0, h1⟩ j * Real.log (P ⟨0, h1⟩ j)) = (2 / lam ^ 2) * Real.log lam := fun j hj ↦ by
      rw [hpj j (Finset.ne_of_mem_erase hj), one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub h1, Nat.cast_one]
    ring
  rw [ht0, htrest]
  have hsq : (N : ℝ) - 1 = lam ^ 2 - lam := by linarith [loopedStarEigenvalue_sq hN]
  rw [hsq]
  field_simp [hlam.ne']
  ring

/-- Every leaf vertex $i \ne 0$ of `loopedStarAdj N` ($N \ge 2$) has unit MERW conditional
perplexity $\mathrm{PP}(i) = 1$. -/
theorem loopedStarMerw_stateCondPerplexity_ne_zero {N : ℕ} (hN : 2 ≤ N) {i : Fin N}
    (hi : i.1 ≠ 0) :
    let lam := loopedStarEigenvalue N
    let P := merwMatrix (loopedStarAdj N) lam (loopedStarEigenvector N)
    stateCondPerplexity P i = 1 := by
  intro lam P
  have h1 : 1 ≤ N := by omega
  have hlam : 0 < lam := loopedStarEigenvalue_pos hN
  have hnorm : Real.sqrt (lam ^ 2 + ((N : ℝ) - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (loopedStarNormConst_pos hN)).ne'
  have hrow : P i = Pi.single (⟨0, h1⟩ : Fin N) (1 : ℝ) := by
    ext j
    by_cases hj : j = ⟨0, h1⟩
    · subst hj
      rw [show P i ⟨0, h1⟩ = (loopedStarAdj N i ⟨0, h1⟩ / lam) *
          (loopedStarEigenvector N ⟨0, h1⟩ / loopedStarEigenvector N i) from rfl,
        show loopedStarAdj N i ⟨0, h1⟩ = 1 by simp [loopedStarAdj],
        loopedStarEigenvector_def, loopedStarEigenvector_def, div_div_div_cancel_right₀ hnorm,
        loopedStarRawEigenvector_def, loopedStarRawEigenvector_def]
      simp [hi, lam, hlam.ne']
    · have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hA0 : loopedStarAdj N i j = 0 := by simp [loopedStarAdj, hi, hj0]
      simp [P, merwMatrix_apply, hA0, hj]
  rw [stateCondPerplexity_def, rowCondEntropy_def, hrow, finiteShannonEntropy_pi_single,
    Real.exp_zero]

/-- **Strict positivity and $O(\log N)$ upper bound for MERW MaxCal deviation on the hub-looped
star graph** (`6_complexity.tex:702-704`): for every $N \ge 2$ on `loopedStarAdj N`,
$$0 < \psi(\pi_{\mathrm{MERW}}, \bm{P}_{\mathrm{MERW}}) \le 2 \log N,$$
disproving the $O(-\log N)$ bound sign in `6_complexity.tex:703` (since $C(-\log N) < 0$ for all
$C > 0$). -/
theorem loopedStarMerw_stochasticInfo_bounds {N : ℕ} (hN : 2 ≤ N) :
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    let A := loopedStarAdj N
    let lam := loopedStarEigenvalue N
    let v := loopedStarEigenvector N
    let P := merwMatrix A lam v
    0 < stochasticInfo (merwStationary v) P ∧
      stochasticInfo (merwStationary v) P ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 1 ≤ N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, h1⟩⟩
  set A := loopedStarAdj N
  set lam := loopedStarEigenvalue N
  set v := loopedStarEigenvector N
  set P := merwMatrix A lam v
  have hlam_gt1 : 1 < lam := one_lt_loopedStarEigenvalue hN
  have hlam : 0 < lam := loopedStarEigenvalue_pos hN
  have hnorm : Real.sqrt (lam ^ 2 + ((N : ℝ) - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr (loopedStarNormConst_pos hN)).ne'
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_merwMatrix (loopedStarAdj_nonneg N) hlam (loopedStarEigenvector_pos hN)
      (mul_loopedStarEigenvector hN)
  have hpi : IsProbDist (merwStationary v) :=
    isProbDist_merwStationary (sum_sq_loopedStarEigenvector hN)
  have hpos : 0 < stochasticInfo (merwStationary v) P := by
    refine lt_of_le_of_ne (stochasticInfo_nonneg hpi hP) fun hzero ↦ ?_
    have heq : merwStationary v = maxCalInputDist P :=
      (stochasticInfo_eq_zero_iff hpi hP).mp hzero.symm
    let i0 : Fin N := ⟨0, h1⟩
    let i1 : Fin N := ⟨1, hN⟩
    have hi1 : i1.1 ≠ 0 := by norm_num [i1]
    have hPP1 : stateCondPerplexity P i1 = 1 := loopedStarMerw_stateCondPerplexity_ne_zero hN hi1
    have hPP0_lt : stateCondPerplexity P i0 < lam ^ 2 := by
      have hloglam : 0 < Real.log lam := Real.log_pos hlam_gt1
      have hinv : 0 < 1 / lam := one_div_pos.mpr hlam
      have hlt_exp : (2 - 1 / lam) * Real.log lam < 2 * Real.log lam := by nlinarith
      calc stateCondPerplexity P i0
          = Real.exp (rowCondEntropy P i0) := rfl
        _ = Real.exp ((2 - 1 / lam) * Real.log lam) := by
            rw [loopedStarMerw_rowCondEntropy_zero hN]
        _ < Real.exp (2 * Real.log lam) := Real.exp_lt_exp.mpr hlt_exp
        _ = lam ^ 2 := by
            rw [← Nat.cast_ofNat, ← Real.log_pow, Real.exp_log (pow_pos hlam 2)]
    have hrat_mu : maxCalInputDist P i0 / maxCalInputDist P i1 < lam ^ 2 := by
      have hκ : maxCalPartition P ≠ 0 := (maxCalPartition_pos P).ne'
      rw [maxCalInputDist_eq_stateCondPerplexity_div, maxCalInputDist_eq_stateCondPerplexity_div,
        div_div_div_cancel_right₀ hκ, hPP1, div_one]
      exact hPP0_lt
    have hrat_pi : merwStationary v i0 / merwStationary v i1 = lam ^ 2 := by
      dsimp only [v, lam]
      rw [merwStationary_apply, merwStationary_apply, ← div_pow, loopedStarEigenvector_def,
        loopedStarEigenvector_def, div_div_div_cancel_right₀ hnorm, loopedStarRawEigenvector_def,
        loopedStarRawEigenvector_def]
      simp [i0, hi1]
    rw [← heq, hrat_pi] at hrat_mu
    exact lt_irrefl _ hrat_mu
  have hle : stochasticInfo (merwStationary v) P ≤ 2 * Real.log (N : ℝ) := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hPP0_le : stateCondPerplexity P ⟨0, h1⟩ ≤ (N : ℝ) := by
      have hle_ent := rowCondEntropy_le_log_card hP ⟨0, h1⟩
      rw [Fintype.card_fin] at hle_ent
      calc stateCondPerplexity P ⟨0, h1⟩
          = Real.exp (rowCondEntropy P ⟨0, h1⟩) := rfl
        _ ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hle_ent
        _ = (N : ℝ) := Real.exp_log hNpos
    have hκ_le : maxCalPartition P ≤ (N : ℝ) ^ 2 := by
      rw [maxCalPartition_eq_sum_stateCondPerplexity,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h1⟩ : Fin N))]
      have hrest :
          ∑ i ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N), stateCondPerplexity P i = (N : ℝ) - 1 := by
        have hconst : ∀ i ∈ Finset.univ.erase (⟨0, h1⟩ : Fin N),
            stateCondPerplexity P i = 1 := fun i hi ↦
          loopedStarMerw_stateCondPerplexity_ne_zero hN
            fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub h1, Nat.cast_one]
      rw [hrest]
      nlinarith
    have hH_nn : 0 ≤ finiteShannonEntropy (merwStationary v) :=
      finiteShannonEntropy_nonneg hpi
    have hh_nn : 0 ≤ condPathEntropy (merwStationary v) P := condPathEntropy_nonneg hpi hP
    calc stochasticInfo (merwStationary v) P
        = Real.log (maxCalPartition P) - finiteShannonEntropy (merwStationary v) -
            condPathEntropy (merwStationary v) P := stochasticInfo_eq_log_sub hpi.nonneg hP
      _ ≤ Real.log (maxCalPartition P) := by linarith
      _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (maxCalPartition_pos P) hκ_le
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
  exact ⟨hpos, hle⟩

/-- On any $N$-node star graph ($N \ge 2$), $-\log N < 0$, so a strictly positive constant
multiple $C (-\log N)$ cannot upper-bound any positive MaxCal deviation (`6_complexity.tex:703`
intends $O(\log N)$ rather than $O(-\log N)$). -/
theorem neg_log_mul_lt_zero_of_one_lt {C N : ℝ} (hC : 0 < C) (hN : 1 < N) :
    C * (-Real.log N) < 0 :=
  mul_neg_of_pos_of_neg hC (neg_neg_iff_pos.mpr (Real.log_pos hN))

end EmpiricalScalingAndVarianceBound

end Papers.arxiv_2605_12536

end
