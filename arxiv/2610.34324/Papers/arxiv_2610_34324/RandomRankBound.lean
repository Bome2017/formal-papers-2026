module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34324.Defs
public import Papers.arxiv_2610_34324.RandomDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2610_34324.OptimalFace
import Papers.arxiv_2610_34324.RandomGaussianBound
import Papers.arxiv_2610_34324.RandomLindeberg
import Papers.arxiv_2610_34324.RandomSpectral

/-!
# Random Graph Max-Cut Rank Lower Bound and Typical-Rank Conjecture

This module assembles the expectation, polynomial-tail, and asymptotic low-rank Max-Cut bounds on
`G(n, 1/2)` and derives the polynomial lower bound on the optimal Max-Cut SDP rank `ρ(G)`:

1. **Combined low-rank upper bound (`\eqref{eq:rankbound}`)**:
   `MaxCut.integral_lowRankMax_wignerSignMatrix_le`,
   `MaxCut.measureReal_lowRankMax_wignerSignMatrix_div_gt_le`, and
   `MaxCut.tendsto_lowRankMax_wignerSignMatrix_div_le` combine Step 1 (Gaussian comparison for
   `zeroDiagGoeMatrix`) and Step 2 (Lindeberg replacement and McDiarmid concentration for
   `wignerSignMatrix`).
2. **Deterministic objective-to-rank separation**:
   `MaxCut.lt_optRank_of_lowRankMax_lt` converts a strict separation
   `lowRankMax (wignerSignMatrix n ω) r < normalizedCutObj n ω X` at a feasible correlation matrix
   `X ∈ Matrix.elliptope n` into `r < (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank`.
3. **Random graph Max-Cut rank lower bound**:
   `MaxCut.exists_const_tendsto_optRank_ge` and
   `MaxCut.exists_const_tendsto_optRank_ge_forall_decidable` prove that there is an absolute
   constant `c > 0` such that `(gnpMeasure n).real {ω | c * (n / (log n)^3)^(1/7) ≤ optRank} → 1`.
4. **Typical-rank conjecture**:
   `MaxCut.TypicalRankTwoFifthsConjecture`, `MaxCut.typicalRankTwoFifthsConjecture_def`, the
   unconditional `1 / 7` log-ratio lower bound `MaxCut.tendsto_log_optRank_div_log_ge_one_seventh`,
   the conditional equivalence `MaxCut.typicalRankTwoFifthsConjecture_iff_rpow`, and the
   conditional polynomial lower bounds
   `MaxCut.tendsto_rpow_le_optRank_of_typicalRankTwoFifthsConjecture` and
   `MaxCut.exists_rpow_le_optRank_of_typicalRankTwoFifthsConjecture`.

## Main declarations

* `MaxCut.integral_lowRankMax_wignerSignMatrix_le`,
  `MaxCut.measureReal_lowRankMax_wignerSignMatrix_div_gt_le`,
  `MaxCut.tendsto_lowRankMax_wignerSignMatrix_div_le`
* `MaxCut.lt_optRank_of_lowRankMax_lt`
* `MaxCut.exists_const_tendsto_optRank_ge`,
  `MaxCut.exists_const_tendsto_optRank_ge_forall_decidable`
* `MaxCut.TypicalRankTwoFifthsConjecture`, `MaxCut.typicalRankTwoFifthsConjecture_def`,
  `MaxCut.tendsto_log_optRank_div_log_ge_one_seventh`,
  `MaxCut.typicalRankTwoFifthsConjecture_iff_rpow`,
  `MaxCut.tendsto_rpow_le_optRank_of_typicalRankTwoFifthsConjecture`,
  `MaxCut.exists_rpow_le_optRank_of_typicalRankTwoFifthsConjecture`

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`
(lines 366–407 and 549–582):
* `\eqref{eq:rankbound}`: `MaxCut.integral_lowRankMax_wignerSignMatrix_le`,
  `MaxCut.measureReal_lowRankMax_wignerSignMatrix_div_gt_le`,
  `MaxCut.tendsto_lowRankMax_wignerSignMatrix_div_le`.
* `\label{thm:random}` (and lines 550–568): `MaxCut.lt_optRank_of_lowRankMax_lt`,
  `MaxCut.exists_const_tendsto_optRank_ge`,
  `MaxCut.exists_const_tendsto_optRank_ge_forall_decidable`.
* `\label{conj:typical}`: `MaxCut.TypicalRankTwoFifthsConjecture`,
  `MaxCut.typicalRankTwoFifthsConjecture_def`,
  `MaxCut.tendsto_log_optRank_div_log_ge_one_seventh`,
  `MaxCut.typicalRankTwoFifthsConjecture_iff_rpow`,
  `MaxCut.tendsto_rpow_le_optRank_of_typicalRankTwoFifthsConjecture`,
  `MaxCut.exists_rpow_le_optRank_of_typicalRankTwoFifthsConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Combined Low-Rank Bound (`\eqref{eq:rankbound}`) -/

section RankBound

/-- Expected low-rank elliptope maximum `(𝔼 M_r(W)) / n` on `G(n, 1/2)` combines Step 1
(Gaussian comparison) and Step 2 (Lindeberg invariance). -/
theorem integral_lowRankMax_wignerSignMatrix_le :
    ∃ C > 0, ∀ n r : ℕ, 2 ≤ n → 1 ≤ r →
      (∫ ω, lowRankMax (wignerSignMatrix n ω) r ∂gnpMeasure n) / n ≤
        2 * gaussianNormRatio r +
          C * (r * Real.sqrt (Real.log n / n) +
            ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨C₁, hC₁, hgauss⟩ := integral_lowRankMax_zeroDiagGoeMatrix_le
  obtain ⟨C₂, hC₂, hlind⟩ := abs_integral_lowRankMax_wignerSignMatrix_sub_gaussian_le
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun n r hn hr ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hgauss_nr := hgauss n r hn hr
  have hdiff_le :
      (∫ ω, lowRankMax (wignerSignMatrix n ω) r ∂gnpMeasure n) / n -
        (∫ g : PairIdx n → ℝ, lowRankMax (zeroDiagGoeMatrix n g) r
          ∂(Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1)) / n ≤
        C₂ * ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← sub_div]; exact (le_abs_self _).trans (hlind n r hn hr)
  have hterm1 : C₁ * (r : ℝ) * Real.sqrt (Real.log n / n) ≤
      max C₁ C₂ * ((r : ℝ) * Real.sqrt (Real.log n / n)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hterm2 : C₂ * ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) ≤
      max C₁ C₂ * (((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [mul_add]; linarith

/-- High-probability low-rank upper bound on `G(n, 1/2)` with polynomial failure probability at
most `n ^ (-D)` for any prescribed exponent `D > 0`. -/
theorem measureReal_lowRankMax_wignerSignMatrix_div_gt_le (D : ℝ) (hD : 0 < D) :
    ∃ C > 0, ∀ n r : ℕ, 2 ≤ n → 1 ≤ r →
      (gnpMeasure n).real
        {ω | 2 * gaussianNormRatio r +
            C * (r * Real.sqrt (Real.log n / n) +
              ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) <
          lowRankMax (wignerSignMatrix n ω) r / n} ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨C₀, hC₀, hint⟩ := integral_lowRankMax_wignerSignMatrix_le
  refine ⟨C₀ + 2 * Real.sqrt D, by positivity, fun n r hn hr ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  let t : ℝ := Real.sqrt (4 * D * Real.log n / n)
  have ht_sq : t ^ 2 = 4 * D * Real.log n / n :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD.le) hlog_nonneg) hn_pos.le)
  have ht_le : t ≤ 2 * Real.sqrt D * ((r : ℝ) * Real.sqrt (Real.log n / n)) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have ht_eq : t = 2 * Real.sqrt D * Real.sqrt (Real.log n / n) := by
      dsimp [t]; rw [mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), h4]
    rw [ht_eq]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by exact_mod_cast hr)) (by positivity)
  have hterm2_nonneg : 0 ≤ ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    positivity
  have hint_nr := hint n r hn hr
  have htail :=
    measureReal_lowRankMax_wignerSignMatrix_sub_integral_ge_le (r := r) (t := t) hn1
      (Real.sqrt_nonneg _)
  have hsub :
      {ω : GnpSample n |
        2 * gaussianNormRatio r +
            (C₀ + 2 * Real.sqrt D) * (r * Real.sqrt (Real.log n / n) +
              ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) <
          lowRankMax (wignerSignMatrix n ω) r / n} ⊆
      {ω : GnpSample n | n * t ≤ lowRankMax (wignerSignMatrix n ω) r -
        ∫ ω', lowRankMax (wignerSignMatrix n ω') r ∂gnpMeasure n} := by
    intro ω hω
    change 2 * gaussianNormRatio r + _ < lowRankMax (wignerSignMatrix n ω) r / n at hω
    change n * t ≤ lowRankMax (wignerSignMatrix n ω) r -
      ∫ ω', lowRankMax (wignerSignMatrix n ω') r ∂gnpMeasure n
    have hle_t : t ≤ 2 * Real.sqrt D * ((r : ℝ) * Real.sqrt (Real.log n / n) +
        ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) :=
      ht_le.trans (by gcongr; linarith)
    have hdiv_lt : (∫ ω', lowRankMax (wignerSignMatrix n ω') r ∂gnpMeasure n) / n + t <
        lowRankMax (wignerSignMatrix n ω) r / n := by linarith
    have hmul_lt := mul_lt_mul_of_pos_right hdiv_lt hn_pos
    rw [add_mul, div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at hmul_lt
    linarith
  have hexp_eq : Real.exp (-(n : ℝ) * t ^ 2 / 4) = (n : ℝ) ^ (-D) := by
    rw [ht_sq, show -(n : ℝ) * (4 * D * Real.log n / n) / 4 = Real.log n * (-D) by
      field_simp [hn_pos.ne'], ← Real.rpow_def_of_pos hn_pos]
  exact (measureReal_mono hsub).trans (htail.trans_eq hexp_eq)

/-- Asymptotic form of `\eqref{eq:rankbound}`: there is an absolute constant `C > 0` such that
for every deterministic sequence `r : ℕ → ℕ` eventually satisfying `1 ≤ r n ≤ √n`, the upper
bound holds with `gnpMeasure n`-probability tending to `1` as `n → ∞`. -/
theorem tendsto_lowRankMax_wignerSignMatrix_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ → ℕ,
      (∀ᶠ n in Filter.atTop, 1 ≤ r n ∧ (r n : ℝ) ≤ Real.sqrt n) →
      Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
        {ω : GnpSample n |
          lowRankMax (wignerSignMatrix n ω) (r n) / n ≤
            2 * gaussianNormRatio (r n) +
              C * ((r n : ℝ) * Real.sqrt (Real.log n / n) +
                ((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))})
        Filter.atTop (nhds 1) := by
  obtain ⟨C, hC, htail⟩ := measureReal_lowRankMax_wignerSignMatrix_div_gt_le 1 zero_lt_one
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have htend_lo : Filter.Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop 2, hr] with n hn hrn
  let S : Set (GnpSample n) := {ω |
    lowRankMax (wignerSignMatrix n ω) (r n) / n ≤
      2 * gaussianNormRatio (r n) +
        C * ((r n : ℝ) * Real.sqrt (Real.log n / n) +
          ((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))}
  have huniv : (1 : ℝ) ≤ (gnpMeasure n).real S + (gnpMeasure n).real Sᶜ := by
    calc (1 : ℝ) = (gnpMeasure n).real Set.univ := probReal_univ.symm
      _ ≤ (gnpMeasure n).real (S ∪ Sᶜ) := measureReal_mono fun _ _ ↦ em _
      _ ≤ (gnpMeasure n).real S + (gnpMeasure n).real Sᶜ := measureReal_union_le S Sᶜ
  have hcompl : (gnpMeasure n).real Sᶜ ≤ (n : ℝ)⁻¹ := by
    have hcompl_eq : Sᶜ = {ω : GnpSample n |
        2 * gaussianNormRatio (r n) +
          C * ((r n : ℝ) * Real.sqrt (Real.log n / n) +
            ((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) <
        lowRankMax (wignerSignMatrix n ω) (r n) / n} := by
      ext ω; simp [S, not_le]
    rw [hcompl_eq]; simpa [Real.rpow_neg_one] using htail n (r n) hn hrn.1
  linarith

end RankBound

/-! ### 2. Deterministic Objective-to-Rank Separation -/

section DeterministicSeparation

private lemma sdpObj_ofSimpleGraph_gnpGraph_eq {n : ℕ} (hn : 1 ≤ n) (ω : GnpSample n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.elliptope n) :
    (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).sdpObj X =
      (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
        (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).adj i j) +
        (1 / 8 : ℝ) * (n + Real.sqrt n * normalizedCutObj n ω X) := by
  let G := WeightedGraph.ofSimpleGraph (gnpGraph n ω)
  have hstd : X.IsStandardized := Matrix.isStandardized_of_mem_elliptope hX
  rw [G.sdpObj_eq_totalWeight_sub hstd]
  have hadj :
      ∑ i : Fin n, ∑ j : Fin n, G.adj i j * X i j =
        -(1 / 2 : ℝ) * (n + Real.sqrt n * normalizedCutObj n ω X) := by
    simpa [G, WeightedGraph.ofSimpleGraph_adj] using
      sum_adj_mul_eq_neg_sqrt_mul_normalizedCutObj hn ω hstd
  rw [hadj]
  ring

/-- Deterministic separation criterion: for `1 ≤ n`, if a feasible correlation matrix
`X ∈ Matrix.elliptope n` achieves `lowRankMax (wignerSignMatrix n ω) r < normalizedCutObj n ω X`,
then every optimal solution of the Max-Cut SDP for `gnpGraph n ω` has rank strictly greater than
`r`. -/
theorem lt_optRank_of_lowRankMax_lt {n : ℕ} (hn : 1 ≤ n) (ω : GnpSample n) (r : ℕ)
    (hcomp : ∃ X ∈ Matrix.elliptope n,
      lowRankMax (wignerSignMatrix n ω) r < normalizedCutObj n ω X) :
    r < (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank := by
  rcases hcomp with ⟨X, hX_ell, hlt⟩
  let G := WeightedGraph.ofSimpleGraph (gnpGraph n ω)
  obtain ⟨Xopt, hXopt_face, hXopt_rk⟩ := G.optRank_mem_rank_image
  by_contra hnot
  have hle_rk : Xopt.rank ≤ r := hXopt_rk.trans_le (Nat.not_lt.mp hnot)
  have hXopt_ell : Xopt ∈ Matrix.elliptope n := G.optFace_subset_elliptope hXopt_face
  have hcut_lt : normalizedCutObj n ω Xopt < normalizedCutObj n ω X :=
    calc normalizedCutObj n ω Xopt
        ≤ ∑ i : Fin n, ∑ j : Fin n, wignerSignMatrix n ω i j * Xopt i j :=
          normalizedCutObj_le_trace ω (Matrix.posSemidef_of_mem_elliptope hXopt_ell)
      _ ≤ lowRankMax (wignerSignMatrix n ω) r :=
          trace_mul_le_lowRankMax (wignerSignMatrix n ω) hXopt_ell hle_rk
      _ < normalizedCutObj n ω X := hlt
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsdp_lt : G.sdpObj Xopt < G.sdpObj X := by
    rw [sdpObj_ofSimpleGraph_gnpGraph_eq hn ω hXopt_ell,
      sdpObj_ofSimpleGraph_gnpGraph_eq hn ω hX_ell]
    nlinarith
  have hsdp_le : G.sdpObj X ≤ G.sdpObj Xopt :=
    (G.sdpObj_le_sdpVal hX_ell).trans_eq hXopt_face.2.symm
  linarith

end DeterministicSeparation

/-! ### 3. Main Random Graph Rank Lower Bound -/

section MainTheorem

private lemma tendsto_rpow_rank_threshold_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ c * (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7))
      Filter.atTop Filter.atTop := by
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound zero_lt_one
  have hbase : Filter.Tendsto (fun x : ℝ ↦ c * x ^ ((1 : ℝ) / 14)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 14)).const_mul_atTop hc
  refine tendsto_atTop_mono' Filter.atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (3 : ℝ), ho] with x hx3 hlog_le
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_ub : Real.log x ≤ x ^ ((1 : ℝ) / 6) := by
    simpa [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] using hlog_le
  have hlog3 : (Real.log x) ^ 3 ≤ x ^ ((1 : ℝ) / 2) := by
    calc (Real.log x) ^ 3 ≤ (x ^ ((1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_ub 3
      _ = x ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hdiv : x ^ ((1 : ℝ) / 2) ≤ x / (Real.log x) ^ 3 := by
    have hsqrt_id : x ^ ((1 : ℝ) / 2) = x / x ^ ((1 : ℝ) / 2) := by
      have hmul : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
        rw [← Real.rpow_add hx0]; norm_num
      exact (eq_div_iff (Real.rpow_pos_of_pos hx0 _).ne').mpr hmul
    rw [hsqrt_id]; exact div_le_div_of_nonneg_left hx0.le (pow_pos hlog_pos 3) hlog3
  have hrpow : x ^ ((1 : ℝ) / 14) ≤ (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7) := by
    have h14 : x ^ ((1 : ℝ) / 14) = (x ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 7) := by
      rw [← Real.rpow_mul hx0.le]; norm_num
    rw [h14]; exact Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hdiv (by norm_num)
  exact mul_le_mul_of_nonneg_left hrpow hc.le

private lemma tendsto_rank_threshold_sq_mul_sqrt_log_div_zero (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto
      (fun x : ℝ ↦ (c * (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7)) ^ 2 *
        Real.sqrt (Real.log x / x))
      Filter.atTop (nhds 0) := by
  have htend_log :=
    (isLittleO_log_rpow_rpow_atTop ((1 : ℝ) / 2)
      (by norm_num : (0 : ℝ) < 3 / 14)).tendsto_div_nhds_zero
  have htend_ub :
      Filter.Tendsto
        (fun x : ℝ ↦ c ^ 2 * ((Real.log x) ^ ((1 : ℝ) / 2) / x ^ ((3 : ℝ) / 14)))
        Filter.atTop (nhds 0) := by
    simpa using htend_log.const_mul (c ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hx0 : 0 < x := by linarith
    have hexp_lt : Real.exp 1 < x :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hx3
    have hlog1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hexp_lt.le
      simpa using h
    have hlog3 : 1 ≤ (Real.log x) ^ 3 := one_le_pow₀ hlog1
    have hdiv_le : x / (Real.log x) ^ 3 ≤ x := div_le_self hx0.le hlog3
    have hrpow_le : (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7) ≤ x ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow (div_nonneg hx0.le (by positivity)) hdiv_le (by norm_num)
    have hsq_le : (c * (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7)) ^ 2 ≤
        (c * x ^ ((1 : ℝ) / 7)) ^ 2 := by
      gcongr
    have hsqrt_eq : Real.sqrt (Real.log x / x) =
        (Real.log x) ^ ((1 : ℝ) / 2) / x ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_div (by linarith), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    calc (c * (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7)) ^ 2 * Real.sqrt (Real.log x / x)
        ≤ (c * x ^ ((1 : ℝ) / 7)) ^ 2 * Real.sqrt (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
      _ = c ^ 2 * ((x ^ ((1 : ℝ) / 7)) ^ 2 *
            ((Real.log x) ^ ((1 : ℝ) / 2) / x ^ ((1 : ℝ) / 2))) := by
          rw [hsqrt_eq]; ring
      _ = c ^ 2 * ((Real.log x) ^ ((1 : ℝ) / 2) / x ^ ((3 : ℝ) / 14)) := by
          congr 1
          have h27 : (x ^ ((1 : ℝ) / 7)) ^ 2 = x ^ ((2 : ℝ) / 7) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
          have hpow_diff : x ^ ((2 : ℝ) / 7) / x ^ ((1 : ℝ) / 2) = (x ^ ((3 : ℝ) / 14))⁻¹ := by
            have hadd : x ^ ((2 : ℝ) / 7) * x ^ ((3 : ℝ) / 14) = x ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_add hx0]; congr 1; norm_num
            rw [div_eq_iff (Real.rpow_pos_of_pos hx0 _).ne',
              eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos hx0 _).ne', mul_comm, hadd]
          rw [h27, mul_div_assoc', ← div_mul_eq_mul_div, hpow_diff, inv_mul_eq_div]

private lemma tendsto_rank_threshold_mul_rpow_neg_fifth_zero (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto
      (fun x : ℝ ↦ c * (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7) * x ^ (-(1 : ℝ) / 5))
      Filter.atTop (nhds 0) := by
  have htend_neg : Filter.Tendsto (fun x : ℝ ↦ c * x ^ (-(2 : ℝ) / 35)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 35)
    simpa [neg_div] using h.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_neg ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hx0 : 0 < x := by linarith
    have hexp_lt : Real.exp 1 < x :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le hx3
    have hlog1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hexp_lt.le
      simpa using h
    have hdiv_le : x / (Real.log x) ^ 3 ≤ x := div_le_self hx0.le (one_le_pow₀ hlog1)
    have hrpow_le : (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7) ≤ x ^ ((1 : ℝ) / 7) :=
      Real.rpow_le_rpow (div_nonneg hx0.le (by positivity)) hdiv_le (by norm_num)
    calc c * (x / (Real.log x) ^ 3) ^ ((1 : ℝ) / 7) * x ^ (-(1 : ℝ) / 5)
        ≤ c * x ^ ((1 : ℝ) / 7) * x ^ (-(1 : ℝ) / 5) := by gcongr
      _ = c * (x ^ ((1 : ℝ) / 7) * x ^ (-(1 : ℝ) / 5)) := by ring
      _ = c * x ^ (-(2 : ℝ) / 35) := by
          rw [← Real.rpow_add hx0]; congr 2; norm_num

private lemma rank_threshold_three_fourths_le {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 < c) :
    let u : ℝ := c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7)
    u * (u * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4) = c ^ ((7 : ℝ) / 4) := by
  intro u
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hu_pos : 0 < u := by positivity
  have hu_split : u * u ^ ((3 : ℝ) / 4) = u ^ ((7 : ℝ) / 4) := by
    conv_lhs => lhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu_pos]
    norm_num
  have hpow74 : u ^ ((7 : ℝ) / 4) =
      c ^ ((7 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (Real.log n) ^ ((3 : ℝ) / 4)) := by
    dsimp only [u]
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (by positivity),
      show (1 : ℝ) / 7 * (7 / 4) = 1 / 4 by norm_num,
      Real.div_rpow hn_pos.le (by positivity), ← Real.rpow_natCast (Real.log n) 3,
      ← Real.rpow_mul hlog_pos.le]
    norm_num
  rw [Real.mul_rpow hu_pos.le hlog_pos.le, ← mul_assoc, hu_split, hpow74]
  have hn14 : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hl34 : (Real.log n) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
  field_simp

private lemma rank_threshold_gap_lt {n r : ℕ} {C_g C₁ C₀ : ℝ}
    (hr_pos : (0 : ℝ) < r)
    (hgauss : 2 * gaussianNormRatio r ≤ 2 - 1 / (2 * (r : ℝ)) + C_g / (r : ℝ) ^ 2)
    (h1 : C_g / (r : ℝ) < 1 / 16)
    (h2 : C₁ * ((r : ℝ) ^ 2 * Real.sqrt (Real.log n / n)) < 1 / 16)
    (h3 : C₀ * ((r : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 5)) < 1 / 16)
    (h4 : C₁ * ((r : ℝ) * (((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
      1 / 16) :
    2 * gaussianNormRatio r +
        C₁ * ((r : ℝ) * Real.sqrt (Real.log n / n) +
          ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) <
      2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) := by
  have hmul_lt :
      (r : ℝ) * (2 * gaussianNormRatio r +
          C₁ * ((r : ℝ) * Real.sqrt (Real.log n / n) +
            ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))) <
        (r : ℝ) * (2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5)) := by
    have hg : (r : ℝ) * (2 * gaussianNormRatio r) ≤
        2 * (r : ℝ) - 1 / 2 + C_g / (r : ℝ) := by
      calc (r : ℝ) * (2 * gaussianNormRatio r)
          ≤ (r : ℝ) * (2 - 1 / (2 * (r : ℝ)) + C_g / (r : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hgauss hr_pos.le
        _ = 2 * (r : ℝ) - 1 / 2 + C_g / (r : ℝ) := by field_simp [hr_pos.ne']
    have ha :
        (r : ℝ) * (C₁ * ((r : ℝ) * Real.sqrt (Real.log n / n) +
          ((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))) =
        C₁ * ((r : ℝ) ^ 2 * Real.sqrt (Real.log n / n)) +
          C₁ * ((r : ℝ) * (((r : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))) := by
      ring
    have hb : (r : ℝ) * (2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5)) =
        2 * (r : ℝ) - C₀ * ((r : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 5)) := by
      ring
    rw [mul_add, ha, hb]
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt hr_pos.le

private lemma measureReal_ge_one_sub_two_inv_of_cover {n : ℕ}
    {Target A_bad B_bad : Set (GnpSample n)}
    (hcover : Set.univ ⊆ Target ∪ (A_bad ∪ B_bad))
    (hA : (gnpMeasure n).real A_bad ≤ (n : ℝ)⁻¹)
    (hB : (gnpMeasure n).real B_bad ≤ (n : ℝ)⁻¹) :
    1 - 2 * (n : ℝ)⁻¹ ≤ (gnpMeasure n).real Target := by
  have huniv : (1 : ℝ) ≤ (gnpMeasure n).real Target +
      ((gnpMeasure n).real A_bad + (gnpMeasure n).real B_bad) := by
    calc (1 : ℝ) = (gnpMeasure n).real Set.univ := probReal_univ.symm
      _ ≤ (gnpMeasure n).real (Target ∪ (A_bad ∪ B_bad)) := measureReal_mono hcover
      _ ≤ (gnpMeasure n).real Target + (gnpMeasure n).real (A_bad ∪ B_bad) :=
          measureReal_union_le _ _
      _ ≤ _ := by gcongr; exact measureReal_union_le _ _
  linarith

/-- **Random-graph Max-Cut SDP rank lower bound**: there exists an absolute
constant `c > 0` such that, for `G ~ G(n, 1/2)`,
`ρ(G) ≥ c (n / (log n)^3)^(1/7)` holds with probability tending to `1` as `n → ∞`. -/
theorem exists_const_tendsto_optRank_ge :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
        {ω : GnpSample n |
          c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7) ≤
            ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ)})
        Filter.atTop (nhds 1) := by
  obtain ⟨C_g, _, h_asymp⟩ := two_mul_gaussianNormRatio_sub_asymp
  obtain ⟨C₁, hC₁, h_rank⟩ := measureReal_lowRankMax_wignerSignMatrix_div_gt_le 1 zero_lt_one
  obtain ⟨C₀, _, h_spec⟩ := exists_const_spectralCompetitor_lower_bound
  obtain ⟨N_spec, hN_spec⟩ := h_spec 1 zero_lt_one
  let c : ℝ := (1 / (16 * C₁)) ^ ((4 : ℝ) / 7)
  have hc : 0 < c := by positivity
  have hc74 : C₁ * c ^ ((7 : ℝ) / 4) = 1 / 16 := by
    have hpow : c ^ ((7 : ℝ) / 4) = 1 / (16 * C₁) := by
      dsimp only [c]
      rw [← Real.rpow_mul (by positivity), show (4 : ℝ) / 7 * (7 / 4) = 1 by norm_num,
        Real.rpow_one]
    rw [hpow]; field_simp
  let f : ℕ → ℝ := fun n ↦ c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7)
  let r : ℕ → ℕ := fun n ↦ Nat.floor (f n)
  have hf_atTop : Filter.Tendsto f Filter.atTop Filter.atTop :=
    (tendsto_rpow_rank_threshold_atTop hc).comp tendsto_natCast_atTop_atTop
  have hr_atTop : Filter.Tendsto (fun n : ℕ ↦ (r n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    exact fun B ↦ (hf_atTop.eventually_ge_atTop (B + 1)).mono fun n hnB ↦ by
      linarith [Nat.lt_floor_add_one (f n)]
  have herr1_t : Filter.Tendsto (fun n : ℕ ↦ C_g / (r n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := C_g)).div_atTop hr_atTop
  have herr2_t : Filter.Tendsto (fun n : ℕ ↦ C₁ * ((f n) ^ 2 * Real.sqrt (Real.log n / n)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, f] using ((tendsto_rank_threshold_sq_mul_sqrt_log_div_zero c hc).comp
      tendsto_natCast_atTop_atTop).const_mul C₁
  have herr3_t : Filter.Tendsto (fun n : ℕ ↦ C₀ * (f n * (n : ℝ) ^ (-(1 : ℝ) / 5)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, f] using ((tendsto_rank_threshold_mul_rpow_neg_fifth_zero c hc).comp
      tendsto_natCast_atTop_atTop).const_mul C₀
  have htend_lo : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine ⟨c, hc, tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)⟩
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop N_spec,
    hf_atTop.eventually_ge_atTop 1,
    herr1_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16),
    herr2_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16),
    herr3_t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16)]
    with n hn3 hnN hf1 herr1 herr2 herr3
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr1 : 1 ≤ r n := (Nat.one_le_floor_iff _).mpr hf1
  have hr_pos : (0 : ℝ) < r n := by exact_mod_cast hr1
  have hr_le_f : (r n : ℝ) ≤ f n := Nat.floor_le (by positivity)
  have hgauss_le :
      2 * gaussianNormRatio (r n) ≤ 2 - 1 / (2 * (r n : ℝ)) + C_g / (r n : ℝ) ^ 2 := by
    linarith [(abs_le.mp (h_asymp (r n) hr1)).2]
  have herr2_r : C₁ * ((r n : ℝ) ^ 2 * Real.sqrt (Real.log n / n)) < 1 / 16 :=
    (show C₁ * ((r n : ℝ) ^ 2 * Real.sqrt (Real.log n / n)) ≤
      C₁ * ((f n) ^ 2 * Real.sqrt (Real.log n / n)) by gcongr).trans_lt herr2
  have herr3_r : C₀ * ((r n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 5)) < 1 / 16 :=
    (show C₀ * ((r n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 5)) ≤
      C₀ * (f n * (n : ℝ) ^ (-(1 : ℝ) / 5)) by gcongr).trans_lt herr3
  have herr4_r :
      C₁ * ((r n : ℝ) * (((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4))) ≤
        1 / 16 := by
    have hle1 :
        (r n : ℝ) * (((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
          f n * ((f n * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
    have hle2 : f n * ((f n * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) =
        c ^ ((7 : ℝ) / 4) := by
      simpa [f, mul_div_assoc] using rank_threshold_three_fourths_le hn3 hc
    calc C₁ * ((r n : ℝ) * (((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)))
        ≤ C₁ * c ^ ((7 : ℝ) / 4) := by rw [← hle2]; exact mul_le_mul_of_nonneg_left hle1 hC₁.le
      _ = 1 / 16 := hc74
  have hsep := rank_threshold_gap_lt hr_pos hgauss_le herr1 herr2_r herr3_r herr4_r
  let A_bad : Set (GnpSample n) := {ω |
    2 * gaussianNormRatio (r n) +
      C₁ * ((r n : ℝ) * Real.sqrt (Real.log n / n) +
        ((r n : ℝ) * Real.log n) ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((1 : ℝ) / 4)) <
    lowRankMax (wignerSignMatrix n ω) (r n) / n}
  let B_bad : Set (GnpSample n) := {ω | ¬ (∃ X ∈ Matrix.elliptope n,
    2 - C₀ * (n : ℝ) ^ (-(1 : ℝ) / 5) ≤ normalizedCutObj n ω X / n)}
  let Target : Set (GnpSample n) := {ω |
    f n ≤ ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ)}
  have hcover : Set.univ ⊆ Target ∪ (A_bad ∪ B_bad) := by
    intro ω _
    by_cases hA : ω ∈ A_bad
    · exact Or.inr (Or.inl hA)
    · by_cases hB : ω ∈ B_bad
      · exact Or.inr (Or.inr hB)
      · refine Or.inl ?_
        obtain ⟨X, hX_ell, hX_lb⟩ := not_not.mp hB
        have hlt_div : lowRankMax (wignerSignMatrix n ω) (r n) / n < normalizedCutObj n ω X / n :=
          (not_lt.mp hA).trans_lt (hsep.trans_le hX_lb)
        have hlt_rk : r n < (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank :=
          lt_optRank_of_lowRankMax_lt hn1 ω (r n)
            ⟨X, hX_ell, (div_lt_div_iff_of_pos_right hn_pos).mp hlt_div⟩
        have hfloor : f n < (r n : ℝ) + 1 := Nat.lt_floor_add_one (f n)
        have hr_succ : (r n : ℝ) + 1 ≤
            ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) := by
          exact_mod_cast hlt_rk
        exact hfloor.le.trans hr_succ
  exact measureReal_ge_one_sub_two_inv_of_cover hcover
    (by simpa [A_bad, Real.rpow_neg_one] using h_rank n (r n) hn2 hr1)
    (by simpa [B_bad, Real.rpow_neg_one] using hN_spec n hnN)

/-- Decidability-invariant variant of `exists_const_tendsto_optRank_ge` quantified over arbitrary
`DecidableRel (gnpGraph n ω).Adj` instances. -/
theorem exists_const_tendsto_optRank_ge_forall_decidable :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
        {ω : GnpSample n | ∀ [d : DecidableRel (gnpGraph n ω).Adj],
          c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7) ≤
            ((@WeightedGraph.ofSimpleGraph (Fin n) (gnpGraph n ω) d).optRank : ℝ)})
        Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, htend⟩ := exists_const_tendsto_optRank_ge
  refine ⟨c, hc, ?_⟩
  have hcongr : ∀ (n : ℕ),
      (gnpMeasure n).real
        {ω : GnpSample n | ∀ [d : DecidableRel (gnpGraph n ω).Adj],
          c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7) ≤
            ((@WeightedGraph.ofSimpleGraph (Fin n) (gnpGraph n ω) d).optRank : ℝ)} =
      (gnpMeasure n).real
        {ω : GnpSample n |
          c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7) ≤
            ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ)} := by
    intro n; congr 1; ext ω
    exact ⟨fun h ↦ @h (instDecidableRelGnpGraphAdj n ω), fun h d ↦ by
      rw [WeightedGraph.ofSimpleGraph_congr_decidable (gnpGraph n ω) d
        (instDecidableRelGnpGraphAdj n ω)]
      exact h⟩
  simpa only [hcongr] using htend

end MainTheorem

/-! ### 4. Typical-Rank Conjecture -/

section TypicalRankConjecture

/-- Conjecture asserting that the optimal Max-Cut SDP rank `ρ(G)` of `G ~ G(n, 1/2)` satisfies
`log ρ(G) / log n → 2 / 5` in probability as `n → ∞`. -/
def TypicalRankTwoFifthsConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
      {ω : GnpSample n |
        ε < |Real.log ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) /
          Real.log (n : ℝ) - (2 / 5 : ℝ)|})
      Filter.atTop (nhds 0)

/-- Definitional characterization of `MaxCut.TypicalRankTwoFifthsConjecture`. -/
theorem typicalRankTwoFifthsConjecture_def :
    TypicalRankTwoFifthsConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
          {ω : GnpSample n |
            ε < |Real.log ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) /
              Real.log (n : ℝ) - (2 / 5 : ℝ)|})
          Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Unconditional `1 / 7` asymptotic log-ratio lower bound derived from
`exists_const_tendsto_optRank_ge`: for every `ε > 0`,
`1 / 7 - ε ≤ log ρ(G) / log n` holds with `gnpMeasure n`-probability tending to `1`. -/
theorem tendsto_log_optRank_div_log_ge_one_seventh (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
      {ω : GnpSample n |
        (1 / 7 : ℝ) - ε ≤
          Real.log ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) /
            Real.log (n : ℝ)})
      Filter.atTop (nhds 1) := by
  obtain ⟨c, hc, htend⟩ := exists_const_tendsto_optRank_ge
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc_div :
      Filter.Tendsto (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := Real.log c)).div_atTop hlog_atTop
  have hloglog_div :
      Filter.Tendsto (fun n : ℕ ↦ (3 / 7 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ ↦ Real.log u / u) Filter.atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    simpa using (h0.comp hlog_atTop).const_mul (3 / 7 : ℝ)
  have herr_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.log c / Real.log (n : ℝ) -
          (3 / 7 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using hc_div.sub hloglog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop 3,
    herr_tendsto.eventually (Ioi_mem_nhds (by linarith : -ε < (0 : ℝ)))] with n hn3 herr_gt
  refine measureReal_mono fun ω hω ↦ ?_
  change c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7) ≤
    ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) at hω
  change (1 / 7 : ℝ) - ε ≤
    Real.log ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) / Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_lt : Real.exp 1 < (n : ℝ) :=
    (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
      (by exact_mod_cast hn3)
  have hlog1 : 1 < Real.log (n : ℝ) := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hthr_pos : 0 < c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7) := by positivity
  have hlog_le := Real.log_le_log hthr_pos hω
  have hlog_lhs :
      Real.log (c * ((n : ℝ) / (Real.log n) ^ 3) ^ ((1 : ℝ) / 7)) =
        Real.log c + (1 / 7 : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ))) := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_div hn_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [hlog_lhs] at hlog_le
  have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
  have hdiv_lhs :
      (Real.log c + (1 / 7 : ℝ) * (Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)))) /
          Real.log (n : ℝ) =
        (1 / 7 : ℝ) + (Real.log c / Real.log (n : ℝ) -
          (3 / 7 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by
    field_simp [hlog_pos.ne']; ring
  rw [hdiv_lhs] at hdiv; linarith

/-- Conditional equivalence characterizing `TypicalRankTwoFifthsConjecture` by two-sided
polynomial bounds `n^(2/5 - ε) ≤ ρ(G) ≤ n^(2/5 + ε)` with probability tending to `1`. -/
theorem typicalRankTwoFifthsConjecture_iff_rpow :
    TypicalRankTwoFifthsConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
          {ω : GnpSample n |
            (n : ℝ) ^ ((2 / 5 : ℝ) - ε) ≤
              ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) ∧
            ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) ≤
              (n : ℝ) ^ ((2 / 5 : ℝ) + ε)})
          Filter.atTop (nhds 1) := by
  have heq_compl : ∀ (ε : ℝ) {n : ℕ}, 2 ≤ n →
      {ω : GnpSample n |
        (n : ℝ) ^ ((2 / 5 : ℝ) - ε) ≤
          ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) ∧
        ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) ≤
          (n : ℝ) ^ ((2 / 5 : ℝ) + ε)} =
      ({ω : GnpSample n |
        ε < |Real.log ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) /
          Real.log (n : ℝ) - (2 / 5 : ℝ)|})ᶜ := by
    intro ε n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : 1 ≤ n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    let R : ℝ := ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ)
    have hR_pos : 0 < R := by
      have hR1 : 1 ≤ (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank :=
        (WeightedGraph.ofSimpleGraph (gnpGraph n ω)).one_le_optRank hn1
      exact lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hR1)
    change (n : ℝ) ^ ((2 / 5 : ℝ) - ε) ≤ R ∧ R ≤ (n : ℝ) ^ ((2 / 5 : ℝ) + ε) ↔
      |Real.log R / Real.log (n : ℝ) - (2 / 5 : ℝ)| ≤ ε
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos, abs_le]
    have hlog_iff : ∀ a : ℝ,
        Real.exp (Real.log (n : ℝ) * a) ≤ R ↔ a ≤ Real.log R / Real.log (n : ℝ) := fun a ↦ by
      conv_lhs => rhs; rw [← Real.exp_log hR_pos]
      rw [Real.exp_le_exp, le_div_iff₀ hlog_pos, mul_comm]
    have hlog_iff' : ∀ b : ℝ,
        R ≤ Real.exp (Real.log (n : ℝ) * b) ↔ Real.log R / Real.log (n : ℝ) ≤ b := fun b ↦ by
      conv_lhs => lhs; rw [← Real.exp_log hR_pos]
      rw [Real.exp_le_exp, div_le_iff₀ hlog_pos, mul_comm]
    rw [hlog_iff, hlog_iff']
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmeas : ∀ (n : ℕ) (S : Set (GnpSample n)), MeasurableSet S := fun _ _ ↦ .of_discrete
  constructor
  · intro hconj ε hε
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (gnpMeasure n).real
        {ω : GnpSample n |
          ε < |Real.log ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) /
            Real.log (n : ℝ) - (2 / 5 : ℝ)|})
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hconj ε hε)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [heq_compl ε hn, probReal_compl_eq_one_sub (hmeas n _)]
  · intro hrpow ε hε
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 - (gnpMeasure n).real
        {ω : GnpSample n |
          (n : ℝ) ^ ((2 / 5 : ℝ) - ε) ≤
            ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) ∧
          ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ) ≤
            (n : ℝ) ^ ((2 / 5 : ℝ) + ε)})
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hrpow ε hε)
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [heq_compl ε hn, probReal_compl_eq_one_sub (hmeas n _)]
    ring

/-- Under `TypicalRankTwoFifthsConjecture`, for every exponent `a < 2 / 5`, `n ^ a ≤ ρ(G)` holds
with `gnpMeasure n`-probability tending to `1` as `n → ∞`. -/
theorem tendsto_rpow_le_optRank_of_typicalRankTwoFifthsConjecture
    (hconj : TypicalRankTwoFifthsConjecture) {a : ℝ} (ha : a < (2 / 5 : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
      {ω : GnpSample n |
        (n : ℝ) ^ a ≤ ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ)})
      Filter.atTop (nhds 1) := by
  have hε : 0 < (2 / 5 : ℝ) - a := sub_pos.mpr ha
  have htwo := (typicalRankTwoFifthsConjecture_iff_rpow.mp hconj) ((2 / 5 : ℝ) - a) hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htwo tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards with n
  refine measureReal_mono fun ω hω ↦ ?_
  simpa [sub_sub_cancel] using hω.1

/-- Under `TypicalRankTwoFifthsConjecture`, there exists an exponent `α ∈ (1 / 7, 2 / 5)` such
that `n ^ α ≤ ρ(G)` holds with `gnpMeasure n`-probability tending to `1` as `n → ∞`. -/
theorem exists_rpow_le_optRank_of_typicalRankTwoFifthsConjecture
    (hconj : TypicalRankTwoFifthsConjecture) :
    ∃ α : ℝ, (1 / 7 : ℝ) < α ∧ α < (2 / 5 : ℝ) ∧
      Filter.Tendsto (fun n : ℕ ↦ (gnpMeasure n).real
        {ω : GnpSample n |
          (n : ℝ) ^ α ≤ ((WeightedGraph.ofSimpleGraph (gnpGraph n ω)).optRank : ℝ)})
        Filter.atTop (nhds 1) :=
  ⟨1 / 3, by norm_num, by norm_num,
    tendsto_rpow_le_optRank_of_typicalRankTwoFifthsConjecture hconj (by norm_num)⟩

end TypicalRankConjecture

end

end MaxCut

