module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import Papers.arxiv_2603_11002.HopfSlices
public import Papers.arxiv_2603_11002.WashoutGAS

import Mathlib.Analysis.ODE.Gronwall

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies

Compiling, `sorry`-free counterexamples on the paper's genuine carriers (`ChemostatParams`,
`chemostatField`, `chemostatPlanarField`, `chemostatSimplexM`, `IsPositiveEquilibrium`,
`chemostatJacobian`, `isoclineFnOne`, `isoclineFnTwo`, `monodMutualismGrowth`,
`paperGrowthOne`, `paperGrowthTwo`, `IsGlobalForwardODESol`) under all standing and local
hypotheses of `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`).

## Main declarations

- `erratum_nonstrict_threshold_single_root`
- `erratum_lemFi_endpoint_not_in_interior`
- `erratum_sec3_three_real_eigenvalues_above_lp`
- `erratum_sec3_hopf_transversality_sign`
- `erratum_sec4_regionII_not_invariant`
- `erratum_sec5_swapped_isocline_args`
- `erratum_sec6_d023_lp_threshold`
- `erratum_appendixA_isoclineDeriv_denom`

## Source correspondence & errata

- Preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`).
- `\label{LemFi}` (line 309) and Appendix A Proposition 1 (line 1739):
  `erratum_nonstrict_threshold_single_root` shows that non-strict `\eqref{CondExis_xji}` allows the
  two boundary roots to coalesce into a singleton `{1}`.
- `\label{LemFi}` (lines 322–324, 345): `erratum_lemFi_endpoint_not_in_interior` shows that at the
  boundary roots `x₂₁ < x₂₂`, `(F₁(x₂ᵢ), x₂ᵢ) = (0, x₂ᵢ)` lies on the coordinate boundary rather
  than in `interior (chemostatSimplexM P)`.
- `\label{SectionHopfBif}` (line 618): `erratum_sec3_three_real_eigenvalues_above_lp` shows that
  above `σ₁` at `D = 1 / 5` (`S_in = monodBranchSin (1 / 5) 1 (17 / 10) (33 / 50)`), the Jacobian at
  the lower-substrate equilibrium `ℰ₁*` has three distinct real eigenvalues rather than a complex
  conjugate pair.
- `\label{SectionHopfBif}` (line 626): `erratum_sec3_hopf_transversality_sign` shows that at the
  critical Hopf threshold `σ₆ ∈ (3.2381, 3.2382)` for `D = 1 / 5`, every differentiable complex
  eigenvalue real-part branch satisfies `deriv μ σ₆ < 0` (`∂μ/∂S_in(σ₆) < 0`, since `ℰ₁*`
  stabilizes as `S_in` increases), refuting the sign `∂μ/∂S_in(σ₆) > 0` written on line 626.
- Section 4 Proposition proof (lines 781–784): `erratum_sec4_regionII_not_invariant` exhibits an
  interior trajectory starting in region `II` (`x₁' < 0, x₂' < 0`) that enters region `III`
  (`x₁' > 0, x₂' < 0`) at a positive time `τ > 0`.
- `\label{Eqs3SNProof}` (lines 878, 884): `erratum_sec5_swapped_isocline_args` shows that at the
  mortality-free saddle-node point for `D = 1 / 5`, the true tangency system holds while the
  swapped equation `x₂* = F₁(x₁*)` fails.
- Table 3 (`\label{Tab-DB22-23}`, line 1668): `erratum_sec6_d023_lp_threshold` shows that at
  `D = 0.23`, the true limit-point threshold lies in `(2.687, 2.688)`, so `S_in = 2.736` yields
  two distinct non-degenerate coexistence equilibria rather than `ℰ₁* = ℰ₂*`.
- Appendix A Proposition 2 proof (line 1787): `erratum_appendixA_isoclineDeriv_denom` shows that
  for `D = 1 / 5 ≠ 1`, `F₁'(x₂)` differs from the printed expression having `D₁` instead of
  `θ₁ = D₁ / D` in its denominator.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Function Metric ODE Polynomial Real Set Topology

private lemma isoclineFnOne_eq_zero_of_lt {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) {x₂ : ℝ} (hx₂ : 0 ≤ x₂)
    (hlt : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂ <
      P.removalRateOne) :
    isoclineFnOne P f₁ x₂ = 0 := by
  have hemp : {x₁ : ℝ | P.HasPosRates ∧
      x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      x₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc - P.removalRateTwo * x₂) / P.removalRateOne) ∧
      f₁ (equilibriumSubstrate P x₁ x₂, x₂) = P.removalRateOne} = ∅ := by
    ext x₁
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hx₁_mem, hx₁_eq⟩
    have hmul : x₁ * P.removalRateOne < P.dilutionRate * P.feedConc - P.removalRateTwo * x₂ :=
      (lt_div_iff₀ hP.removalRateOne_pos).mp hx₁_mem.2
    have hsub_pos : 0 < equilibriumSubstrate P x₁ x₂ := by
      rw [equilibriumSubstrate_def]
      have hd : P.dilutionRate ≠ 0 := hP.dilutionRate_pos.ne'
      have hdiv : (P.removalRateOne / P.dilutionRate) * x₁ +
          (P.removalRateTwo / P.dilutionRate) * x₂ < P.feedConc := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hP.dilutionRate_pos]
        linarith
      linarith
    have hsub_le : equilibriumSubstrate P x₁ x₂ ≤
        P.feedConc - (P.removalRateTwo / P.dilutionRate) * x₂ := by
      rw [equilibriumSubstrate_def]
      linarith [mul_nonneg (div_pos hP.removalRateOne_pos hP.dilutionRate_pos).le hx₁_mem.1]
    have hle := hf₁.monotoneOn_fst hx₂ hsub_pos.le (hsub_pos.le.trans hsub_le) hsub_le
    change f₁ (equilibriumSubstrate P x₁ x₂, x₂) ≤
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo f₁ x₂ at hle
    linarith
  rw [isoclineFnOne_def, hemp, Real.sInf_empty]

/-- Under a non-strict boundary growth threshold `max φ ≤ D₁` attained at equality, two distinct
boundary roots can coalesce into a singleton root set `{1}` for `monodMutualismGrowth 4 1 1` and
`ChemostatParams.noMortality 2 1`. -/
theorem erratum_nonstrict_threshold_single_root :
    let f := monodMutualismGrowth 4 1 1
    let P := ChemostatParams.noMortality 2 1
    P.HasPosRates ∧
      IsObligateMutualismGrowth f ∧
      HasAtMostTwoBoundaryRoots 2 1 1 1 f ∧
      HasBoundaryGrowthThreshold 2 1 1 1 f ∧
      ¬ HasStrictBoundaryGrowthThreshold 2 1 1 1 f ∧
      {x ∈ Ioo (0 : ℝ) (1 * 2 / 1) | boundaryGrowthProfile 2 1 1 f x = 1} = {1} := by
  have hP : (ChemostatParams.noMortality 2 1).HasPosRates := by
    rw [ChemostatParams.hasPosRates_iff]; norm_num
  have hf : IsObligateMutualismGrowth (monodMutualismGrowth 4 1 1) :=
    isObligateMutualismGrowth_monodMutualismGrowth (by norm_num) (by norm_num) (by norm_num)
  have hroots : HasAtMostTwoBoundaryRoots 2 1 1 1 (monodMutualismGrowth 4 1 1) :=
    hasAtMostTwoBoundaryRoots_monodMutualismGrowth 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hval_le : ∀ x ∈ Icc (0 : ℝ) (1 * 2 / 1),
      boundaryGrowthProfile 2 1 1 (monodMutualismGrowth 4 1 1) x ≤ 1 := by
    intro x hx
    rw [boundaryGrowthProfile_apply, monodMutualismGrowth_apply]
    have h1 : 0 < 1 + (2 - 1 / 1 * x) := by linarith [hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
    rw [div_mul_div_comm, div_le_one (mul_pos h1 h2)]
    nlinarith [sq_nonneg (x - 1)]
  have h1_eq : boundaryGrowthProfile 2 1 1 (monodMutualismGrowth 4 1 1) 1 = 1 := by
    rw [boundaryGrowthProfile_apply, monodMutualismGrowth_apply]; norm_num
  have hthresh : HasBoundaryGrowthThreshold 2 1 1 1 (monodMutualismGrowth 4 1 1) :=
    (exists_mem_Ioo_boundaryGrowthProfile_eq_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf).mp ⟨1, by norm_num, h1_eq⟩
  have hnot_strict : ¬ HasStrictBoundaryGrowthThreshold 2 1 1 1 (monodMutualismGrowth 4 1 1) := by
    rw [hasStrictBoundaryGrowthThreshold_iff, not_lt]
    exact csSup_le (Nonempty.image _ ⟨0, by norm_num⟩)
      (forall_mem_image.mpr fun x hx ↦ hval_le x hx)
  have hset : {x ∈ Ioo (0 : ℝ) (1 * 2 / 1) |
      boundaryGrowthProfile 2 1 1 (monodMutualismGrowth 4 1 1) x = 1} = {1} := by
    ext x
    simp only [mem_sep_iff, mem_singleton_iff]
    refine ⟨fun ⟨hx, heq⟩ ↦ ?_, fun h ↦ h.symm ▸ ⟨by norm_num, h1_eq⟩⟩
    rw [boundaryGrowthProfile_apply, monodMutualismGrowth_apply] at heq
    have h1 : 0 < 1 + (2 - 1 / 1 * x) := by linarith [hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos h1 h2).ne'] at heq
    have hsq : (x - 1) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  exact ⟨hP, hf, hroots, hthresh, hnot_strict, hset⟩

/-- At `P = paperNoMortalityParams (1 / 2) (1 / 5)` with growth `paperGrowthOne`, all standing
hypotheses and the strict boundary growth threshold hold with unique ordered boundary roots
`0 < x₂₁ < x₂₂ < D * S_in / D₂`, yet neither endpoint `(isoclineFnOne P paperGrowthOne x₂ᵢ, x₂ᵢ)`
lies in `interior (chemostatSimplexM P)`. -/
theorem erratum_lemFi_endpoint_not_in_interior :
    let P := paperNoMortalityParams (1 / 2) (1 / 5)
    P.HasPosRates ∧
      IsObligateMutualismGrowth paperGrowthOne ∧
      HasAtMostTwoBoundaryRoots P.feedConc P.dilutionRate P.removalRateOne
        P.removalRateTwo paperGrowthOne ∧
      HasStrictBoundaryGrowthThreshold P.feedConc P.dilutionRate P.removalRateOne
        P.removalRateTwo paperGrowthOne ∧
      ∃ x₂₁ x₂₂,
        0 < x₂₁ ∧ x₂₁ < x₂₂ ∧ x₂₂ < P.dilutionRate * P.feedConc / P.removalRateTwo ∧
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
          paperGrowthOne x₂₁ = P.removalRateOne ∧
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
          paperGrowthOne x₂₂ = P.removalRateOne ∧
        {x ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) |
            boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
              paperGrowthOne x = P.removalRateOne} = {x₂₁, x₂₂} ∧
        (isoclineFnOne P paperGrowthOne x₂₁, x₂₁) ∉ interior (chemostatSimplexM P) ∧
        (isoclineFnOne P paperGrowthOne x₂₂, x₂₂) ∉ interior (chemostatSimplexM P) := by
  let P := paperNoMortalityParams (1 / 2) (1 / 5)
  have hP : P.HasPosRates := by
    dsimp [P]; rw [paperNoMortalityParams_def, ChemostatParams.hasPosRates_iff]; norm_num
  have hstrict : HasStrictBoundaryGrowthThreshold P.feedConc P.dilutionRate P.removalRateOne
      P.removalRateTwo paperGrowthOne := by
    obtain ⟨xm, _, hgreat, hsup, _⟩ := exists_isGreatest_boundaryGrowthProfile
      hP.feedConc_pos hP.dilutionRate_pos hP.removalRateTwo_pos
      isObligateMutualismGrowth_paperGrowthOne
    rw [hasStrictBoundaryGrowthThreshold_iff, hsup]
    have hmem : (1 / 4 : ℝ) ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) := by
      simp [P]; norm_num
    have hlt : P.removalRateOne < boundaryGrowthProfile P.feedConc P.dilutionRate
        P.removalRateTwo paperGrowthOne (1 / 4) := by
      simp [P, boundaryGrowthProfile_apply, paperGrowthOne_apply]; norm_num
    exact hlt.trans_le (hgreat.2 (mem_image_of_mem _ hmem))
  have hroots := hasAtMostTwoBoundaryRoots_paperGrowthOne P.removalRateOne
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateTwo_pos
  obtain ⟨⟨x₂₁, x₂₂⟩, ⟨hx₂₁_pos, hlt, hx₂₂_lt, hS_eq, _, _⟩, _⟩ :=
    existsUnique_ordered_boundaryRoots hP.feedConc_pos hP.dilutionRate_pos
      hP.removalRateOne_pos hP.removalRateTwo_pos isObligateMutualismGrowth_paperGrowthOne
      hstrict hroots
  have hmem₁ : x₂₁ ∈ {x ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) |
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
        paperGrowthOne x = P.removalRateOne} := hS_eq.symm ▸ mem_insert x₂₁ {x₂₂}
  have hmem₂ : x₂₂ ∈ {x ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) |
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
        paperGrowthOne x = P.removalRateOne} := hS_eq.symm ▸ mem_insert_of_mem x₂₁ rfl
  obtain ⟨_, ⟨hz₁, hz₂⟩, _, _, _, _, _⟩ := isoclineFnOne_properties_on_Icc hP
    isObligateMutualismGrowth_paperGrowthOne hstrict hroots hlt
    (Ioo_subset_Icc_self hmem₁.1) hmem₁.2 (Ioo_subset_Icc_self hmem₂.1) hmem₂.2
  refine ⟨hP, isObligateMutualismGrowth_paperGrowthOne, hroots, hstrict,
    x₂₁, x₂₂, hx₂₁_pos, hlt, hx₂₂_lt, hmem₁.2, hmem₂.2, hS_eq, ?_, ?_⟩
  · intro hint; rw [interior_chemostatSimplexM hP, hz₁] at hint; exact lt_irrefl 0 hint.1
  · intro hint; rw [interior_chemostatSimplexM hP, hz₂] at hint; exact lt_irrefl 0 hint.1

/-- For `d = 1 / 5` and `sIn = monodBranchSin (1 / 5) 1 (17 / 10) (33 / 50)` strictly above the
fold threshold `monodFoldSin (1 / 5) 1 (17 / 10)`, the Jacobian at the lower-substrate coexistence
equilibrium `u₁` (`c₃ > 0`) has three distinct real eigenvalues in `(-1, 0)`, `(0, 1 / 5)`, and
`(1 / 5, 1)`, refuting a complex-conjugate eigenvalue pair for all `S_in > σ₁`. -/
theorem erratum_sec3_three_real_eigenvalues_above_lp :
    let sIn := monodBranchSin (1 / 5) 1 (17 / 10) (33 / 50)
    let P := paperMortalityParams sIn (1 / 5)
    let u₁ :=
      chemostatVec (33 / 50) (monodBranchX1 (17 / 10) (33 / 50)) (monodBranchX2 1 (33 / 50))
    monodFoldSin (1 / 5) 1 (17 / 10) < sIn ∧
      IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u₁ ∧
      u₁ 0 < monodFoldSubstrate (1 / 5) 1 (17 / 10) ∧
      0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
      (∃ e₁ ∈ Ioo (-1 : ℝ) 0, ∃ e₂ ∈ Ioo (0 : ℝ) (1 / 5), ∃ e₃ ∈ Ioo (1 / 5 : ℝ) 1,
        (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly.IsRoot e₁ ∧
        (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly.IsRoot e₂ ∧
        (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly.IsRoot e₃) ∧
      ¬ ∃ r μ ν : ℝ, ν ≠ 0 ∧
        (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly =
          (X - C r) * ((X - C μ) ^ 2 + C ν ^ 2) := by
  let sIn := monodBranchSin (1 / 5) 1 (17 / 10) (33 / 50)
  let P := paperMortalityParams sIn (1 / 5)
  let u₁ :=
    chemostatVec (33 / 50) (monodBranchX1 (17 / 10) (33 / 50)) (monodBranchX2 1 (33 / 50))
  have hP_eq : P = ⟨sIn, 1 / 5, 1, 17 / 10⟩ := by
    dsimp [P]; ext <;> simp <;> norm_num
  have hs_min : monodBranchMinSubstrate 1 (17 / 10) < 33 / 50 := by
    rw [monodBranchMinSubstrate_apply]; norm_num
  have hderiv_neg : monodBranchSinDeriv (1 / 5) 1 (17 / 10) (33 / 50) < 0 := by
    rw [monodBranchSinDeriv_apply]; norm_num
  have hs_lt_fold : (33 / 50 : ℝ) < monodFoldSubstrate (1 / 5) 1 (17 / 10) :=
    (monodBranchSinDeriv_sign_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs_min).1.mp hderiv_neg
  have hfold_lt : monodFoldSin (1 / 5) 1 (17 / 10) < sIn :=
    monodFoldSin_lt_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hs_min hs_lt_fold.ne
  have hu₁ : IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u₁ :=
    hP_eq ▸ isPositiveEquilibrium_monodBranch (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs_min
  have hu₁_lt : u₁ 0 < monodFoldSubstrate (1 / 5) 1 (17 / 10) := by
    simpa [u₁] using hs_lt_fold
  have hc₃_pos : 0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ :=
    hP_eq ▸ (routhCoeffThree_monodBranch_sign sIn (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs_min).1.mpr hderiv_neg
  let p := (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly
  have hchar : p = X ^ 3 + C (routhCoeffOne P paperGrowthOne paperGrowthTwo u₁) * X ^ 2 +
      C (routhCoeffTwo P paperGrowthOne paperGrowthTwo u₁) * X +
      C (routhCoeffThree P paperGrowthOne paperGrowthTwo u₁) :=
    charpoly_chemostatJacobian_of_isPositiveEquilibrium hu₁
  obtain ⟨hE, hG, hF, hH⟩ := monodBranch_partials (d₁ := 1) (d₂ := 17 / 10) (s := 33 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs_min
  have heval (r : ℝ) : p.eval r =
      r ^ 3 + routhCoeffOne P paperGrowthOne paperGrowthTwo u₁ * r ^ 2 +
        routhCoeffTwo P paperGrowthOne paperGrowthTwo u₁ * r +
        routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ := by
    rw [hchar]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hp_neg1 : p.eval (-1) < 0 := by
    rw [heval, hP_eq, routhCoeffOne_def, routhCoeffTwo_def, routhCoeffThree_def]
    simp only [u₁, chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two]
    rw [hE, hG, hF, hH, monodBranchX1_apply, monodBranchX2_apply]
    norm_num
  have hp_0 : 0 < p.eval 0 := by
    rw [heval, zero_pow (by norm_num), zero_pow (by norm_num), mul_zero, mul_zero, zero_add,
      zero_add, zero_add]
    exact hc₃_pos
  have hp_fifth : p.eval (1 / 5) < 0 := by
    rw [heval, hP_eq, routhCoeffOne_def, routhCoeffTwo_def, routhCoeffThree_def]
    simp only [u₁, chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two]
    rw [hE, hG, hF, hH, monodBranchX1_apply, monodBranchX2_apply]
    norm_num
  have hp_1 : 0 < p.eval 1 := by
    rw [heval, hP_eq, routhCoeffOne_def, routhCoeffTwo_def, routhCoeffThree_def]
    simp only [u₁, chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two]
    rw [hE, hG, hF, hH, monodBranchX1_apply, monodBranchX2_apply]
    norm_num
  obtain ⟨e₁, he₁_mem, he₁_root⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) p.continuousOn ⟨hp_neg1.le, hp_0.le⟩
  have he₁_Ioo : e₁ ∈ Ioo (-1 : ℝ) 0 :=
    ⟨he₁_mem.1.lt_of_ne' fun h ↦ hp_neg1.ne (h ▸ he₁_root),
      he₁_mem.2.lt_of_ne fun h ↦ hp_0.ne' (h ▸ he₁_root)⟩
  obtain ⟨e₂, he₂_mem, he₂_root⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 5) p.continuousOn ⟨hp_fifth.le, hp_0.le⟩
  have he₂_Ioo : e₂ ∈ Ioo (0 : ℝ) (1 / 5) :=
    ⟨he₂_mem.1.lt_of_ne' fun h ↦ hp_0.ne' (h ▸ he₂_root),
      he₂_mem.2.lt_of_ne fun h ↦ hp_fifth.ne (h ▸ he₂_root)⟩
  obtain ⟨e₃, he₃_mem, he₃_root⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 1) p.continuousOn ⟨hp_fifth.le, hp_1.le⟩
  have he₃_Ioo : e₃ ∈ Ioo (1 / 5 : ℝ) 1 :=
    ⟨he₃_mem.1.lt_of_ne' fun h ↦ hp_fifth.ne (h ▸ he₃_root),
      he₃_mem.2.lt_of_ne fun h ↦ hp_1.ne' (h ▸ he₃_root)⟩
  refine ⟨hfold_lt, hu₁, hu₁_lt, hc₃_pos,
    ⟨e₁, he₁_Ioo, e₂, he₂_Ioo, e₃, he₃_Ioo, he₁_root, he₂_root, he₃_root⟩, ?_⟩
  rintro ⟨r, μ, ν, hν, hfac⟩
  have hroot_eq : ∀ z : ℝ, p.IsRoot z → z = r := fun z hz ↦ by
    have hmul : (z - r) * ((z - μ) ^ 2 + ν ^ 2) = 0 := by
      have he := congrArg (Polynomial.eval z) hfac
      rw [hz.eq_zero] at he
      simpa only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C] using he.symm
    have hpos : 0 < (z - μ) ^ 2 + ν ^ 2 := by linarith [sq_nonneg (z - μ), sq_pos_of_ne_zero hν]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos.ne')
  have heq1 : e₁ = r := hroot_eq e₁ he₁_root
  have heq2 : e₂ = r := hroot_eq e₂ he₂_root
  linarith [he₁_Ioo.2, he₂_Ioo.1]

/-- At the critical Hopf parameter `σ₆ ∈ (3.2381, 3.2382)` for `d = 1 / 5`, the lower-substrate
coexistence equilibrium branch `u₁` admits `C¹` eigenvalue curves `r, μ, ν` near `σ₆` with
`μ σ₆ = 0`, `ν σ₆ > 0`, and `deriv μ σ₆ < 0` (losing stability as `S_in` decreases); moreover, for
*any* differentiable family `(r̃, μ̃, ν̃)` factoring `(chemostatJacobian ... (u₁ sIn)).charpoly`
near `σ₆` with `μ̃ σ₆ = 0`, necessarily `deriv μ̃ σ₆ < 0` (`∂μ/∂S_in(σ₆) < 0` rather than `> 0`). -/
theorem erratum_sec3_hopf_transversality_sign :
    let P : ℝ → ChemostatParams := fun sIn ↦ paperMortalityParams sIn (1 / 5)
    ∃ σ₆ ∈ Ioo (32381 / 10000 : ℝ) (32382 / 10000), ∃ uH,
      IsPositiveEquilibrium (P σ₆) paperGrowthOne paperGrowthTwo uH ∧
      0 < routhCoeffThree (P σ₆) paperGrowthOne paperGrowthTwo uH ∧
      routhCoeffFour (P σ₆) paperGrowthOne paperGrowthTwo uH = 0 ∧
      (∃ (u₁ : ℝ → EuclideanSpace ℝ (Fin 3)) (r μ ν : ℝ → ℝ) (ε : ℝ),
        0 < ε ∧ ContDiffAt ℝ 1 r σ₆ ∧ ContDiffAt ℝ 1 μ σ₆ ∧ ContDiffAt ℝ 1 ν σ₆ ∧
        u₁ σ₆ = uH ∧ μ σ₆ = 0 ∧
        ν σ₆ = Real.sqrt (routhCoeffTwo (P σ₆) paperGrowthOne paperGrowthTwo uH) ∧
        deriv μ σ₆ < 0 ∧
        (∀ sIn ∈ Ioo (σ₆ - ε) (σ₆ + ε),
          IsPositiveEquilibrium (P sIn) paperGrowthOne paperGrowthTwo (u₁ sIn) ∧
          r sIn < 0 ∧ 0 < ν sIn ∧
          (chemostatJacobian (P sIn) paperGrowthOne paperGrowthTwo (u₁ sIn)).charpoly =
            (X - C (r sIn)) * ((X - C (μ sIn)) ^ 2 + C (ν sIn ^ 2))) ∧
        (∀ r' μ' ν' : ℝ → ℝ, DifferentiableAt ℝ μ' σ₆ → μ' σ₆ = 0 →
          (∀ᶠ sIn in 𝓝 σ₆,
            (chemostatJacobian (P sIn) paperGrowthOne paperGrowthTwo (u₁ sIn)).charpoly =
              (X - C (r' sIn)) * ((X - C (μ' sIn)) ^ 2 + C (ν' sIn ^ 2))) →
          deriv μ' σ₆ < 0 ∧ deriv μ' σ₆ = deriv μ σ₆)) := by
  obtain ⟨σ₆, uH, _, huH, hc₃, hc₄, _, hσ₆_mem, _, _, _, _, _, _,
    ⟨u₁, r, μ, ν, ε, hε, hr_cd, hμ_cd, hν_cd, hu₁_at, hμ₀, hν₀, hdμ_neg, hloc⟩, _, _⟩ :=
    paperSlice_d0200.hopfBifurcation
  refine ⟨σ₆, hσ₆_mem, uH, huH, hc₃, hc₄, u₁, r, μ, ν, ε, hε, hr_cd, hμ_cd, hν_cd,
    hu₁_at, hμ₀, hν₀, hdμ_neg, fun sIn hsIn ↦ ?_, fun r' μ' ν' hμ'_diff hμ'₀ hfac' ↦ ?_⟩
  · obtain ⟨hu₁_eq, _, hr, hν, hfac, _⟩ := hloc sIn hsIn
    exact ⟨hu₁_eq, hr, hν, hfac⟩
  · have hμ_diff : DifferentiableAt ℝ μ σ₆ := hμ_cd.differentiableAt one_ne_zero
    have hev_nhd : ∀ᶠ sIn in 𝓝 σ₆, sIn ∈ Ioo (σ₆ - ε) (σ₆ + ε) :=
      Ioo_mem_nhds (by linarith : σ₆ - ε < σ₆) (by linarith : σ₆ < σ₆ + ε)
    have hr_cont : ContinuousAt r σ₆ := hr_cd.continuousAt
    have hμ_cont : ContinuousAt μ σ₆ := hμ_cd.continuousAt
    have hν_cont : ContinuousAt ν σ₆ := hν_cd.continuousAt
    have hμ'_cont : ContinuousAt μ' σ₆ := hμ'_diff.continuousAt
    have hr₀ : r σ₆ < 0 := (hloc σ₆ ⟨by linarith, by linarith⟩).2.2.1
    have hν₀' : 0 < ν σ₆ := (hloc σ₆ ⟨by linarith, by linarith⟩).2.2.2.1
    have hrμν_ev : ∀ᶠ sIn in 𝓝 σ₆,
        (X - C (r sIn)) * ((X - C (μ sIn)) ^ 2 + C (ν sIn ^ 2)) =
          (X - C (r' sIn)) * ((X - C (μ' sIn)) ^ 2 + C (ν' sIn ^ 2)) ∧
        r sIn < μ' sIn ∧ 0 < ν sIn :=
      ((hev_nhd.mono fun sIn hsIn ↦ (hloc sIn hsIn).2.2.2.2.1.symm).and
        (hfac'.and (((hr_cont.sub hμ'_cont).eventually
          (Iio_mem_nhds (by linarith : r σ₆ - μ' σ₆ < 0))).and
          (hν_cont.eventually (Ioi_mem_nhds hν₀'))))).mono
        fun _ ⟨h1, h2, hsub, hν⟩ ↦ ⟨h1.trans h2, sub_lt_zero.mp hsub, hν⟩
    have hμ_ev : ∀ᶠ sIn in 𝓝 σ₆, μ' sIn = μ sIn := by
      refine hrμν_ev.mono fun sIn ⟨hpoly, _, _⟩ ↦ ?_
      have hroot_r' :
          ((X - C (r sIn)) * ((X - C (μ sIn)) ^ 2 + C (ν sIn ^ 2))).IsRoot (r' sIn) := by
        rw [hpoly]; simp [Polynomial.IsRoot]
      have hsq_pos : 0 < (r' sIn - μ sIn) ^ 2 + ν sIn ^ 2 := by positivity
      have hr'eq : r' sIn = r sIn := by
        simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C,
          mul_eq_zero] at hroot_r'
        exact sub_eq_zero.mp (hroot_r'.resolve_right hsq_pos.ne')
      have hsub1 : (X - C (r sIn)) * ((X - C (μ sIn)) ^ 2 + C (ν sIn ^ 2)) =
          X ^ 3 + C (-(r sIn + 2 * μ sIn)) * X ^ 2 +
            C (2 * r sIn * μ sIn + μ sIn ^ 2 + ν sIn ^ 2) * X +
            C (-r sIn * (μ sIn ^ 2 + ν sIn ^ 2)) := by
        simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]; ring
      have hsub2 : (X - C (r' sIn)) * ((X - C (μ' sIn)) ^ 2 + C (ν' sIn ^ 2)) =
          X ^ 3 + C (-(r' sIn + 2 * μ' sIn)) * X ^ 2 +
            C (2 * r' sIn * μ' sIn + μ' sIn ^ 2 + ν' sIn ^ 2) * X +
            C (-r' sIn * (μ' sIn ^ 2 + ν' sIn ^ 2)) := by
        simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hsub1, hsub2] at hpoly
      have hc := congrArg (fun P : ℝ[X] ↦ P.coeff 2) hpoly
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc
      norm_num at hc
      linarith
    have hderiv_eq : deriv μ' σ₆ = deriv μ σ₆ := Filter.EventuallyEq.deriv_eq hμ_ev
    exact ⟨hderiv_eq ▸ hdμ_neg, hderiv_eq⟩

/-- For `P = paperNoMortalityParams (4 / 25) (1 / 5)` with `paperGrowthOne` and `paperGrowthTwo`,
no positive coexistence equilibrium exists, yet there is an interior initial state `p₀` strictly in
planar region `II` (`x₁' < 0` and `x₂' < 0`) whose forward trajectory in `chemostatSimplexM P`
enters region `III` (`x₁' > 0` and `x₂' < 0`) at a positive time `τ > 0`. -/
theorem erratum_sec4_regionII_not_invariant :
    let P := paperNoMortalityParams (4 / 25) (1 / 5)
    (¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u) ∧
      ∃ p₀ ∈ interior (chemostatSimplexM P),
        (chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo p₀).1 < 0 ∧
        (chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo p₀).2 < 0 ∧
        ∃ (p : ℝ → ℝ × ℝ) (τ : ℝ),
          0 < τ ∧
          IsGlobalForwardODESol
            (chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo)
            (chemostatSimplexM P) p₀ p ∧
          0 < (chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo (p τ)).1 ∧
          (chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo (p τ)).2 < 0 := by
  let P := paperNoMortalityParams (4 / 25) (1 / 5)
  let V := chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo
  let M := chemostatSimplexM (ChemostatParams.noMortality (4 / 25) (1 / 5))
  have hPM : chemostatSimplexM P = M := by dsimp [P, M]; rw [paperNoMortalityParams_def]
  have hP : P.HasPosRates := by
    dsimp [P]; rw [paperNoMortalityParams_def, ChemostatParams.hasPosRates_iff]; norm_num
  have hσ_lo := monodFoldSin_paperNoMortality_one_fifth_mem_Ioo.2.1
  have hno : ¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u :=
    ((paperNoMortality_operatingDiagram (by norm_num : (0 : ℝ) < 4 / 25)
      (by norm_num : (0 : ℝ) < 1 / 5)).2.1 (Or.inr (by linarith))).1
  refine ⟨hno, ?_⟩
  let pStar : ℝ × ℝ := (1 / 100, 1 / 10)
  have hpStar_M : pStar ∈ M := by simp [M, pStar]; norm_num
  obtain ⟨q, hq⟩ := exists_isGlobalForwardODESol_chemostatPlanarField (s := 4 / 25) (d := 1 / 5)
    (by norm_num) (by norm_num) isObligateMutualismGrowth_paperGrowthOne
    isObligateMutualismGrowth_paperGrowthTwo hpStar_M
  have hq0 : q 0 = pStar := hq.apply_zero
  have hf1_star : paperGrowthOne (4 / 25 - pStar.1 - pStar.2, pStar.2) = 1 / 5 := by
    simp [pStar, paperGrowthOne_apply]; norm_num
  have hV_star : V pStar = (0, -43 / 3150) := by
    ext <;> simp [V, pStar, chemostatPlanarField_def, paperGrowthOne_apply, paperGrowthTwo_apply]
      <;> norm_num
  have hq_deriv0 : HasDerivWithinAt q (0, -43 / 3150) (Ici 0) 0 := by
    have hd := hq.hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0)
    rw [hq0] at hd; exact hV_star ▸ hd
  have hq1_d0 : HasDerivWithinAt (fun t ↦ (q t).1) 0 (Ici 0) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hq_deriv0
  have hq2_d0 : HasDerivWithinAt (fun t ↦ (q t).2) (-43 / 3150) (Ici 0) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hq_deriv0
  have hsub_d0 : HasDerivWithinAt (fun t ↦ (4 / 25 : ℝ) - (q t).1 - (q t).2) (43 / 3150)
      (Ici 0) 0 := by
    refine (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (4 / 25 : ℝ)).sub hq1_d0).sub
      hq2_d0).congr (fun _ _ ↦ rfl) rfl |>.congr_deriv (by norm_num)
  have hpair_d0 : HasDerivWithinAt (fun t ↦ ((4 / 25 : ℝ) - (q t).1 - (q t).2, (q t).2))
      (43 / 3150, -43 / 3150) (Ici 0) 0 :=
    hsub_d0.prodMk hq2_d0
  have hf1_fd := hasFDerivAt_of_contDiffAt
    (isObligateMutualismGrowth_paperGrowthOne.contDiffAt
      (by simp [pStar]; norm_num : (0 : ℝ) ≤ 4 / 25 - pStar.1 - pStar.2)
      (by simp [pStar] : (0 : ℝ) ≤ pStar.2))
  have hE_star : growthPartialS paperGrowthOne (4 / 25 - pStar.1 - pStar.2) pStar.2 = 16 / 5 := by
    rw [paperGrowthOne_def, growthPartialS_monodMutualismGrowth (by norm_num) (by norm_num)
      (by simp [pStar]; norm_num) (by simp [pStar])]; simp [pStar]; norm_num
  have hG_star : growthPartialPartner paperGrowthOne (4 / 25 - pStar.1 - pStar.2) pStar.2 =
      3 / 2 := by
    rw [paperGrowthOne_def, growthPartialPartner_monodMutualismGrowth (by norm_num) (by norm_num)
      (by simp [pStar]; norm_num) (by simp [pStar])]; simp [pStar]; norm_num
  have hφ_d0 : HasDerivWithinAt
      (fun t ↦ paperGrowthOne ((4 / 25 : ℝ) - (q t).1 - (q t).2, (q t).2) - 1 / 5)
      (731 / 31500) (Ici 0) 0 := by
    have hf1_fd' : HasFDerivAt paperGrowthOne
        (growthPartialS paperGrowthOne (4 / 25 - pStar.1 - pStar.2) pStar.2 •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          growthPartialPartner paperGrowthOne (4 / 25 - pStar.1 - pStar.2) pStar.2 •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((4 / 25 : ℝ) - (q 0).1 - (q 0).2, (q 0).2) := by rw [hq0]; exact hf1_fd
    refine ((hf1_fd'.comp_hasDerivWithinAt (0 : ℝ) hpair_d0).sub_const (1 / 5 : ℝ)).congr_deriv ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hE_star, hG_star]
    norm_num
  let g : ℝ → ℝ := fun t ↦ (V (q t)).1
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hq0, hV_star]
  have hg_d0 : HasDerivWithinAt g (731 / 3150000) (Ici 0) 0 := by
    have hm := hφ_d0.mul hq1_d0
    have hfn : (fun t ↦ (paperGrowthOne ((4 / 25 : ℝ) - (q t).1 - (q t).2, (q t).2) - 1 / 5) *
        (q t).1) = g := by ext t; simp [g, V]
    rw [← hfn]
    refine hm.congr_deriv ?_
    simp only [hq0, hf1_star, sub_self, mul_zero, add_zero, pStar]; norm_num
  have hV_cd : ∀ x : ℝ × ℝ, -1 / 20 < 4 / 25 - x.1 - x.2 → -1 / 20 < x.1 → -1 / 20 < x.2 →
      ContDiffAt ℝ 1 V x := by
    intro x hs hx1 hx2
    have hfun : V = fun y : ℝ × ℝ ↦
        (((4 * (4 / 25 - y.1 - y.2) / (1 / 5 + (4 / 25 - y.1 - y.2))) *
            (y.2 / (3 / 10 + y.2)) - 1 / 5) * y.1,
          ((4 * (4 / 25 - y.1 - y.2) / (1 / 10 + (4 / 25 - y.1 - y.2))) *
            (y.1 / (1 / 5 + y.1)) - 1 / 5) * y.2) := by
      ext y <;> simp [V, chemostatPlanarField_def, paperGrowthOne_apply, paperGrowthTwo_apply]
    rw [hfun]
    fun_prop (disch := dsimp; linarith)
  have hV_cont_at : ∀ x : ℝ × ℝ, 0 ≤ 4 / 25 - x.1 - x.2 → 0 ≤ x.1 → 0 ≤ x.2 →
      ContinuousAt V x := fun x hs hx1 hx2 ↦
    (hV_cd x (by linarith) (by linarith) (by linarith)).continuousAt
  have hslope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t := by
    have hsub : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun t ht ↦ ⟨ht.le, ht.ne'⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hg_d0).mono_left (nhdsWithin_mono 0 hsub)
    exact htend.eventually (Ioi_mem_nhds (by norm_num))
  have hVq2_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (V (q t)).2 < 0 := by
    have hcV : ContinuousAt (fun y ↦ (V y).2) pStar :=
      continuous_snd.continuousAt.comp
        (hV_cont_at pStar (by simp [pStar]; norm_num) (by simp [pStar]) (by simp [pStar]))
    have hcont0 : ContinuousWithinAt (fun t ↦ (V (q t)).2) (Ioi 0) 0 :=
      ((hq0 ▸ hcV).comp_continuousWithinAt
        (hq.continuousOn 0 (mem_Ici.mpr le_rfl))).mono Ioi_subset_Ici_self
    exact hcont0.eventually (Iio_mem_nhds (by dsimp; rw [hq0, hV_star]; norm_num))
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨τ, hτ_pos, hτ_sl, hτ_v2⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem hslope_ev hVq2_ev))
  have hτ_pos' : 0 < τ := hτ_pos
  have hτ_v1 : 0 < (V (q τ)).1 := by
    dsimp only [mem_ofPred_eq] at hτ_sl
    rw [slope_def_field, hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right hτ_pos'] at hτ_sl
    exact hτ_sl
  have hqτ_bds : 0 ≤ (q τ).1 ∧ 0 ≤ (q τ).2 ∧ (q τ).1 + (q τ).2 ≤ 4 / 25 := by
    simpa [M] using hq.mem_domain hτ_pos'.le
  have hV_cont_qτ : ContinuousAt V (q τ) :=
    hV_cont_at (q τ) (by linarith [hqτ_bds.2.2]) hqτ_bds.1 hqτ_bds.2.1
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp
    (((continuous_fst.continuousAt.comp hV_cont_qτ).eventually (Ioi_mem_nhds hτ_v1)).and
      ((continuous_snd.continuousAt.comp hV_cont_qτ).eventually (Iio_mem_nhds hτ_v2)))
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_snd.continuousAt.comp (hV_cont_at pStar (by simp [pStar]; norm_num)
      (by simp [pStar]) (by simp [pStar]))).eventually
      (Iio_mem_nhds (by rw [hV_star]; norm_num : (V pStar).2 < 0)))
  have hlip_loc : LocallyLipschitzOn M V := fun x hx ↦ by
    have hxb : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 4 / 25 := by simpa [M] using hx
    obtain ⟨K, W, hW, hK⟩ :=
      (hV_cd x (by linarith) (by linarith) (by linarith)).exists_lipschitzOnWith
    exact ⟨K, W, mem_nhdsWithin_of_mem_nhds hW, hK⟩
  obtain ⟨K, hK⟩ := hlip_loc.exists_lipschitzOnWith_of_compact
    (isCompact_chemostatSimplexM_noMortality (s := 4 / 25) (by norm_num))
  have hexp_pos : 0 < Real.exp ((K : ℝ) * τ) := Real.exp_pos _
  let δ := min (1 / 40) (min (η / 2) (ε / (2 * Real.exp ((K : ℝ) * τ))))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min (half_pos hη_pos) (div_pos hε_pos (by positivity)))
  have hδ_le1 : δ ≤ 1 / 40 := min_le_left _ _
  have hδ_lt_η : δ < η :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη_pos)
  have hδ_le_ε : δ ≤ ε / (2 * Real.exp ((K : ℝ) * τ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let p₀ : ℝ × ℝ := (1 / 100 + δ, 1 / 10)
  have hp₀_int : p₀ ∈ interior (chemostatSimplexM P) := by
    rw [interior_chemostatSimplexM hP]
    simp only [P, p₀, mem_ofPred_eq, paperNoMortalityParams_removalRateOne,
      paperNoMortalityParams_removalRateTwo, paperNoMortalityParams_dilutionRate,
      paperNoMortalityParams_feedConc]
    refine ⟨by linarith, by norm_num, by linarith⟩
  have hp₀_M : p₀ ∈ M := hPM ▸ interior_subset hp₀_int
  have hdist_p₀ : dist p₀ pStar = δ := by
    simp only [p₀, pStar, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero,
      abs_of_pos hδ_pos, max_eq_left hδ_pos.le]
  have hp₀_v1 : (V p₀).1 < 0 := by
    change (chemostatPlanarField (4 / 25) (1 / 5) paperGrowthOne paperGrowthTwo p₀).1 < 0
    rw [chemostatPlanarField_fst]
    have hlt_f1 : paperGrowthOne (4 / 25 - p₀.1 - p₀.2, p₀.2) < 1 / 5 := by
      rw [← hf1_star, (rfl : p₀.2 = 1 / 10), (rfl : pStar.2 = 1 / 10)]
      exact isObligateMutualismGrowth_paperGrowthOne.strictMonoOn_fst (by norm_num)
        (mem_Ici.mpr (by dsimp [p₀]; linarith))
        (mem_Ici.mpr (by dsimp [pStar]; norm_num))
        (by dsimp [p₀, pStar]; linarith)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt_f1) (by simp [p₀]; linarith)
  have hp₀_v2 : (V p₀).2 < 0 := hη_ball (by rw [Metric.mem_ball, hdist_p₀]; exact hδ_lt_η)
  obtain ⟨p, hp⟩ := exists_isGlobalForwardODESol_chemostatPlanarField (s := 4 / 25) (d := 1 / 5)
    (by norm_num) (by norm_num) isObligateMutualismGrowth_paperGrowthOne
    isObligateMutualismGrowth_paperGrowthTwo hp₀_M
  have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ V) (s := fun _ ↦ M) (K := K)
    (a := 0) (b := τ) (δ := δ) (fun _ _ ↦ hK)
    (hp.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ hp.hasDerivWithinAt_Ici hr.1)
    (fun r hr ↦ hp.mem_domain hr.1)
    (hq.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ hq.hasDerivWithinAt_Ici hr.1)
    (fun r hr ↦ hq.mem_domain hr.1)
    (by rw [hp.apply_zero, hq.apply_zero, hdist_p₀]) τ ⟨hτ_pos'.le, le_rfl⟩
  rw [sub_zero] at hgr
  have hdist_τ : dist (p τ) (q τ) < ε := by
    calc dist (p τ) (q τ) ≤ δ * Real.exp ((K : ℝ) * τ) := hgr
      _ ≤ (ε / (2 * Real.exp ((K : ℝ) * τ))) * Real.exp ((K : ℝ) * τ) :=
          mul_le_mul_of_nonneg_right hδ_le_ε hexp_pos.le
      _ = ε / 2 := by field_simp [hexp_pos.ne']
      _ < ε := half_lt_self hε_pos
  obtain ⟨hpτ_v1, hpτ_v2⟩ := hε_ball hdist_τ
  exact ⟨p₀, hp₀_int, hp₀_v1, hp₀_v2, p, τ, hτ_pos', hPM.symm ▸ hp, hpτ_v1, hpτ_v2⟩

/-- At the mortality-free saddle-node point `σ := monodFoldSin (1 / 5) (1 / 5) (1 / 5)`, the
unique positive equilibrium `u` satisfies the true isocline tangency system `u 1 = F₁(u 2)` and
`u 2 = F₂(u 1)` with `F₁'(u 2) * F₂'(u 1) = 1`, whereas the swapped equation `u 2 = F₁(u 1)`
fails because `F₁(u 1) = 0 < u 2`. -/
theorem erratum_sec5_swapped_isocline_args :
    let σ := monodFoldSin (1 / 5) (1 / 5) (1 / 5)
    let P := paperNoMortalityParams σ (1 / 5)
    ∃ u,
      {v | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo v} = {u} ∧
        IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u ∧
        routhCoeffThree P paperGrowthOne paperGrowthTwo u = 0 ∧
        (u 1 = isoclineFnOne P paperGrowthOne (u 2) ∧
          u 2 = isoclineFnTwo P paperGrowthTwo (u 1) ∧
          deriv (isoclineFnOne P paperGrowthOne) (u 2) *
            deriv (isoclineFnTwo P paperGrowthTwo) (u 1) = 1) ∧
        u 2 ≠ isoclineFnOne P paperGrowthOne (u 1) := by
  let σ := monodFoldSin (1 / 5) (1 / 5) (1 / 5)
  let P := paperNoMortalityParams σ (1 / 5)
  obtain ⟨hs_mem, hσ_mem⟩ := monodFoldSin_paperNoMortality_one_fifth_mem_Ioo
  have hσ_pos : 0 < σ := by linarith [hσ_mem.1]
  have hP : P.HasPosRates := by
    dsimp [P]; rw [paperNoMortalityParams_def, ChemostatParams.hasPosRates_iff]
    exact ⟨hσ_pos, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨_, _, hLP, _⟩ := paperNoMortality_operatingDiagram hσ_pos (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨hset, hc₃, _, htan⟩ := hLP ⟨by norm_num, rfl⟩
  let sLP := monodFoldSubstrate (1 / 5) (1 / 5) (1 / 5)
  let u := chemostatVec sLP (monodBranchX1 (1 / 5) sLP) (monodBranchX2 (1 / 5) sLP)
  have hu : IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u := by
    have hmem : u ∈ ({u} : Set (EuclideanSpace ℝ (Fin 3))) := mem_singleton u
    rwa [← hset, mem_ofPred_eq] at hmem
  obtain ⟨hu1_pos, hu2_pos, hx1_eq, hx2_eq, _⟩ :=
    (isPositiveEquilibrium_iff_isocline_eq hP isObligateMutualismGrowth_paperGrowthOne
      isObligateMutualismGrowth_paperGrowthTwo u).mp hu
  have hx₁_lo_026 : (26 / 1000 : ℝ) ≤ u 1 := by
    have hval : (26 / 1000 : ℝ) ≤ monodBranchX1 (1 / 5) (760 / 10000) := by
      rw [monodBranchX1_apply]; norm_num
    have hanti := monodBranchX1_antitone (d₂ := 1 / 5) (by norm_num) (by norm_num)
      (by linarith [hs_mem.1] : (1 / 5 : ℝ) * (1 / 10) / (4 - 1 / 5) < sLP) hs_mem.2.le
    have hu1 : monodBranchX1 (1 / 5) (760 / 10000) ≤ u 1 := by
      dsimp [u, sLP]; exact hanti
    exact hval.trans hu1
  have hx₁_hi_027 : u 1 ≤ 27 / 1000 := by
    have hanti := monodBranchX1_antitone (d₂ := 1 / 5) (by norm_num) (by norm_num)
      (by norm_num : (1 / 5 : ℝ) * (1 / 10) / (4 - 1 / 5) < 758 / 10000) hs_mem.1.le
    have hval : monodBranchX1 (1 / 5) (758 / 10000) ≤ 27 / 1000 := by
      rw [monodBranchX1_apply]; norm_num
    have hu1 : u 1 ≤ monodBranchX1 (1 / 5) (758 / 10000) := by
      dsimp [u, sLP]; exact hanti
    exact hu1.trans hval
  have hprof_lt : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      paperGrowthOne (u 1) < P.removalRateOne := by
    rw [boundaryGrowthProfile_apply]
    simp only [P, paperNoMortalityParams_feedConc, paperNoMortalityParams_dilutionRate,
      paperNoMortalityParams_removalRateOne, paperNoMortalityParams_removalRateTwo]
    rw [div_self (by norm_num : (1 / 5 : ℝ) ≠ 0), one_mul]
    have hsub_pos : 0 ≤ σ - u 1 := by linarith [hσ_mem.1]
    have hsub_le : σ - u 1 ≤ 1688 / 10000 - 26 / 1000 := by linarith [hσ_mem.2]
    have hm1 := isObligateMutualismGrowth_paperGrowthOne.monotoneOn_fst hu1_pos.le
      (mem_Ici.mpr hsub_pos) (mem_Ici.mpr (by linarith)) hsub_le
    have hm2 := isObligateMutualismGrowth_paperGrowthOne.monotoneOn_snd
      (by norm_num : (0 : ℝ) ≤ 1688 / 10000 - 26 / 1000)
      (mem_Ici.mpr hu1_pos.le) (mem_Ici.mpr (by norm_num)) hx₁_hi_027
    have hnum : paperGrowthOne (1688 / 10000 - 26 / 1000, 27 / 1000) < 1 / 5 := by
      simp [paperGrowthOne_apply]; norm_num
    exact (hm1.trans hm2).trans_lt hnum
  have hiso_zero : isoclineFnOne P paperGrowthOne (u 1) = 0 :=
    isoclineFnOne_eq_zero_of_lt hP isObligateMutualismGrowth_paperGrowthOne hu1_pos.le hprof_lt
  refine ⟨u, hset, hu, hc₃, ⟨hx1_eq, hx2_eq, htan⟩, ?_⟩
  rw [hiso_zero]
  exact hu2_pos.ne'

/-- At `d = 23 / 100`, the true mortality-regime limit-point threshold satisfies
`monodFoldSin (23 / 100) (23 / 100 + 4 / 5) (23 / 100 + 3 / 2) ∈ Ioo (2687 / 1000) (2688 / 1000)`,
so at `sIn = 2736 / 1000` there exist two distinct non-degenerate coexistence equilibria `u₁ ≠ u₂`
with `0 < c₃(u₁)` and `c₃(u₂) < 0`. -/
theorem erratum_sec6_d023_lp_threshold :
    let P := paperMortalityParams (2736 / 1000) (23 / 100)
    monodFoldSin (23 / 100) (23 / 100 + 4 / 5) (23 / 100 + 3 / 2) ∈
        Ioo (2687 / 1000 : ℝ) (2688 / 1000) ∧
      ∃ u₁ u₂,
        {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
        u₁ ≠ u₂ ∧
        0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
        routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
        (∀ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u →
          routhCoeffThree P paperGrowthOne paperGrowthTwo u ≠ 0) ∧
        ¬ ∃ uLP, {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {uLP} := by
  let d : ℝ := 23 / 100
  let d₁ : ℝ := 23 / 100 + 4 / 5
  let d₂ : ℝ := 23 / 100 + 3 / 2
  let a : ℝ := 6472 / 10000
  let b : ℝ := 6473 / 10000
  have ha_min : monodBranchMinSubstrate d₁ d₂ < a := by
    rw [monodBranchMinSubstrate_apply]; dsimp [d₁, d₂, a]; norm_num
  have hs : monodFoldSubstrate d d₁ d₂ ∈ Ioo a b := by
    rw [monodFoldSubstrate_mem_Ioo_iff (by dsimp [d]; norm_num) (by dsimp [d₁]; norm_num)
      (by dsimp [d₁]; norm_num) (by dsimp [d₂]; norm_num) (by dsimp [d₂]; norm_num) ha_min
      (by dsimp [a, b]; norm_num)]
    rw [monodBranchSinDeriv_apply, monodBranchSinDeriv_apply]
    dsimp [d, d₁, d₂, a, b]
    norm_num
  let sLP := monodFoldSubstrate d d₁ d₂
  change sLP ∈ Ioo a b at hs
  have hx₁_lo : monodBranchX1 d₂ b ≤ monodBranchX1 d₂ sLP :=
    monodBranchX1_antitone (by dsimp [d₂]; norm_num) (by dsimp [d₂]; norm_num)
      (by dsimp [d₂, a] at hs ⊢; linarith [hs.1]) hs.2.le
  have hx₁_hi : monodBranchX1 d₂ sLP ≤ monodBranchX1 d₂ a :=
    monodBranchX1_antitone (by dsimp [d₂]; norm_num) (by dsimp [d₂]; norm_num)
      (by dsimp [d₂, a]; norm_num) hs.1.le
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; norm_num
  have hx₂_lo : monodBranchX2 d₁ b ≤ monodBranchX2 d₁ sLP :=
    monodBranchX2_antitone hd₁_pos (by dsimp [d₁]; norm_num)
      (by dsimp [d₁, a] at hs ⊢; linarith [hs.1]) hs.2.le
  have hx₂_hi : monodBranchX2 d₁ sLP ≤ monodBranchX2 d₁ a :=
    monodBranchX2_antitone hd₁_pos (by dsimp [d₁]; norm_num)
      (by dsimp [d₁, a]; norm_num) hs.1.le
  have hlo : 2687 / 1000 < a + (d₁ / d) * monodBranchX1 d₂ b + (d₂ / d) * monodBranchX2 d₁ b := by
    rw [monodBranchX1_apply, monodBranchX2_apply]; dsimp [d, d₁, d₂, a, b]; norm_num
  have hhi : b + (d₁ / d) * monodBranchX1 d₂ a + (d₂ / d) * monodBranchX2 d₁ a < 2688 / 1000 := by
    rw [monodBranchX1_apply, monodBranchX2_apply]; dsimp [d, d₁, d₂, a, b]; norm_num
  have hd1_nn : 0 ≤ d₁ / d := by dsimp [d, d₁]; positivity
  have hd2_nn : 0 ≤ d₂ / d := by dsimp [d, d₂]; positivity
  have hfold_Ioo : monodFoldSin d d₁ d₂ ∈ Ioo (2687 / 1000 : ℝ) (2688 / 1000) := by
    rw [monodFoldSin_apply, monodBranchSin_apply]
    change 2687 / 1000 < sLP + (d₁ / d) * monodBranchX1 d₂ sLP + (d₂ / d) * monodBranchX2 d₁ sLP ∧
      sLP + (d₁ / d) * monodBranchX1 d₂ sLP + (d₂ / d) * monodBranchX2 d₁ sLP < 2688 / 1000
    have hs_lo : a < sLP := hs.1
    have hs_hi : sLP < b := hs.2
    exact ⟨hlo.trans_le (add_le_add (add_le_add hs_lo.le (mul_le_mul_of_nonneg_left hx₁_lo hd1_nn))
        (mul_le_mul_of_nonneg_left hx₂_lo hd2_nn)),
      (add_lt_add_of_lt_of_le
        (add_lt_add_of_lt_of_le hs_hi (mul_le_mul_of_nonneg_left hx₁_hi hd1_nn))
        (mul_le_mul_of_nonneg_left hx₂_hi hd2_nn)).trans hhi⟩
  have hgt : monodFoldSin (23 / 100) (23 / 100 + 4 / 5) (23 / 100 + 3 / 2) < 2736 / 1000 := by
    linarith [hfold_Ioo.2]
  obtain ⟨_, _, _, hJ⟩ := paperMortality_operatingDiagram (by norm_num : (0 : ℝ) < 2736 / 1000)
    (by norm_num : (0 : ℝ) < 23 / 100)
  obtain ⟨u₁, u₂, hset, hne, _, _, hc₃_1, hc₃_2, _⟩ := hJ ⟨by norm_num, hgt⟩
  refine ⟨hfold_Ioo, u₁, u₂, hset, hne, hc₃_1, hc₃_2, fun u hu ↦ ?_, ?_⟩
  · have hmem : u ∈ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := by rwa [← hset, mem_ofPred_eq]
    rcases hmem with rfl | rfl
    · exact hc₃_1.ne'
    · exact hc₃_2.ne
  · rintro ⟨uLP, hLP⟩
    have heq := hset.symm.trans hLP
    have h1 : u₁ = uLP := by simpa using (Set.ext_iff.mp heq u₁).mp (mem_insert u₁ {u₂})
    have h2 : u₂ = uLP := by
      simpa using (Set.ext_iff.mp heq u₂).mp (mem_insert_of_mem u₁ rfl)
    exact hne (h1.trans h2.symm)

/-- At `P = paperNoMortalityParams (1 / 2) (1 / 5)` (`D = 1 / 5 ≠ 1`) and `x₂ = 1 / 4`, the true
derivative `deriv (isoclineFnOne P paperGrowthOne) (1 / 4)` differs by a factor of `D = 1 / 5` from
the formula written with `D₁` instead of `θ₁ = D₁ / D` in the denominator. -/
theorem erratum_appendixA_isoclineDeriv_denom :
    let P := paperNoMortalityParams (1 / 2) (1 / 5)
    let θ₂ := P.removalRateTwo / P.dilutionRate
    let x₂ : ℝ := 1 / 4
    x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      P.removalRateOne <
        boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo paperGrowthOne x₂ ∧
      (isoclineFnOne P paperGrowthOne x₂, x₂) ∈ interior (chemostatSimplexM P) ∧
      deriv (isoclineFnOne P paperGrowthOne) x₂ ≠
        (-θ₂ * (P.removalRateOne - 4) ^ 2 * x₂ ^ 2 -
            2 * θ₂ * P.removalRateOne * (3 / 10) * (P.removalRateOne - 4) * x₂ +
            P.removalRateOne * (3 / 10) * (4 * (1 / 5) - P.removalRateOne * θ₂ * (3 / 10))) /
          (P.removalRateOne * ((P.removalRateOne - 4) * x₂ + P.removalRateOne * (3 / 10)) ^ 2) := by
  let P := paperNoMortalityParams (1 / 2) (1 / 5)
  have hP : P.HasPosRates := by
    dsimp [P]; rw [paperNoMortalityParams_def, ChemostatParams.hasPosRates_iff]; norm_num
  have hx₂ : (1 / 4 : ℝ) ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) := by
    simp [P]; norm_num
  have hbound : P.removalRateOne <
      boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo paperGrowthOne (1 / 4) := by
    simp [P, boundaryGrowthProfile_apply, paperGrowthOne_apply]; norm_num
  have hint := (hasDerivAt_isoclineFnOne hP isObligateMutualismGrowth_paperGrowthOne
    hx₂ hbound).2.1
  have hd := deriv_isoclineFnOne_monodMutualismGrowth_eq hP
    (m := 4) (k := 1 / 5) (l := 3 / 10) (x₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hx₂ (paperGrowthOne_def ▸ hbound)
  rw [← paperGrowthOne_def] at hd
  refine ⟨hx₂, hbound, hint, ?_⟩
  dsimp only [P] at hd ⊢
  rw [hd]
  simp only [paperNoMortalityParams_removalRateOne, paperNoMortalityParams_removalRateTwo,
    paperNoMortalityParams_dilutionRate]
  norm_num

end Papers.arxiv_2603_11002
