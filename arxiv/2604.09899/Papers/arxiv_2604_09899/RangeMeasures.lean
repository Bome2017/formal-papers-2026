module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09899.DependentRange
public import Papers.arxiv_2604_09899.IndependentRange
public import Papers.arxiv_2604_09899.LargeDimensions

import PaperLib.Topology.MetricSpace.PhiDimension.Properties

/-!
# Attainable Almost Sure Large $\Phi$-Dimensions of Random Moran Measures and Sets

This module lifts the dependent- and independent-probability dimension-range theorems from the
auxiliary curves `supG` and `infGprime` directly to the actual upper and lower large
$\Phi$-dimensions `upperPhiDimMeasure`, `lowerPhiDimMeasure`, `upperPhiDimSet`, and
`lowerPhiDimSet` of `moranMeasure` and `moranSet`.

## Main declarations

- `thm_upper_dependent`, `thm_lower_dependent`: full dependent-probability attainment of
  `[D, ∞)` and `(0, D]` simultaneously for all large dimension functions `Φ` with support-doubling
  measures.
- `ae_forall_phiDimSet_moranSet_eq_hausdorffDimParam`, `sInf_dependent_asdim_upperPhiDimMeasure`,
  `sSup_dependent_asdim_lowerPhiDimMeasure`: almost sure equality
  $\overline{\dim}_\Phi F_{\boldsymbol{\lambda}} = \underline{\dim}_\Phi F_{\boldsymbol{\lambda}}
  = D = \dim_{\mathrm{H}} F_{\boldsymbol{\lambda}}$ simultaneously for all large `Φ` and
  variational attainment of `D` over dependent models (`\label{cor:asdimF}`).
- `ae_equicontractive_independent_upper_range`, `ae_equicontractive_independent_lower_range`:
  full `[D, ∞)` and `(0, D]` range for equicontractive independent models.
- `ae_gap_of_naturalWeight_sep`, `ae_gap_finite_of_naturalWeight_ne`,
  `ae_singleWeight_eq_hausdorffDimParam_of_naturalWeight_const`: almost sure measure-dimension
  gaps and discrete equality characterization (`\label{thm:general_gap_condition}`,
  `\label{cor:gap_finite}`).
- `asUpperPhiDim`, `asLowerPhiDim`, `continuous_asUpperPhiDim`, `continuous_asLowerPhiDim`,
  `finiteWeightModel`, `continuous_supG_finiteWeightModel`,
  `continuous_infGprime_finiteWeightModel`: continuity of almost sure large $\Phi$-dimensions for
  single-vector and finite-alphabet independent models.
- `iInf_asUpperPhiDim_le_upperPhiDimMeasure`, `ae_lowerPhiDimMeasure_le_iSup_asLowerPhiDim`,
  `sInf_independent_asdim_upperPhiDimMeasure_eq_iInf`,
  `sSup_independent_asdim_lowerPhiDimMeasure_eq_iSup`: independent variational reduction to single
  valid probability vectors.
- `ae_exists_eps_approach_infinity_and_zero`, `ae_exists_min_single_upperPhiDimMeasure`,
  `ae_exists_max_single_lowerPhiDimMeasure`, `ae_singlefull_upperPhiDimMeasure`,
  `ae_singlefull_lowerPhiDimMeasure`: boundary limits, extremal attainment, and full interval
  attainment (`[d, ∞)` and `(0, d']`).

## Source correspondence

Completes the measure- and set-level statements of Sections 4 and 5
(`\label{thm:upper_dependent}`, `\label{thm:lower_dependent}`, `\label{cor:asdimF}`, Section 5
equicontractive preamble, `\label{thm:general_gap_condition}`, `\label{cor:gap_finite}`,
`\label{prop:single_continuous}` and its finite-`𝒲` remark/corollary, Lemma and Corollary at
lines 1388–1416, `\label{prop:approachzeroandinfinity}`, `\label{prop:min_single}`,
`\label{prop:max_single}`, `\label{thm:singlefull}`) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

/-! ### Section 4: Measure and set range for dependent probabilities -/

section DependentMeasures

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Dependent upper-dimension attainment (`\label{thm:upper_dependent}`): for every
`d ≥ hausdorffDimParam F`, there exists a dependent random Moran model
`M : RandomMoranModel 𝒜 (ProbSimplex F.K)` extending `F` whose random measure is almost surely
locally doubling on its support and satisfies
`upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal d` simultaneously for all large
dimension functions `Φ`. -/
theorem thm_upper_dependent {d : ℝ} (hd : hausdorffDimParam F ≤ d) :
    ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
      ∀ᵐ ω ∂M.prodMeasure,
        IsSupportDoubling (moranMeasure M ω) ∧
        ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
          upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal d := by
  rcases exists_dependentModel_supG_eq F hd with ⟨M, hMF, hsup, hdoub⟩
  refine ⟨M, hMF, ?_⟩
  filter_upwards [hdoub, ae_forall_upperPhiDimMeasure_eq_supG M] with ω hω_doub hω_up
  refine ⟨hω_doub, fun Φ hΦ ↦ ?_⟩
  rw [hω_up Φ hΦ, hsup]

/-- Dependent lower-dimension attainment (`\label{thm:lower_dependent}`): for every
`d ∈ (0, hausdorffDimParam F]`, there exists a dependent random Moran model
`M : RandomMoranModel 𝒜 (ProbSimplex F.K)` extending `F` whose random measure is almost surely
locally doubling on its support and satisfies
`lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal d` simultaneously for all large
dimension functions `Φ`. -/
theorem thm_lower_dependent {d : ℝ} (hd0 : 0 < d) (hdD : d ≤ hausdorffDimParam F) :
    ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
      ∀ᵐ ω ∂M.prodMeasure,
        IsSupportDoubling (moranMeasure M ω) ∧
        ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
          lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal d := by
  rcases exists_dependentModel_infGprime_eq F hd0 hdD with ⟨M, hMF, hinf, hdoub⟩
  refine ⟨M, hMF, ?_⟩
  filter_upwards [hdoub, ae_forall_lowerPhiDimMeasure_eq_infGprime M] with ω hω_doub hω_low
  refine ⟨hω_doub, fun Φ hΦ ↦ ?_⟩
  rw [hω_low Φ hΦ, hinf]

/-- Almost sure equality of set dimensions (`\label{cor:asdimF}`): under the product IFS law
`Measure.infinitePi (fun _ : ℕ ↦ F.Q)`, almost surely `dimH (moranSet F u) = ENNReal.ofReal D` and
simultaneously for every large dimension function `Φ`,
`upperPhiDimSet Φ (moranSet F u) = ENNReal.ofReal D` and
`lowerPhiDimSet Φ (moranSet F u) = ENNReal.ofReal D`. -/
theorem ae_forall_phiDimSet_moranSet_eq_hausdorffDimParam :
    ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ F.Q),
      dimH (moranSet F u) = ENNReal.ofReal (hausdorffDimParam F) ∧
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimSet Φ (moranSet F u) = ENNReal.ofReal (hausdorffDimParam F) ∧
        lowerPhiDimSet Φ (moranSet F u) = ENNReal.ofReal (hausdorffDimParam F) := by
  let D := hausdorffDimParam F
  let M := gibbsModel F D
  have hae_M : ∀ᵐ ω ∂M.prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimSet Φ (moranSet F (Prod.fst ∘ ω)) = ENNReal.ofReal D ∧
        lowerPhiDimSet Φ (moranSet F (Prod.fst ∘ ω)) = ENNReal.ofReal D := by
    filter_upwards [ae_support_moranMeasure_eq_moranSet M,
      ae_isSupportDoubling_gibbsModel F D,
      ae_forall_upperPhiDimMeasure_eq_supG M,
      ae_forall_lowerPhiDimMeasure_eq_infGprime M] with ω hsupp hdoub hup hlow Φ hΦ
    have hup_eq : upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D :=
      (hup Φ hΦ).trans (by rw [supG_gibbsModel_hausdorffDimParam])
    have hlow_eq : lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D :=
      (hlow Φ hΦ).trans (by rw [infGprime_gibbsModel_hausdorffDimParam])
    exact phiDimSet_moranSet_eq_of_measure_eq F rfl hΦ.1 hsupp hdoub hup_eq hlow_eq
  have hae_set : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ ↦ F.Q),
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimSet Φ (moranSet F u) = ENNReal.ofReal D ∧
        lowerPhiDimSet Φ (moranSet F u) = ENNReal.ofReal D :=
    ae_infinitePi_of_dependentModelOfUniformLower F (gibbsWeight F D) (measurable_gibbsWeight F D)
      (sum_gibbsWeight F D) (gibbsLowerBound_pos F D) (gibbsLowerBound_le_gibbsWeight F D) hae_M
  filter_upwards [ae_dimH_moranSet_eq F, hae_set] with u hdim hphi
  exact ⟨hdim, hphi⟩

/-- Variational minimum of almost sure upper $\Phi$-dimension over dependent models
(`\label{cor:asdimF}`): for every large dimension function `Φ`, the infimum of the almost sure
values of `upperPhiDimMeasure Φ (moranMeasure M ω)` over dependent models extending `F` equals
`ENNReal.ofReal (hausdorffDimParam F)` and is attained. -/
theorem sInf_dependent_asdim_upperPhiDimMeasure {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    sInf { y : ℝ≥0∞ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
      ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } =
        ENNReal.ofReal (hausdorffDimParam F) ∧
      ENNReal.ofReal (hausdorffDimParam F) ∈
        { y : ℝ≥0∞ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
          ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } := by
  let S : Set ℝ≥0∞ :=
    { y : ℝ≥0∞ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
      ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y }
  have hmem : ENNReal.ofReal (hausdorffDimParam F) ∈ S := by
    rcases thm_upper_dependent F le_rfl with ⟨M, hMF, hae⟩
    exact ⟨M, hMF, hae.mono fun _ hω ↦ hω.2 Φ hΦ⟩
  have hlb : ∀ y ∈ S, ENNReal.ofReal (hausdorffDimParam F) ≤ y := by
    rintro y ⟨M, hMF, hy⟩
    rcases ((ae_upperPhiDimMeasure_eq_supG M hΦ).and
      (ae_hausdorffDimParam_le_upperPhiDimMeasure M hΦ)).and hy |>.exists with
      ⟨_, ⟨_, hD_le⟩, rfl⟩
    exact (congrArg (fun G ↦ ENNReal.ofReal (hausdorffDimParam G)) hMF).symm.trans_le hD_le
  exact ⟨le_antisymm (sInf_le hmem) (le_sInf hlb), hmem⟩

/-- Variational maximum of almost sure lower $\Phi$-dimension over dependent models
(`\label{cor:asdimF}`): for every large dimension function `Φ`, the supremum of the almost sure
values of `lowerPhiDimMeasure Φ (moranMeasure M ω)` over dependent models extending `F` equals
`ENNReal.ofReal (hausdorffDimParam F)` and is attained. -/
theorem sSup_dependent_asdim_lowerPhiDimMeasure {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    sSup { y : ℝ≥0∞ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
      ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = y } =
        ENNReal.ofReal (hausdorffDimParam F) ∧
      ENNReal.ofReal (hausdorffDimParam F) ∈
        { y : ℝ≥0∞ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
          ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = y } := by
  let S : Set ℝ≥0∞ :=
    { y : ℝ≥0∞ | ∃ M : RandomMoranModel 𝒜 (ProbSimplex F.K), M.toMoranIFSFamily = F ∧
      ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = y }
  have hmem : ENNReal.ofReal (hausdorffDimParam F) ∈ S := by
    rcases thm_lower_dependent F (hausdorffDimParam_pos F) le_rfl with ⟨M, hMF, hae⟩
    exact ⟨M, hMF, hae.mono fun _ hω ↦ hω.2 Φ hΦ⟩
  have hub : ∀ y ∈ S, y ≤ ENNReal.ofReal (hausdorffDimParam F) := by
    rintro y ⟨M, hMF, hy⟩
    rcases (ae_lowerPhiDimMeasure_le_hausdorffDimParam M hΦ).and hy |>.exists with
      ⟨_, h_leD, rfl⟩
    exact h_leD.trans_eq (congrArg (fun G ↦ ENNReal.ofReal (hausdorffDimParam G)) hMF)
  exact ⟨le_antisymm (sSup_le hub) (le_sSup hmem), hmem⟩

end DependentMeasures

/-! ### Section 5: Equicontractive independent range and dimension gap measures -/

section IndependentGapMeasures

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- Equicontractive independent upper range (Section 5 preamble): when `F` is `F.Q`-almost surely
equicontractive, every `d ≥ hausdorffDimParam F` is attained almost surely as
`upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω)` simultaneously for all large `Φ`.
-/
theorem ae_equicontractive_independent_upper_range
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j)
    {d : ℝ} (hd : hausdorffDimParam F ≤ d) :
    ∃ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal d := by
  rcases exists_equicontractive_singleSupG_eq F heq hd with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel p)] with ω hω Φ hΦ
  exact (hω Φ hΦ).trans (by rw [← singleSupG_def, hp])

/-- Equicontractive independent lower range (Section 5 preamble): when `F` is `F.Q`-almost surely
equicontractive, every `d' ∈ (0, hausdorffDimParam F]` is attained almost surely as
`lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω)` simultaneously for all large `Φ`.
-/
theorem ae_equicontractive_independent_lower_range
    (heq : ∀ᵐ u ∂F.Q, ∀ i j : Fin F.K, F.ratio u i = F.ratio u j)
    {d' : ℝ} (hd0 : 0 < d') (hdD : d' ≤ hausdorffDimParam F) :
    ∃ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal d' := by
  rcases exists_equicontractive_singleInfGprime_eq F heq hd0 hdD with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  filter_upwards [ae_forall_lowerPhiDimMeasure_eq_infGprime (F.singleWeightModel p)] with ω hω Φ hΦ
  exact (hω Φ hΦ).trans (by rw [← singleInfGprime_def, hp])

/-- Measure-level general dimension gap theorem (`\label{thm:general_gap_condition}`): under
separation of natural Gibbs weights on positive-`Q` measurable sets `Υ₁, Υ₂ ⊆ 𝒜`, there exist
uniform `δ₁, δ₂ > 0` such that every independent model `M` extending `F` almost surely satisfies
`ENNReal.ofReal (D + δ₁) < upperPhiDimMeasure Φ (moranMeasure M ω)` and
`lowerPhiDimMeasure Φ (moranMeasure M ω) < ENNReal.ofReal (D - δ₂)` simultaneously for all large
dimension functions `Φ`. -/
theorem ae_gap_of_naturalWeight_sep {Υ₁ Υ₂ : Set 𝒜}
    (hΥ₁_meas : MeasurableSet Υ₁) (hΥ₂_meas : MeasurableSet Υ₂)
    (hΥ₁_pos : 0 < F.Q Υ₁) (hΥ₂_pos : 0 < F.Q Υ₂) {i : Fin F.K}
    (hsep : sSup ((fun u ↦ naturalWeight F u i) '' Υ₁) <
      sInf ((fun u ↦ naturalWeight F u i) '' Υ₂)) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      ∀ {𝒲 : Type*} [MeasurableSpace 𝒲] (R : Measure 𝒲) (M : RandomMoranModel 𝒜 𝒲),
        M.toMoranIFSFamily = F → M.IsIndependent R →
          ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
            ENNReal.ofReal (hausdorffDimParam F + δ₁) <
              upperPhiDimMeasure Φ (moranMeasure M ω) ∧
            lowerPhiDimMeasure Φ (moranMeasure M ω) <
              ENNReal.ofReal (hausdorffDimParam F - δ₂) := by
  rcases exists_gap_of_naturalWeight_sep F hΥ₁_meas hΥ₂_meas hΥ₁_pos hΥ₂_pos hsep with
    ⟨δ₁, hδ₁, δ₂, hδ₂, hgap⟩
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, fun R M hMF hInd ↦ ?_⟩
  rcases hgap R M hMF hInd with ⟨_, _, hsup, hinf⟩
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG M,
    ae_forall_lowerPhiDimMeasure_eq_infGprime M] with ω hup hlow Φ hΦ
  rw [hup Φ hΦ, hlow Φ hΦ]
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff (supG_pos M)).mpr hsup, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (infGprime_pos M) hinf)).mpr hinf

/-- Measure-level finite-alphabet gap (`\label{cor:gap_finite}`(1)): when `𝒜` has positive
singleton probabilities `0 < F.Q {u}` and `naturalWeight F j i ≠ naturalWeight F j' i` for some
`i, j, j'`, there exist uniform `δ₁, δ₂ > 0` separating all independent measure dimensions away
from `D`. -/
theorem ae_gap_finite_of_naturalWeight_ne [MeasurableSingletonClass 𝒜]
    (hQ : ∀ u : 𝒜, 0 < F.Q {u})
    (hne : ∃ (i : Fin F.K) (j j' : 𝒜), naturalWeight F j i ≠ naturalWeight F j' i) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      ∀ {𝒲 : Type*} [MeasurableSpace 𝒲] (R : Measure 𝒲) (M : RandomMoranModel 𝒜 𝒲),
        M.toMoranIFSFamily = F → M.IsIndependent R →
          ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
            ENNReal.ofReal (hausdorffDimParam F + δ₁) <
              upperPhiDimMeasure Φ (moranMeasure M ω) ∧
            lowerPhiDimMeasure Φ (moranMeasure M ω) <
              ENNReal.ofReal (hausdorffDimParam F - δ₂) := by
  rcases exists_gap_finite_of_naturalWeight_ne F hQ hne with ⟨δ₁, hδ₁, δ₂, hδ₂, hgap⟩
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, fun R M hMF hInd ↦ ?_⟩
  rcases hgap R M hMF hInd with ⟨_, _, hsup, hinf⟩
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG M,
    ae_forall_lowerPhiDimMeasure_eq_infGprime M] with ω hup hlow Φ hΦ
  rw [hup Φ hΦ, hlow Φ hΦ]
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff (supG_pos M)).mpr hsup, ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (infGprime_pos M) hinf)).mpr hinf

/-- Measure-level equality case (`\label{cor:gap_finite}`(2) and remark at lines 1286–1290): if
`naturalWeight F u i` is independent of `u : 𝒜`, then a single valid probability vector `p`
satisfies `Gfunc (F.singleWeightModel p) θ = D` and `GprimeFunc (F.singleWeightModel p) θ = D` for
all `θ : ℝ`, and almost surely simultaneously for all large `Φ`,
`lowerPhiDimMeasure Φ = upperPhiDimMeasure Φ = ENNReal.ofReal D`. -/
theorem ae_singleWeight_eq_hausdorffDimParam_of_naturalWeight_const
    (hconst : ∀ (i : Fin F.K) (j j' : 𝒜), naturalWeight F j i = naturalWeight F j' i) :
    ∃ p : ValidProbVec F.K,
      let M := F.singleWeightModel p
      let D := hausdorffDimParam F
      (∀ θ : ℝ, Gfunc M θ = D ∧ GprimeFunc M θ = D) ∧
      ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        lowerPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D ∧
        upperPhiDimMeasure Φ (moranMeasure M ω) = ENNReal.ofReal D := by
  rcases exists_singleWeight_eq_hausdorffDimParam_of_naturalWeight_const F hconst with
    ⟨p, _, _, hsup, hinf, hθ⟩
  refine ⟨p, hθ, ?_⟩
  filter_upwards [ae_forall_lowerPhiDimMeasure_eq_infGprime (F.singleWeightModel p),
    ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel p)] with ω hlow hup Φ hΦ
  exact ⟨(hlow Φ hΦ).trans (by rw [hinf]), (hup Φ hΦ).trans (by rw [hsup])⟩

end IndependentGapMeasures

/-! ### Section 5.2: Continuity, reduction, boundary behavior, and full interval attainment -/

section SingleAndFiniteContinuity

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

/-- The `ℝ≥0∞`-valued almost sure upper large $\Phi$-dimension map
`p ↦ ENNReal.ofReal (singleSupG F p)` on `ValidProbVec F.K`. -/
@[expose] noncomputable def asUpperPhiDim (p : ValidProbVec F.K) : ℝ≥0∞ :=
  ENNReal.ofReal (singleSupG F p)

/-- The `ℝ≥0∞`-valued almost sure lower large $\Phi$-dimension map
`p ↦ ENNReal.ofReal (singleInfGprime F p)` on `ValidProbVec F.K`. -/
@[expose] noncomputable def asLowerPhiDim (p : ValidProbVec F.K) : ℝ≥0∞ :=
  ENNReal.ofReal (singleInfGprime F p)

lemma asUpperPhiDim_def (p : ValidProbVec F.K) :
    asUpperPhiDim F p = ENNReal.ofReal (singleSupG F p) := rfl

lemma asLowerPhiDim_def (p : ValidProbVec F.K) :
    asLowerPhiDim F p = ENNReal.ofReal (singleInfGprime F p) := rfl

lemma ae_upperPhiDimMeasure_eq_asUpperPhiDim (p : ValidProbVec F.K) :
    ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = asUpperPhiDim F p :=
  ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel p)

lemma ae_lowerPhiDimMeasure_eq_asLowerPhiDim (p : ValidProbVec F.K) :
    ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = asLowerPhiDim F p :=
  ae_forall_lowerPhiDimMeasure_eq_infGprime (F.singleWeightModel p)

/-- Continuity of the almost sure upper large $\Phi$-dimension map
`p ↦ asUpperPhiDim F p` on `ValidProbVec F.K` (`\label{prop:single_continuous}` corollary). -/
theorem continuous_asUpperPhiDim : Continuous (asUpperPhiDim F) :=
  ENNReal.continuous_ofReal.comp (continuous_singleSupG F)

/-- Continuity of the almost sure lower large $\Phi$-dimension map
`p ↦ asLowerPhiDim F p` on `ValidProbVec F.K` (`\label{prop:single_continuous}` corollary). -/
theorem continuous_asLowerPhiDim : Continuous (asLowerPhiDim F) :=
  ENNReal.continuous_ofReal.comp (continuous_singleInfGprime F)

/-- Independent finite-`𝒲` random Moran model parameterized by a tuple of valid probability
vectors `p : 𝒲 → ValidProbVec F.K` under a fixed probability measure `R` on a finite discrete
parameter space `𝒲`. -/
@[expose] noncomputable def finiteWeightModel {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R]
    (p : 𝒲 → ValidProbVec F.K) : RandomMoranModel 𝒜 𝒲 where
  toMoranIFSFamily := F
  weight := fun v i ↦ (p v).1 i
  measurable_weight := fun _ ↦ measurable_of_finite _
  weight_nonneg := fun v i ↦ ((p v).2.1 i).le
  sum_weight_eq_one := fun v ↦ (p v).2.2
  P := F.Q.prod R
  isProb_P := inferInstance
  map_fst_P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  neg_moment := by
    have : Nonempty 𝒲 := nonempty_of_isProbabilityMeasure R
    refine ⟨1, zero_lt_one, fun i ↦ ?_⟩
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun v : 𝒲 ↦ (p v).1 i)
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ (p v).2.1 i
    have hle : ∀ q : 𝒜 × 𝒲, (ENNReal.ofReal ((p q.2).1 i)) ^ (-1 : ℝ) ≤
        (ENNReal.ofReal ε)⁻¹ := fun q ↦ by
      rw [ENNReal.rpow_neg_one]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.ofReal_le_ofReal (Finset.inf'_le (fun v : 𝒲 ↦ (p v).1 i) (Finset.mem_univ q.2)))
    calc ∫⁻ q : 𝒜 × 𝒲, (ENNReal.ofReal ((p q.2).1 i)) ^ (-1 : ℝ) ∂(F.Q.prod R)
        ≤ ∫⁻ _q, (ENNReal.ofReal ε)⁻¹ ∂(F.Q.prod R) := lintegral_mono hle
      _ = (ENNReal.ofReal ε)⁻¹ := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hε_pos)

@[simp]
lemma finiteWeightModel_weight {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R]
    (p : 𝒲 → ValidProbVec F.K) (v : 𝒲) (i : Fin F.K) :
    (finiteWeightModel F R p).weight v i = (p v).1 i := rfl

lemma finiteWeightModel_P_def {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R]
    (p : 𝒲 → ValidProbVec F.K) :
    (finiteWeightModel F R p).P = F.Q.prod R := rfl

lemma finiteWeightModel_isIndependent {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R]
    (p : 𝒲 → ValidProbVec F.K) :
    (finiteWeightModel F R p).IsIndependent R := rfl

private lemma abs_Hfunc_finiteWeightModel_sub_le {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R]
    (p q : 𝒲 → ValidProbVec F.K) {ε : ℝ} (hε : 0 ≤ ε)
    (hlog : ∀ v : 𝒲, ∀ j : Fin F.K, |Real.log ((p v).1 j) - Real.log ((q v).1 j)| ≤ ε)
    {χ : 𝒜 × 𝒲 → Fin F.K} (hχ : Measurable χ) :
    |Hfunc (finiteWeightModel F R p) χ - Hfunc (finiteWeightModel F R q) χ| ≤
      ε / (-Real.log F.B) := by
  let M₁ := finiteWeightModel F R p
  let M₂ := finiteWeightModel F R q
  have hχ₁ : Measurable (χ : 𝒜 × 𝒲 → Fin M₁.K) := hχ
  have hχ₂ : Measurable (χ : 𝒜 × 𝒲 → Fin M₂.K) := hχ
  have hint_p : Integrable (fun r : 𝒜 × 𝒲 ↦ Real.log ((p r.2).1 (χ r))) (F.Q.prod R) :=
    integrable_log_weight_comp M₁ hχ₁
  have hint_q : Integrable (fun r : 𝒜 × 𝒲 ↦ Real.log ((q r.2).1 (χ r))) (F.Q.prod R) :=
    integrable_log_weight_comp M₂ hχ₂
  have hden_bounds := integral_log_ratio_comp_bounds M₁ hχ₁
  have hden_le : ∫ r : 𝒜 × 𝒲, Real.log (F.ratio r.1 (χ r)) ∂(F.Q.prod R) ≤ Real.log F.B :=
    hden_bounds.2
  have hden_neg : ∫ r : 𝒜 × 𝒲, Real.log (F.ratio r.1 (χ r)) ∂(F.Q.prod R) < 0 :=
    lt_of_le_of_lt hden_le F.log_B_neg
  have hnum_abs :
      |∫ r : 𝒜 × 𝒲, (Real.log ((p r.2).1 (χ r)) - Real.log ((q r.2).1 (χ r))) ∂(F.Q.prod R)| ≤
        ε := by
    calc
      |∫ r : 𝒜 × 𝒲, (Real.log ((p r.2).1 (χ r)) - Real.log ((q r.2).1 (χ r))) ∂(F.Q.prod R)|
          ≤ ∫ r : 𝒜 × 𝒲, |Real.log ((p r.2).1 (χ r)) - Real.log ((q r.2).1 (χ r))|
              ∂(F.Q.prod R) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _r : 𝒜 × 𝒲, ε ∂(F.Q.prod R) :=
            integral_mono (hint_p.sub hint_q).abs (integrable_const _) fun r ↦ hlog r.2 (χ r)
      _ = ε := by simp
  change |(∫ r : 𝒜 × 𝒲, Real.log ((p r.2).1 (χ r)) ∂(F.Q.prod R)) /
        (∫ r : 𝒜 × 𝒲, Real.log (F.ratio r.1 (χ r)) ∂(F.Q.prod R)) -
      (∫ r : 𝒜 × 𝒲, Real.log ((q r.2).1 (χ r)) ∂(F.Q.prod R)) /
        (∫ r : 𝒜 × 𝒲, Real.log (F.ratio r.1 (χ r)) ∂(F.Q.prod R))| ≤ ε / (-Real.log F.B)
  rw [← sub_div, ← integral_sub hint_p hint_q, abs_div, abs_of_neg hden_neg]
  exact div_le_div₀ hε hnum_abs (neg_pos.mpr F.log_B_neg) (neg_le_neg hden_le)

private lemma exists_delta_log_close_finite {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    (R : Measure 𝒲) [IsProbabilityMeasure R]
    (q : 𝒲 → ValidProbVec F.K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : 𝒲 → ValidProbVec F.K, dist p q < δ →
      ∀ v : 𝒲, ∀ j : Fin F.K, |Real.log ((p v).1 j) - Real.log ((q v).1 j)| ≤ ε := by
  have : Nonempty 𝒲 := nonempty_of_isProbabilityMeasure R
  have : Nonempty (Fin F.K) := ⟨⟨0, F.K_pos⟩⟩
  have hcont : ∀ p₀ : 𝒲 × Fin F.K,
      ∃ δ > 0, ∀ x : ℝ, dist x ((q p₀.1).1 p₀.2) < δ →
        |Real.log x - Real.log ((q p₀.1).1 p₀.2)| < ε := fun ⟨v, j⟩ ↦ by
    have hc : ContinuousAt Real.log ((q v).1 j) := Real.continuousAt_log ((q v).2.1 j).ne'
    simpa [Real.dist_eq] using Metric.continuousAt_iff.mp hc ε hε
  choose δf hδf_pos hδf_lt using hcont
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p₀ _ ↦ hδf_pos p₀
  refine ⟨δ, hδ_pos, fun p hp v j ↦ ?_⟩
  have hv_lt : dist (p v) (q v) < δ := (dist_pi_lt_iff hδ_pos).mp hp v
  have hp_pi : dist (p v).1 (q v).1 < δ := hv_lt
  have hj_lt : dist ((p v).1 j) ((q v).1 j) < δf (v, j) :=
    lt_of_lt_of_le ((dist_pi_lt_iff hδ_pos).mp hp_pi j)
      (Finset.inf'_le δf (Finset.mem_univ (v, j)))
  exact (hδf_lt (v, j) ((p v).1 j) hj_lt).le

/-- Remark after Proposition `\label{prop:single_continuous}` (upper dimension): for a fixed
probability measure `R` on a finite discrete space `𝒲`, the map
`p ↦ supG (finiteWeightModel F R p)` is continuous on `𝒲 → ValidProbVec F.K`. -/
theorem continuous_supG_finiteWeightModel {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R] :
    Continuous (fun p : 𝒲 → ValidProbVec F.K ↦ supG (finiteWeightModel F R p)) := by
  rw [continuous_iff_continuousAt]; intro q
  rw [Metric.continuousAt_iff]; intro ε_tar hε_tar
  have hB_pos : 0 < -Real.log F.B := neg_pos.mpr F.log_B_neg
  let ε : ℝ := ε_tar * (-Real.log F.B) / 2
  have hε_pos : 0 < ε := div_pos (mul_pos hε_tar hB_pos) zero_lt_two
  rcases exists_delta_log_close_finite F R q hε_pos with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  have hlog := hδ p hp
  have hbound : ∀ r₁ r₂ : 𝒲 → ValidProbVec F.K,
      (∀ v j, |Real.log ((r₁ v).1 j) - Real.log ((r₂ v).1 j)| ≤ ε) →
      supG (finiteWeightModel F R r₁) ≤ supG (finiteWeightModel F R r₂) + ε / (-Real.log F.B) := by
    intro r₁ r₂ hlr
    rw [← supH_eq_supG (finiteWeightModel F R r₁)]
    refine csSup_le ⟨Hfunc (finiteWeightModel F R r₁) (maxIndex (finiteWeightModel F R r₁) 0),
        maxIndex (finiteWeightModel F R r₁) 0, measurable_maxIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    have hdiff := abs_Hfunc_finiteWeightModel_sub_le F R r₁ r₂ hε_pos.le hlr hχ
    have hle_sup : Hfunc (finiteWeightModel F R r₂) χ ≤ supG (finiteWeightModel F R r₂) :=
      Hfunc_le_supG (finiteWeightModel F R r₂) hχ
    linarith [(abs_le.mp hdiff).2]
  have h1 := hbound p q hlog
  have h2 := hbound q p (fun v j ↦ by rw [abs_sub_comm]; exact hlog v j)
  rw [Real.dist_eq, abs_lt]
  have heps_div : ε / (-Real.log F.B) = ε_tar / 2 := by
    dsimp only [ε]
    calc ε_tar * (-Real.log F.B) / 2 / (-Real.log F.B)
        = (ε_tar / 2) * ((-Real.log F.B) / (-Real.log F.B)) := by ring
      _ = ε_tar / 2 := by rw [div_self hB_pos.ne', mul_one]
  rw [heps_div] at h1 h2
  constructor <;> linarith

/-- Remark after Proposition `\label{prop:single_continuous}` (lower dimension): for a fixed
probability measure `R` on a finite discrete space `𝒲`, the map
`p ↦ infGprime (finiteWeightModel F R p)` is continuous on `𝒲 → ValidProbVec F.K`. -/
theorem continuous_infGprime_finiteWeightModel {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R] :
    Continuous (fun p : 𝒲 → ValidProbVec F.K ↦ infGprime (finiteWeightModel F R p)) := by
  rw [continuous_iff_continuousAt]; intro q
  rw [Metric.continuousAt_iff]; intro ε_tar hε_tar
  have hB_pos : 0 < -Real.log F.B := neg_pos.mpr F.log_B_neg
  let ε : ℝ := ε_tar * (-Real.log F.B) / 2
  have hε_pos : 0 < ε := div_pos (mul_pos hε_tar hB_pos) zero_lt_two
  rcases exists_delta_log_close_finite F R q hε_pos with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  have hlog := hδ p hp
  have hbound : ∀ r₁ r₂ : 𝒲 → ValidProbVec F.K,
      (∀ v j, |Real.log ((r₁ v).1 j) - Real.log ((r₂ v).1 j)| ≤ ε) →
      infGprime (finiteWeightModel F R r₂) - ε / (-Real.log F.B) ≤
        infGprime (finiteWeightModel F R r₁) := by
    intro r₁ r₂ hlr
    rw [← infH_eq_infGprime (finiteWeightModel F R r₁)]
    refine le_csInf ⟨Hfunc (finiteWeightModel F R r₁) (minIndex (finiteWeightModel F R r₁) 0),
        minIndex (finiteWeightModel F R r₁) 0, measurable_minIndex _ 0, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    have hdiff := abs_Hfunc_finiteWeightModel_sub_le F R r₁ r₂ hε_pos.le hlr hχ
    have hge_inf : infGprime (finiteWeightModel F R r₂) ≤ Hfunc (finiteWeightModel F R r₂) χ :=
      infGprime_le_Hfunc (finiteWeightModel F R r₂) hχ
    linarith [(abs_le.mp hdiff).1]
  have h1 := hbound p q hlog
  have h2 := hbound q p (fun v j ↦ by rw [abs_sub_comm]; exact hlog v j)
  rw [Real.dist_eq, abs_lt]
  have heps_div : ε / (-Real.log F.B) = ε_tar / 2 := by
    dsimp only [ε]
    calc ε_tar * (-Real.log F.B) / 2 / (-Real.log F.B)
        = (ε_tar / 2) * ((-Real.log F.B) / (-Real.log F.B)) := by ring
      _ = ε_tar / 2 := by rw [div_self hB_pos.ne', mul_one]
  rw [heps_div] at h1 h2
  constructor <;> linarith

/-- Continuity of the `ℝ≥0∞`-valued almost sure upper large $\Phi$-dimension map
for finite `𝒲`. -/
theorem continuous_asUpperPhiDim_finiteWeightModel {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R] :
    Continuous (fun p : 𝒲 → ValidProbVec F.K ↦ ENNReal.ofReal (supG (finiteWeightModel F R p))) :=
  ENNReal.continuous_ofReal.comp (continuous_supG_finiteWeightModel F R)

/-- Continuity of the `ℝ≥0∞`-valued almost sure lower large $\Phi$-dimension map
for finite `𝒲`. -/
theorem continuous_asLowerPhiDim_finiteWeightModel {𝒲 : Type*} [Fintype 𝒲] [MeasurableSpace 𝒲]
    [MeasurableSingletonClass 𝒲] (R : Measure 𝒲) [IsProbabilityMeasure R] :
    Continuous
      (fun p : 𝒲 → ValidProbVec F.K ↦ ENNReal.ofReal (infGprime (finiteWeightModel F R p))) :=
  ENNReal.continuous_ofReal.comp (continuous_infGprime_finiteWeightModel F R)

end SingleAndFiniteContinuity

/-! ### Measure-level variational reduction, boundary limits, and full range attainment -/

section MeasureIndependentRange

variable {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)

lemma iInf_asUpperPhiDim_eq_ofReal_iInf :
    (⨅ p : ValidProbVec F.K, asUpperPhiDim F p) =
      ENNReal.ofReal (⨅ p : ValidProbVec F.K, singleSupG F p) := by
  rcases exists_singleSupG_eq_iInf F with ⟨p₀, hp₀⟩
  refine le_antisymm ?_ ?_
  · refine (iInf_le (asUpperPhiDim F) p₀).trans_eq ?_
    rw [asUpperPhiDim_def, hp₀]
  · refine le_iInf fun p ↦ ENNReal.ofReal_le_ofReal ?_
    exact ciInf_le (bddBelow_range_singleSupG F) p

lemma iSup_asLowerPhiDim_eq_ofReal_iSup :
    (⨆ p : ValidProbVec F.K, asLowerPhiDim F p) =
      ENNReal.ofReal (⨆ p : ValidProbVec F.K, singleInfGprime F p) := by
  rcases exists_singleInfGprime_eq_iSup F with ⟨q₀, hq₀⟩
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_ciSup (bddAbove_range_singleInfGprime F) p
  · refine le_trans ?_ (le_iSup (asLowerPhiDim F) q₀)
    rw [asLowerPhiDim_def, hq₀]

/-- Lower bound over all independent models (Lemma at lines 1388–1407): let
`d = ⨅ p, asUpperPhiDim F p`. Then for any independent random Moran model `(R, M)` extending `F`,
almost surely `d ≤ upperPhiDimMeasure Φ (moranMeasure M ω)` simultaneously for all large `Φ`. -/
theorem iInf_asUpperPhiDim_le_upperPhiDimMeasure {𝒲 : Type*} [MeasurableSpace 𝒲]
    (R : Measure 𝒲) (M : RandomMoranModel 𝒜 𝒲) (hMF : M.toMoranIFSFamily = F)
    (hInd : M.IsIndependent R) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      (⨅ p : ValidProbVec F.K, asUpperPhiDim F p) ≤ upperPhiDimMeasure Φ (moranMeasure M ω) := by
  rw [iInf_asUpperPhiDim_eq_ofReal_iInf]
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG M] with ω hω Φ hΦ
  rw [hω Φ hΦ]
  exact ENNReal.ofReal_le_ofReal (iInf_singleSupG_le_supG_of_isIndependent F hMF hInd)

/-- Upper bound over all independent models (symmetric lower version): for any independent random
Moran model `(R, M)` extending `F`, almost surely
`lowerPhiDimMeasure Φ (moranMeasure M ω) ≤ ⨆ p, asLowerPhiDim F p` simultaneously for all large
`Φ`. -/
theorem ae_lowerPhiDimMeasure_le_iSup_asLowerPhiDim {𝒲 : Type*} [MeasurableSpace 𝒲]
    (R : Measure 𝒲) (M : RandomMoranModel 𝒜 𝒲) (hMF : M.toMoranIFSFamily = F)
    (hInd : M.IsIndependent R) :
    ∀ᵐ ω ∂M.prodMeasure, ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
      lowerPhiDimMeasure Φ (moranMeasure M ω) ≤ ⨆ p : ValidProbVec F.K, asLowerPhiDim F p := by
  rw [iSup_asLowerPhiDim_eq_ofReal_iSup]
  filter_upwards [ae_forall_lowerPhiDimMeasure_eq_infGprime M] with ω hω Φ hΦ
  rw [hω Φ hΦ]
  exact ENNReal.ofReal_le_ofReal (infGprime_le_iSup_singleInfGprime_of_isIndependent F hMF hInd)

/-- Measure-level variational reduction (Corollary at lines 1409–1416, upper dimension): for every
large dimension function `Φ`, the infimum of the almost sure values of
`upperPhiDimMeasure Φ (moranMeasure M ω)` over all independent models extending `F` equals
`⨅ p : ValidProbVec F.K, asUpperPhiDim F p`. -/
theorem sInf_independent_asdim_upperPhiDimMeasure_eq_iInf {Φ : ℝ → ℝ}
    (hΦ : IsLargeDimFunction Φ) :
    sInf { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
      ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } =
      ⨅ p : ValidProbVec F.K, asUpperPhiDim F p := by
  let S : Set ℝ≥0∞ :=
    { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
      ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y }
  have hmem : ∀ p : ValidProbVec F.K, asUpperPhiDim F p ∈ S := fun p ↦ by
    refine ⟨Measure.dirac ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩, simplexDiracModel F p, rfl,
      simplexDiracModel_isIndependent F p, ?_⟩
    filter_upwards [ae_upperPhiDimMeasure_eq_supG (simplexDiracModel F p) hΦ] with ω hω
    rw [hω, supG_simplexDiracModel F p, asUpperPhiDim_def]
  have hlb : ∀ y ∈ S, (⨅ p : ValidProbVec F.K, asUpperPhiDim F p) ≤ y := by
    rintro y ⟨R, M, hMF, hInd, hy⟩
    rcases ((iInf_asUpperPhiDim_le_upperPhiDimMeasure F R M hMF hInd).and hy).exists with
      ⟨_, h_le, rfl⟩
    exact h_le Φ hΦ
  exact le_antisymm (le_iInf fun p ↦ sInf_le (hmem p)) (le_sInf hlb)

/-- Measure-level variational reduction (Corollary at lines 1409–1416, lower dimension): for every
large dimension function `Φ`, the supremum of the almost sure values of
`lowerPhiDimMeasure Φ (moranMeasure M ω)` over all independent models extending `F` equals
`⨆ p : ValidProbVec F.K, asLowerPhiDim F p`. -/
theorem sSup_independent_asdim_lowerPhiDimMeasure_eq_iSup {Φ : ℝ → ℝ}
    (hΦ : IsLargeDimFunction Φ) :
    sSup { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
      ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = y } =
      ⨆ p : ValidProbVec F.K, asLowerPhiDim F p := by
  let S : Set ℝ≥0∞ :=
    { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K)) (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
      ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = y }
  have hmem : ∀ p : ValidProbVec F.K, asLowerPhiDim F p ∈ S := fun p ↦ by
    refine ⟨Measure.dirac ⟨p.1, fun i ↦ (p.2.1 i).le, p.2.2⟩, simplexDiracModel F p, rfl,
      simplexDiracModel_isIndependent F p, ?_⟩
    filter_upwards [ae_lowerPhiDimMeasure_eq_infGprime (simplexDiracModel F p) hΦ] with ω hω
    rw [hω, infGprime_simplexDiracModel F p, asLowerPhiDim_def]
  have hub : ∀ y ∈ S, y ≤ ⨆ p : ValidProbVec F.K, asLowerPhiDim F p := by
    rintro y ⟨R, M, hMF, hInd, hy⟩
    rcases ((ae_lowerPhiDimMeasure_le_iSup_asLowerPhiDim F R M hMF hInd).and hy).exists with
      ⟨_, h_le, rfl⟩
    exact h_le Φ hΦ
  exact le_antisymm (sSup_le hub) (iSup_le fun p ↦ le_sSup (hmem p))

/-- Measure-level boundary limits (`\label{prop:approachzeroandinfinity}`): for every `N > 0`,
there exists `ε > 0` such that for every valid single probability vector `p`, almost surely
simultaneously for all large dimension functions `Φ`, if some `p.1 j < ε` then
`ENNReal.ofReal N < upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω)`, and if some
`1 - ε < p.1 j` then
`lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) < ENNReal.ofReal (1 / N)`. -/
theorem ae_exists_eps_approach_infinity_and_zero {N : ℝ} (hN : 0 < N) :
    ∃ ε > 0, ∀ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        ((∃ j : Fin F.K, p.1 j < ε) →
          ENNReal.ofReal N < upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω)) ∧
        ((∃ j : Fin F.K, 1 - ε < p.1 j) →
          lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) <
            ENNReal.ofReal (1 / N)) := by
  rcases exists_eps_singleSupG_gt_and_singleInfGprime_lt F hN with ⟨ε, hε_pos, hε⟩
  refine ⟨ε, hε_pos, fun p ↦ ?_⟩
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel p),
    ae_forall_lowerPhiDimMeasure_eq_infGprime (F.singleWeightModel p)] with ω hup hlow Φ hΦ
  rw [hup Φ hΦ, hlow Φ hΦ, ← singleSupG_def, ← singleInfGprime_def]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hpos : 0 < singleSupG F p :=
      lt_of_lt_of_le (hausdorffDimParam_pos F) (hausdorffDimParam_le_singleSupG F p)
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ((hε p).1 hp)
  · exact (ENNReal.ofReal_lt_ofReal_iff (div_pos one_pos hN)).mpr ((hε p).2 hp)

/-- Measure-level minimal upper-dimension attainment (`\label{prop:min_single}`): there exists a
valid single probability vector `p₀ : ValidProbVec F.K` such that almost surely simultaneously for
all large dimension functions `Φ`,
`upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p₀) ω)` equals the infimum of all
attainable independent almost sure upper $\Phi$-dimensions. -/
theorem ae_exists_min_single_upperPhiDimMeasure :
    ∃ p₀ : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p₀).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p₀) ω) =
          ⨅ p : ValidProbVec F.K, asUpperPhiDim F p ∧
        upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p₀) ω) =
          sInf { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K))
            (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
            M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
            ∀ᵐ ω' ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω') = y } := by
  rcases exists_singleSupG_eq_iInf F with ⟨p₀, hp₀⟩
  refine ⟨p₀, ?_⟩
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel p₀)] with ω hω Φ hΦ
  have heq_inf : upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p₀) ω) =
      ⨅ p : ValidProbVec F.K, asUpperPhiDim F p := by
    rw [hω Φ hΦ, ← singleSupG_def, hp₀, iInf_asUpperPhiDim_eq_ofReal_iInf]
  exact ⟨heq_inf, heq_inf.trans (sInf_independent_asdim_upperPhiDimMeasure_eq_iInf F hΦ).symm⟩

/-- Measure-level maximal lower-dimension attainment (`\label{prop:max_single}`): there exists a
valid single probability vector `q₀ : ValidProbVec F.K` such that almost surely simultaneously for
all large dimension functions `Φ`,
`lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel q₀) ω)` equals the supremum of all
attainable independent almost sure lower $\Phi$-dimensions. -/
theorem ae_exists_max_single_lowerPhiDimMeasure :
    ∃ q₀ : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel q₀).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel q₀) ω) =
          ⨆ p : ValidProbVec F.K, asLowerPhiDim F p ∧
        lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel q₀) ω) =
          sSup { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K))
            (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
            M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
            ∀ᵐ ω' ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω') = y } := by
  rcases exists_singleInfGprime_eq_iSup F with ⟨q₀, hq₀⟩
  refine ⟨q₀, ?_⟩
  filter_upwards [ae_forall_lowerPhiDimMeasure_eq_infGprime (F.singleWeightModel q₀)] with ω hω Φ hΦ
  have heq_sup : lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel q₀) ω) =
      ⨆ p : ValidProbVec F.K, asLowerPhiDim F p := by
    rw [hω Φ hΦ, ← singleInfGprime_def, hq₀, iSup_asLowerPhiDim_eq_ofReal_iSup]
  exact ⟨heq_sup, heq_sup.trans (sSup_independent_asdim_lowerPhiDimMeasure_eq_iSup F hΦ).symm⟩

/-- Measure-level full upper interval attainment (`\label{thm:singlefull}`, upper half):
if `t : ℝ` satisfies `⨅ p, asUpperPhiDim F p ≤ ENNReal.ofReal t` (equivalently
`d ≤ ENNReal.ofReal t` where `d` is the infimum over all independent probability models), then
there exists a valid single probability vector `p : ValidProbVec F.K` such that almost surely
simultaneously for all large `Φ`,
`upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal t`. -/
theorem ae_singlefull_upperPhiDimMeasure {t : ℝ}
    (ht : (⨅ p : ValidProbVec F.K, asUpperPhiDim F p) ≤ ENNReal.ofReal t) :
    ∃ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        upperPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal t := by
  have hd_pos : 0 < ⨅ p : ValidProbVec F.K, singleSupG F p := by
    rcases exists_singleSupG_eq_iInf F with ⟨p₀, hp₀⟩
    rw [← hp₀]
    exact lt_of_lt_of_le (hausdorffDimParam_pos F) (hausdorffDimParam_le_singleSupG F p₀)
  have ht_pos : 0 < t := by
    by_contra ht0
    have h0 : ENNReal.ofReal t = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp ht0)
    rw [iInf_asUpperPhiDim_eq_ofReal_iInf, h0] at ht
    exact absurd ht (not_le_of_gt (ENNReal.ofReal_pos.mpr hd_pos))
  rw [iInf_asUpperPhiDim_eq_ofReal_iInf, ENNReal.ofReal_le_ofReal_iff ht_pos.le] at ht
  rcases exists_singleSupG_eq_of_ge F ht with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  filter_upwards [ae_forall_upperPhiDimMeasure_eq_supG (F.singleWeightModel p)] with ω hω Φ hΦ
  exact (hω Φ hΦ).trans (by rw [← singleSupG_def, hp])

/-- Measure-level full upper interval attainment (`\label{thm:singlefull}`, phrased directly via
`d = sInf_{R} odim_Φ μ_R` for any large dimension function `Φ`). -/
theorem ae_singlefull_upperPhiDimMeasure_of_sInf {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ)
    {t : ℝ}
    (ht : sInf { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K))
      (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
      ∀ᵐ ω ∂M.prodMeasure, upperPhiDimMeasure Φ (moranMeasure M ω) = y } ≤ ENNReal.ofReal t) :
    ∃ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Ψ : ℝ → ℝ, IsLargeDimFunction Ψ →
        upperPhiDimMeasure Ψ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal t := by
  rw [sInf_independent_asdim_upperPhiDimMeasure_eq_iInf F hΦ] at ht
  exact ae_singlefull_upperPhiDimMeasure F ht

/-- Measure-level full lower interval attainment (`\label{thm:singlefull}`, lower half):
for every `t' : ℝ` with `0 < t'` and `ENNReal.ofReal t' ≤ ⨆ p, asLowerPhiDim F p`, there exists a
valid single probability vector `p : ValidProbVec F.K` such that almost surely simultaneously for
all large `Φ`,
`lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal t'`. -/
theorem ae_singlefull_lowerPhiDimMeasure {t' : ℝ} (ht'0 : 0 < t')
    (ht' : ENNReal.ofReal t' ≤ ⨆ p : ValidProbVec F.K, asLowerPhiDim F p) :
    ∃ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Φ : ℝ → ℝ, IsLargeDimFunction Φ →
        lowerPhiDimMeasure Φ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal t' := by
  have hd'_pos : 0 < ⨆ p : ValidProbVec F.K, singleInfGprime F p := by
    let pu := uniformValidProbVec F.K F.K_pos
    exact lt_of_lt_of_le (singleInfGprime_pos F pu) (le_ciSup (bddAbove_range_singleInfGprime F) pu)
  rw [iSup_asLowerPhiDim_eq_ofReal_iSup, ENNReal.ofReal_le_ofReal_iff hd'_pos.le] at ht'
  rcases exists_singleInfGprime_eq_of_mem_Ioc F ht'0 ht' with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  filter_upwards [ae_forall_lowerPhiDimMeasure_eq_infGprime (F.singleWeightModel p)] with ω hω Φ hΦ
  exact (hω Φ hΦ).trans (by rw [← singleInfGprime_def, hp])

/-- Measure-level full lower interval attainment (`\label{thm:singlefull}`, phrased directly via
`d' = sSup_{R} udim_Φ μ_R` for any large dimension function `Φ`). -/
theorem ae_singlefull_lowerPhiDimMeasure_of_sSup {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ)
    {t' : ℝ} (ht'0 : 0 < t')
    (ht' : ENNReal.ofReal t' ≤ sSup { y : ℝ≥0∞ | ∃ (R : Measure (ProbSimplex F.K))
      (M : RandomMoranModel 𝒜 (ProbSimplex F.K)),
      M.toMoranIFSFamily = F ∧ M.IsIndependent R ∧
      ∀ᵐ ω ∂M.prodMeasure, lowerPhiDimMeasure Φ (moranMeasure M ω) = y }) :
    ∃ p : ValidProbVec F.K, ∀ᵐ ω ∂(F.singleWeightModel p).prodMeasure,
      ∀ Ψ : ℝ → ℝ, IsLargeDimFunction Ψ →
        lowerPhiDimMeasure Ψ (moranMeasure (F.singleWeightModel p) ω) = ENNReal.ofReal t' := by
  rw [sSup_independent_asdim_lowerPhiDimMeasure_eq_iSup F hΦ] at ht'
  exact ae_singlefull_lowerPhiDimMeasure F ht'0 ht'

end MeasureIndependentRange

end Papers.arxiv_2604_09899
