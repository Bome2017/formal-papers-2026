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

public import Papers.arxiv_2603_11002.MonodBranch
public import Papers.arxiv_2603_11002.WashoutGAS

/-!
# Two-Parameter Operating Diagrams and Bogdanov–Takens Bifurcation

Analytical two-parameter `(S_in, D)` operating diagrams for the three-dimensional mutualistic
chemostat model with benchmark Monod-mutualism growth functions `paperGrowthOne` and
`paperGrowthTwo` in both the mortality-free regime (`paperNoMortalityParams`) and the positive
mortality regime (`paperMortalityParams`), certified interval enclosures at `D = 1 / 5`,
continuity of the saddle-node limit-point curves `Γ_LP`, and analytical existence of the
codimension-two Bogdanov–Takens (`BT`) bifurcation point where `Γ_LP` and the Hopf locus `c₄ = 0`
meet with double-zero Jacobian spectrum. Proved under standard Lean axioms.

## Main declarations

- **Continuity of the saddle-node curve**:
  `continuousAt_monodFoldSubstrate_comp`, `continuousOn_monodFoldSin_paperNoMortality`,
  `continuousOn_monodFoldSin_paperMortality`.
- **Mortality-free operating diagram & witnesses**:
  `paperNoMortality_operatingDiagram`, `monodFoldSin_paperNoMortality_one_fifth_mem_Ioo`,
  `exists_saddleNode_paperNoMortality`, `no_posEq_and_washoutGAS_paperNoMortality_regimeJ0`,
  `exists_bistable_posEqs_paperNoMortality_regimeJ1`.
- **Operating diagram with mortality & Bogdanov–Takens point**:
  `paperMortality_operatingDiagram`, `exists_bogdanovTakens_paperMortality`.

## Source correspondence

- Preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 801–1088).
- `\label{SubSec-SanMort}`, `\label{Tab-ExiStabDO}`, `\label{FigDOSSMort}`, `\label{Eqs3SNProof}`
  (Proposition at lines 829–832, proof at lines 877–896):
  `continuousOn_monodFoldSin_paperNoMortality`, `paperNoMortality_operatingDiagram`,
  `monodFoldSin_paperNoMortality_one_fifth_mem_Ioo`, `exists_saddleNode_paperNoMortality`,
  `no_posEq_and_washoutGAS_paperNoMortality_regimeJ0`,
  `exists_bistable_posEqs_paperNoMortality_regimeJ1`.
- `\label{SubSec-AvMort}`, `\label{TabCurvBif}`, `\label{Tab-RegionOD}`
  (Proposition at lines 915–921, steady-state and Hopf spectral classification):
  `continuousOn_monodFoldSin_paperMortality`, `paperMortality_operatingDiagram`.
- `\label{Tab-VPDOMatc1}` (lines 1041, 1057, Bogdanov–Takens intersection of `Γ_LP` and `Γ_H`
  near `(S_in, D) ≈ (2.243, 0.550)`): `exists_bogdanovTakens_paperMortality`.

## Formalization notes

- `\label{Eqs3SNProof}` (lines 878, 884): writes `x₂ = F₁(x₁), x₁ = F₂(x₂), F₁'(x₁) F₂'(x₂) = 1`,
  swapping species arguments relative to `x₁ = F₁(x₂), x₂ = F₂(x₁)` (`\label{EquExisEet}`);
  formalized with consistent species arguments in `paperNoMortality_operatingDiagram`,
  `exists_saddleNode_paperNoMortality`, and `paperMortality_operatingDiagram`.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Function Matrix Metric ODE Polynomial Real Set Topology

/-! ### 1. Continuity of the Saddle-Node Fold Substrate and Critical Input Curve -/

/-- Along any parameter curves `f, g₁, g₂` continuous at `x₀` with `0 < f x₀`, `0 < g₁ x₀ < 4`,
and `0 < g₂ x₀ < 4`, the fold substrate `x ↦ monodFoldSubstrate (f x) (g₁ x) (g₂ x)` is continuous
at `x₀`. -/
theorem continuousAt_monodFoldSubstrate_comp {f g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hg₁ : ContinuousAt g₁ x₀) (hg₂ : ContinuousAt g₂ x₀)
    (hf₀ : 0 < f x₀) (hg₁_pos : 0 < g₁ x₀) (hg₁_lt : g₁ x₀ < 4)
    (hg₂_pos : 0 < g₂ x₀) (hg₂_lt : g₂ x₀ < 4) :
    ContinuousAt (fun x ↦ monodFoldSubstrate (f x) (g₁ x) (g₂ x)) x₀ := by
  let s₀ := monodFoldSubstrate (f x₀) (g₁ x₀) (g₂ x₀)
  let sMin₀ := monodBranchMinSubstrate (g₁ x₀) (g₂ x₀)
  have hs₀_gt : sMin₀ < s₀ :=
    (monodFoldSubstrate_spec hf₀ hg₁_pos hg₁_lt hg₂_pos hg₂_lt).1
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := max ((sMin₀ + s₀) / 2) (s₀ - ε / 2)
  let b := s₀ + ε / 2
  have ha_gt : sMin₀ < a := (by linarith : sMin₀ < (sMin₀ + s₀) / 2).trans_le (le_max_left _ _)
  have ha_lt : a < s₀ := max_lt (by linarith) (by linarith)
  have hb_gt : s₀ < b := by dsimp [b]; linarith
  have hab : a < b := ha_lt.trans hb_gt
  obtain ⟨hd_neg, hd_pos⟩ := (monodFoldSubstrate_mem_Ioo_iff hf₀ hg₁_pos hg₁_lt hg₂_pos hg₂_lt
    ha_gt hab).mp ⟨ha_lt, hb_gt⟩
  have hcont_min : ContinuousAt (fun x ↦ monodBranchMinSubstrate (g₁ x) (g₂ x)) x₀ := by
    rw [monodBranchMinSubstrate_def]
    refine ContinuousAt.sup ?_ ?_
    · exact (hg₁.mul continuousAt_const).div (continuousAt_const.sub hg₁) (by linarith)
    · exact (hg₂.mul continuousAt_const).div (continuousAt_const.sub hg₂) (by linarith)
  have hcont_deriv (s : ℝ) (hs : sMin₀ < s) :
      ContinuousAt (fun x ↦ monodBranchSinDeriv (f x) (g₁ x) (g₂ x) s) x₀ := by
    obtain ⟨_, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hg₁_pos hg₁_lt hg₂_pos hg₂_lt hs
    rw [monodBranchSinDeriv_def]
    refine (continuousAt_const.sub ?_).sub ?_
    · refine ((hg₁.div hf hf₀.ne').mul ((continuousAt_const.mul hg₂).div_const 25)).div ?_
        (pow_ne_zero 2 hA₂.ne')
      exact (((continuousAt_const.sub hg₂).mul continuousAt_const).sub
        (hg₂.mul continuousAt_const)).pow 2
    · refine ((hg₂.div hf hf₀.ne').mul ((continuousAt_const.mul hg₁).div_const 25)).div ?_
        (pow_ne_zero 2 hA₁.ne')
      exact (((continuousAt_const.sub hg₁).mul continuousAt_const).sub
        (hg₁.mul continuousAt_const)).pow 2
  have hev : ∀ᶠ x in 𝓝 x₀, 0 < f x ∧ 0 < g₁ x ∧ g₁ x < 4 ∧ 0 < g₂ x ∧ g₂ x < 4 ∧
      monodBranchMinSubstrate (g₁ x) (g₂ x) < a ∧
      monodBranchSinDeriv (f x) (g₁ x) (g₂ x) a < 0 ∧
      0 < monodBranchSinDeriv (f x) (g₁ x) (g₂ x) b := by
    refine ((hf.eventually (Ioi_mem_nhds hf₀)).and <|
      (hg₁.eventually (Ioo_mem_nhds hg₁_pos hg₁_lt)).and <|
      (hg₂.eventually (Ioo_mem_nhds hg₂_pos hg₂_lt)).and <|
      (hcont_min.eventually (Iio_mem_nhds ha_gt)).and <|
      ((hcont_deriv a ha_gt).eventually (Iio_mem_nhds hd_neg)).and <|
      (hcont_deriv b (ha_gt.trans hab)).eventually (Ioi_mem_nhds hd_pos)).mono ?_
    rintro x ⟨hfx, ⟨hg1a, hg1b⟩, ⟨hg2a, hg2b⟩, hmin, hda, hdb⟩
    exact ⟨hfx, hg1a, hg1b, hg2a, hg2b, hmin, hda, hdb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hfx, hg1a, hg1b, hg2a, hg2b, hmin, hda, hdb⟩ := hball hx
  obtain ⟨hlo, hhi⟩ :=
    (monodFoldSubstrate_mem_Ioo_iff hfx hg1a hg1b hg2a hg2b hmin hab).mpr ⟨hda, hdb⟩
  have ha_ge : s₀ - ε / 2 ≤ a := le_max_right _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp [b] at hhi; linarith, by dsimp [b] at hhi; linarith⟩

private theorem continuousAt_monodFoldSin_comp {f g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hg₁ : ContinuousAt g₁ x₀) (hg₂ : ContinuousAt g₂ x₀)
    (hf₀ : 0 < f x₀) (hg₁_pos : 0 < g₁ x₀) (hg₁_lt : g₁ x₀ < 4)
    (hg₂_pos : 0 < g₂ x₀) (hg₂_lt : g₂ x₀ < 4) :
    ContinuousAt (fun x ↦ monodFoldSin (f x) (g₁ x) (g₂ x)) x₀ := by
  let φ := fun x ↦ monodFoldSubstrate (f x) (g₁ x) (g₂ x)
  have hφ : ContinuousAt φ x₀ :=
    continuousAt_monodFoldSubstrate_comp hf hg₁ hg₂ hf₀ hg₁_pos hg₁_lt hg₂_pos hg₂_lt
  obtain ⟨_, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hg₁_pos hg₁_lt hg₂_pos hg₂_lt
    (monodFoldSubstrate_spec hf₀ hg₁_pos hg₁_lt hg₂_pos hg₂_lt).1
  have heq : (fun x ↦ monodFoldSin (f x) (g₁ x) (g₂ x)) = fun x ↦
      φ x + (g₁ x / f x) *
        (g₂ x * (1 / 5) * (1 / 10 + φ x) / ((4 - g₂ x) * φ x - g₂ x * (1 / 10))) +
      (g₂ x / f x) *
        (g₁ x * (3 / 10) * (1 / 5 + φ x) / ((4 - g₁ x) * φ x - g₁ x * (1 / 5))) := by
    ext x
    rw [monodFoldSin_apply, monodBranchSin_apply, monodBranchX1_apply, monodBranchX2_apply]
  rw [heq]
  refine (hφ.add ((hg₁.div hf hf₀.ne').mul ?_)).add ((hg₂.div hf hf₀.ne').mul ?_)
  · exact ((hg₂.mul continuousAt_const).mul (continuousAt_const.add hφ)).div
      (((continuousAt_const.sub hg₂).mul hφ).sub (hg₂.mul continuousAt_const)) hA₂.ne'
  · exact ((hg₁.mul continuousAt_const).mul (continuousAt_const.add hφ)).div
      (((continuousAt_const.sub hg₁).mul hφ).sub (hg₁.mul continuousAt_const)) hA₁.ne'

/-- Continuity of the mortality-free saddle-node input curve `d ↦ monodFoldSin d d d` on
`Ioo 0 4`. -/
theorem continuousOn_monodFoldSin_paperNoMortality :
    ContinuousOn (fun d ↦ monodFoldSin d d d) (Ioo 0 4) := fun _ hd ↦
  (continuousAt_monodFoldSin_comp continuousAt_id continuousAt_id continuousAt_id
    hd.1 hd.1 hd.2 hd.1 hd.2).continuousWithinAt

/-- Continuity of the saddle-node input curve `d ↦ monodFoldSin d (d + 4 / 5) (d + 3 / 2)` on
`Ioo 0 (5 / 2)` in the positive mortality regime. -/
theorem continuousOn_monodFoldSin_paperMortality :
    ContinuousOn (fun d ↦ monodFoldSin d (d + 4 / 5) (d + 3 / 2)) (Ioo 0 (5 / 2)) := fun _ hd ↦
  (continuousAt_monodFoldSin_comp (f := fun x ↦ x) (g₁ := fun x ↦ x + 4 / 5)
    (g₂ := fun x ↦ x + 3 / 2) continuousAt_id
    (continuousAt_id.add continuousAt_const) (continuousAt_id.add continuousAt_const)
    hd.1 (by linarith [hd.1]) (by linarith [hd.2])
    (by linarith [hd.1]) (by linarith [hd.2])).continuousWithinAt

/-! ### 2. Global Operating Diagram Without Mortality and Certified `D = 1 / 5` Witnesses -/

/-- **Global two-parameter operating diagram without mortality**: for
`P = paperNoMortalityParams sIn d` with `0 < sIn` and `0 < d`, `washoutEquilibrium P` is always
locally exponentially stable on `ODE.nonnegOrthant (Fin 3)`, and the `(sIn, d)`-quarter-plane
partitions into:
- the washout region `4 ≤ d ∨ sIn < monodFoldSin d d d`, where no positive coexistence equilibrium
  exists and `washoutEquilibrium P` is globally asymptotically stable in
  `ODE.nonnegOrthant (Fin 3)`;
- the saddle-node curve `d < 4 ∧ sIn = monodFoldSin d d d`, where a unique positive equilibrium
  `uLP` exists with `c₃ = 0`, `det(J*) = 0`, and unit isocline-slope product;
- the bistable coexistence region `d < 4 ∧ monodFoldSin d d d < sIn`, where exact two distinct
  positive equilibria `{u₁, u₂}` exist (`u₁ 0 < sLP < u₂ 0`), with `u₁` locally exponentially
  stable (`c₃ > 0`) and `u₂` unstable (`c₃ < 0`). -/
theorem paperNoMortality_operatingDiagram {sIn d : ℝ} (hsIn : 0 < sIn) (hd : 0 < d) :
    let P := paperNoMortalityParams sIn d
    IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) (washoutEquilibrium P) ∧
      (4 ≤ d ∨ sIn < monodFoldSin d d d →
        (¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u) ∧
          IsGloballyAsymptoticallyStableIn (chemostatField P paperGrowthOne paperGrowthTwo)
            (nonnegOrthant (Fin 3)) (washoutEquilibrium P)) ∧
      (d < 4 ∧ sIn = monodFoldSin d d d →
        let sLP := monodFoldSubstrate d d d
        let uLP := chemostatVec sLP (monodBranchX1 d sLP) (monodBranchX2 d sLP)
        {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {uLP} ∧
          routhCoeffThree P paperGrowthOne paperGrowthTwo uLP = 0 ∧
          (chemostatJacobian P paperGrowthOne paperGrowthTwo uLP).det = 0 ∧
          deriv (isoclineFnOne P paperGrowthOne) (uLP 2) *
            deriv (isoclineFnTwo P paperGrowthTwo) (uLP 1) = 1) ∧
      (d < 4 ∧ monodFoldSin d d d < sIn →
        ∃ u₁ u₂,
          {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
          u₁ ≠ u₂ ∧
          u₁ 0 < monodFoldSubstrate d d d ∧
          monodFoldSubstrate d d d < u₂ 0 ∧
          0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
          IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
            (nonnegOrthant (Fin 3)) u₁ ∧
          routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
          ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
            (nonnegOrthant (Fin 3)) u₂) := by
  dsimp only
  have hPEq : paperNoMortalityParams sIn d = ⟨sIn, d, d, d⟩ := by
    rw [paperNoMortalityParams_def, ChemostatParams.noMortality_def]
  have hP : (paperNoMortalityParams sIn d).HasPosRates := by
    rw [hPEq, ChemostatParams.hasPosRates_iff]
    exact ⟨hsIn, hd, hd, hd⟩
  have hf₁ := isObligateMutualismGrowth_paperGrowthOne
  have hf₂ := isObligateMutualismGrowth_paperGrowthTwo
  refine ⟨isExpStableOn_washoutEquilibrium hP hf₁ hf₂, fun hJ0 ↦ ?_, fun ⟨hd_lt, heq⟩ ↦ ?_,
    fun ⟨hd_lt, hgt⟩ ↦ ?_⟩
  · have hno : ¬ ∃ u, IsPositiveEquilibrium (paperNoMortalityParams sIn d)
        paperGrowthOne paperGrowthTwo u := by
      rw [hPEq]
      rcases le_or_gt 4 d with hge | hd_lt
      · exact no_isPositiveEquilibrium_of_ge_four hd hd hd (Or.inl hge)
      · rcases hJ0 with hge | hlt
        · linarith
        · exact (monodBranch_equilibrium_trichotomy hsIn hd hd hd_lt hd hd_lt).1 hlt
    refine ⟨hno, ?_⟩
    rw [paperNoMortalityParams_def] at hno ⊢
    exact isGloballyAsymptoticallyStableIn_washoutEquilibrium_of_noMortality hsIn hd hf₁ hf₂ hno
  · rw [hPEq]
    exact (monodBranch_equilibrium_trichotomy hsIn hd hd hd_lt hd hd_lt).2.1 heq
  · obtain ⟨s₁, hs₁_Ioo, s₂, hs₂_Ioi, _, _, hset, hne, hc₃_1, hc₃_2, hnot_exp2⟩ :=
      (monodBranch_equilibrium_trichotomy hsIn hd hd hd_lt hd hd_lt).2.2 hgt
    let u₁ := chemostatVec s₁ (monodBranchX1 d s₁) (monodBranchX2 d s₁)
    let u₂ := chemostatVec s₂ (monodBranchX1 d s₂) (monodBranchX2 d s₂)
    rw [← hPEq] at hset hc₃_1 hc₃_2 hnot_exp2
    have hu₁ : IsPositiveEquilibrium (paperNoMortalityParams sIn d)
        paperGrowthOne paperGrowthTwo u₁ := by
      have hmem : u₁ ∈ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := mem_insert u₁ {u₂}
      rwa [← hset, mem_ofPred_eq] at hmem
    have hslope : deriv (isoclineFnOne (paperNoMortalityParams sIn d) paperGrowthOne) (u₁ 2) *
        deriv (isoclineFnTwo (paperNoMortalityParams sIn d) paperGrowthTwo) (u₁ 1) < 1 :=
      (routhCoeffThree_pos_iff_deriv_mul_lt_one hP hf₁ hf₂ hu₁).mp hc₃_1
    have hexp1 : IsExpStableOn (chemostatField (paperNoMortalityParams sIn d)
        paperGrowthOne paperGrowthTwo) (nonnegOrthant (Fin 3)) u₁ := by
      rw [paperNoMortalityParams_def] at hu₁ hslope ⊢
      exact (isExpStableOn_noMortality_iff hsIn hd hf₁ hf₂ hu₁).mpr hslope
    exact ⟨u₁, u₂, hset, hne, by simpa [u₁] using hs₁_Ioo.2, by simpa [u₂] using hs₂_Ioi,
      hc₃_1, hexp1, hc₃_2, hnot_exp2⟩

/-- Certified enclosures `monodFoldSubstrate (1 / 5) (1 / 5) (1 / 5) ∈ (0.0758, 0.0760)` and
`monodFoldSin (1 / 5) (1 / 5) (1 / 5) ∈ (0.1687, 0.1688)` for the mortality-free slice
`D = 1 / 5`. -/
theorem monodFoldSin_paperNoMortality_one_fifth_mem_Ioo :
    monodFoldSubstrate (1 / 5) (1 / 5) (1 / 5) ∈ Ioo (758 / 10000) (760 / 10000) ∧
      monodFoldSin (1 / 5) (1 / 5) (1 / 5) ∈ Ioo (1687 / 10000) (1688 / 10000) := by
  let a : ℝ := 7589 / 100000
  let b : ℝ := 7591 / 100000
  have ha_min : monodBranchMinSubstrate (1 / 5) (1 / 5) < a := by
    rw [monodBranchMinSubstrate_apply]; dsimp [a]; norm_num
  have hs : monodFoldSubstrate (1 / 5) (1 / 5) (1 / 5) ∈ Ioo a b := by
    rw [monodFoldSubstrate_mem_Ioo_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ha_min (by dsimp [a, b]; norm_num)]
    rw [monodBranchSinDeriv_apply, monodBranchSinDeriv_apply]
    dsimp [a, b]
    norm_num
  refine ⟨⟨by dsimp [a] at hs; linarith [hs.1], by dsimp [b] at hs; linarith [hs.2]⟩, ?_⟩
  let sLP := monodFoldSubstrate (1 / 5) (1 / 5) (1 / 5)
  change sLP ∈ Ioo a b at hs
  have hx₁_lo : monodBranchX1 (1 / 5) b ≤ monodBranchX1 (1 / 5) sLP :=
    monodBranchX1_antitone (by norm_num) (by norm_num) (by dsimp [a] at hs; linarith [hs.1]) hs.2.le
  have hx₁_hi : monodBranchX1 (1 / 5) sLP ≤ monodBranchX1 (1 / 5) a :=
    monodBranchX1_antitone (by norm_num) (by norm_num) (by dsimp [a]; norm_num) hs.1.le
  have hx₂_lo : monodBranchX2 (1 / 5) b ≤ monodBranchX2 (1 / 5) sLP :=
    monodBranchX2_antitone (by norm_num) (by norm_num) (by dsimp [a] at hs; linarith [hs.1]) hs.2.le
  have hx₂_hi : monodBranchX2 (1 / 5) sLP ≤ monodBranchX2 (1 / 5) a :=
    monodBranchX2_antitone (by norm_num) (by norm_num) (by dsimp [a]; norm_num) hs.1.le
  have hlo : 1687 / 10000 < a + monodBranchX1 (1 / 5) b + monodBranchX2 (1 / 5) b := by
    rw [monodBranchX1_apply, monodBranchX2_apply]; dsimp [a, b]; norm_num
  have hhi : b + monodBranchX1 (1 / 5) a + monodBranchX2 (1 / 5) a < 1688 / 10000 := by
    rw [monodBranchX1_apply, monodBranchX2_apply]; dsimp [a, b]; norm_num
  rw [monodFoldSin_apply, monodBranchSin_apply,
    show ((1 / 5 : ℝ) / (1 / 5)) = 1 by norm_num, one_mul, one_mul]
  change 1687 / 10000 < sLP + monodBranchX1 (1 / 5) sLP + monodBranchX2 (1 / 5) sLP ∧
    sLP + monodBranchX1 (1 / 5) sLP + monodBranchX2 (1 / 5) sLP < 1688 / 10000
  have hs_lo : a < sLP := hs.1
  have hs_hi : sLP < b := hs.2
  exact ⟨hlo.trans_le (add_le_add (add_le_add hs_lo.le hx₁_lo) hx₂_lo),
    (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hs_hi hx₁_hi) hx₂_hi).trans hhi⟩

/-- **Existence of the mortality-free saddle-node bifurcation parameter at `D = 1 / 5`**: there
exists `σ ∈ (0.1687, 0.1688)` at which `paperNoMortalityParams σ (1 / 5)` has a unique positive
coexistence equilibrium `u`, satisfying `c₃ = 0`, `det(J*) = 0`, and unit isocline-slope
product. -/
theorem exists_saddleNode_paperNoMortality :
    ∃ σ ∈ Ioo (1687 / 10000 : ℝ) (1688 / 10000), ∃ u,
      let P := paperNoMortalityParams σ (1 / 5)
      {v | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo v} = {u} ∧
        IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u ∧
        routhCoeffThree P paperGrowthOne paperGrowthTwo u = 0 ∧
        (chemostatJacobian P paperGrowthOne paperGrowthTwo u).det = 0 ∧
        deriv (isoclineFnOne P paperGrowthOne) (u 2) *
          deriv (isoclineFnTwo P paperGrowthTwo) (u 1) = 1 := by
  let σ := monodFoldSin (1 / 5) (1 / 5) (1 / 5)
  have hσ_mem := monodFoldSin_paperNoMortality_one_fifth_mem_Ioo.2
  have hσ_pos : 0 < σ := by linarith [hσ_mem.1]
  obtain ⟨_, _, hLP, _⟩ := paperNoMortality_operatingDiagram hσ_pos (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨hset, hc₃, hdet, htan⟩ := hLP ⟨by norm_num, rfl⟩
  let sLP := monodFoldSubstrate (1 / 5) (1 / 5) (1 / 5)
  let uLP := chemostatVec sLP (monodBranchX1 (1 / 5) sLP) (monodBranchX2 (1 / 5) sLP)
  have hu : IsPositiveEquilibrium (paperNoMortalityParams σ (1 / 5))
      paperGrowthOne paperGrowthTwo uLP := by
    have hmem : uLP ∈ ({uLP} : Set (EuclideanSpace ℝ (Fin 3))) := mem_singleton uLP
    rwa [← hset, mem_ofPred_eq] at hmem
  exact ⟨σ, hσ_mem, uLP, hset, hu, hc₃, hdet, htan⟩

/-- **Concrete washout-region witness without mortality**: at `S_in = 1 / 10` and `D = 1 / 5`, no
positive coexistence equilibrium exists and `washoutEquilibrium` is globally asymptotically stable
in `ODE.nonnegOrthant (Fin 3)`. -/
theorem no_posEq_and_washoutGAS_paperNoMortality_regimeJ0 :
    let P := paperNoMortalityParams (1 / 10) (1 / 5)
    (¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u) ∧
      IsGloballyAsymptoticallyStableIn
        (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) (washoutEquilibrium P) := by
  have hσ := monodFoldSin_paperNoMortality_one_fifth_mem_Ioo.2.1
  exact (paperNoMortality_operatingDiagram (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 5)).2.1 (Or.inr (by linarith))

/-- **Concrete bistable-coexistence witness without mortality**: at `S_in = 1 / 2` and `D = 1 / 5`,
`paperNoMortalityParams (1 / 2) (1 / 5)` admits exact two positive coexistence equilibria
`{u₁, u₂}` with `u₁ 0 ∈ (0.015, 0.025)` locally exponentially stable (`c₃ > 0`) and
`u₂ 0 ∈ (0.45, 0.47)` unstable (`c₃ < 0`). -/
theorem exists_bistable_posEqs_paperNoMortality_regimeJ1 :
    let P := paperNoMortalityParams (1 / 2) (1 / 5)
    ∃ u₁ u₂,
      {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
      u₁ ≠ u₂ ∧
      u₁ 0 ∈ Ioo (15 / 1000) (25 / 1000) ∧
      u₂ 0 ∈ Ioo (45 / 100) (47 / 100) ∧
      0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
      IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) u₁ ∧
      routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
      ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) u₂ := by
  dsimp only
  obtain ⟨hsLP_mem, hσ_mem⟩ := monodFoldSin_paperNoMortality_one_fifth_mem_Ioo
  obtain ⟨_, _, _, hJ1⟩ := paperNoMortality_operatingDiagram (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 5)
  obtain ⟨u₁, u₂, hset, hne, hu₁_lt, hu₂_gt, hc₃_1, hexp1, hc₃_2, hnot2⟩ :=
    hJ1 ⟨by norm_num, by linarith [hσ_mem.2]⟩
  have hPEq : paperNoMortalityParams (1 / 2) (1 / 5) = ⟨1 / 2, 1 / 5, 1 / 5, 1 / 5⟩ := by
    rw [paperNoMortalityParams_def, ChemostatParams.noMortality_def]
  have hu₁_pos : IsPositiveEquilibrium ⟨1 / 2, 1 / 5, 1 / 5, 1 / 5⟩
      paperGrowthOne paperGrowthTwo u₁ := by
    have hmem : u₁ ∈ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := mem_insert u₁ {u₂}
    rwa [← hset, hPEq, mem_ofPred_eq] at hmem
  have hu₂_pos : IsPositiveEquilibrium ⟨1 / 2, 1 / 5, 1 / 5, 1 / 5⟩
      paperGrowthOne paperGrowthTwo u₂ := by
    have hmem : u₂ ∈ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) :=
      mem_insert_of_mem u₁ (mem_singleton u₂)
    rwa [← hset, hPEq, mem_ofPred_eq] at hmem
  obtain ⟨hs₁_min, _, hs₁_eq⟩ := (isPositiveEquilibrium_iff_monodBranch (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hu₁_pos
  obtain ⟨_, _, hs₂_eq⟩ := (isPositiveEquilibrium_iff_monodBranch (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hu₂_pos
  have hanti := monodBranchSin_strictAntiOn_Ioc (d := 1 / 5) (d₁ := 1 / 5) (d₂ := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmono := monodBranchSin_strictMonoOn_Ici (d := 1 / 5) (d₁ := 1 / 5) (d₂ := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsMin_val : monodBranchMinSubstrate (1 / 5) (1 / 5) = 1 / 95 := by
    rw [monodBranchMinSubstrate_apply]; norm_num
  have hu₁_Ioo : u₁ 0 ∈ Ioo (15 / 1000) (25 / 1000) := by
    have h15 : 1 / 2 < monodBranchSin (1 / 5) (1 / 5) (1 / 5) (15 / 1000) := by
      rw [monodBranchSin_apply, monodBranchX1_apply, monodBranchX2_apply]; norm_num
    have h25 : monodBranchSin (1 / 5) (1 / 5) (1 / 5) (25 / 1000) < 1 / 2 := by
      rw [monodBranchSin_apply, monodBranchX1_apply, monodBranchX2_apply]; norm_num
    refine ⟨?_, ?_⟩
    · by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · linarith [heq ▸ hs₁_eq]
      · linarith [hanti ⟨hs₁_min, hu₁_lt.le⟩
          ⟨by linarith [hsMin_val], by linarith [hsLP_mem.1]⟩ hlt]
    · by_contra! hge
      rcases hge.eq_or_lt with heq | hgt
      · linarith [heq.symm ▸ hs₁_eq]
      · linarith [hanti ⟨by linarith [hsMin_val], by linarith [hsLP_mem.1]⟩
          ⟨hs₁_min, hu₁_lt.le⟩ hgt]
  have hu₂_Ioo : u₂ 0 ∈ Ioo (45 / 100) (47 / 100) := by
    have h45 : monodBranchSin (1 / 5) (1 / 5) (1 / 5) (45 / 100) < 1 / 2 := by
      rw [monodBranchSin_apply, monodBranchX1_apply, monodBranchX2_apply]; norm_num
    have h47 : 1 / 2 < monodBranchSin (1 / 5) (1 / 5) (1 / 5) (47 / 100) := by
      rw [monodBranchSin_apply, monodBranchX1_apply, monodBranchX2_apply]; norm_num
    refine ⟨?_, ?_⟩
    · by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · linarith [heq ▸ hs₂_eq]
      · have hm := hmono (mem_Ici.mpr hu₂_gt.le) (mem_Ici.mpr (by linarith [hsLP_mem.2])) hlt
        linarith
    · by_contra! hge
      rcases hge.eq_or_lt with heq | hgt
      · linarith [heq.symm ▸ hs₂_eq]
      · have hm := hmono (mem_Ici.mpr (by linarith [hsLP_mem.2])) (mem_Ici.mpr hu₂_gt.le) hgt
        linarith
  exact ⟨u₁, u₂, hset, hne, hu₁_Ioo, hu₂_Ioo, hc₃_1, hexp1, hc₃_2, hnot2⟩

/-! ### 3. Global Steady-State and Spectral Operating Diagram With Mortality -/

private lemma paperMortalityParams_eq (sIn d : ℝ) :
    paperMortalityParams sIn d = ⟨sIn, d, d + 4 / 5, d + 3 / 2⟩ := by
  ext <;> simp

/-- **Global steady-state and Routh–Hurwitz / Hopf spectral operating diagram with mortality**:
for `P = paperMortalityParams sIn d` (`d₁ = d + 4 / 5`, `d₂ = d + 3 / 2`) with `0 < sIn` and
`0 < d`, `washoutEquilibrium P` is always locally exponentially stable on
`ODE.nonnegOrthant (Fin 3)`, and:
- in the washout region `5 / 2 ≤ d ∨ sIn < monodFoldSin d d₁ d₂`, no positive coexistence
  equilibrium exists;
- on the saddle-node curve `d < 5 / 2 ∧ sIn = monodFoldSin d d₁ d₂`, a unique positive coexistence
  equilibrium `uLP` exists with `c₃ = 0`, `det(J*) = 0`, and unit isocline-slope product;
- in the supercritical region `d < 5 / 2 ∧ monodFoldSin d d₁ d₂ < sIn`, exact two distinct
  positive equilibria `{u₁, u₂}` exist (`u₁ 0 < sLP < u₂ 0`) with `0 < c₃(u₁)`, `c₃(u₂) < 0`
  (`u₂` unstable), and `u₁` unstable when `c₄(u₁) < 0`, undergoing spectral Hopf criticality with
  eigenvalues `-c₁ < 0` and `±i √c₂` (`c₂ > 0`) when `c₄(u₁) = 0`, and locally exponentially
  stable on `ODE.nonnegOrthant (Fin 3)` when `0 < c₄(u₁)`. -/
theorem paperMortality_operatingDiagram {sIn d : ℝ} (hsIn : 0 < sIn) (hd : 0 < d) :
    let P := paperMortalityParams sIn d
    let d₁ := d + 4 / 5
    let d₂ := d + 3 / 2
    IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
        (nonnegOrthant (Fin 3)) (washoutEquilibrium P) ∧
      (5 / 2 ≤ d ∨ sIn < monodFoldSin d d₁ d₂ →
        ¬ ∃ u, IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u) ∧
      (d < 5 / 2 ∧ sIn = monodFoldSin d d₁ d₂ →
        let sLP := monodFoldSubstrate d d₁ d₂
        let uLP := chemostatVec sLP (monodBranchX1 d₂ sLP) (monodBranchX2 d₁ sLP)
        {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {uLP} ∧
          routhCoeffThree P paperGrowthOne paperGrowthTwo uLP = 0 ∧
          (chemostatJacobian P paperGrowthOne paperGrowthTwo uLP).det = 0 ∧
          deriv (isoclineFnOne P paperGrowthOne) (uLP 2) *
            deriv (isoclineFnTwo P paperGrowthTwo) (uLP 1) = 1) ∧
      (d < 5 / 2 ∧ monodFoldSin d d₁ d₂ < sIn →
        ∃ u₁ u₂,
          {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {u₁, u₂} ∧
          u₁ ≠ u₂ ∧
          u₁ 0 < monodFoldSubstrate d d₁ d₂ ∧
          monodFoldSubstrate d d₁ d₂ < u₂ 0 ∧
          0 < routhCoeffThree P paperGrowthOne paperGrowthTwo u₁ ∧
          routhCoeffThree P paperGrowthOne paperGrowthTwo u₂ < 0 ∧
          ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
            (nonnegOrthant (Fin 3)) u₂ ∧
          (routhCoeffFour P paperGrowthOne paperGrowthTwo u₁ < 0 →
            ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
              (nonnegOrthant (Fin 3)) u₁) ∧
          (routhCoeffFour P paperGrowthOne paperGrowthTwo u₁ = 0 →
            0 < routhCoeffTwo P paperGrowthOne paperGrowthTwo u₁ ∧
              ((chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly.IsRoot
                  (-routhCoeffOne P paperGrowthOne paperGrowthTwo u₁) ∧
                -routhCoeffOne P paperGrowthOne paperGrowthTwo u₁ < 0) ∧
              aeval (⟨0, Real.sqrt (routhCoeffTwo P paperGrowthOne paperGrowthTwo u₁)⟩ : ℂ)
                (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly = 0 ∧
              aeval (⟨0, -Real.sqrt (routhCoeffTwo P paperGrowthOne paperGrowthTwo u₁)⟩ : ℂ)
                (chemostatJacobian P paperGrowthOne paperGrowthTwo u₁).charpoly = 0 ∧
              ¬ IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
                (nonnegOrthant (Fin 3)) u₁) ∧
          (0 < routhCoeffFour P paperGrowthOne paperGrowthTwo u₁ →
            IsExpStableOn (chemostatField P paperGrowthOne paperGrowthTwo)
              (nonnegOrthant (Fin 3)) u₁)) := by
  dsimp only
  let d₁ := d + 4 / 5
  let d₂ := d + 3 / 2
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₂ : 0 < d₂ := by dsimp [d₂]; linarith
  have hPEq := paperMortalityParams_eq sIn d
  have hP : (paperMortalityParams sIn d).HasPosRates := by
    rw [hPEq, ChemostatParams.hasPosRates_iff]
    exact ⟨hsIn, hd, hd₁, hd₂⟩
  have hf₁ := isObligateMutualismGrowth_paperGrowthOne
  have hf₂ := isObligateMutualismGrowth_paperGrowthTwo
  refine ⟨isExpStableOn_washoutEquilibrium hP hf₁ hf₂, fun hJ0 ↦ ?_, fun ⟨hd_lt, heq⟩ ↦ ?_,
    fun ⟨hd_lt, hgt⟩ ↦ ?_⟩
  · rw [hPEq]
    rcases le_or_gt (5 / 2) d with hge | hd_lt
    · exact no_isPositiveEquilibrium_of_ge_four hd hd₁ hd₂ (Or.inr (by linarith))
    · rcases hJ0 with hge | hlt
      · linarith
      · exact (monodBranch_equilibrium_trichotomy hsIn hd hd₁ (by dsimp [d₁]; linarith)
          hd₂ (by dsimp [d₂]; linarith)).1 hlt
  · rw [hPEq]
    exact (monodBranch_equilibrium_trichotomy hsIn hd hd₁ (by dsimp [d₁]; linarith)
      hd₂ (by dsimp [d₂]; linarith)).2.1 heq
  · have hd₁_lt : d₁ < 4 := by dsimp [d₁]; linarith
    have hd₂_lt : d₂ < 4 := by dsimp [d₂]; linarith
    obtain ⟨s₁, hs₁_Ioo, s₂, hs₂_Ioi, _, _, hset, hne, hc₃_1, hc₃_2, hnot2⟩ :=
      (monodBranch_equilibrium_trichotomy hsIn hd hd₁ hd₁_lt hd₂ hd₂_lt).2.2 hgt
    let u₁ := chemostatVec s₁ (monodBranchX1 d₂ s₁) (monodBranchX2 d₁ s₁)
    let u₂ := chemostatVec s₂ (monodBranchX1 d₂ s₂) (monodBranchX2 d₁ s₂)
    rw [← hPEq] at hset hc₃_1 hc₃_2 hnot2
    have hu₁ : IsPositiveEquilibrium (paperMortalityParams sIn d)
        paperGrowthOne paperGrowthTwo u₁ := by
      have hmem : u₁ ∈ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin 3))) := mem_insert u₁ {u₂}
      rwa [← hset, mem_ofPred_eq] at hmem
    have hslope := (routhCoeffThree_pos_iff_deriv_mul_lt_one hP hf₁ hf₂ hu₁).mp hc₃_1
    refine ⟨u₁, u₂, hset, hne, by simpa [u₁] using hs₁_Ioo.2, by simpa [u₂] using hs₂_Ioi,
      hc₃_1, hc₃_2, hnot2, fun hc₄_neg hexp ↦ ?_, fun hc₄_zero ↦ ?_, fun hc₄_pos ↦
        isExpStableOn_of_deriv_mul_lt_one_and_routhCoeffFour_pos hP hf₁ hf₂ hu₁ hslope hc₄_pos⟩
    · linarith [((isExpStableOn_iff_deriv_mul_lt_one_and_routhCoeffFour_pos hP hf₁ hf₂ hu₁).mp
        hexp).2]
    · obtain ⟨hc₂, _, hreal, ⟨_, him_pos, him_neg⟩, _, hnot1⟩ :=
        hopf_spectrum_of_routhCoeffThree_pos_of_routhCoeffFour_eq_zero hP hf₁ hf₂ hu₁ hc₃_1 hc₄_zero
      exact ⟨hc₂, hreal, him_pos, him_neg, hnot1⟩

/-! ### 4. Codimension-Two Bogdanov–Takens (`BT`) Bifurcation Point -/

private noncomputable def monodBranchRouthTwo (d₁ d₂ s : ℝ) : ℝ :=
  let E := d₁ / (5 * s * (1 / 5 + s))
  let F := d₂ / (10 * s * (1 / 10 + s))
  let Gx₂ := d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * s)
  let Hx₁ := d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * s)
  d₁ * E * monodBranchX1 d₂ s + d₂ * F * monodBranchX2 d₁ s +
    F * monodBranchX1 d₂ s * Gx₂ + E * monodBranchX2 d₁ s * Hx₁ - Gx₂ * Hx₁

private lemma routhCoeffTwo_monodBranch_eq (sIn d : ℝ) {d₁ d₂ s : ℝ} (hd₁ : 0 < d₁)
    (hd₁_lt : d₁ < 4) (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) (hs : monodBranchMinSubstrate d₁ d₂ < s) :
    routhCoeffTwo ⟨sIn, d, d₁, d₂⟩ paperGrowthOne paperGrowthTwo
        (chemostatVec s (monodBranchX1 d₂ s) (monodBranchX2 d₁ s)) =
      monodBranchRouthTwo d₁ d₂ s := by
  obtain ⟨hs_pos, hA₁, hA₂, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs
  obtain ⟨hE, hG, hF, hH⟩ := monodBranch_partials hd₁ hd₁_lt hd₂ hd₂_lt hs
  rw [routhCoeffTwo_def]
  dsimp only [monodBranchRouthTwo]
  rw [chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two, hE, hG, hF, hH,
    monodBranchX1_apply, monodBranchX2_apply]
  field_simp (disch := linarith)
  ring

private lemma monodBranchRouthTwo_bounds {d₁ d₂ a b s : ℝ} (hd₁ : 0 < d₁) (hd₁_lt : d₁ < 4)
    (hd₂ : 0 < d₂) (hd₂_lt : d₂ < 4) (ha : monodBranchMinSubstrate d₁ d₂ < a)
    (hs : s ∈ Icc a b) :
    let E (r : ℝ) := d₁ / (5 * r * (1 / 5 + r))
    let F (r : ℝ) := d₂ / (10 * r * (1 / 10 + r))
    let Gx₂ (r : ℝ) := d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * r)
    let Hx₁ (r : ℝ) := d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * r)
    (d₁ * E b * monodBranchX1 d₂ b + d₂ * F b * monodBranchX2 d₁ b +
        F b * monodBranchX1 d₂ b * Gx₂ a + E b * monodBranchX2 d₁ b * Hx₁ a -
        Gx₂ b * Hx₁ b ≤ monodBranchRouthTwo d₁ d₂ s) ∧
      monodBranchRouthTwo d₁ d₂ s ≤
        d₁ * E a * monodBranchX1 d₂ a + d₂ * F a * monodBranchX2 d₁ a +
          F a * monodBranchX1 d₂ a * Gx₂ b + E a * monodBranchX2 d₁ a * Hx₁ b -
          Gx₂ a * Hx₁ a := by
  dsimp only
  have hs_min : monodBranchMinSubstrate d₁ d₂ < s := ha.trans_le hs.1
  have hb_min : monodBranchMinSubstrate d₁ d₂ < b := hs_min.trans_le hs.2
  obtain ⟨ha_pos, hA₁a, hA₂a, _, _⟩ := monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt ha
  obtain ⟨hs_pos, hA₁s, hA₂s, hx₁s_pos, hx₂s_pos⟩ :=
    monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hs_min
  obtain ⟨hb_pos, hA₁b, hA₂b, hx₁b_pos, hx₂b_pos⟩ :=
    monodBranch_denoms_pos hd₁ hd₁_lt hd₂ hd₂_lt hb_min
  have ha' : max (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂)) < a := by
    rwa [monodBranchMinSubstrate_apply] at ha
  have hs_min' : max (d₁ * (1 / 5) / (4 - d₁)) (d₂ * (1 / 10) / (4 - d₂)) < s := ha'.trans_le hs.1
  have hx₁_as : monodBranchX1 d₂ s ≤ monodBranchX1 d₂ a :=
    monodBranchX1_antitone hd₂ hd₂_lt ((le_max_right _ _).trans_lt ha') hs.1
  have hx₁_sb : monodBranchX1 d₂ b ≤ monodBranchX1 d₂ s :=
    monodBranchX1_antitone hd₂ hd₂_lt ((le_max_right _ _).trans_lt hs_min') hs.2
  have hx₂_as : monodBranchX2 d₁ s ≤ monodBranchX2 d₁ a :=
    monodBranchX2_antitone hd₁ hd₁_lt ((le_max_left _ _).trans_lt ha') hs.1
  have hx₂_sb : monodBranchX2 d₁ b ≤ monodBranchX2 d₁ s :=
    monodBranchX2_antitone hd₁ hd₁_lt ((le_max_left _ _).trans_lt hs_min') hs.2
  have hE_as : d₁ / (5 * s * (1 / 5 + s)) ≤ d₁ / (5 * a * (1 / 5 + a)) := by
    gcongr <;> exact hs.1
  have hE_sb : d₁ / (5 * b * (1 / 5 + b)) ≤ d₁ / (5 * s * (1 / 5 + s)) := by
    gcongr <;> exact hs.2
  have hF_as : d₂ / (10 * s * (1 / 10 + s)) ≤ d₂ / (10 * a * (1 / 10 + a)) := by
    gcongr <;> exact hs.1
  have hF_sb : d₂ / (10 * b * (1 / 10 + b)) ≤ d₂ / (10 * s * (1 / 10 + s)) := by
    gcongr <;> exact hs.2
  have hG_pos (r : ℝ) (hr : 0 < r) (hA₁ : 0 < (4 - d₁) * r - d₁ * (1 / 5)) :
      0 < d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * r) := by
    have heq : d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * r) =
        d₁ * ((4 - d₁) * r - d₁ * (1 / 5)) / (4 * r) := by field_simp [hr.ne']; ring
    rw [heq]; positivity
  have hH_pos (r : ℝ) (hr : 0 < r) (hA₂ : 0 < (4 - d₂) * r - d₂ * (1 / 10)) :
      0 < d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * r) := by
    have heq : d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * r) =
        d₂ * ((4 - d₂) * r - d₂ * (1 / 10)) / (4 * r) := by field_simp [hr.ne']; ring
    rw [heq]; positivity
  have hGa_pos := hG_pos a ha_pos hA₁a
  have hGs_pos := hG_pos s hs_pos hA₁s
  have hGb_pos := hG_pos b hb_pos hA₁b
  have hHa_pos := hH_pos a ha_pos hA₂a
  have hHs_pos := hH_pos s hs_pos hA₂s
  have hHb_pos := hH_pos b hb_pos hA₂b
  have hG_as : d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * a) ≤
      d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * s) := by gcongr; exact hs.1
  have hG_sb : d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * s) ≤
      d₁ * (4 - d₁) / 4 - d₁ ^ 2 / (20 * b) := by gcongr; exact hs.2
  have hH_as : d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * a) ≤
      d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * s) := by gcongr; exact hs.1
  have hH_sb : d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * s) ≤
      d₂ * (4 - d₂) / 4 - d₂ ^ 2 / (40 * b) := by gcongr; exact hs.2
  dsimp only [monodBranchRouthTwo]
  refine ⟨?_, ?_⟩ <;> gcongr

private lemma bt_fold_box_enclosure {d : ℝ} (hd : d ∈ Icc (5504 / 10000) (5505 / 10000)) :
    monodFoldSubstrate d (d + 4 / 5) (d + 3 / 2) ∈ Ioo (6302 / 10000) (6304 / 10000) ∧
      monodFoldSin d (d + 4 / 5) (d + 3 / 2) ∈ Ioo (2242 / 1000) (2244 / 1000) := by
  let dLo : ℝ := 5504 / 10000
  let dHi : ℝ := 5505 / 10000
  let sLo : ℝ := 6302 / 10000
  let sHi : ℝ := 6304 / 10000
  let d₁ := d + 4 / 5
  let d₂ := d + 3 / 2
  have hd_pos : 0 < d := by linarith [hd.1]
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; linarith [hd.1]
  have hd₁_lt : d₁ < 4 := by dsimp [d₁]; linarith [hd.2]
  have hd₂_pos : 0 < d₂ := by dsimp [d₂]; linarith [hd.1]
  have hd₂_lt : d₂ < 4 := by dsimp [d₂]; linarith [hd.2]
  have hsMin_lt : monodBranchMinSubstrate d₁ d₂ < sLo := by
    rw [monodBranchMinSubstrate_apply]
    refine max_lt ((div_lt_iff₀ (by linarith)).mpr ?_) ((div_lt_iff₀ (by linarith)).mpr ?_) <;>
      · dsimp [d₁, d₂, sLo]; linarith [hd.1, hd.2]
  have hsd_lo : monodBranchSinDeriv d d₁ d₂ sLo < 0 := by
    have hA₂_pos : 0 < (4 - d₂) * sLo - d₂ * (1 / 10) := by
      dsimp [d₂, sLo]; linarith [hd.2]
    have hA₁_pos : 0 < (4 - d₁) * sLo - d₁ * (1 / 5) := by
      dsimp [d₁, sLo]; linarith [hd.2]
    have hA₂_le : (4 - d₂) * sLo - d₂ * (1 / 10) ≤
        (4 - (dLo + 3 / 2)) * sLo - (dLo + 3 / 2) * (1 / 10) := by
      dsimp [d₂, dLo, sLo]; linarith [hd.1]
    have hA₁_le : (4 - d₁) * sLo - d₁ * (1 / 5) ≤
        (4 - (dLo + 4 / 5)) * sLo - (dLo + 4 / 5) * (1 / 5) := by
      dsimp [d₁, dLo, sLo]; linarith [hd.1]
    have hd1_ge : dLo + 4 / 5 ≤ d₁ := by dsimp [d₁, dLo]; linarith [hd.1]
    have hd2_ge : dLo + 3 / 2 ≤ d₂ := by dsimp [d₂, dLo]; linarith [hd.1]
    have ht1 : ((dLo + 4 / 5) / dHi) * (2 * (dLo + 3 / 2) / 25) /
          ((4 - (dLo + 3 / 2)) * sLo - (dLo + 3 / 2) * (1 / 10)) ^ 2 ≤
        (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * sLo - d₂ * (1 / 10)) ^ 2 := by
      have : 0 < dLo + 4 / 5 := by dsimp [dLo]; norm_num
      have : 0 < dLo + 3 / 2 := by dsimp [dLo]; norm_num
      gcongr; exact hd.2
    have ht2 : ((dLo + 3 / 2) / dHi) * (6 * (dLo + 4 / 5) / 25) /
          ((4 - (dLo + 4 / 5)) * sLo - (dLo + 4 / 5) * (1 / 5)) ^ 2 ≤
        (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * sLo - d₁ * (1 / 5)) ^ 2 := by
      have : 0 < dLo + 4 / 5 := by dsimp [dLo]; norm_num
      have : 0 < dLo + 3 / 2 := by dsimp [dLo]; norm_num
      gcongr; exact hd.2
    have hnum : 1 - ((dLo + 4 / 5) / dHi) * (2 * (dLo + 3 / 2) / 25) /
          ((4 - (dLo + 3 / 2)) * sLo - (dLo + 3 / 2) * (1 / 10)) ^ 2 -
        ((dLo + 3 / 2) / dHi) * (6 * (dLo + 4 / 5) / 25) /
          ((4 - (dLo + 4 / 5)) * sLo - (dLo + 4 / 5) * (1 / 5)) ^ 2 < 0 := by
      dsimp [dLo, dHi, sLo]; norm_num
    rw [monodBranchSinDeriv_apply]
    linarith
  have hsd_hi : 0 < monodBranchSinDeriv d d₁ d₂ sHi := by
    have hA₂_min : 0 < (4 - (dHi + 3 / 2)) * sHi - (dHi + 3 / 2) * (1 / 10) := by
      dsimp [dHi, sHi]; norm_num
    have hA₁_min : 0 < (4 - (dHi + 4 / 5)) * sHi - (dHi + 4 / 5) * (1 / 5) := by
      dsimp [dHi, sHi]; norm_num
    have hA₂_ge : (4 - (dHi + 3 / 2)) * sHi - (dHi + 3 / 2) * (1 / 10) ≤
        (4 - d₂) * sHi - d₂ * (1 / 10) := by
      dsimp [d₂, dHi, sHi]; linarith [hd.2]
    have hA₁_ge : (4 - (dHi + 4 / 5)) * sHi - (dHi + 4 / 5) * (1 / 5) ≤
        (4 - d₁) * sHi - d₁ * (1 / 5) := by
      dsimp [d₁, dHi, sHi]; linarith [hd.2]
    have hd1_le : d₁ ≤ dHi + 4 / 5 := by dsimp [d₁, dHi]; linarith [hd.2]
    have hd2_le : d₂ ≤ dHi + 3 / 2 := by dsimp [d₂, dHi]; linarith [hd.2]
    have ht1 : (d₁ / d) * (2 * d₂ / 25) / ((4 - d₂) * sHi - d₂ * (1 / 10)) ^ 2 ≤
        ((dHi + 4 / 5) / dLo) * (2 * (dHi + 3 / 2) / 25) /
          ((4 - (dHi + 3 / 2)) * sHi - (dHi + 3 / 2) * (1 / 10)) ^ 2 := by
      have : 0 < dLo := by dsimp [dLo]; norm_num
      gcongr; exact hd.1
    have ht2 : (d₂ / d) * (6 * d₁ / 25) / ((4 - d₁) * sHi - d₁ * (1 / 5)) ^ 2 ≤
        ((dHi + 3 / 2) / dLo) * (6 * (dHi + 4 / 5) / 25) /
          ((4 - (dHi + 4 / 5)) * sHi - (dHi + 4 / 5) * (1 / 5)) ^ 2 := by
      have : 0 < dLo := by dsimp [dLo]; norm_num
      gcongr; exact hd.1
    have hnum : 0 < 1 - ((dHi + 4 / 5) / dLo) * (2 * (dHi + 3 / 2) / 25) /
          ((4 - (dHi + 3 / 2)) * sHi - (dHi + 3 / 2) * (1 / 10)) ^ 2 -
        ((dHi + 3 / 2) / dLo) * (6 * (dHi + 4 / 5) / 25) /
          ((4 - (dHi + 4 / 5)) * sHi - (dHi + 4 / 5) * (1 / 5)) ^ 2 := by
      dsimp [dLo, dHi, sHi]; norm_num
    rw [monodBranchSinDeriv_apply]
    linarith
  let s := monodFoldSubstrate d d₁ d₂
  have hs_mem : s ∈ Ioo sLo sHi :=
    (monodFoldSubstrate_mem_Ioo_iff hd_pos hd₁_pos hd₁_lt hd₂_pos hd₂_lt hsMin_lt
      (by dsimp [sLo, sHi]; norm_num)).mpr ⟨hsd_lo, hsd_hi⟩
  refine ⟨hs_mem, ?_⟩
  have hs_lo : sLo < s := hs_mem.1
  have hs_hi : s < sHi := hs_mem.2
  have hd_lo : dLo ≤ d := hd.1
  have hd_hi : d ≤ dHi := hd.2
  obtain ⟨hs_pos, hden1_pos, hden2_pos, hx₁_pos, hx₂_pos⟩ :=
    monodBranch_denoms_pos hd₁_pos hd₁_lt hd₂_pos hd₂_lt (hsMin_lt.trans hs_lo)
  have hd1_ge : dLo + 4 / 5 ≤ d₁ := add_le_add_left hd_lo (4 / 5)
  have hd1_le : d₁ ≤ dHi + 4 / 5 := add_le_add_left hd_hi (4 / 5)
  have hd2_ge : dLo + 3 / 2 ≤ d₂ := add_le_add_left hd_lo (3 / 2)
  have hd2_le : d₂ ≤ dHi + 3 / 2 := add_le_add_left hd_hi (3 / 2)
  have hsLo_pos : 0 < sLo := by dsimp [sLo]; norm_num
  have hx₁_lo : (dLo + 3 / 2) * (1 / 5) * (1 / 10 + sLo) /
        ((4 - (dLo + 3 / 2)) * sHi - (dLo + 3 / 2) * (1 / 10)) ≤ monodBranchX1 d₂ s := by
    rw [monodBranchX1_apply]
    have h2 : 1 / 10 + sLo ≤ 1 / 10 + s := add_le_add_right hs_lo.le _
    have h3 : (4 - d₂) * s - d₂ * (1 / 10) ≤
        (4 - (dLo + 3 / 2)) * sHi - (dLo + 3 / 2) * (1 / 10) :=
      sub_le_sub
        (mul_le_mul (sub_le_sub_left hd2_ge 4) hs_hi.le hs_pos.le (by dsimp [dLo]; norm_num))
        (mul_le_mul_of_nonneg_right hd2_ge (by norm_num))
    have : 0 < dLo + 3 / 2 := by dsimp [dLo]; norm_num
    have : 0 < 1 / 10 + sLo := by dsimp [sLo]; norm_num
    gcongr
  have hx₁_hi : monodBranchX1 d₂ s ≤ (dHi + 3 / 2) * (1 / 5) * (1 / 10 + sHi) /
        ((4 - (dHi + 3 / 2)) * sLo - (dHi + 3 / 2) * (1 / 10)) := by
    rw [monodBranchX1_apply]
    have hden_pos : 0 < (4 - (dHi + 3 / 2)) * sLo - (dHi + 3 / 2) * (1 / 10) := by
      dsimp [dHi, sLo]; norm_num
    have h2 : 1 / 10 + s ≤ 1 / 10 + sHi := add_le_add_right hs_hi.le _
    have h3 : (4 - (dHi + 3 / 2)) * sLo - (dHi + 3 / 2) * (1 / 10) ≤
        (4 - d₂) * s - d₂ * (1 / 10) :=
      sub_le_sub
        (mul_le_mul (sub_le_sub_left hd2_le 4) hs_lo.le hsLo_pos.le (sub_nonneg.mpr hd₂_lt.le))
        (mul_le_mul_of_nonneg_right hd2_le (by norm_num))
    have : 0 < 1 / 10 + s := add_pos (by norm_num) hs_pos
    gcongr
  have hx₂_lo : (dLo + 4 / 5) * (3 / 10) * (1 / 5 + sLo) /
        ((4 - (dLo + 4 / 5)) * sHi - (dLo + 4 / 5) * (1 / 5)) ≤ monodBranchX2 d₁ s := by
    rw [monodBranchX2_apply]
    have h2 : 1 / 5 + sLo ≤ 1 / 5 + s := add_le_add_right hs_lo.le _
    have h3 : (4 - d₁) * s - d₁ * (1 / 5) ≤
        (4 - (dLo + 4 / 5)) * sHi - (dLo + 4 / 5) * (1 / 5) :=
      sub_le_sub
        (mul_le_mul (sub_le_sub_left hd1_ge 4) hs_hi.le hs_pos.le (by dsimp [dLo]; norm_num))
        (mul_le_mul_of_nonneg_right hd1_ge (by norm_num))
    have : 0 < dLo + 4 / 5 := by dsimp [dLo]; norm_num
    have : 0 < 1 / 5 + sLo := by dsimp [sLo]; norm_num
    gcongr
  have hx₂_hi : monodBranchX2 d₁ s ≤ (dHi + 4 / 5) * (3 / 10) * (1 / 5 + sHi) /
        ((4 - (dHi + 4 / 5)) * sLo - (dHi + 4 / 5) * (1 / 5)) := by
    rw [monodBranchX2_apply]
    have hden_pos : 0 < (4 - (dHi + 4 / 5)) * sLo - (dHi + 4 / 5) * (1 / 5) := by
      dsimp [dHi, sLo]; norm_num
    have h2 : 1 / 5 + s ≤ 1 / 5 + sHi := add_le_add_right hs_hi.le _
    have h3 : (4 - (dHi + 4 / 5)) * sLo - (dHi + 4 / 5) * (1 / 5) ≤
        (4 - d₁) * s - d₁ * (1 / 5) :=
      sub_le_sub
        (mul_le_mul (sub_le_sub_left hd1_le 4) hs_lo.le hsLo_pos.le (sub_nonneg.mpr hd₁_lt.le))
        (mul_le_mul_of_nonneg_right hd1_le (by norm_num))
    have : 0 < 1 / 5 + s := add_pos (by norm_num) hs_pos
    gcongr
  have hrat1_lo : (dLo + 4 / 5) / dHi ≤ d₁ / d := by
    have : 0 < dLo + 4 / 5 := by dsimp [dLo]; norm_num
    gcongr
  have hrat1_hi : d₁ / d ≤ (dHi + 4 / 5) / dLo := by
    have : 0 < dLo := by dsimp [dLo]; norm_num
    gcongr
  have hrat2_lo : (dLo + 3 / 2) / dHi ≤ d₂ / d := by
    have : 0 < dLo + 3 / 2 := by dsimp [dLo]; norm_num
    gcongr
  have hrat2_hi : d₂ / d ≤ (dHi + 3 / 2) / dLo := by
    have : 0 < dLo := by dsimp [dLo]; norm_num
    gcongr
  rw [monodFoldSin_apply, monodBranchSin_apply]
  change 2242 / 1000 < s + (d₁ / d) * monodBranchX1 d₂ s + (d₂ / d) * monodBranchX2 d₁ s ∧
    s + (d₁ / d) * monodBranchX1 d₂ s + (d₂ / d) * monodBranchX2 d₁ s < 2244 / 1000
  refine ⟨?_, ?_⟩
  · have hterm1 : ((dLo + 4 / 5) / dHi) * ((dLo + 3 / 2) * (1 / 5) * (1 / 10 + sLo) /
        ((4 - (dLo + 3 / 2)) * sHi - (dLo + 3 / 2) * (1 / 10))) ≤
        (d₁ / d) * monodBranchX1 d₂ s := by
      have : 0 ≤ (dLo + 4 / 5) / dHi := by dsimp [dLo, dHi]; positivity
      have : 0 ≤ (dLo + 3 / 2) * (1 / 5) * (1 / 10 + sLo) /
          ((4 - (dLo + 3 / 2)) * sHi - (dLo + 3 / 2) * (1 / 10)) := by
        dsimp [dLo, sLo, sHi]; positivity
      gcongr
    have hterm2 : ((dLo + 3 / 2) / dHi) * ((dLo + 4 / 5) * (3 / 10) * (1 / 5 + sLo) /
        ((4 - (dLo + 4 / 5)) * sHi - (dLo + 4 / 5) * (1 / 5))) ≤
        (d₂ / d) * monodBranchX2 d₁ s := by
      have : 0 ≤ (dLo + 3 / 2) / dHi := by dsimp [dLo, dHi]; positivity
      have : 0 ≤ (dLo + 4 / 5) * (3 / 10) * (1 / 5 + sLo) /
          ((4 - (dLo + 4 / 5)) * sHi - (dLo + 4 / 5) * (1 / 5)) := by
        dsimp [dLo, sLo, sHi]; positivity
      gcongr
    have hnum : 2242 / 1000 < sLo +
        ((dLo + 4 / 5) / dHi) * ((dLo + 3 / 2) * (1 / 5) * (1 / 10 + sLo) /
          ((4 - (dLo + 3 / 2)) * sHi - (dLo + 3 / 2) * (1 / 10))) +
        ((dLo + 3 / 2) / dHi) * ((dLo + 4 / 5) * (3 / 10) * (1 / 5 + sLo) /
          ((4 - (dLo + 4 / 5)) * sHi - (dLo + 4 / 5) * (1 / 5))) := by
      dsimp [dLo, dHi, sLo, sHi]; norm_num
    exact hnum.trans_le (add_le_add (add_le_add hs_lo.le hterm1) hterm2)
  · have hterm1 : (d₁ / d) * monodBranchX1 d₂ s ≤
        ((dHi + 4 / 5) / dLo) * ((dHi + 3 / 2) * (1 / 5) * (1 / 10 + sHi) /
          ((4 - (dHi + 3 / 2)) * sLo - (dHi + 3 / 2) * (1 / 10))) := by
      have : 0 ≤ (dHi + 4 / 5) / dLo := by dsimp [dLo, dHi]; positivity
      gcongr
    have hterm2 : (d₂ / d) * monodBranchX2 d₁ s ≤
        ((dHi + 3 / 2) / dLo) * ((dHi + 4 / 5) * (3 / 10) * (1 / 5 + sHi) /
          ((4 - (dHi + 4 / 5)) * sLo - (dHi + 4 / 5) * (1 / 5))) := by
      have : 0 ≤ (dHi + 3 / 2) / dLo := by dsimp [dLo, dHi]; positivity
      gcongr
    have hnum : sHi +
        ((dHi + 4 / 5) / dLo) * ((dHi + 3 / 2) * (1 / 5) * (1 / 10 + sHi) /
          ((4 - (dHi + 3 / 2)) * sLo - (dHi + 3 / 2) * (1 / 10))) +
        ((dHi + 3 / 2) / dLo) * ((dHi + 4 / 5) * (3 / 10) * (1 / 5 + sHi) /
          ((4 - (dHi + 4 / 5)) * sLo - (dHi + 4 / 5) * (1 / 5))) < 2244 / 1000 := by
      dsimp [dLo, dHi, sLo, sHi]; norm_num
    exact (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hs_hi hterm1) hterm2).trans hnum

/-- **Existence of the codimension-two Bogdanov–Takens (`BT`) bifurcation point**: there exist
`dBT ∈ (0.550, 0.551)` and `sInBT ∈ (2.242, 2.244)` on the saddle-node curve
`sInBT = monodFoldSin dBT (dBT + 4 / 5) (dBT + 3 / 2)` where `paperMortalityParams sInBT dBT`
admits a unique positive coexistence equilibrium `uBT` satisfying simultaneous saddle-node and
Hopf degeneracy `c₃ = 0`, `c₄ = 0`, and `c₂ = 0`, with `0 < c₁` and double-zero Jacobian
characteristic polynomial `X ^ 2 * (X + C c₁)`. -/
theorem exists_bogdanovTakens_paperMortality :
    ∃ dBT ∈ Ioo (550 / 1000 : ℝ) (551 / 1000),
      ∃ sInBT ∈ Ioo (2242 / 1000 : ℝ) (2244 / 1000),
        let P := paperMortalityParams sInBT dBT
        sInBT = monodFoldSin dBT (dBT + 4 / 5) (dBT + 3 / 2) ∧
        ∃ uBT,
          {u | IsPositiveEquilibrium P paperGrowthOne paperGrowthTwo u} = {uBT} ∧
          routhCoeffThree P paperGrowthOne paperGrowthTwo uBT = 0 ∧
          routhCoeffFour P paperGrowthOne paperGrowthTwo uBT = 0 ∧
          routhCoeffTwo P paperGrowthOne paperGrowthTwo uBT = 0 ∧
          0 < routhCoeffOne P paperGrowthOne paperGrowthTwo uBT ∧
          (chemostatJacobian P paperGrowthOne paperGrowthTwo uBT).charpoly =
            X ^ 2 * (X + C (routhCoeffOne P paperGrowthOne paperGrowthTwo uBT)) := by
  let dLo : ℝ := 5504 / 10000
  let dHi : ℝ := 5505 / 10000
  let φ : ℝ → ℝ := fun d ↦ monodFoldSubstrate d (d + 4 / 5) (d + 3 / 2)
  let ψ : ℝ → ℝ := fun d ↦ monodBranchRouthTwo (d + 4 / 5) (d + 3 / 2) (φ d)
  have hφ_cont : ContinuousOn φ (Icc dLo dHi) := fun d hd ↦
    (continuousAt_monodFoldSubstrate_comp (f := fun x ↦ x) (g₁ := fun x ↦ x + 4 / 5)
      (g₂ := fun x ↦ x + 3 / 2) continuousAt_id
      (continuousAt_id.add continuousAt_const) (continuousAt_id.add continuousAt_const)
      (by dsimp [dLo] at hd; linarith [hd.1]) (by dsimp [dLo] at hd; linarith [hd.1])
      (by dsimp [dHi] at hd; linarith [hd.2]) (by dsimp [dLo] at hd; linarith [hd.1])
      (by dsimp [dHi] at hd; linarith [hd.2])).continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc dLo dHi) := by
    intro d hd
    have hbox := (bt_fold_box_enclosure hd).1
    have hs_pos : 0 < φ d := by linarith [hbox.1]
    have hA₁ : (4 - (d + 4 / 5)) * φ d - (d + 4 / 5) * (1 / 5) ≠ 0 := by
      dsimp [dHi] at hd; nlinarith [hd.2, hbox.1]
    have hA₂ : (4 - (d + 3 / 2)) * φ d - (d + 3 / 2) * (1 / 10) ≠ 0 := by
      dsimp [dHi] at hd; nlinarith [hd.2, hbox.1]
    have hφd : ContinuousWithinAt φ (Icc dLo dHi) d := hφ_cont d hd
    have hd1 : ContinuousWithinAt (fun r ↦ r + 4 / 5) (Icc dLo dHi) d :=
      continuousWithinAt_id.add continuousWithinAt_const
    have hd2 : ContinuousWithinAt (fun r ↦ r + 3 / 2) (Icc dLo dHi) d :=
      continuousWithinAt_id.add continuousWithinAt_const
    have hx₁ : ContinuousWithinAt (fun r ↦ monodBranchX1 (r + 3 / 2) (φ r)) (Icc dLo dHi) d := by
      simp_rw [monodBranchX1_apply]
      exact ((hd2.mul continuousWithinAt_const).mul (continuousWithinAt_const.add hφd)).div
        (((continuousWithinAt_const.sub hd2).mul hφd).sub (hd2.mul continuousWithinAt_const)) hA₂
    have hx₂ : ContinuousWithinAt (fun r ↦ monodBranchX2 (r + 4 / 5) (φ r)) (Icc dLo dHi) d := by
      simp_rw [monodBranchX2_apply]
      exact ((hd1.mul continuousWithinAt_const).mul (continuousWithinAt_const.add hφd)).div
        (((continuousWithinAt_const.sub hd1).mul hφd).sub (hd1.mul continuousWithinAt_const)) hA₁
    have hE : ContinuousWithinAt (fun r ↦ (r + 4 / 5) / (5 * φ r * (1 / 5 + φ r)))
        (Icc dLo dHi) d :=
      hd1.div ((continuousWithinAt_const.mul hφd).mul (continuousWithinAt_const.add hφd))
        (by positivity)
    have hF : ContinuousWithinAt (fun r ↦ (r + 3 / 2) / (10 * φ r * (1 / 10 + φ r)))
        (Icc dLo dHi) d :=
      hd2.div ((continuousWithinAt_const.mul hφd).mul (continuousWithinAt_const.add hφd))
        (by positivity)
    have hG : ContinuousWithinAt
        (fun r ↦ (r + 4 / 5) * (4 - (r + 4 / 5)) / 4 - (r + 4 / 5) ^ 2 / (20 * φ r))
        (Icc dLo dHi) d :=
      ((hd1.mul (continuousWithinAt_const.sub hd1)).div_const 4).sub
        ((hd1.pow 2).div (continuousWithinAt_const.mul hφd) (by positivity))
    have hH : ContinuousWithinAt
        (fun r ↦ (r + 3 / 2) * (4 - (r + 3 / 2)) / 4 - (r + 3 / 2) ^ 2 / (40 * φ r))
        (Icc dLo dHi) d :=
      ((hd2.mul (continuousWithinAt_const.sub hd2)).div_const 4).sub
        ((hd2.pow 2).div (continuousWithinAt_const.mul hφd) (by positivity))
    exact ((((hd1.mul hE).mul hx₁).add ((hd2.mul hF).mul hx₂)).add
      ((hF.mul hx₁).mul hG) |>.add ((hE.mul hx₂).mul hH)).sub (hG.mul hH)
  have hψ_lo : ψ dLo < 0 := by
    have hφ_lo : φ dLo ∈ Ioo (63029 / 100000) (63030 / 100000) := by
      rw [monodFoldSubstrate_mem_Ioo_iff (by dsimp [dLo]; norm_num) (by dsimp [dLo]; norm_num)
        (by dsimp [dLo]; norm_num) (by dsimp [dLo]; norm_num) (by dsimp [dLo]; norm_num)
        (by rw [monodBranchMinSubstrate_apply]; dsimp [dLo]; norm_num) (by norm_num)]
      rw [monodBranchSinDeriv_apply, monodBranchSinDeriv_apply]
      dsimp [dLo]; norm_num
    have hbd := (monodBranchRouthTwo_bounds (d₁ := dLo + 4 / 5) (d₂ := dLo + 3 / 2)
      (a := 63029 / 100000) (b := 63030 / 100000) (by dsimp [dLo]; norm_num)
      (by dsimp [dLo]; norm_num) (by dsimp [dLo]; norm_num) (by dsimp [dLo]; norm_num)
      (by rw [monodBranchMinSubstrate_apply]; dsimp [dLo]; norm_num)
      (Ioo_subset_Icc_self hφ_lo)).2
    refine hbd.trans_lt ?_
    rw [monodBranchX1_apply, monodBranchX2_apply]
    dsimp [dLo]; norm_num
  have hψ_hi : 0 < ψ dHi := by
    have hφ_hi : φ dHi ∈ Ioo (63031 / 100000) (63032 / 100000) := by
      rw [monodFoldSubstrate_mem_Ioo_iff (by dsimp [dHi]; norm_num) (by dsimp [dHi]; norm_num)
        (by dsimp [dHi]; norm_num) (by dsimp [dHi]; norm_num) (by dsimp [dHi]; norm_num)
        (by rw [monodBranchMinSubstrate_apply]; dsimp [dHi]; norm_num) (by norm_num)]
      rw [monodBranchSinDeriv_apply, monodBranchSinDeriv_apply]
      dsimp [dHi]; norm_num
    have hbd := (monodBranchRouthTwo_bounds (d₁ := dHi + 4 / 5) (d₂ := dHi + 3 / 2)
      (a := 63031 / 100000) (b := 63032 / 100000) (by dsimp [dHi]; norm_num)
      (by dsimp [dHi]; norm_num) (by dsimp [dHi]; norm_num) (by dsimp [dHi]; norm_num)
      (by rw [monodBranchMinSubstrate_apply]; dsimp [dHi]; norm_num)
      (Ioo_subset_Icc_self hφ_hi)).1
    refine lt_of_lt_of_le ?_ hbd
    rw [monodBranchX1_apply, monodBranchX2_apply]
    dsimp [dHi]; norm_num
  obtain ⟨dBT, hdBT_mem, hdBT_zero⟩ :=
    intermediate_value_Icc (by dsimp [dLo, dHi]; norm_num) hψ_cont ⟨hψ_lo.le, hψ_hi.le⟩
  obtain ⟨hsBT_box, hsInBT_mem⟩ := bt_fold_box_enclosure hdBT_mem
  let sInBT := monodFoldSin dBT (dBT + 4 / 5) (dBT + 3 / 2)
  have hdBT_Ioo : dBT ∈ Ioo (550 / 1000 : ℝ) (551 / 1000) :=
    ⟨by dsimp [dLo] at hdBT_mem; linarith [hdBT_mem.1],
      by dsimp [dHi] at hdBT_mem; linarith [hdBT_mem.2]⟩
  have hdBT_pos : 0 < dBT := by linarith [hdBT_Ioo.1]
  have hsInBT_pos : 0 < sInBT := by linarith [hsInBT_mem.1]
  obtain ⟨_, _, hLP, _⟩ := paperMortality_operatingDiagram hsInBT_pos hdBT_pos
  obtain ⟨hset, hc₃, _, _⟩ := hLP ⟨by linarith [hdBT_Ioo.2], rfl⟩
  let sBT := φ dBT
  let uBT := chemostatVec sBT (monodBranchX1 (dBT + 3 / 2) sBT) (monodBranchX2 (dBT + 4 / 5) sBT)
  have huBT : IsPositiveEquilibrium (paperMortalityParams sInBT dBT)
      paperGrowthOne paperGrowthTwo uBT := by
    have hmem : uBT ∈ ({uBT} : Set (EuclideanSpace ℝ (Fin 3))) := mem_singleton uBT
    rwa [← hset, mem_ofPred_eq] at hmem
  have hP : (paperMortalityParams sInBT dBT).HasPosRates := by
    rw [paperMortalityParams_eq, ChemostatParams.hasPosRates_iff]
    exact ⟨hsInBT_pos, hdBT_pos, by linarith, by linarith⟩
  have hc₁ : 0 < routhCoeffOne (paperMortalityParams sInBT dBT)
      paperGrowthOne paperGrowthTwo uBT :=
    routhCoeffOne_pos_of_isPositiveEquilibrium hP
      isObligateMutualismGrowth_paperGrowthOne isObligateMutualismGrowth_paperGrowthTwo huBT
  have hsBT_min : monodBranchMinSubstrate (dBT + 4 / 5) (dBT + 3 / 2) < sBT :=
    (monodFoldSubstrate_spec hdBT_pos (by linarith) (by linarith [hdBT_Ioo.2])
      (by linarith) (by linarith [hdBT_Ioo.2])).1
  have hc₂ : routhCoeffTwo (paperMortalityParams sInBT dBT)
      paperGrowthOne paperGrowthTwo uBT = 0 := by
    rw [paperMortalityParams_eq, routhCoeffTwo_monodBranch_eq sInBT dBT
      (by linarith) (by linarith [hdBT_Ioo.2]) (by linarith) (by linarith [hdBT_Ioo.2]) hsBT_min]
    exact hdBT_zero
  have hc₄ : routhCoeffFour (paperMortalityParams sInBT dBT)
      paperGrowthOne paperGrowthTwo uBT = 0 := by
    rw [routhCoeffFour_def, hc₂, hc₃, mul_zero, sub_zero]
  have hchar : (chemostatJacobian (paperMortalityParams sInBT dBT)
      paperGrowthOne paperGrowthTwo uBT).charpoly =
      X ^ 2 * (X + C (routhCoeffOne (paperMortalityParams sInBT dBT)
        paperGrowthOne paperGrowthTwo uBT)) := by
    rw [charpoly_chemostatJacobian_of_isPositiveEquilibrium huBT, hc₂, hc₃, map_zero, zero_mul,
      add_zero, add_zero]
    ring
  exact ⟨dBT, hdBT_Ioo, sInBT, hsInBT_mem, rfl, uBT, hset, hc₃, hc₄, hc₂, hc₁, hchar⟩

end Papers.arxiv_2603_11002
