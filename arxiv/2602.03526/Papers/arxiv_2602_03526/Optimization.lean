module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2602_03526.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Beam Divergence Optimization and Analytical Intractability

This module formalizes the signal-to-interference-plus-noise ratio (SINR), spatial coverage
optimization problem, and analytical intractability results from Section III of Safi, Ahmad,
Tavakkolnia, and Haas, *Q-Learning for 3D Coverage in VCSEL-based Optical Wireless Systems*
(`arXiv:2602.03526`).

## Main declarations
- `Papers.arxiv_2602_03526.dominantIndex`, `Papers.arxiv_2602_03526.apply_dominantIndex`,
  `Papers.arxiv_2602_03526.le_dominantIndex`: dominant transmitter beam selection.
- `Papers.arxiv_2602_03526.sinr`, `Papers.arxiv_2602_03526.sinr_eq_max_div_sum_sub_max`,
  `Papers.arxiv_2602_03526.sinr_eq_div_of_isMax`,
  `Papers.arxiv_2602_03526.continuousAt_sinr`,
  `Papers.arxiv_2602_03526.gridSinr`,
  `Papers.arxiv_2602_03526.continuousAt_gridSinr_thetaDiv`: grid-point SINR with tie-breaking
  invariance, noise upper bound, continuity in the divergence angle, and the serving-beam switch
  non-differentiability witnesses
  `Papers.arxiv_2602_03526.exists_sinr_not_differentiableAt_switch` and
  `Papers.arxiv_2602_03526.exists_gridSinr_not_differentiableAt_switch`.
- `Papers.arxiv_2602_03526.coverageFrac`, `Papers.arxiv_2602_03526.coveragePct`,
  `Papers.arxiv_2602_03526.holePct`,
  `Papers.arxiv_2602_03526.IsOptimalDivergence`,
  `Papers.arxiv_2602_03526.exists_isOptimalDivergence_of_finite_nonempty`: discrete spatial
  coverage fraction, hole percentage, and optimal divergence problem.
- `Papers.arxiv_2602_03526.coverageFrac_mem_discrete_range`,
  `Papers.arxiv_2602_03526.hasDerivAt_coverageFrac_zero_of_ne_threshold`,
  `Papers.arxiv_2602_03526.deriv_coverageFrac_eq_zero_of_ne_threshold`,
  `Papers.arxiv_2602_03526.not_differentiableAt_coverageFrac_of_jump`,
  `Papers.arxiv_2602_03526.exists_coverageFrac_not_differentiableAt`,
  `Papers.arxiv_2602_03526.exists_coverageFrac_not_concaveOn`,
  `Papers.arxiv_2602_03526.exists_coverageFrac_not_convexOn`: analytical intractability
  theorems showing zero classical derivative away from threshold crossings, jump
  non-differentiability, and non-concavity / non-convexity on concrete VCSEL arrays.

## Source correspondence
- `Div_Angle_VCSEL_Final.tex`, Section III
  (, lines 205–248):
  - Eq. (7): `IsOptimalDivergence`,
    `exists_isOptimalDivergence_of_finite_nonempty`
  - Eq. (8): `coverageFrac`, `coveragePct`, `holePct`
  - Eq. (9): `dominantIndex`, `sinr`, `sinr_eq_max_div_sum_sub_max`,
    `sinr_eq_div_of_isMax`, `gridSinr`
  - Section III.B (Eq. (10), lines 237–247): `continuousAt_gridSinr_thetaDiv`,
    `exists_sinr_not_differentiableAt_switch`, `exists_gridSinr_not_differentiableAt_switch`,
    `coverageFrac_mem_discrete_range`, `hasDerivAt_coverageFrac_zero_of_ne_threshold`,
    `deriv_coverageFrac_eq_zero_of_ne_threshold`, `not_differentiableAt_coverageFrac_of_jump`,
    `exists_coverageFrac_not_differentiableAt`, `exists_coverageFrac_not_concaveOn`,
    `exists_coverageFrac_not_convexOn`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2602_03526

/-! ### 1. SINR and Dominant Beam Selection -/

section SINR

/-- Index of a dominant transmitter beam maximizing the received power vector `p` over
`Fin nTx`. -/
noncomputable def dominantIndex {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) : Fin nTx :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty p).choose

/-- Definitional unfolding of `dominantIndex`. -/
theorem dominantIndex_def {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) :
    dominantIndex p = (Finset.exists_mem_eq_sup' Finset.univ_nonempty p).choose :=
  rfl

/-- Evaluating `p` at `dominantIndex p` attains the maximum received power across all
transmitters. -/
theorem apply_dominantIndex {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) :
    p (dominantIndex p) = Finset.univ.sup' Finset.univ_nonempty p :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty p).choose_spec.2.symm

/-- Every transmitter's received power `p k` is bounded above by `p (dominantIndex p)`. -/
theorem le_dominantIndex {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) (k : Fin nTx) :
    p k ≤ p (dominantIndex p) := by
  rw [apply_dominantIndex p]
  exact Finset.le_sup' p (Finset.mem_univ k)

/-- Signal-to-interference-plus-noise ratio (SINR) for received power vector `p : Fin nTx → ℝ`
and noise power `N0`, treating the dominant beam `dominantIndex p` as signal and all remaining
beams as interference. -/
noncomputable def sinr {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) (N0 : ℝ) : ℝ :=
  p (dominantIndex p) / ((∑ l ∈ Finset.univ.erase (dominantIndex p), p l) + N0)

/-- Definitional unfolding of `sinr`. -/
theorem sinr_def {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) (N0 : ℝ) :
    sinr p N0 =
      p (dominantIndex p) / ((∑ l ∈ Finset.univ.erase (dominantIndex p), p l) + N0) :=
  rfl

private lemma sum_erase_eq_sum_sub {nTx : ℕ} (p : Fin nTx → ℝ) (k : Fin nTx) :
    ∑ l ∈ Finset.univ.erase k, p l = (∑ l : Fin nTx, p l) - p k := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin nTx)) p (Finset.mem_univ k)
  exact eq_sub_of_add_eq' h

/-- Tie-breaking invariance: `sinr p N0` depends only on the maximum received power and the total
received power sum, regardless of which maximizing transmitter index is selected. -/
theorem sinr_eq_max_div_sum_sub_max {nTx : ℕ} [NeZero nTx] (p : Fin nTx → ℝ) (N0 : ℝ) :
    sinr p N0 =
      (Finset.univ.sup' Finset.univ_nonempty p) /
        (((∑ l : Fin nTx, p l) - Finset.univ.sup' Finset.univ_nonempty p) + N0) := by
  rw [sinr_def, sum_erase_eq_sum_sub, apply_dominantIndex p]

/-- Any index `kStar` maximizing `p` yields the exact same SINR quotient as `dominantIndex p`. -/
theorem sinr_eq_div_of_isMax {nTx : ℕ} [NeZero nTx] {p : Fin nTx → ℝ} (N0 : ℝ)
    {kStar : Fin nTx} (hk : ∀ k, p k ≤ p kStar) :
    sinr p N0 = p kStar / ((∑ l ∈ Finset.univ.erase kStar, p l) + N0) := by
  have hsup : p kStar = Finset.univ.sup' Finset.univ_nonempty p :=
    le_antisymm (Finset.le_sup' p (Finset.mem_univ kStar))
      (Finset.sup'_le Finset.univ_nonempty p fun k _ => hk k)
  rw [sinr_eq_max_div_sum_sub_max, sum_erase_eq_sum_sub, hsup]

/-- For a single-transmitter system (`nTx = 1`), `sinr p N0` simplifies to `p 0 / N0`. -/
@[simp, grind =]
theorem sinr_fin_one (p : Fin 1 → ℝ) (N0 : ℝ) : sinr p N0 = p 0 / N0 := by
  rw [sinr_def]
  have h0 : dominantIndex p = 0 := Subsingleton.elim _ _
  rw [h0]
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [herase, Finset.sum_empty, zero_add]

/-- When all received powers and noise power `N0` are nonnegative, `sinr p N0` is nonnegative. -/
theorem sinr_nonneg {nTx : ℕ} [NeZero nTx] {p : Fin nTx → ℝ} {N0 : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hN0 : 0 ≤ N0) : 0 ≤ sinr p N0 := by
  rw [sinr_def]
  exact div_nonneg (hp _) (add_nonneg (Finset.sum_nonneg fun l _ => hp l) hN0)

/-- Under nonnegative received powers and strictly positive noise `0 < N0`, `sinr p N0` is
bounded above by the interference-free SNR `p (dominantIndex p) / N0`. -/
theorem sinr_le_div_noise {nTx : ℕ} [NeZero nTx] {p : Fin nTx → ℝ} {N0 : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hN0 : 0 < N0) :
    sinr p N0 ≤ p (dominantIndex p) / N0 := by
  rw [sinr_def]
  exact div_le_div_of_nonneg_left (hp _) hN0
    (le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => hp l))

private lemma continuousAt_finset_sup' {ι : Type*} (s : Finset ι) :
    ∀ (hs : s.Nonempty) {f : ι → ℝ → ℝ} {θ : ℝ}, (∀ i ∈ s, ContinuousAt (f i) θ) →
      ContinuousAt (fun θ' => s.sup' hs (fun i => f i θ')) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
      intro hs f θ hf
      by_cases hs' : s.Nonempty
      · have hhead : ContinuousAt (f a) θ := hf a (Finset.mem_insert_self a s)
        have htail : ContinuousAt (fun θ' => s.sup' hs' (fun i => f i θ')) θ :=
          ih hs' fun i hi => hf i (Finset.mem_insert_of_mem hi)
        have hfun : (fun θ' => (insert a s).sup' hs (fun i => f i θ')) =
            fun θ' => f a θ' ⊔ s.sup' hs' (fun i => f i θ') := by
          ext θ'
          exact Finset.sup'_insert hs' (fun i => f i θ')
        rw [hfun]
        exact hhead.sup htail
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst he
        simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {θ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) θ) :
    ContinuousAt (fun θ' => ∑ i ∈ s, f i θ') θ := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact continuousAt_const
  | insert a s ha ih =>
      intro hmem
      simp only [Finset.sum_insert ha]
      exact (hmem a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi))

/-- If each component power `p k` is continuous at `θ`, all `p k θ` are nonnegative, and `0 < N0`,
then `θ' ↦ sinr (fun k => p k θ') N0` is continuous at `θ`. -/
theorem continuousAt_sinr {nTx : ℕ} [NeZero nTx] {p : Fin nTx → ℝ → ℝ} {N0 θ : ℝ}
    (hp_cont : ∀ k, ContinuousAt (p k) θ) (hp_nn : ∀ k, 0 ≤ p k θ) (hN0 : 0 < N0) :
    ContinuousAt (fun θ' => sinr (fun k => p k θ') N0) θ := by
  have hfun :
      (fun θ' => sinr (fun k => p k θ') N0) =
        fun θ' =>
          (Finset.univ.sup' Finset.univ_nonempty (fun k => p k θ')) /
            (((∑ l : Fin nTx, p l θ') -
              Finset.univ.sup' Finset.univ_nonempty (fun k => p k θ')) + N0) := by
    ext θ'
    exact sinr_eq_max_div_sum_sub_max (fun k => p k θ') N0
  rw [hfun]
  have hsup : ContinuousAt (fun θ' => Finset.univ.sup' Finset.univ_nonempty (fun k => p k θ')) θ :=
    continuousAt_finset_sup' Finset.univ Finset.univ_nonempty fun k _ => hp_cont k
  have hsum : ContinuousAt (fun θ' => ∑ l : Fin nTx, p l θ') θ :=
    continuousAt_finset_sum' Finset.univ fun l _ => hp_cont l
  have hden_pos :
      0 < ((∑ l : Fin nTx, p l θ) -
        Finset.univ.sup' Finset.univ_nonempty (fun k => p k θ)) + N0 := by
    rw [← apply_dominantIndex (fun k => p k θ), ← sum_erase_eq_sum_sub]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ => hp_nn l) hN0
  exact hsup.div ((hsum.sub hsup).add continuousAt_const) hden_pos.ne'

/-- Far-field SINR at receiver position `rxPos` for transmitter array `arr`, receiver optics
`rxOpt`, noise power `N0`, and divergence angle `θDiv`. -/
noncomputable def gridSinr {nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (N0 : ℝ) (rxPos : EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) : ℝ :=
  sinr (receivedPowerFarField arr rxOpt rxPos θDiv) N0

/-- Definitional unfolding of `gridSinr`. -/
theorem gridSinr_def {nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) (N0 : ℝ) (rxPos : EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    gridSinr arr rxOpt N0 rxPos θDiv =
      sinr (receivedPowerFarField arr rxOpt rxPos θDiv) N0 :=
  rfl

/-- `gridSinr` is nonnegative under nonnegative optical parameters and noise power. -/
theorem gridSinr_nonneg {nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) {N0 : ℝ} (rxPos : EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ)
    (hN0 : 0 ≤ N0) (hPt : 0 ≤ arr.txPower) (hAd : 0 ≤ rxOpt.detectorArea)
    (hG : 0 ≤ rxOpt.concentratorGain) (hFoV : rxOpt.fovAngle ≤ Real.pi / 2) :
    0 ≤ gridSinr arr rxOpt N0 rxPos θDiv := by
  rw [gridSinr_def]
  exact sinr_nonneg
    (fun k => receivedPowerFarField_nonneg arr rxOpt rxPos θDiv k hPt hAd hG hFoV) hN0

/-- `gridSinr` is continuous in the divergence angle at every `θDiv ≠ 0` under positive noise and
nonnegative optical parameters. -/
theorem continuousAt_gridSinr_thetaDiv {nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx)
    (rxOpt : ReceiverOptics) {N0 : ℝ} (rxPos : EuclideanSpace ℝ (Fin 3)) {θDiv : ℝ}
    (hθ : θDiv ≠ 0) (hN0 : 0 < N0) (hPt : 0 ≤ arr.txPower) (hAd : 0 ≤ rxOpt.detectorArea)
    (hG : 0 ≤ rxOpt.concentratorGain) (hFoV : rxOpt.fovAngle ≤ Real.pi / 2) :
    ContinuousAt (gridSinr arr rxOpt N0 rxPos) θDiv := by
  change ContinuousAt (fun θ => sinr (fun k => receivedPowerFarField arr rxOpt rxPos θ k) N0) θDiv
  exact continuousAt_sinr
    (fun k => continuousAt_receivedPowerFarField_thetaDiv arr rxOpt rxPos k hθ)
    (fun k => receivedPowerFarField_nonneg arr rxOpt rxPos θDiv k hPt hAd hG hFoV) hN0

private lemma sinr_fin_two_eq_of_le_right (p : Fin 2 → ℝ) (N0 : ℝ) (h : p 0 ≤ p 1) :
    sinr p N0 = p 1 / (p 0 + N0) := by
  have hk : ∀ k : Fin 2, p k ≤ p 1 := by
    intro k
    fin_cases k
    · exact h
    · exact le_rfl
  rw [sinr_eq_div_of_isMax N0 hk]
  have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [herase, Finset.sum_singleton]

private lemma sinr_fin_two_eq_of_le_left (p : Fin 2 → ℝ) (N0 : ℝ) (h : p 1 ≤ p 0) :
    sinr p N0 = p 0 / (p 1 + N0) := by
  have hk : ∀ k : Fin 2, p k ≤ p 0 := by
    intro k
    fin_cases k
    · exact le_rfl
    · exact h
  rw [sinr_eq_div_of_isMax N0 hk]
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton]

private lemma not_differentiableAt_sinr_two_of_lt {p : Fin 2 → ℝ → ℝ} {N0 θ₀ d₀ d₁ : ℝ}
    (hN0 : 0 < N0) (hp0_nn : 0 ≤ p 0 θ₀) (heq : p 0 θ₀ = p 1 θ₀)
    (hd₀ : HasDerivAt (p 0) d₀ θ₀) (hd₁ : HasDerivAt (p 1) d₁ θ₀) (hlt : d₀ < d₁) :
    ¬ DifferentiableAt ℝ (fun θ => sinr (fun k => p k θ) N0) θ₀ := by
  intro hf
  let f : ℝ → ℝ := fun θ => sinr (fun k => p k θ) N0
  let L := deriv f θ₀
  have hL : HasDerivAt f L θ₀ := hf.hasDerivAt
  have hden0 : p 1 θ₀ + N0 ≠ 0 := (add_pos_of_nonneg_of_pos (heq ▸ hp0_nn) hN0).ne'
  have hden1 : p 0 θ₀ + N0 ≠ 0 := (add_pos_of_nonneg_of_pos hp0_nn hN0).ne'
  let L0 : ℝ := (d₀ * (p 1 θ₀ + N0) - p 0 θ₀ * d₁) / (p 1 θ₀ + N0) ^ 2
  let L1 : ℝ := (d₁ * (p 0 θ₀ + N0) - p 1 θ₀ * d₀) / (p 0 θ₀ + N0) ^ 2
  have hg0_den : HasDerivAt (fun θ => p 1 θ + N0) d₁ θ₀ := by
    have hadd := hd₁.add (hasDerivAt_const θ₀ N0)
    rw [add_zero] at hadd
    exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hg1_den : HasDerivAt (fun θ => p 0 θ + N0) d₀ θ₀ := by
    have hadd := hd₀.add (hasDerivAt_const θ₀ N0)
    rw [add_zero] at hadd
    exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hg0 : HasDerivAt (fun θ => p 0 θ / (p 1 θ + N0)) L0 θ₀ :=
    hd₀.div hg0_den hden0
  have hg1 : HasDerivAt (fun θ => p 1 θ / (p 0 θ + N0)) L1 θ₀ :=
    hd₁.div hg1_den hden1
  have hslope : Tendsto (slope (fun θ => p 1 θ - p 0 θ) θ₀) (𝓝[≠] θ₀) (𝓝 (d₁ - d₀)) :=
    hasDerivAt_iff_tendsto_slope.mp (hd₁.sub hd₀)
  have hpos_ne : ∀ᶠ θ in 𝓝[≠] θ₀, 0 < slope (fun θ => p 1 θ - p 0 θ) θ₀ θ :=
    hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
  have hright_lt : ∀ᶠ θ in 𝓝[>] θ₀, p 0 θ < p 1 θ := by
    have hgt := (hpos_ne.filter_mono (nhdsGT_le_nhdsNE θ₀)).and eventually_mem_nhdsWithin
    refine hgt.mono fun θ ⟨hs, hmem⟩ => ?_
    have hsub : 0 < θ - θ₀ := sub_pos.mpr hmem
    have hval : 0 < (p 1 θ - p 0 θ) / (θ - θ₀) := by
      simpa only [slope_def_field, sub_eq_zero.mpr heq.symm, sub_zero] using hs
    have hprod : 0 < ((p 1 θ - p 0 θ) / (θ - θ₀)) * (θ - θ₀) := mul_pos hval hsub
    rw [div_mul_cancel₀ _ hsub.ne'] at hprod
    exact sub_pos.mp hprod
  have hleft_lt : ∀ᶠ θ in 𝓝[<] θ₀, p 1 θ < p 0 θ := by
    have hlt' := (hpos_ne.filter_mono (nhdsLT_le_nhdsNE θ₀)).and eventually_mem_nhdsWithin
    refine hlt'.mono fun θ ⟨hs, hmem⟩ => ?_
    have hsub : θ - θ₀ < 0 := sub_neg.mpr hmem
    have hval : 0 < (p 1 θ - p 0 θ) / (θ - θ₀) := by
      simpa only [slope_def_field, sub_eq_zero.mpr heq.symm, sub_zero] using hs
    have hprod : ((p 1 θ - p 0 θ) / (θ - θ₀)) * (θ - θ₀) < 0 :=
      mul_neg_of_pos_of_neg hval hsub
    rw [div_mul_cancel₀ _ hsub.ne] at hprod
    exact sub_neg.mp hprod
  have hf_right : f =ᶠ[𝓝[>] θ₀] fun θ => p 1 θ / (p 0 θ + N0) :=
    hright_lt.mono fun θ h => sinr_fin_two_eq_of_le_right (fun k => p k θ) N0 h.le
  have hf_left : f =ᶠ[𝓝[<] θ₀] fun θ => p 0 θ / (p 1 θ + N0) :=
    hleft_lt.mono fun θ h => sinr_fin_two_eq_of_le_left (fun k => p k θ) N0 h.le
  have hf0_right : f θ₀ = p 1 θ₀ / (p 0 θ₀ + N0) :=
    sinr_fin_two_eq_of_le_right (fun k => p k θ₀) N0 heq.le
  have hf0_left : f θ₀ = p 0 θ₀ / (p 1 θ₀ + N0) :=
    sinr_fin_two_eq_of_le_left (fun k => p k θ₀) N0 heq.symm.le
  have h_eq_L1 : L = L1 := by
    have hd_right : HasDerivWithinAt f L1 (Set.Ioi θ₀) θ₀ :=
      hg1.hasDerivWithinAt.congr_of_eventuallyEq hf_right hf0_right
    exact (uniqueDiffWithinAt_Ioi θ₀).eq_deriv _ hL.hasDerivWithinAt hd_right
  have h_eq_L0 : L = L0 := by
    have hd_left : HasDerivWithinAt f L0 (Set.Iio θ₀) θ₀ :=
      hg0.hasDerivWithinAt.congr_of_eventuallyEq hf_left hf0_left
    exact (uniqueDiffWithinAt_Iio θ₀).eq_deriv _ hL.hasDerivWithinAt hd_left
  have hL01 : L0 = L1 := h_eq_L0.symm.trans h_eq_L1
  simp only [L0, L1, ← heq] at hL01
  have hsq_pos : 0 < (p 0 θ₀ + N0) ^ 2 := sq_pos_of_pos (add_pos_of_nonneg_of_pos hp0_nn hN0)
  have hnum : d₀ * (p 0 θ₀ + N0) - p 0 θ₀ * d₁ = d₁ * (p 0 θ₀ + N0) - p 0 θ₀ * d₀ := by
    field_simp [hsq_pos.ne'] at hL01
    linarith
  have hprod : (d₁ - d₀) * (2 * p 0 θ₀ + N0) = 0 := by linarith
  have hpos1 : 0 < d₁ - d₀ := sub_pos.mpr hlt
  have hpos2 : 0 < 2 * p 0 θ₀ + N0 := by linarith
  exact (mul_pos hpos1 hpos2).ne' hprod

/-- General serving-beam switch kink criterion for two beams: if `p 0` and `p 1` are
differentiable at `θ₀` with equal nonnegative value `p 0 θ₀ = p 1 θ₀` and distinct derivatives
`d₀ ≠ d₁`, and `0 < N0`, then `θ ↦ sinr (fun k => p k θ) N0` is not differentiable at `θ₀`. -/
theorem not_differentiableAt_sinr_two_of_crossing {p : Fin 2 → ℝ → ℝ} {N0 θ₀ d₀ d₁ : ℝ}
    (hN0 : 0 < N0) (hp0_nn : 0 ≤ p 0 θ₀) (heq : p 0 θ₀ = p 1 θ₀)
    (hd₀ : HasDerivAt (p 0) d₀ θ₀) (hd₁ : HasDerivAt (p 1) d₁ θ₀) (hne : d₀ ≠ d₁) :
    ¬ DifferentiableAt ℝ (fun θ => sinr (fun k => p k θ) N0) θ₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_differentiableAt_sinr_two_of_lt hN0 hp0_nn heq hd₀ hd₁ hlt
  · let q : Fin 2 → ℝ → ℝ := ![p 1, p 0]
    have hq_sinr : (fun θ => sinr (fun k => q k θ) N0) = fun θ => sinr (fun k => p k θ) N0 := by
      ext θ
      simp only [sinr_eq_max_div_sum_sub_max, Fin.sum_univ_two, q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsup :
          Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 => ![p 1, p 0] k θ) =
            Finset.univ.sup' Finset.univ_nonempty (fun k => p k θ) := by
        apply le_antisymm
        · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ => ?_
          fin_cases k
          · exact Finset.le_sup' (fun k => p k θ) (Finset.mem_univ 1)
          · exact Finset.le_sup' (fun k => p k θ) (Finset.mem_univ 0)
        · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ => ?_
          fin_cases k
          · exact Finset.le_sup' (fun k : Fin 2 => ![p 1, p 0] k θ) (Finset.mem_univ 1)
          · exact Finset.le_sup' (fun k : Fin 2 => ![p 1, p 0] k θ) (Finset.mem_univ 0)
      rw [hsup, add_comm (p 1 θ) (p 0 θ)]
    rw [← hq_sinr]
    have hq0_nn : 0 ≤ q 0 θ₀ := by simpa [q, ← heq] using hp0_nn
    exact not_differentiableAt_sinr_two_of_lt hN0 hq0_nn heq.symm hd₁ hd₀ hgt

/-- Serving-beam switch kink witness for abstract power trajectories: there exist globally
continuous nonnegative power profiles `p 0, p 1` crossing transversely at `θ₀` such that the
resulting two-beam SINR is continuous everywhere on `ℝ` yet not differentiable at `θ₀`. -/
theorem exists_sinr_not_differentiableAt_switch :
    ∃ (p : Fin 2 → ℝ → ℝ) (N0 θ₀ : ℝ),
      0 < N0 ∧ (∀ k, Continuous (p k)) ∧ (∀ k θ, 0 ≤ p k θ) ∧ p 0 θ₀ = p 1 θ₀ ∧
        Continuous (fun θ => sinr (fun k => p k θ) N0) ∧
        ¬ DifferentiableAt ℝ (fun θ => sinr (fun k => p k θ) N0) θ₀ := by
  let p : Fin 2 → ℝ → ℝ := ![fun _ => (1 : ℝ), fun θ => θ ^ 2]
  refine ⟨p, 1, 1, zero_lt_one, ?_, ?_, by simp [p], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact continuous_const
    · exact continuous_pow 2
  · intro k θ
    fin_cases k
    · exact zero_le_one
    · exact sq_nonneg θ
  · rw [continuous_iff_continuousAt]
    intro θ
    refine continuousAt_sinr (fun k => ?_) (fun k => ?_) zero_lt_one
    · fin_cases k
      · exact continuousAt_const
      · exact (continuous_pow 2).continuousAt
    · fin_cases k
      · exact zero_le_one
      · exact sq_nonneg θ
  · have hd0 : HasDerivAt (p 0) 0 1 := hasDerivAt_const 1 1
    have hd1 : HasDerivAt (p 1) 2 1 := by
      have hpow : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * (1 : ℝ) ^ (1 : ℕ)) 1 :=
        _root_.hasDerivAt_pow 2 (1 : ℝ)
      have hpow' : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) 2 1 := by
        simpa only [Nat.cast_ofNat, pow_one, mul_one] using hpow
      exact hpow'.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    exact not_differentiableAt_sinr_two_of_crossing zero_lt_one (by simp [p]) (by simp [p])
      hd0 hd1 (by norm_num)

/-- Serving-beam switch kink witness on the optical VCSEL array model: there exist a
2-transmitter `VCSELArray 2`, receiver optics, positive noise `N0`, receiver position `rxPos`,
and positive divergence angle `θ₀ > 0` where `gridSinr` is continuous on `(0, ∞)` yet fails to
be differentiable at `θ₀` due to an off-axis beam overtaking a farther on-axis beam. -/
theorem exists_gridSinr_not_differentiableAt_switch :
    ∃ (arr : VCSELArray 2) (rxOpt : ReceiverOptics) (N0 : ℝ)
      (rxPos : EuclideanSpace ℝ (Fin 3)) (θ₀ : ℝ),
      0 < N0 ∧ 0 < θ₀ ∧
        ContinuousOn (gridSinr arr rxOpt N0 rxPos) (Set.Ioi 0) ∧
        ¬ DifferentiableAt ℝ (gridSinr arr rxOpt N0 rxPos) θ₀ := by
  let arr : VCSELArray 2 :=
    { roomL := 8
      roomW := 8
      roomH := 3
      txPos := ![WithLp.toLp 2 ![0, 0, 3], WithLp.toLp 2 ![1, 0, 2]]
      θMain := ![Real.pi, Real.pi]
      φMain := ![0, 0]
      txPower := 10⁻¹ ^ 2 }
  let rxOpt : ReceiverOptics :=
    { detectorArea := 10⁻¹ ^ 4
      concentratorGain := 1
      fovAngle := Real.pi / 3 }
  let N0 : ℝ := 1
  let rxPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let θ₀ : ℝ := Real.pi / (2 * Real.sqrt (Real.log 2))
  have hθ₀ : 0 < θ₀ := by positivity
  refine ⟨arr, rxOpt, N0, rxPos, θ₀, by positivity, hθ₀, ?_, ?_⟩
  · intro θ hθ
    exact (continuousAt_gridSinr_thetaDiv arr rxOpt rxPos hθ.ne' (by positivity) (by simp [arr])
      (by simp [rxOpt]) (by simp [rxOpt])
      (by dsimp [rxOpt]; linarith [Real.pi_pos])).continuousWithinAt
  · have hd0_dist : gridDist rxPos (arr.txPos 0) = 2 := by
      refine (sq_eq_sq₀ (gridDist_nonneg _ _) zero_le_two).mp ?_
      rw [gridDist_sq_eq]
      simp [arr, rxPos]
      norm_num
    have hd1_dist : gridDist rxPos (arr.txPos 1) = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (gridDist_nonneg _ _) (Real.sqrt_nonneg 2)).mp ?_
      rw [gridDist_sq_eq, Real.sq_sqrt zero_le_two]
      simp [arr, rxPos]
      norm_num
    have hvec0 : gridVec rxPos (arr.txPos 0) = (2 : ℝ) • beamDir (arr.θMain 0) (arr.φMain 0) := by
      ext i
      fin_cases i <;> simp [gridVec_apply, beamDir_apply_zero, beamDir_apply_one,
        beamDir_apply_two, arr, rxPos]
      norm_num
    have hang0 : angularDiff (arr.θMain 0) (arr.φMain 0) rxPos (arr.txPos 0) = 0 :=
      angularDiff_eq_zero_of_smul zero_lt_two hvec0
    have hinv_sqrt2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero, ← sq,
        Real.sq_sqrt zero_le_two]
      ring
    have hang1 : angularDiff (arr.θMain 1) (arr.φMain 1) rxPos (arr.txPos 1) = Real.pi / 4 := by
      rw [angularDiff_eq_arccos, hd1_dist]
      have hdot :
          ⟪beamDir (arr.θMain 1) (arr.φMain 1), gridVec rxPos (arr.txPos 1)⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [beamDir_apply_zero, beamDir_apply_one, beamDir_apply_two, gridVec_apply, arr, rxPos]
        norm_num
      rw [hdot, hinv_sqrt2, ← Real.cos_pi_div_four,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hinc0 : incidenceAngle rxPos (arr.txPos 0) = 0 := by
      have hup : arr.txPos 0 - rxPos = (2 : ℝ) • upwardNormal := by
        ext i
        fin_cases i <;> simp [arr, rxPos, upwardNormal_apply_zero, upwardNormal_apply_one,
          upwardNormal_apply_two]
        norm_num
      rw [incidenceAngle_def, hup, InnerProductGeometry.angle_smul_right_of_pos _ _ zero_lt_two,
        InnerProductGeometry.angle_self upwardNormal_ne_zero]
    have hinc1 : incidenceAngle rxPos (arr.txPos 1) = Real.pi / 4 := by
      rw [incidenceAngle_def, InnerProductGeometry.angle, norm_upwardNormal_eq_one, one_mul]
      have hnorm : ‖arr.txPos 1 - rxPos‖ = Real.sqrt 2 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt zero_le_two]
        simp [arr, rxPos]
        norm_num
      have hdot : ⟪upwardNormal, arr.txPos 1 - rxPos⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [upwardNormal_apply_zero, upwardNormal_apply_one, upwardNormal_apply_two, arr, rxPos]
        norm_num
      rw [hnorm, hdot, hinv_sqrt2, ← Real.cos_pi_div_four,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    let C₀ : ℝ := 2 * arr.txPower * rxOpt.detectorArea * rxOpt.concentratorGain / Real.pi
    have hC₀ : 0 < C₀ := by
      dsimp [C₀, arr, rxOpt]
      positivity
    let p₀ : ℝ → ℝ := fun θ => (C₀ / 4) * θ ^ (-2 : ℤ)
    let B : ℝ := Real.pi ^ 2 / 8
    have hB : 0 < B := by positivity
    let p₁ : ℝ → ℝ := fun θ => Real.sqrt 2 * Real.exp (-B * θ ^ (-2 : ℤ)) * p₀ θ
    have hp0_eq : ∀ θ, receivedPowerFarField arr rxOpt rxPos θ 0 = p₀ θ := by
      intro θ
      rw [receivedPowerFarField_def, receivedPower_def, farFieldIrradiance_def, hd0_dist, hang0,
        hinc0, Real.cos_zero, fovGate_of_abs_le (by rw [abs_zero]; dsimp [rxOpt]; positivity)]
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one, C₀, p₀, zpow_neg, zpow_two]
      ring
    have hp1_eq : ∀ θ, receivedPowerFarField arr rxOpt rxPos θ 1 = p₁ θ := by
      intro θ
      rw [receivedPowerFarField_def, receivedPower_def, farFieldIrradiance_def, hd1_dist, hang1,
        hinc1, Real.cos_pi_div_four,
        fovGate_of_abs_le
          (by rw [abs_of_pos (by positivity)]; dsimp [rxOpt]; linarith [Real.pi_pos])]
      simp only [C₀, p₁, p₀, B, zpow_neg, zpow_two, mul_one]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have harg : -2 * (Real.pi / 4 / θ) ^ 2 = -(Real.pi ^ 2 / 8 * (θ ^ 2)⁻¹) := by ring
      rw [harg]
      by_cases hθ : θ = 0
      · subst hθ
        simp
      · field_simp [hθ, Real.pi_ne_zero]
        rw [hsq2]
        ring
    have hgrid_eq :
        gridSinr arr rxOpt N0 rxPos =
          fun θ => sinr (fun k => (![p₀, p₁] : Fin 2 → ℝ → ℝ) k θ) N0 := by
      ext θ
      rw [gridSinr_def]
      congr 1
      ext k
      fin_cases k
      · exact hp0_eq θ
      · exact hp1_eq θ
    rw [hgrid_eq]
    have hexp_eq : Real.sqrt 2 * Real.exp (-B * θ₀ ^ (-2 : ℤ)) = 1 := by
      have harg : -B * θ₀ ^ (-2 : ℤ) = -(Real.log 2 / 2) := by
        have hθ₀_sq : θ₀ ^ 2 = Real.pi ^ 2 / (4 * Real.log 2) := by
          dsimp [θ₀]
          rw [div_pow, mul_pow, Real.sq_sqrt hlog2.le]
          ring
        rw [zpow_neg, zpow_two]
        have hpow_inv : (θ₀ * θ₀)⁻¹ = (θ₀ ^ 2)⁻¹ := by rw [sq]
        rw [hpow_inv, hθ₀_sq]
        dsimp [B]
        field_simp [Real.pi_ne_zero, hlog2.ne']
        ring
      rw [harg, Real.exp_neg]
      have hsqrt_exp : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
        refine (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg 2)).mp ?_
        rw [← Real.exp_nat_mul]
        have h2log : ((2 : ℕ) : ℝ) * (Real.log 2 / 2) = Real.log 2 := by
          norm_num
          ring
        rw [h2log, Real.exp_log zero_lt_two, Real.sq_sqrt zero_le_two]
      rw [hsqrt_exp, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
    have heq_val : p₀ θ₀ = p₁ θ₀ := by
      dsimp [p₁]
      rw [hexp_eq, one_mul]
    have hd_zpow : HasDerivAt (fun θ => θ ^ (-2 : ℤ)) ((-2 : ℝ) * θ₀ ^ (-3 : ℤ)) θ₀ := by
      have hsq : HasDerivAt (fun θ => θ ^ (2 : ℕ)) (2 * θ₀ ^ (1 : ℕ)) θ₀ := by
        simpa using _root_.hasDerivAt_pow 2 θ₀
      have hinv := hsq.inv (pow_ne_zero 2 hθ₀.ne')
      have hfun : ∀ θ : ℝ, (θ ^ (2 : ℕ))⁻¹ = θ ^ (-2 : ℤ) := fun θ => by
        rw [zpow_neg, zpow_two, sq]
      have hder : -(2 * θ₀ ^ (1 : ℕ)) / (θ₀ ^ (2 : ℕ)) ^ 2 = (-2 : ℝ) * θ₀ ^ (-3 : ℤ) := by
        have hz3 : θ₀ ^ (-3 : ℤ) = (θ₀ ^ (3 : ℕ))⁻¹ := by
          rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        rw [hz3]
        field_simp [hθ₀.ne']
      have hinv' : HasDerivAt (fun θ => θ ^ (-2 : ℤ)) (-(2 * θ₀ ^ (1 : ℕ)) / (θ₀ ^ (2 : ℕ)) ^ 2)
          θ₀ :=
        hinv.congr_of_eventuallyEq (Eventually.of_forall fun θ => (hfun θ).symm)
      exact hder ▸ hinv'
    have hd0 : HasDerivAt p₀ ((C₀ / 4) * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ))) θ₀ :=
      hd_zpow.const_mul (C₀ / 4)
    have hd_factor :
        HasDerivAt (fun θ => Real.sqrt 2 * Real.exp (-B * θ ^ (-2 : ℤ)))
          (Real.sqrt 2 *
            (Real.exp (-B * θ₀ ^ (-2 : ℤ)) * (-B * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ)))))
          θ₀ :=
      ((hd_zpow.const_mul (-B)).exp).const_mul (Real.sqrt 2)
    have hd1 :
        HasDerivAt p₁
          (Real.sqrt 2 *
              (Real.exp (-B * θ₀ ^ (-2 : ℤ)) * (-B * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ)))) * p₀ θ₀ +
            (Real.sqrt 2 * Real.exp (-B * θ₀ ^ (-2 : ℤ))) *
              ((C₀ / 4) * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ))))
          θ₀ :=
      hd_factor.mul hd0
    let d₀ : ℝ := (C₀ / 4) * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ))
    let d₁ : ℝ := 2 * B * θ₀ ^ (-3 : ℤ) * p₀ θ₀ + d₀
    have hd1' : HasDerivAt p₁ d₁ θ₀ := by
      have h1 :
          Real.sqrt 2 *
              (Real.exp (-B * θ₀ ^ (-2 : ℤ)) * (-B * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ)))) =
            2 * B * θ₀ ^ (-3 : ℤ) := by
        have hre :
            Real.sqrt 2 *
                (Real.exp (-B * θ₀ ^ (-2 : ℤ)) * (-B * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ)))) =
              (Real.sqrt 2 * Real.exp (-B * θ₀ ^ (-2 : ℤ))) *
                (2 * B * θ₀ ^ (-3 : ℤ)) := by
          ring
        rw [hre, hexp_eq, one_mul]
      have hcoeff :
          Real.sqrt 2 *
              (Real.exp (-B * θ₀ ^ (-2 : ℤ)) * (-B * ((-2 : ℝ) * θ₀ ^ (-3 : ℤ)))) * p₀ θ₀ +
            (Real.sqrt 2 * Real.exp (-B * θ₀ ^ (-2 : ℤ))) * d₀ = d₁ := by
        rw [h1, hexp_eq, one_mul]
      exact hcoeff ▸ hd1
    have hdiff_ne : d₀ ≠ d₁ := by
      have hp0_pos : 0 < p₀ θ₀ := mul_pos (by positivity) (zpow_pos hθ₀ (-2))
      have hgap : 0 < 2 * B * θ₀ ^ (-3 : ℤ) * p₀ θ₀ := by positivity
      dsimp [d₁]
      linarith
    exact not_differentiableAt_sinr_two_of_crossing (by positivity)
      (mul_nonneg (by positivity) (zpow_nonneg hθ₀.le (-2))) heq_val hd0 hd1' hdiff_ne

end SINR

/-! ### 2. Spatial Coverage and Optimization Formulation -/

section CoverageOptimization

/-- Spatial coverage fraction $C(\theta_{\mathrm{divergence}})$: fraction of discrete grid
points whose far-field SINR meets or exceeds the SINR threshold `Γth`. -/
noncomputable def coverageFrac {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) : ℝ :=
  (∑ g : Fin nGrid, if Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv then (1 : ℝ) else 0) / nGrid

/-- Definitional unfolding of `coverageFrac`. -/
theorem coverageFrac_def {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    coverageFrac arr rxOpt N0 Γth grid θDiv =
      (∑ g : Fin nGrid, if Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv then (1 : ℝ) else 0) /
        nGrid :=
  rfl

/-- Cardinality form of `coverageFrac` as the count of covered grid points divided by `nGrid`. -/
theorem coverageFrac_eq_card_div {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    coverageFrac arr rxOpt N0 Γth grid θDiv =
      ((Finset.univ.filter fun g : Fin nGrid =>
          Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv).card : ℝ) / nGrid := by
  classical
  rw [coverageFrac_def, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

/-- `coverageFrac` is always nonnegative. -/
theorem coverageFrac_nonneg {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    0 ≤ coverageFrac arr rxOpt N0 Γth grid θDiv := by
  rw [coverageFrac_def]
  refine div_nonneg (Finset.sum_nonneg fun g _ => ?_) (Nat.cast_nonneg nGrid)
  split_ifs <;> norm_num

/-- `coverageFrac` is always at most `1`. -/
theorem coverageFrac_le_one {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    coverageFrac arr rxOpt N0 Γth grid θDiv ≤ 1 := by
  rw [coverageFrac_def]
  have hn : (0 : ℝ) < nGrid := Nat.cast_pos.mpr (NeZero.pos nGrid)
  rw [div_le_one hn]
  calc
    ∑ g : Fin nGrid, (if Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv then (1 : ℝ) else 0)
      ≤ ∑ _g : Fin nGrid, (1 : ℝ) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs <;> norm_num
    _ = nGrid := by simp

/-- `coverageFrac` always lies in `[0, 1]`. -/
theorem coverageFrac_mem_Icc {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    coverageFrac arr rxOpt N0 Γth grid θDiv ∈ Set.Icc 0 1 :=
  ⟨coverageFrac_nonneg arr rxOpt N0 Γth grid θDiv,
    coverageFrac_le_one arr rxOpt N0 Γth grid θDiv⟩

/-- `coverageFrac` is antitone in the SINR threshold `Γth`. -/
theorem coverageFrac_antitone_threshold {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) {Γ₁ Γ₂ : ℝ} (hΓ : Γ₁ ≤ Γ₂) :
    coverageFrac arr rxOpt N0 Γ₂ grid θDiv ≤ coverageFrac arr rxOpt N0 Γ₁ grid θDiv := by
  rw [coverageFrac_def, coverageFrac_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (Nat.cast_nonneg nGrid)
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hΓ.trans h2) h1
  · exact zero_le_one
  · exact le_rfl

/-- Spatial coverage percentage `100 * coverageFrac`. -/
noncomputable def coveragePct {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) : ℝ :=
  100 * coverageFrac arr rxOpt N0 Γth grid θDiv

/-- Definitional unfolding of `coveragePct`. -/
theorem coveragePct_def {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    coveragePct arr rxOpt N0 Γth grid θDiv = 100 * coverageFrac arr rxOpt N0 Γth grid θDiv :=
  rfl

/-- `coveragePct` always lies in `[0, 100]`. -/
theorem coveragePct_mem_Icc {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    coveragePct arr rxOpt N0 Γth grid θDiv ∈ Set.Icc 0 100 := by
  have h := coverageFrac_mem_Icc arr rxOpt N0 Γth grid θDiv
  rw [coveragePct_def, Set.mem_Icc]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Spatial coverage-hole percentage `100 - coveragePct`. -/
noncomputable def holePct {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) : ℝ :=
  100 - coveragePct arr rxOpt N0 Γth grid θDiv

/-- Definitional unfolding of `holePct`. -/
theorem holePct_def {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    holePct arr rxOpt N0 Γth grid θDiv = 100 - coveragePct arr rxOpt N0 Γth grid θDiv :=
  rfl

/-- `holePct` always lies in `[0, 100]`. -/
theorem holePct_mem_Icc {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    holePct arr rxOpt N0 Γth grid θDiv ∈ Set.Icc 0 100 := by
  have h := coveragePct_mem_Icc arr rxOpt N0 Γth grid θDiv
  rw [holePct_def, Set.mem_Icc]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Reward complementarity identity: `100 - holePct = 100 * coverageFrac`. -/
theorem hundred_sub_holePct_eq_coveragePct {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    100 - holePct arr rxOpt N0 Γth grid θDiv = 100 * coverageFrac arr rxOpt N0 Γth grid θDiv := by
  rw [holePct_def, coveragePct_def]
  ring

/-- `holePct` equals `100` times the fraction of uncovered grid points (`gridSinr < Γth`). -/
theorem holePct_eq_uncovered_div {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θDiv : ℝ) :
    holePct arr rxOpt N0 Γth grid θDiv =
      100 * ((∑ g : Fin nGrid, if gridSinr arr rxOpt N0 (grid g) θDiv < Γth then (1 : ℝ) else 0) /
        nGrid) := by
  rw [holePct_def, coveragePct_def, coverageFrac_def]
  have hn : (nGrid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne nGrid)
  have hsum :
      (∑ g : Fin nGrid, if Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv then (1 : ℝ) else 0) +
        (∑ g : Fin nGrid, if gridSinr arr rxOpt N0 (grid g) θDiv < Γth then (1 : ℝ) else 0) =
      nGrid := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ g : Fin nGrid,
          ((if Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv then (1 : ℝ) else 0) +
            (if gridSinr arr rxOpt N0 (grid g) θDiv < Γth then (1 : ℝ) else 0))
        = ∑ _g : Fin nGrid, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            by_cases h1 : Γth ≤ gridSinr arr rxOpt N0 (grid g) θDiv
            · have h2 : ¬ gridSinr arr rxOpt N0 (grid g) θDiv < Γth := not_lt.mpr h1
              simp [h1, h2]
            · have h2 : gridSinr arr rxOpt N0 (grid g) θDiv < Γth := not_le.mp h1
              simp [h1, h2]
      _ = nGrid := by simp
  field_simp [hn]
  linarith

/-- Optimality predicate for the beam divergence optimization problem: `θOpt` belongs to the
feasible set `A` and maximizes `cov` over `A`. -/
def IsOptimalDivergence (A : Set ℝ) (cov : ℝ → ℝ) (θOpt : ℝ) : Prop :=
  θOpt ∈ A ∧ ∀ θ ∈ A, cov θ ≤ cov θOpt

/-- Definitional unfolding of `IsOptimalDivergence`. -/
theorem isOptimalDivergence_def (A : Set ℝ) (cov : ℝ → ℝ) (θOpt : ℝ) :
    IsOptimalDivergence A cov θOpt ↔ θOpt ∈ A ∧ ∀ θ ∈ A, cov θ ≤ cov θOpt :=
  Iff.rfl

/-- Characterization of `IsOptimalDivergence`. -/
@[simp, grind =]
theorem isOptimalDivergence_iff (A : Set ℝ) (cov : ℝ → ℝ) (θOpt : ℝ) :
    IsOptimalDivergence A cov θOpt ↔ θOpt ∈ A ∧ ∀ θ ∈ A, cov θ ≤ cov θOpt :=
  Iff.rfl

/-- Existence of an optimal divergence angle for any finite nonempty feasible action set `A`. -/
theorem exists_isOptimalDivergence_of_finite_nonempty (A : Finset ℝ) (hA : A.Nonempty)
    (cov : ℝ → ℝ) :
    ∃ θOpt, IsOptimalDivergence (A : Set ℝ) cov θOpt := by
  obtain ⟨θOpt, hmem, hmax⟩ := Finset.exists_mem_eq_sup' hA cov
  refine ⟨θOpt, hmem, fun θ hθ => ?_⟩
  rw [← hmax]
  exact Finset.le_sup' cov hθ

/-- Maximizing `coveragePct` over `A` is equivalent to maximizing `coverageFrac` over `A`. -/
theorem isOptimalDivergence_coveragePct_iff {nGrid nTx : ℕ} [NeZero nTx]
    (A : Set ℝ) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θOpt : ℝ) :
    IsOptimalDivergence A (coveragePct arr rxOpt N0 Γth grid) θOpt ↔
      IsOptimalDivergence A (coverageFrac arr rxOpt N0 Γth grid) θOpt := by
  simp only [isOptimalDivergence_iff, coveragePct_def]
  constructor
  · rintro ⟨hmem, hmax⟩
    exact ⟨hmem, fun θ hθ => by linarith [hmax θ hθ]⟩
  · rintro ⟨hmem, hmax⟩
    exact ⟨hmem, fun θ hθ => by linarith [hmax θ hθ]⟩

/-- Maximizing `coverageFrac` over `A` is equivalent to minimizing `holePct` over `A`. -/
theorem isOptimalDivergence_iff_min_holePct {nGrid nTx : ℕ} [NeZero nTx]
    (A : Set ℝ) (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θOpt : ℝ) :
    IsOptimalDivergence A (coverageFrac arr rxOpt N0 Γth grid) θOpt ↔
      θOpt ∈ A ∧ ∀ θ ∈ A,
        holePct arr rxOpt N0 Γth grid θOpt ≤ holePct arr rxOpt N0 Γth grid θ := by
  simp only [isOptimalDivergence_iff, holePct_def, coveragePct_def]
  constructor
  · rintro ⟨hmem, hmax⟩
    exact ⟨hmem, fun θ hθ => by linarith [hmax θ hθ]⟩
  · rintro ⟨hmem, hmin⟩
    exact ⟨hmem, fun θ hθ => by linarith [hmin θ hθ]⟩

end CoverageOptimization

/-! ### 3. Analytical Intractability and Non-Convexity -/

section AnalyticalIntractability

/-- Discreteness of the spatial coverage range: at every divergence angle `θ`, `coverageFrac`
equals `m / nGrid` for some natural number `m ≤ nGrid`. -/
theorem coverageFrac_mem_discrete_range {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    ∃ m : ℕ, m ≤ nGrid ∧ coverageFrac arr rxOpt N0 Γth grid θ = (m : ℝ) / nGrid := by
  refine ⟨(Finset.univ.filter fun g : Fin nGrid =>
      Γth ≤ gridSinr arr rxOpt N0 (grid g) θ).card, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin nGrid)
  · exact coverageFrac_eq_card_div arr rxOpt N0 Γth grid θ

/-- Away from SINR threshold crossings at `θ ≠ 0`, `coverageFrac` is locally constant in a
neighborhood of `θ`. -/
theorem eventuallyEq_coverageFrac_const_of_ne_threshold {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) {N0 : ℝ} (Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hθ : θ ≠ 0) (hN0 : 0 < N0) (hPt : 0 ≤ arr.txPower) (hAd : 0 ≤ rxOpt.detectorArea)
    (hG : 0 ≤ rxOpt.concentratorGain) (hFoV : rxOpt.fovAngle ≤ Real.pi / 2)
    (hne : ∀ g, gridSinr arr rxOpt N0 (grid g) θ ≠ Γth) :
    coverageFrac arr rxOpt N0 Γth grid =ᶠ[𝓝 θ]
      fun _ => coverageFrac arr rxOpt N0 Γth grid θ := by
  have hterm : ∀ g : Fin nGrid,
      ∀ᶠ θ' in 𝓝 θ,
        (if Γth ≤ gridSinr arr rxOpt N0 (grid g) θ' then (1 : ℝ) else 0) =
          if Γth ≤ gridSinr arr rxOpt N0 (grid g) θ then (1 : ℝ) else 0 := by
    intro g
    have hcont : ContinuousAt (gridSinr arr rxOpt N0 (grid g)) θ :=
      continuousAt_gridSinr_thetaDiv arr rxOpt (grid g) hθ hN0 hPt hAd hG hFoV
    rcases lt_or_gt_of_ne (hne g) with hlt | hgt
    · have hev : ∀ᶠ θ' in 𝓝 θ, gridSinr arr rxOpt N0 (grid g) θ' < Γth :=
        hcont.eventually (Iio_mem_nhds hlt)
      refine hev.mono fun θ' hlt' => ?_
      simp [not_le.mpr hlt, not_le.mpr hlt']
    · have hev : ∀ᶠ θ' in 𝓝 θ, Γth < gridSinr arr rxOpt N0 (grid g) θ' :=
        hcont.eventually (Ioi_mem_nhds hgt)
      refine hev.mono fun θ' hgt' => ?_
      simp [hgt.le, hgt'.le]
  have hall :
      ∀ᶠ θ' in 𝓝 θ, ∀ g ∈ (Finset.univ : Finset (Fin nGrid)),
        (if Γth ≤ gridSinr arr rxOpt N0 (grid g) θ' then (1 : ℝ) else 0) =
          if Γth ≤ gridSinr arr rxOpt N0 (grid g) θ then (1 : ℝ) else 0 :=
    (Finset.eventually_all (Finset.univ : Finset (Fin nGrid))).mpr fun g _ => hterm g
  refine hall.mono fun θ' hg => ?_
  rw [coverageFrac_def, coverageFrac_def]
  congr 1
  exact Finset.sum_congr rfl hg

/-- Away from threshold crossings at `θ ≠ 0`, `coverageFrac` is differentiable at `θ` with exact
classical derivative `0`. -/
theorem hasDerivAt_coverageFrac_zero_of_ne_threshold {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) {N0 : ℝ} (Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hθ : θ ≠ 0) (hN0 : 0 < N0) (hPt : 0 ≤ arr.txPower) (hAd : 0 ≤ rxOpt.detectorArea)
    (hG : 0 ≤ rxOpt.concentratorGain) (hFoV : rxOpt.fovAngle ≤ Real.pi / 2)
    (hne : ∀ g, gridSinr arr rxOpt N0 (grid g) θ ≠ Γth) :
    HasDerivAt (coverageFrac arr rxOpt N0 Γth grid) 0 θ := by
  have hev := eventuallyEq_coverageFrac_const_of_ne_threshold arr rxOpt Γth grid hθ hN0 hPt hAd hG
    hFoV hne
  exact (hasDerivAt_const θ (coverageFrac arr rxOpt N0 Γth grid θ)).congr_of_eventuallyEq hev

/-- Zero gradient away from threshold crossings: `deriv (coverageFrac ...) θ = 0`, showing
classical gradient-based methods obtain zero ascent direction away from thresholds. -/
theorem deriv_coverageFrac_eq_zero_of_ne_threshold {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) {N0 : ℝ} (Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hθ : θ ≠ 0) (hN0 : 0 < N0) (hPt : 0 ≤ arr.txPower) (hAd : 0 ≤ rxOpt.detectorArea)
    (hG : 0 ≤ rxOpt.concentratorGain) (hFoV : rxOpt.fovAngle ≤ Real.pi / 2)
    (hne : ∀ g, gridSinr arr rxOpt N0 (grid g) θ ≠ Γth) :
    deriv (coverageFrac arr rxOpt N0 Γth grid) θ = 0 :=
  (hasDerivAt_coverageFrac_zero_of_ne_threshold arr rxOpt Γth grid hθ hN0 hPt hAd hG hFoV
    hne).deriv

/-- Any two distinct values of `coverageFrac` are separated by at least `1 / nGrid`. -/
theorem inv_nGrid_le_abs_coverageFrac_sub_of_ne {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) {θ₁ θ₂ : ℝ}
    (hne : coverageFrac arr rxOpt N0 Γth grid θ₁ ≠ coverageFrac arr rxOpt N0 Γth grid θ₂) :
    1 / (nGrid : ℝ) ≤
      |coverageFrac arr rxOpt N0 Γth grid θ₁ - coverageFrac arr rxOpt N0 Γth grid θ₂| := by
  obtain ⟨m₁, _, hm₁⟩ := coverageFrac_mem_discrete_range arr rxOpt N0 Γth grid θ₁
  obtain ⟨m₂, _, hm₂⟩ := coverageFrac_mem_discrete_range arr rxOpt N0 Γth grid θ₂
  have hmne : m₁ ≠ m₂ := by
    intro heq
    apply hne
    rw [hm₁, hm₂, heq]
  have hdiff_int : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne hmne with hlt | hgt
    · have hle : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have hle : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]
      linarith
  have hn : (0 : ℝ) < nGrid := Nat.cast_pos.mpr (NeZero.pos nGrid)
  rw [hm₁, hm₂, ← sub_div, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right hdiff_int hn.le

/-- Any threshold jump in every neighborhood of `θ` implies `coverageFrac` is discontinuous at
`θ`. -/
theorem not_continuousAt_coverageFrac_of_jump {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hjump : ∀ ε > 0, ∃ θ₁ ∈ Metric.ball θ ε, ∃ θ₂ ∈ Metric.ball θ ε,
      coverageFrac arr rxOpt N0 Γth grid θ₁ ≠ coverageFrac arr rxOpt N0 Γth grid θ₂) :
    ¬ ContinuousAt (coverageFrac arr rxOpt N0 Γth grid) θ := by
  intro hc
  have hn : (0 : ℝ) < nGrid := Nat.cast_pos.mpr (NeZero.pos nGrid)
  have hhalf : 0 < 1 / (2 * (nGrid : ℝ)) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / (2 * (nGrid : ℝ))) hhalf
  obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hne⟩ := hjump δ hδ
  have h1 := hball hθ₁
  have h2 := hball hθ₂
  rw [Real.dist_eq] at h1 h2
  have hgap := inv_nGrid_le_abs_coverageFrac_sub_of_ne arr rxOpt N0 Γth grid hne
  have htri :
      |coverageFrac arr rxOpt N0 Γth grid θ₁ - coverageFrac arr rxOpt N0 Γth grid θ₂| ≤
        |coverageFrac arr rxOpt N0 Γth grid θ₁ - coverageFrac arr rxOpt N0 Γth grid θ| +
          |coverageFrac arr rxOpt N0 Γth grid θ₂ - coverageFrac arr rxOpt N0 Γth grid θ| := by
    calc
      |coverageFrac arr rxOpt N0 Γth grid θ₁ - coverageFrac arr rxOpt N0 Γth grid θ₂|
        = |(coverageFrac arr rxOpt N0 Γth grid θ₁ - coverageFrac arr rxOpt N0 Γth grid θ) -
            (coverageFrac arr rxOpt N0 Γth grid θ₂ - coverageFrac arr rxOpt N0 Γth grid θ)| := by
            ring_nf
      _ ≤ |coverageFrac arr rxOpt N0 Γth grid θ₁ - coverageFrac arr rxOpt N0 Γth grid θ| +
            |coverageFrac arr rxOpt N0 Γth grid θ₂ - coverageFrac arr rxOpt N0 Γth grid θ| :=
            abs_sub _ _
  have hsum_half : 1 / (2 * (nGrid : ℝ)) + 1 / (2 * (nGrid : ℝ)) = 1 / (nGrid : ℝ) := by
    field_simp [hn.ne']
    ring
  linarith

/-- Any threshold jump in every neighborhood of `θ` implies `coverageFrac` is not differentiable
at `θ`. -/
theorem not_differentiableAt_coverageFrac_of_jump {nGrid nTx : ℕ} [NeZero nGrid] [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) {θ : ℝ}
    (hjump : ∀ ε > 0, ∃ θ₁ ∈ Metric.ball θ ε, ∃ θ₂ ∈ Metric.ball θ ε,
      coverageFrac arr rxOpt N0 Γth grid θ₁ ≠ coverageFrac arr rxOpt N0 Γth grid θ₂) :
    ¬ DifferentiableAt ℝ (coverageFrac arr rxOpt N0 Γth grid) θ :=
  fun hd => not_continuousAt_coverageFrac_of_jump arr rxOpt N0 Γth grid hjump hd.continuousAt

section ConcreteWitnesses

private noncomputable def benchArr : VCSELArray 1 where
  roomL := 8
  roomW := 8
  roomH := 3
  txPos := fun _ => WithLp.toLp 2 ![0, 0, 3]
  θMain := fun _ => Real.pi
  φMain := fun _ => 0
  txPower := 10⁻¹ ^ 2

private noncomputable def benchRxOpt : ReceiverOptics where
  detectorArea := 10⁻¹ ^ 4
  concentratorGain := concentratorGain (3 / 2) (5 * Real.pi / 12)
  fovAngle := 5 * Real.pi / 12

private noncomputable def benchGrid : Fin 1 → EuclideanSpace ℝ (Fin 3) :=
  fun _ => WithLp.toLp 2 ![0, 0, 2]

private noncomputable def benchN0 : ℝ := 1

private noncomputable def benchTheta0 : ℝ := Real.pi / 12

private noncomputable def benchGammaTh : ℝ :=
  gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) benchTheta0

private lemma benchN0_pos : 0 < benchN0 := by
  rw [benchN0]
  positivity

private lemma benchTheta0_pos : 0 < benchTheta0 := by
  rw [benchTheta0]
  positivity

private lemma benchRxOpt_fov_nonneg : 0 ≤ benchRxOpt.fovAngle := by
  change 0 ≤ 5 * Real.pi / 12
  positivity

private lemma benchArr_txPower_pos : 0 < benchArr.txPower := by
  change 0 < (10⁻¹ : ℝ) ^ 2
  positivity

private lemma strictAntiOn_benchSinr :
    StrictAntiOn (gridSinr benchArr benchRxOpt benchN0 (benchGrid 0)) (Set.Ioi 0) := by
  have hd_eq : gridDist (benchGrid 0) (benchArr.txPos 0) = 1 := by
    refine (sq_eq_sq₀ (gridDist_nonneg _ _) zero_le_one).mp ?_
    rw [gridDist_sq_eq]
    simp [benchArr, benchGrid]
    norm_num
  have hang :
      angularDiff (benchArr.θMain 0) (benchArr.φMain 0) (benchGrid 0) (benchArr.txPos 0) = 0 := by
    have hvec :
        gridVec (benchGrid 0) (benchArr.txPos 0) =
          (1 : ℝ) • beamDir (benchArr.θMain 0) (benchArr.φMain 0) := by
      ext i
      fin_cases i <;> simp [gridVec_apply, beamDir_apply_zero, beamDir_apply_one,
        beamDir_apply_two, benchArr, benchGrid]
      norm_num
    exact angularDiff_eq_zero_of_smul zero_lt_one hvec
  have hinc : incidenceAngle (benchGrid 0) (benchArr.txPos 0) = 0 := by
    have hup : benchArr.txPos 0 - benchGrid 0 = (1 : ℝ) • upwardNormal := by
      ext i
      fin_cases i <;> simp [benchArr, benchGrid, upwardNormal_apply_zero, upwardNormal_apply_one,
        upwardNormal_apply_two]
      norm_num
    rw [incidenceAngle_def, hup, InnerProductGeometry.angle_smul_right_of_pos _ _ zero_lt_one,
      InnerProductGeometry.angle_self upwardNormal_ne_zero]
  have hG : 0 < benchRxOpt.concentratorGain :=
    concentratorGain_pos (by norm_num) (by positivity) (by linarith [Real.pi_pos])
  have hAd : 0 < benchRxOpt.detectorArea := by
    simp [benchRxOpt]
  have hC : 0 < benchRxOpt.detectorArea * benchRxOpt.concentratorGain / benchN0 :=
    div_pos (mul_pos hAd hG) benchN0_pos
  have hsinr_eq : ∀ θ,
      gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ =
        farFieldIrradiance benchArr.txPower θ 1 0 *
          (benchRxOpt.detectorArea * benchRxOpt.concentratorGain / benchN0) := by
    intro θ
    rw [gridSinr_def, sinr_fin_one, receivedPowerFarField_def, receivedPower_def, hd_eq, hang,
      hinc, Real.cos_zero, fovGate_of_abs_le (by rw [abs_zero]; exact benchRxOpt_fov_nonneg),
      mul_one, mul_one]
    ring
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  change gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ₂ <
    gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ₁
  rw [hsinr_eq θ₁, hsinr_eq θ₂]
  have hanti := farFieldIrradiance_zero_strictAntiOn benchArr_txPower_pos one_ne_zero hθ₁ hθ₂ hlt
  exact mul_lt_mul_of_pos_right hanti hC

private lemma benchGammaTh_pos : 0 < benchGammaTh := by
  rw [benchGammaTh, gridSinr_def, sinr_fin_one, receivedPowerFarField_def, receivedPower_def]
  have hG : 0 < benchRxOpt.concentratorGain :=
    concentratorGain_pos (by norm_num) (by positivity) (by linarith [Real.pi_pos])
  have hd : gridDist (benchGrid 0) (benchArr.txPos 0) ≠ 0 := by
    refine ne_of_gt ((gridDist_pos_iff _ _).mpr ?_)
    intro heq
    have h2 : benchGrid 0 2 = benchArr.txPos 0 2 := by rw [heq]
    simp [benchGrid, benchArr] at h2
  have hI : 0 < farFieldIrradiance benchArr.txPower benchTheta0
      (gridDist (benchGrid 0) (benchArr.txPos 0))
      (angularDiff (benchArr.θMain 0) (benchArr.φMain 0) (benchGrid 0) (benchArr.txPos 0)) :=
    farFieldIrradiance_pos benchArr_txPower_pos benchTheta0_pos.ne' hd _
  have hinc : incidenceAngle (benchGrid 0) (benchArr.txPos 0) = 0 := by
    have hup : benchArr.txPos 0 - benchGrid 0 = (1 : ℝ) • upwardNormal := by
      ext i
      fin_cases i <;> simp [benchArr, benchGrid, upwardNormal_apply_zero, upwardNormal_apply_one,
        upwardNormal_apply_two]
      norm_num
    rw [incidenceAngle_def, hup, InnerProductGeometry.angle_smul_right_of_pos _ _ zero_lt_one,
      InnerProductGeometry.angle_self upwardNormal_ne_zero]
  rw [hinc, Real.cos_zero, fovGate_of_abs_le (by rw [abs_zero]; exact benchRxOpt_fov_nonneg),
    mul_one, mul_one]
  have hAd : 0 < benchRxOpt.detectorArea := by simp [benchRxOpt]
  exact div_pos (mul_pos (mul_pos hI hAd) hG) benchN0_pos

private lemma benchCoverageFrac_eq_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ benchTheta0) :
    coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid θ = 1 := by
  have hge : benchGammaTh ≤ gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ := by
    rcases eq_or_lt_of_le hθ₁ with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_benchSinr hθ₀ benchTheta0_pos hlt).le
  rw [coverageFrac_def, Fin.sum_univ_one]
  have hite : (if benchGammaTh ≤ gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ then (1 : ℝ)
      else 0) = 1 :=
    ite_eq_left hge
  rw [hite, Nat.cast_one, div_one]

private lemma benchCoverageFrac_eq_zero {θ : ℝ} (hθ : benchTheta0 < θ) :
    coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid θ = 0 := by
  have hlt : gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ < benchGammaTh :=
    strictAntiOn_benchSinr benchTheta0_pos (benchTheta0_pos.trans hθ) hθ
  rw [coverageFrac_def, Fin.sum_univ_one]
  have hite : (if benchGammaTh ≤ gridSinr benchArr benchRxOpt benchN0 (benchGrid 0) θ then (1 : ℝ)
      else 0) = 0 :=
    ite_eq_right (not_le.mpr hlt)
  rw [hite, Nat.cast_one, div_one]

/-- Concrete VCSEL non-differentiability witness: there exist a 1-transmitter VCSEL array,
receiver optics, positive noise `N0`, positive SINR threshold `Γth`, 1-point grid, and positive
divergence angle `θ₀ > 0` where `coverageFrac` is not differentiable at `θ₀`. -/
theorem exists_coverageFrac_not_differentiableAt :
    ∃ (arr : VCSELArray 1) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
      (grid : Fin 1 → EuclideanSpace ℝ (Fin 3)) (θ₀ : ℝ),
      0 < N0 ∧ 0 < Γth ∧ 0 < θ₀ ∧
        ¬ DifferentiableAt ℝ (coverageFrac arr rxOpt N0 Γth grid) θ₀ := by
  refine ⟨benchArr, benchRxOpt, benchN0, benchGammaTh, benchGrid, benchTheta0,
    benchN0_pos, benchGammaTh_pos, benchTheta0_pos, ?_⟩
  refine not_differentiableAt_coverageFrac_of_jump benchArr benchRxOpt benchN0 benchGammaTh
    benchGrid fun ε hε => ?_
  let θ₂ : ℝ := benchTheta0 + ε / 2
  refine ⟨benchTheta0, Metric.mem_ball_self hε, θ₂, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show θ₂ - benchTheta0 = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith
  · rw [benchCoverageFrac_eq_one benchTheta0_pos le_rfl,
      benchCoverageFrac_eq_zero (by dsimp [θ₂]; linarith)]
    exact one_ne_zero

/-- Concrete VCSEL non-concavity witness: `coverageFrac` is not concave on `(0, ∞)`. -/
theorem exists_coverageFrac_not_concaveOn :
    ∃ (arr : VCSELArray 1) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
      (grid : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      0 < N0 ∧ 0 < Γth ∧
        ¬ ConcaveOn ℝ (Set.Ioi 0) (coverageFrac arr rxOpt N0 Γth grid) := by
  refine ⟨benchArr, benchRxOpt, benchN0, benchGammaTh, benchGrid,
    benchN0_pos, benchGammaTh_pos, ?_⟩
  intro hconc
  have hx : benchTheta0 ∈ Set.Ioi (0 : ℝ) := benchTheta0_pos
  have hy : 2 * benchTheta0 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [benchTheta0_pos])
  have hmid := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h1 : coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid benchTheta0 = 1 :=
    benchCoverageFrac_eq_one benchTheta0_pos le_rfl
  have h2 :
      coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid (2 * benchTheta0) = 0 :=
    benchCoverageFrac_eq_zero (by linarith [benchTheta0_pos])
  have h3 :
      coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid (3 / 2 * benchTheta0) = 0 :=
    benchCoverageFrac_eq_zero (by linarith [benchTheta0_pos])
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * benchTheta0 + (1 / 2 : ℝ) * (2 * benchTheta0) = 3 / 2 * benchTheta0
      by ring, h1, h2, h3] at hmid
  linarith

/-- Concrete VCSEL non-convexity witness: `coverageFrac` is not convex on `(0, ∞)`. -/
theorem exists_coverageFrac_not_convexOn :
    ∃ (arr : VCSELArray 1) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
      (grid : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      0 < N0 ∧ 0 < Γth ∧
        ¬ ConvexOn ℝ (Set.Ioi 0) (coverageFrac arr rxOpt N0 Γth grid) := by
  refine ⟨benchArr, benchRxOpt, benchN0, benchGammaTh, benchGrid,
    benchN0_pos, benchGammaTh_pos, ?_⟩
  intro hconv
  have hx : benchTheta0 / 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [benchTheta0_pos])
  have hy : 2 * benchTheta0 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [benchTheta0_pos])
  have hmid := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have h1 :
      coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid (benchTheta0 / 2) = 1 :=
    benchCoverageFrac_eq_one (by linarith [benchTheta0_pos]) (by linarith [benchTheta0_pos])
  have h2 :
      coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid (2 * benchTheta0) = 0 :=
    benchCoverageFrac_eq_zero (by linarith [benchTheta0_pos])
  have h3 : coverageFrac benchArr benchRxOpt benchN0 benchGammaTh benchGrid benchTheta0 = 1 :=
    benchCoverageFrac_eq_one benchTheta0_pos le_rfl
  simp only [smul_eq_mul] at hmid
  rw [show (2 / 3 : ℝ) * (benchTheta0 / 2) + (1 / 3 : ℝ) * (2 * benchTheta0) = benchTheta0
      by ring, h1, h2, h3] at hmid
  linarith

end ConcreteWitnesses

end AnalyticalIntractability

end Papers.arxiv_2602_03526
