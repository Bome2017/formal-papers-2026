module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16817.MoranHutchinson
public import Papers.arxiv_2608_16817.PowerSemimetrics

/-!
# Examples: Power Semimetrics on $\mathbb{R}$ and Anisotropic Semimetrics on $\mathbb{R}^2$

This module formalizes Section 6 (`\label{sec:exa}`, Examples 6.1 and 6.2) of Kazuki Okamura,
*The Moran--Hutchinson formula in semimetric spaces* (`arXiv:2608.16817v1`), under standard Lean
axioms:

- **One-dimensional power semimetric IFS (`realTwoMapIFS`)**: verification of the contracting
  surjective similitude hypothesis, the open set condition via $V = (0, 1)$ when
  $r_1^{1/\beta} + r_2^{1/\beta} \le 1$, the full Moran--Hutchinson formula (including Euclidean
  Hausdorff dimension scaling $\dim_{\mathrm{H}}^{\mathrm{Euc}}(K) = \beta \alpha$), and the
  overlapping failure regime $r_1^{1/\beta} + r_2^{1/\beta} > 1$ (where $K = [0, 1]$,
  $\dim_{\mathrm{H}, d}(K) = 1 / \beta < \alpha$, $\mathcal{H}^\alpha_d(K) = 0$, the conclusions
  of `moran_hutchinson_formula` fail, and the open set condition fails by contrapositive).
- **Planar anisotropic semimetric IFS (`planarFourMapIFS`)**: verification of the contracting
  surjective similitude hypothesis, the open set condition via $V = (0, 1) \times (0, 1)$ when
  the four corner rectangles are pairwise disjoint, and the full Moran--Hutchinson formula.
- **Concrete non-metric separation witnesses**: explicit parameter choices ($\beta = 2$,
  $r_1 = r_2 = 1/4$, $\alpha = 1/2$ in dimension $1$; $\beta_1 = 2$, $\beta_2 = 3$, $r_j = 1/64$,
  $\alpha = 1/3$ in dimension $2$) where the semimetric violates the metric triangle inequality
  while satisfying every hypothesis and conclusion of `moran_hutchinson_formula`.
-/

public section

namespace Papers.arxiv_2608_16817

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

/-! ### Elementary real-power and finite-index helpers -/

section Helpers

private lemma rpow_inv_nat_of_pow {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) :
    (a ^ n) ^ (1 / (n : ℝ)) = a := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

private lemma sum_fin2_rpow (r₁ r₂ α : ℝ) :
    ∑ j : Fin 2, ![r₁, r₂] j ^ α = r₁ ^ α + r₂ ^ α := by
  simp [Fin.sum_univ_two]

private lemma realPowerSemimetric_Icc_hausdorffMeasure_lt_top {β : ℝ} (hβ : 0 < β) :
    semimetricHausdorffMeasure (realPowerSemimetric β) (1 / β) (Icc (0 : ℝ) 1) < ⊤ := by
  let q : ℝ := (1 / 2 : ℝ) ^ β
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) β
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hq_pow : q ^ (1 / β) = 1 / 2 := by
    dsimp [q]
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hβ.ne', Real.rpow_one]
  have hsum_ge : 1 ≤ q ^ (1 / β) + q ^ (1 / β) := by linarith
  have hK_eq :
      Icc (0 : ℝ) 1 = ⋃ j : Fin 2, realTwoMapIFS β q q j '' Icc (0 : ℝ) 1 :=
    realTwoMapIFS_Icc_eq_iUnion hβ hq0 hq1 hq0 hq1 hsum_ge
  have hcpt : @IsCompact ℝ (semimetricTopology (realPowerSemimetric β)) (Icc (0 : ℝ) 1) := by
    rw [semimetricTopology_realPowerSemimetric_eq hβ]
    exact isCompact_Icc
  let _ : TopologicalSpace ℝ := semimetricTopology (realPowerSemimetric β)
  let K₀ : NonemptyCompacts ℝ := ⟨⟨Icc 0 1, hcpt⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hsim :
      IsContractingSimilitudeSystem (realPowerSemimetric β) (realTwoMapIFS β q q) ![q, q] := by
    rw [isContractingSimilitudeSystem_iff]
    intro j
    refine ⟨realTwoMapIFS_surjective hq0 hq0 j, ?_, ?_,
      realPowerSemimetric_realTwoMapIFS hβ hq0.le hq0.le j⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · exact hq0
      · rw [Fin.eq_zero k]; exact hq0
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · exact hq1
      · rw [Fin.eq_zero k]; exact hq1
  have hsum_q : ∑ j : Fin 2, ![q, q] j ^ (1 / β) = 1 := by
    rw [sum_fin2_rpow, hq_pow]; ring
  exact semimetricHausdorffMeasure_attractor_lt_top
    (isRegularSemimetric_realPowerSemimetric hβ) (isNormalSemimetric_realPowerSemimetric hβ)
    hsim (K := K₀) hK_eq (one_div_pos.mpr hβ) hsum_q

end Helpers

/-! ### One-dimensional power semimetric IFS (OSC and overlapping regimes) -/

section RealTwoMapExamples

/-- For $\beta > 0$ and $r_1, r_2 \in (0, 1)$, the two-map system `realTwoMapIFS β r₁ r₂` is a
contracting surjective similitude system on $(\mathbb{R}, |x - y|^\beta)$ with contraction
ratios `![r₁, r₂]`. -/
theorem realTwoMapIFS_isContractingSimilitudeSystem {β r₁ r₂ : ℝ} (hβ : 0 < β)
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    IsContractingSimilitudeSystem (realPowerSemimetric β) (realTwoMapIFS β r₁ r₂) ![r₁, r₂] := by
  rw [isContractingSimilitudeSystem_iff]
  intro j
  refine ⟨realTwoMapIFS_surjective hr₁0 hr₂0 j, ?_, ?_,
    realPowerSemimetric_realTwoMapIFS hβ hr₁0.le hr₂0.le j⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact hr₁0
    · rw [Fin.eq_zero k]; exact hr₂0
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact hr₁1
    · rw [Fin.eq_zero k]; exact hr₂1

/-- Under $\beta > 0$, $r_1, r_2 \in (0, 1)$, and $r_1^{1/\beta} + r_2^{1/\beta} \le 1$, the
system `realTwoMapIFS β r₁ r₂` satisfies the open set condition on $(\mathbb{R}, |x - y|^\beta)$
with open set $V = (0, 1)$. -/
theorem realTwoMapIFS_openSetCondition {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hsum : r₁ ^ (1 / β) + r₂ ^ (1 / β) ≤ 1) :
    OpenSetCondition (realPowerSemimetric β) (realTwoMapIFS β r₁ r₂) :=
  openSetCondition_iff.mpr ⟨Ioo 0 1, nonempty_Ioo_zero_one,
    isSemimetricBounded_realPowerSemimetric_Ioo_zero_one hβ,
    isOpen_semimetricTopology_realPowerSemimetric_Ioo hβ 0 1,
    realTwoMapIFS_iUnion_image_Ioo_subset hβ hr₁0 hr₁1 hr₂0 hr₂1,
    realTwoMapIFS_pairwise_disjoint_image_Ioo hr₁0 hr₂0 hsum⟩

/-- Under $\beta > 0$, $r_1, r_2 \in (0, 1)$, and $r_1^{1/\beta} + r_2^{1/\beta} \le 1$, the
system `realTwoMapIFS β r₁ r₂` admits a unique nonempty compact attractor $K$ and a unique
similarity dimension $\alpha > 0$ ($r_1^\alpha + r_2^\alpha = 1$), and satisfies
$0 < \mathcal{H}^\alpha_d(K) < \infty$,
$\dim_{\mathrm{H}, d}(K) = \underline{\dim}_{\mathrm{M}, d}(K) =
\overline{\dim}_{\mathrm{M}, d}(K) = \alpha$, and
$\dim_{\mathrm{H}}^{\mathrm{Euc}}(K) = \beta \alpha$. -/
theorem realTwoMapIFS_moran_hutchinson {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hsum : r₁ ^ (1 / β) + r₂ ^ (1 / β) ≤ 1) :
    (∃! K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β)),
      (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ)) ∧
    (∃! α : ℝ, 0 < α ∧ r₁ ^ α + r₂ ^ α = 1) ∧
    ∀ {K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β))} {α : ℝ},
      (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ) →
      0 < α → r₁ ^ α + r₂ ^ α = 1 →
      0 < semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) ∧
        semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) < ⊤ ∧
        semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) = ENNReal.ofReal α ∧
        semimetricLowerMinkowskiDim (realPowerSemimetric β) (K : Set ℝ) = (α : EReal) ∧
        semimetricUpperMinkowskiDim (realPowerSemimetric β) (K : Set ℝ) = (α : EReal) ∧
        dimH (K : Set ℝ) = ENNReal.ofReal (β * α) := by
  have hsim := realTwoMapIFS_isContractingSimilitudeSystem hβ hr₁0 hr₁1 hr₂0 hr₂1
  have hosc := realTwoMapIFS_openSetCondition hβ hr₁0 hr₁1 hr₂0 hr₂1 hsum
  have hK_uniq :
      ∃! K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β)),
        (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ) :=
    attractor_existsUnique (isRegularSemimetric_realPowerSemimetric hβ)
      (isNormalSemimetric_realPowerSemimetric hβ)
      (isSemimetricComplete_realPowerSemimetric hβ)
      (fun j ↦ hsim.isRightContinuousComparisonFunction j)
      (fun j ↦ hsim.isSemimetricPhiContraction j)
  have hα_uniq : ∃! α : ℝ, 0 < α ∧ r₁ ^ α + r₂ ^ α = 1 := by
    have hsim_dim := existsUnique_similarityDim (r := ![r₁, r₂]) le_rfl fun j ↦
      ⟨hsim.ratio_pos j, hsim.ratio_lt_one j⟩
    simpa [sum_fin2_rpow] using hsim_dim
  refine ⟨hK_uniq, hα_uniq, fun {K} {α} hK hα_pos hα_sum ↦ ?_⟩
  have hα_fin : ∑ j : Fin 2, ![r₁, r₂] j ^ α = 1 := by
    rw [sum_fin2_rpow]; exact hα_sum
  obtain ⟨hpos, hfin, hdimH, hlow, hup⟩ := moran_hutchinson_formula
    (isStronglyRegularSemimetric_realPowerSemimetric hβ)
    (isNormalSemimetric_realPowerSemimetric hβ)
    (isSemimetricDoubling_realPowerSemimetric hβ)
    hosc hsim hK hα_pos hα_fin
  have hdim_euc : dimH (K : Set ℝ) = ENNReal.ofReal (β * α) := by
    have hscale := semimetricHausdorffDim_realPowerSemimetric hβ (K : Set ℝ)
    rw [hdimH] at hscale
    have hmul : ENNReal.ofReal β * ENNReal.ofReal α =
        ENNReal.ofReal β * (ENNReal.ofReal β⁻¹ * dimH (K : Set ℝ)) :=
      congrArg (ENNReal.ofReal β * ·) hscale
    rw [← mul_assoc, ← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_mul hβ.le,
      mul_inv_cancel₀ hβ.ne', ENNReal.ofReal_one, one_mul] at hmul
    exact hmul.symm
  exact ⟨hpos, hfin, hdimH, hlow, hup, hdim_euc⟩

/-- In the strict overlap regime $r_1^{1/\beta} + r_2^{1/\beta} > 1$ with $\beta > 0$ and
$r_1, r_2 \in (0, 1)$, the unique compact attractor $K$ is $[0, 1]$, its semimetric Hausdorff
dimension is $1 / \beta$, the unique similarity dimension $\alpha > 0$ satisfies
$1 / \beta < \alpha$, $\dim_{\mathrm{H}, d}(K) \ne \alpha$,
$\mathcal{H}^\alpha_d(K) = 0$, the conclusions of the Moran--Hutchinson formula fail, and the
open set condition fails. -/
theorem realTwoMapIFS_overlap_failure {β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁0 : 0 < r₁)
    (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hover : 1 < r₁ ^ (1 / β) + r₂ ^ (1 / β)) :
    (∃! K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β)),
      (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ)) ∧
    (∃! α : ℝ, 0 < α ∧ r₁ ^ α + r₂ ^ α = 1) ∧
    (∀ {K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β))} {α : ℝ},
      (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ) →
      0 < α → r₁ ^ α + r₂ ^ α = 1 →
      (K : Set ℝ) = Icc 0 1 ∧
        semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) = ENNReal.ofReal (1 / β) ∧
        1 / β < α ∧
        semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) ≠ ENNReal.ofReal α ∧
        semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) = 0 ∧
        ¬ (0 < semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) ∧
          semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) < ⊤ ∧
          semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) = ENNReal.ofReal α ∧
          semimetricLowerMinkowskiDim (realPowerSemimetric β) (K : Set ℝ) = (α : EReal) ∧
          semimetricUpperMinkowskiDim (realPowerSemimetric β) (K : Set ℝ) = (α : EReal))) ∧
    ¬ OpenSetCondition (realPowerSemimetric β) (realTwoMapIFS β r₁ r₂) := by
  have hsim := realTwoMapIFS_isContractingSimilitudeSystem hβ hr₁0 hr₁1 hr₂0 hr₂1
  have hK_uniq :
      ∃! K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β)),
        (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ) :=
    attractor_existsUnique (isRegularSemimetric_realPowerSemimetric hβ)
      (isNormalSemimetric_realPowerSemimetric hβ)
      (isSemimetricComplete_realPowerSemimetric hβ)
      (fun j ↦ hsim.isRightContinuousComparisonFunction j)
      (fun j ↦ hsim.isSemimetricPhiContraction j)
  have hα_uniq : ∃! α : ℝ, 0 < α ∧ r₁ ^ α + r₂ ^ α = 1 := by
    have hsim_dim := existsUnique_similarityDim (r := ![r₁, r₂]) le_rfl fun j ↦
      ⟨hsim.ratio_pos j, hsim.ratio_lt_one j⟩
    simpa [sum_fin2_rpow] using hsim_dim
  have hprop :
      ∀ {K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric β))} {α : ℝ},
        (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS β r₁ r₂ j '' (K : Set ℝ) →
        0 < α → r₁ ^ α + r₂ ^ α = 1 →
        (K : Set ℝ) = Icc 0 1 ∧
          semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) = ENNReal.ofReal (1 / β) ∧
          1 / β < α ∧
          semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) ≠ ENNReal.ofReal α ∧
          semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) = 0 ∧
          ¬ (0 < semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) ∧
            semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) < ⊤ ∧
            semimetricHausdorffDim (realPowerSemimetric β) (K : Set ℝ) = ENNReal.ofReal α ∧
            semimetricLowerMinkowskiDim (realPowerSemimetric β) (K : Set ℝ) = (α : EReal) ∧
            semimetricUpperMinkowskiDim (realPowerSemimetric β) (K : Set ℝ) = (α : EReal)) := by
    intro K α hK hα_pos hα_sum
    obtain ⟨hK_Icc, hdim_Icc⟩ :=
      realTwoMapIFS_attractor_eq_Icc hβ hr₁0 hr₁1 hr₂0 hr₂1 hover.le hK
    obtain ⟨hinv_lt, hdim_ne⟩ :=
      realTwoMapIFS_overlap_moran_fails hβ hr₁0 hr₁1 hr₂0 hr₂1 hover hα_sum hK
    have hmeas_zero : semimetricHausdorffMeasure (realPowerSemimetric β) α (K : Set ℝ) = 0 := by
      rw [hK_Icc]
      exact semimetricHausdorffMeasure_eq_zero_of_lt (one_div_nonneg.mpr hβ.le) hinv_lt
        (realPowerSemimetric_Icc_hausdorffMeasure_lt_top hβ)
    refine ⟨hK_Icc, hdim_Icc, hinv_lt, hdim_ne, hmeas_zero, fun hconc ↦ hdim_ne hconc.2.2.1⟩
  refine ⟨hK_uniq, hα_uniq, hprop, fun hosc ↦ ?_⟩
  obtain ⟨K, hK, _⟩ := hK_uniq
  obtain ⟨α, ⟨hα_pos, hα_sum⟩, _⟩ := hα_uniq
  have hα_fin : ∑ j : Fin 2, ![r₁, r₂] j ^ α = 1 := by
    rw [sum_fin2_rpow]; exact hα_sum
  have hconc := moran_hutchinson_formula
    (isStronglyRegularSemimetric_realPowerSemimetric hβ)
    (isNormalSemimetric_realPowerSemimetric hβ)
    (isSemimetricDoubling_realPowerSemimetric hβ)
    hosc hsim hK hα_pos hα_fin
  exact (hprop hK hα_pos hα_sum).2.2.2.2.2 hconc

end RealTwoMapExamples

/-! ### Planar anisotropic semimetric IFS -/

section PlanarFourMapExamples

/-- For $\beta_1, \beta_2 > 0$ and $r_j \in (0, 1)$, the four-map system
`planarFourMapIFS β₁ β₂ r` is a contracting surjective similitude system on
$(\mathbb{R} \times \mathbb{R}, \max\{|x_1 - y_1|^{\beta_1}, |x_2 - y_2|^{\beta_2}\})$ with
contraction ratios `r`. -/
theorem planarFourMapIFS_isContractingSimilitudeSystem {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {r : Fin 4 → ℝ} (hr0 : ∀ j : Fin 4, 0 < r j)
    (hr1 : ∀ j : Fin 4, r j < 1) :
    IsContractingSimilitudeSystem (planarAnisotropicSemimetric β₁ β₂)
      (planarFourMapIFS β₁ β₂ r) r :=
  isContractingSimilitudeSystem_iff.mpr fun j ↦
    ⟨planarFourMapIFS_surjective hr0 j, hr0 j, hr1 j,
      planarAnisotropicSemimetric_planarFourMapIFS hβ₁ hβ₂ (fun i ↦ (hr0 i).le) j⟩

/-- When $\beta_1, \beta_2 > 0$, $r_j \in (0, 1)$, and the four open corner rectangles
`planarFourMapRect β₁ β₂ r j` are pairwise disjoint, `planarFourMapIFS β₁ β₂ r` satisfies the
open set condition on $(\mathbb{R} \times \mathbb{R}, \max\{|x_1 - y_1|^{\beta_1},
|x_2 - y_2|^{\beta_2}\})$ with open set $V = (0, 1) \times (0, 1)$. -/
theorem planarFourMapIFS_openSetCondition {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {r : Fin 4 → ℝ} (hr0 : ∀ j : Fin 4, 0 < r j) (hr1 : ∀ j : Fin 4, r j < 1)
    (hdisj : Pairwise (fun i j : Fin 4 ↦
      Disjoint (planarFourMapRect β₁ β₂ r i) (planarFourMapRect β₁ β₂ r j))) :
    OpenSetCondition (planarAnisotropicSemimetric β₁ β₂) (planarFourMapIFS β₁ β₂ r) :=
  openSetCondition_iff.mpr ⟨Ioo 0 1 ×ˢ Ioo 0 1, nonempty_unitSquare,
    isSemimetricBounded_planarAnisotropicSemimetric_unitSquare hβ₁ hβ₂,
    isOpen_semimetricTopology_planarAnisotropicSemimetric_unitSquare hβ₁ hβ₂,
    planarFourMapIFS_iUnion_image_unitSquare_subset hβ₁ hβ₂ hr0 hr1,
    planarFourMapIFS_pairwise_disjoint_image_unitSquare hr0 hdisj⟩

/-- Under $\beta_1, \beta_2 > 0$, $r_j \in (0, 1)$, and pairwise disjointness of the four open
corner rectangles `planarFourMapRect β₁ β₂ r j`, the system `planarFourMapIFS β₁ β₂ r` admits a
unique compact attractor $K$ and a unique similarity dimension $\alpha > 0$
($\sum_{j=0}^3 r_j^\alpha = 1$), and satisfies $0 < \mathcal{H}^\alpha_d(K) < \infty$ and
$\dim_{\mathrm{H}, d}(K) = \underline{\dim}_{\mathrm{M}, d}(K) =
\overline{\dim}_{\mathrm{M}, d}(K) = \alpha$. -/
theorem planarFourMapIFS_moran_hutchinson {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {r : Fin 4 → ℝ} (hr0 : ∀ j : Fin 4, 0 < r j) (hr1 : ∀ j : Fin 4, r j < 1)
    (hdisj : Pairwise (fun i j : Fin 4 ↦
      Disjoint (planarFourMapRect β₁ β₂ r i) (planarFourMapRect β₁ β₂ r j))) :
    (∃! K : @NonemptyCompacts (ℝ × ℝ) (semimetricTopology (planarAnisotropicSemimetric β₁ β₂)),
      (K : Set (ℝ × ℝ)) = ⋃ j : Fin 4, planarFourMapIFS β₁ β₂ r j '' (K : Set (ℝ × ℝ))) ∧
    (∃! α : ℝ, 0 < α ∧ ∑ j : Fin 4, r j ^ α = 1) ∧
    ∀ {K : @NonemptyCompacts (ℝ × ℝ) (semimetricTopology (planarAnisotropicSemimetric β₁ β₂))}
      {α : ℝ},
      (K : Set (ℝ × ℝ)) = ⋃ j : Fin 4, planarFourMapIFS β₁ β₂ r j '' (K : Set (ℝ × ℝ)) →
      0 < α → ∑ j : Fin 4, r j ^ α = 1 →
      0 < semimetricHausdorffMeasure (planarAnisotropicSemimetric β₁ β₂) α (K : Set (ℝ × ℝ)) ∧
        semimetricHausdorffMeasure (planarAnisotropicSemimetric β₁ β₂) α (K : Set (ℝ × ℝ)) < ⊤ ∧
        semimetricHausdorffDim (planarAnisotropicSemimetric β₁ β₂) (K : Set (ℝ × ℝ)) =
          ENNReal.ofReal α ∧
        semimetricLowerMinkowskiDim (planarAnisotropicSemimetric β₁ β₂) (K : Set (ℝ × ℝ)) =
          (α : EReal) ∧
        semimetricUpperMinkowskiDim (planarAnisotropicSemimetric β₁ β₂) (K : Set (ℝ × ℝ)) =
          (α : EReal) := by
  have hsim := planarFourMapIFS_isContractingSimilitudeSystem hβ₁ hβ₂ hr0 hr1
  have hosc := planarFourMapIFS_openSetCondition hβ₁ hβ₂ hr0 hr1 hdisj
  have hK_uniq :
      ∃! K : @NonemptyCompacts (ℝ × ℝ) (semimetricTopology (planarAnisotropicSemimetric β₁ β₂)),
        (K : Set (ℝ × ℝ)) = ⋃ j : Fin 4, planarFourMapIFS β₁ β₂ r j '' (K : Set (ℝ × ℝ)) :=
    attractor_existsUnique (isRegularSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂)
      (isNormalSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂)
      (isSemimetricComplete_planarAnisotropicSemimetric hβ₁ hβ₂)
      (fun j ↦ hsim.isRightContinuousComparisonFunction j)
      (fun j ↦ hsim.isSemimetricPhiContraction j)
  have hα_uniq : ∃! α : ℝ, 0 < α ∧ ∑ j : Fin 4, r j ^ α = 1 :=
    existsUnique_similarityDim (by norm_num : 2 ≤ 4) fun j ↦ ⟨hr0 j, hr1 j⟩
  refine ⟨hK_uniq, hα_uniq, fun {K} {α} hK hα_pos hα_sum ↦ ?_⟩
  exact moran_hutchinson_formula
    (isStronglyRegularSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂)
    (isNormalSemimetric_planarAnisotropicSemimetric hβ₁ hβ₂)
    (isSemimetricDoubling_planarAnisotropicSemimetric hβ₁ hβ₂)
    hosc hsim hK hα_pos hα_sum

end PlanarFourMapExamples

/-! ### Intended-domain non-metric separation witnesses -/

section NonMetricWitnesses

/-- Concrete non-metric one-dimensional witness ($\beta = 2$, $r_1 = r_2 = 1/4$, $\alpha = 1/2$):
`realPowerSemimetric 2` violates the triangle inequality at $(0, 1, 2)$, satisfies all hypotheses
of `moran_hutchinson_formula`, and yields $0 < \mathcal{H}^{1/2}_d(K) < \infty$,
$\dim_{\mathrm{H}, d}(K) = \underline{\dim}_{\mathrm{M}, d}(K) =
\overline{\dim}_{\mathrm{M}, d}(K) = 1/2$, and $\dim_{\mathrm{H}}^{\mathrm{Euc}}(K) = 1$. -/
theorem realTwoMapIFS_nonmetric_witness :
    ¬ (∀ x y z : ℝ,
      realPowerSemimetric 2 x z ≤
        realPowerSemimetric 2 x y + realPowerSemimetric 2 y z) ∧
    IsStronglyRegularSemimetric (realPowerSemimetric 2) ∧
    IsNormalSemimetric (realPowerSemimetric 2) ∧
    IsSemimetricDoubling (realPowerSemimetric 2) ∧
    OpenSetCondition (realPowerSemimetric 2) (realTwoMapIFS 2 (1 / 4) (1 / 4)) ∧
    IsContractingSimilitudeSystem (realPowerSemimetric 2)
      (realTwoMapIFS 2 (1 / 4) (1 / 4)) ![1 / 4, 1 / 4] ∧
    (1 / 4 : ℝ) ^ (1 / 2 : ℝ) + (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 ∧
    ∃ K : @NonemptyCompacts ℝ (semimetricTopology (realPowerSemimetric 2)),
      (K : Set ℝ) = ⋃ j : Fin 2, realTwoMapIFS 2 (1 / 4) (1 / 4) j '' (K : Set ℝ) ∧
      0 < semimetricHausdorffMeasure (realPowerSemimetric 2) (1 / 2) (K : Set ℝ) ∧
      semimetricHausdorffMeasure (realPowerSemimetric 2) (1 / 2) (K : Set ℝ) < ⊤ ∧
      semimetricHausdorffDim (realPowerSemimetric 2) (K : Set ℝ) = ENNReal.ofReal (1 / 2) ∧
      semimetricLowerMinkowskiDim (realPowerSemimetric 2) (K : Set ℝ) = ((1 / 2 : ℝ) : EReal) ∧
      semimetricUpperMinkowskiDim (realPowerSemimetric 2) (K : Set ℝ) = ((1 / 2 : ℝ) : EReal) ∧
      dimH (K : Set ℝ) = 1 := by
  have hnot_tri :
      ¬ (∀ x y z : ℝ,
        realPowerSemimetric 2 x z ≤ realPowerSemimetric 2 x y + realPowerSemimetric 2 y z) := by
    intro htri
    have h012 := htri 0 1 2
    simp only [realPowerSemimetric_apply] at h012
    norm_num at h012
  have hrpow : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    have heq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [heq]
    simpa using rpow_inv_nat_of_pow (a := (1 / 2 : ℝ)) (by norm_num) (n := 2) (by decide)
  have hsum : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) + (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [hrpow]; norm_num
  have hosc := realTwoMapIFS_openSetCondition (β := 2) (r₁ := 1 / 4) (r₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsum.le
  have hsim := realTwoMapIFS_isContractingSimilitudeSystem (β := 2) (r₁ := 1 / 4) (r₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨K, hK, _⟩, _, hmoran⟩ := realTwoMapIFS_moran_hutchinson (β := 2) (r₁ := 1 / 4)
    (r₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsum.le
  obtain ⟨hpos, hfin, hdimH, hlow, hup, heuc⟩ := hmoran hK (by norm_num) hsum
  have heuc_one : dimH (K : Set ℝ) = 1 := by
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using heuc
  exact ⟨hnot_tri, isStronglyRegularSemimetric_realPowerSemimetric (by norm_num),
    isNormalSemimetric_realPowerSemimetric (by norm_num),
    isSemimetricDoubling_realPowerSemimetric (by norm_num),
    hosc, hsim, hsum, ⟨K, hK, hpos, hfin, hdimH, hlow, hup, heuc_one⟩⟩

private lemma disjoint_planarFourMapRect_witness :
    Pairwise (fun i j : Fin 4 ↦
      Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) i)
        (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) j)) := by
  have hpow2 : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 := by
    have heq : (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
    rw [heq]
    simpa using rpow_inv_nat_of_pow (a := (1 / 8 : ℝ)) (by norm_num) (n := 2) (by decide)
  have hpow3 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 / 4 := by
    have heq : (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ 3 := by norm_num
    rw [heq]
    simpa using rpow_inv_nat_of_pow (a := (1 / 4 : ℝ)) (by norm_num) (n := 3) (by decide)
  have h01 : Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 0)
      (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 1) := by
    rw [planarFourMapRect_zero, planarFourMapRect_one, hpow2, hpow3]
    refine Set.disjoint_left.mpr fun p hp0 hp1 ↦ ?_
    linarith [hp0.2.2, hp1.2.1]
  have h02 : Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 0)
      (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 2) := by
    rw [planarFourMapRect_zero, planarFourMapRect_two, hpow2, hpow3]
    refine Set.disjoint_left.mpr fun p hp0 hp2 ↦ ?_
    linarith [hp0.1.2, hp2.1.1]
  have h03 : Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 0)
      (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 3) := by
    rw [planarFourMapRect_zero, planarFourMapRect_three, hpow2, hpow3]
    refine Set.disjoint_left.mpr fun p hp0 hp3 ↦ ?_
    linarith [hp0.1.2, hp3.1.1]
  have h12 : Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 1)
      (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 2) := by
    rw [planarFourMapRect_one, planarFourMapRect_two, hpow2, hpow3]
    refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    linarith [hp1.1.2, hp2.1.1]
  have h13 : Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 1)
      (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 3) := by
    rw [planarFourMapRect_one, planarFourMapRect_three, hpow2, hpow3]
    refine Set.disjoint_left.mpr fun p hp1 hp3 ↦ ?_
    linarith [hp1.1.2, hp3.1.1]
  have h23 : Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 2)
      (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) 3) := by
    rw [planarFourMapRect_two, planarFourMapRect_three, hpow2, hpow3]
    refine Set.disjoint_left.mpr fun p hp2 hp3 ↦ ?_
    linarith [hp2.2.2, hp3.2.1]
  intro i j hij
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩ <;> rcases j with ⟨_ | _ | _ | _ | m, hm⟩
  all_goals first
    | exact absurd rfl hij
    | omega
    | exact h01
    | exact h01.symm
    | exact h02
    | exact h02.symm
    | exact h03
    | exact h03.symm
    | exact h12
    | exact h12.symm
    | exact h13
    | exact h13.symm
    | exact h23
    | exact h23.symm

/-- Concrete non-metric planar anisotropic witness ($\beta_1 = 2$, $\beta_2 = 3$, $r_j = 1/64$,
$\alpha = 1/3$): `planarAnisotropicSemimetric 2 3` violates the metric triangle inequality, the
four corner rectangles are pairwise disjoint, $\sum_{j=0}^3 r_j^{1/3} = 1$, all hypotheses of
`moran_hutchinson_formula` hold, and the attractor $K$ satisfies
$0 < \mathcal{H}^{1/3}_d(K) < \infty$ and
$\dim_{\mathrm{H}, d}(K) = \underline{\dim}_{\mathrm{M}, d}(K) =
\overline{\dim}_{\mathrm{M}, d}(K) = 1/3$. -/
theorem planarFourMapIFS_nonmetric_witness :
    ¬ (∀ p q u : ℝ × ℝ,
      planarAnisotropicSemimetric 2 3 p u ≤
        planarAnisotropicSemimetric 2 3 p q + planarAnisotropicSemimetric 2 3 q u) ∧
    Pairwise (fun i j : Fin 4 ↦
      Disjoint (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) i)
        (planarFourMapRect 2 3 (fun _ ↦ 1 / 64) j)) ∧
    ∑ _j : Fin 4, (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 ∧
    IsStronglyRegularSemimetric (planarAnisotropicSemimetric 2 3) ∧
    IsNormalSemimetric (planarAnisotropicSemimetric 2 3) ∧
    IsSemimetricDoubling (planarAnisotropicSemimetric 2 3) ∧
    OpenSetCondition (planarAnisotropicSemimetric 2 3) (planarFourMapIFS 2 3 (fun _ ↦ 1 / 64)) ∧
    IsContractingSimilitudeSystem (planarAnisotropicSemimetric 2 3)
      (planarFourMapIFS 2 3 (fun _ ↦ 1 / 64)) (fun _ ↦ 1 / 64) ∧
    ∃ K : @NonemptyCompacts (ℝ × ℝ) (semimetricTopology (planarAnisotropicSemimetric 2 3)),
      (K : Set (ℝ × ℝ)) =
        ⋃ j : Fin 4, planarFourMapIFS 2 3 (fun _ ↦ 1 / 64) j '' (K : Set (ℝ × ℝ)) ∧
      0 < semimetricHausdorffMeasure (planarAnisotropicSemimetric 2 3) (1 / 3) (K : Set (ℝ × ℝ)) ∧
      semimetricHausdorffMeasure (planarAnisotropicSemimetric 2 3) (1 / 3) (K : Set (ℝ × ℝ)) < ⊤ ∧
      semimetricHausdorffDim (planarAnisotropicSemimetric 2 3) (K : Set (ℝ × ℝ)) =
        ENNReal.ofReal (1 / 3) ∧
      semimetricLowerMinkowskiDim (planarAnisotropicSemimetric 2 3) (K : Set (ℝ × ℝ)) =
        ((1 / 3 : ℝ) : EReal) ∧
      semimetricUpperMinkowskiDim (planarAnisotropicSemimetric 2 3) (K : Set (ℝ × ℝ)) =
        ((1 / 3 : ℝ) : EReal) := by
  have hnot_tri :
      ¬ (∀ p q u : ℝ × ℝ,
        planarAnisotropicSemimetric 2 3 p u ≤
          planarAnisotropicSemimetric 2 3 p q + planarAnisotropicSemimetric 2 3 q u) := by
    intro htri
    have h012 := htri (0, 0) (1, 0) (2, 0)
    simp only [planarAnisotropicSemimetric_apply] at h012
    norm_num at h012
  have hpow3 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 / 4 := by
    have heq : (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ 3 := by norm_num
    rw [heq]
    simpa using rpow_inv_nat_of_pow (a := (1 / 4 : ℝ)) (by norm_num) (n := 3) (by decide)
  have hsum : ∑ _j : Fin 4, (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hpow3]
    norm_num
  have hdisj := disjoint_planarFourMapRect_witness
  have hosc := planarFourMapIFS_openSetCondition (β₁ := 2) (β₂ := 3) (r := fun _ ↦ 1 / 64)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hdisj
  have hsim := planarFourMapIFS_isContractingSimilitudeSystem (β₁ := 2) (β₂ := 3)
    (r := fun _ ↦ 1 / 64) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  obtain ⟨⟨K, hK, _⟩, _, hmoran⟩ := planarFourMapIFS_moran_hutchinson (β₁ := 2) (β₂ := 3)
    (r := fun _ ↦ 1 / 64) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) hdisj
  obtain ⟨hpos, hfin, hdimH, hlow, hup⟩ := hmoran hK (by norm_num) hsum
  exact ⟨hnot_tri, hdisj, hsum,
    isStronglyRegularSemimetric_planarAnisotropicSemimetric (by norm_num) (by norm_num),
    isNormalSemimetric_planarAnisotropicSemimetric (by norm_num) (by norm_num),
    isSemimetricDoubling_planarAnisotropicSemimetric (by norm_num) (by norm_num),
    hosc, hsim, ⟨K, hK, hpos, hfin, hdimH, hlow, hup⟩⟩

end NonMetricWitnesses

end Papers.arxiv_2608_16817
