module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Nguyen Hong Phuc, "An
   Epidemic Threshold Set for Networks", arXiv:2607.14048 (v1),
   https://arxiv.org/abs/2607.14048v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14048.SISModel

/-!
# Global Epidemic Threshold, Extinction, and Persistence

This module formalizes Section 2.2 of Hoang Phi Dung
and Nguyen Hong Phuc, *An Epidemic Threshold Set for Networks* (`arXiv:2607.14048v1`),
building on `Papers.arxiv_2607_14048.SISModel`:

1. **Positivity and spectral bounds for `τ = 1 / λ₁(A)`**: nonnegativity, `1 ≤ λ₁(A)` on graphs
   with at least one edge or connected graphs with `|V| ≥ 2`, and `0 < τ ≤ 1`.
2. **Sub-threshold exponential extinction (`\label{eigen}`, Appendix A of Chakrabarti et al.)**:
   pointwise upper bound `sisStep G β δ p ≤ sisLinearMatrix G β δ *ᵥ p`, `DiesOutExponentially`,
   and `p(t) → 0` when `β / δ < τ`.
3. **Super-threshold persistence and Definition 1 verification**:
   Perron–Frobenius + Bonferroni lower-barrier subsolution `u₀ ≤ sisStep G β δ u₀`,
   `PersistsOverTime` when `β / δ > τ`, and `IsEpidemicThreshold G (globalEpidemicThreshold G)`
   under the standing assumptions `G.Connected` and `[Nontrivial V]`.

## Main declarations

- `globalEpidemicThreshold_nonneg`, `one_le_adjSpectralRadius_of_adj`,
  `Connected.one_le_adjSpectralRadius`, `Connected.globalEpidemicThreshold_pos`,
  `Connected.globalEpidemicThreshold_le_one`, `sisStep_le_sisLinearMatrix_mulVec`,
  `Connected.diesOutExponentially_of_lt_globalEpidemicThreshold`,
  `Connected.tendsto_sisTrajectory_zero_of_lt_globalEpidemicThreshold`,
  `Connected.exists_pos_subsolution_sisStep`,
  `Connected.persistsOverTime_of_gt_globalEpidemicThreshold`,
  `Connected.isEpidemicThreshold_globalEpidemicThreshold`.

## Source correspondence

Corresponds to `Dung-Phuc-Eidt2026.tex` Section 2.2 (lines 252–269):
- `\label{threshold}` (Definition 1, lines 254–260):
  `Connected.isEpidemicThreshold_globalEpidemicThreshold`.
- `\label{eigen}` (Definition 2 & Appendix A decay, lines 265–269):
  `Connected.globalEpidemicThreshold_pos`,
  `Connected.diesOutExponentially_of_lt_globalEpidemicThreshold`,
  `Connected.tendsto_sisTrajectory_zero_of_lt_globalEpidemicThreshold`,
  `Connected.persistsOverTime_of_gt_globalEpidemicThreshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14048

open SimpleGraph Matrix Filter
open scoped Matrix

section GlobalThreshold

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma adjMatrix_nonneg_entry (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]
  split_ifs <;> norm_num

/-- Nonnegativity of `globalEpidemicThreshold`. -/
theorem globalEpidemicThreshold_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ globalEpidemicThreshold G := by
  rw [globalEpidemicThreshold_def]
  exact inv_nonneg.mpr G.adjSpectralRadius_nonneg

/-- Any finite simple graph containing at least one edge `G.Adj u v` has strictly positive
adjacency spectral radius `1 ≤ G.adjSpectralRadius`. -/
theorem one_le_adjSpectralRadius_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    1 ≤ G.adjSpectralRadius := by
  classical
  let c : V → ℝ := fun w ↦ if w = u ∨ w = v then 1 else 0
  have hne : u ≠ v := G.ne_of_adj huv
  have hc_ne : c ≠ 0 := by
    intro h0
    have := congrFun h0 u
    simp [c] at this
  have hcc : c ⬝ᵥ c = 2 := by
    simp only [dotProduct, c]
    have hsum :
        (∑ w : V, (if w = u ∨ w = v then (1 : ℝ) else 0) *
          (if w = u ∨ w = v then 1 else 0)) =
        ∑ w ∈ ({u, v} : Finset V), (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp [hw]
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1, hw.2]
    rw [hsum, Finset.sum_const, Finset.card_pair hne]
    norm_num
  have hcAc : 2 ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, c]
    have hnonneg : ∀ w ∈ (Finset.univ : Finset V), w ∉ ({u, v} : Finset V) →
        0 ≤ (if w = u ∨ w = v then (1 : ℝ) else 0) *
          ∑ z : V, G.adjMatrix ℝ w z * (if z = u ∨ z = v then 1 else 0) := by
      intro w _ _
      refine mul_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun z _ ↦ ?_)
      exact mul_nonneg (adjMatrix_nonneg_entry G w z) (by split_ifs <;> norm_num)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({u, v} : Finset V)) hnonneg
    rw [Finset.sum_pair hne] at hsub
    have hu_term :
        1 ≤ ∑ z : V, G.adjMatrix ℝ u z * (if z = u ∨ z = v then 1 else 0) := by
      have hsingle := Finset.single_le_sum (f := fun z : V ↦
          G.adjMatrix ℝ u z * (if z = u ∨ z = v then 1 else 0))
        (fun z _ ↦ mul_nonneg (adjMatrix_nonneg_entry G u z) (by split_ifs <;> norm_num))
        (Finset.mem_univ v)
      simpa [adjMatrix_apply, huv] using hsingle
    have hv_term :
        1 ≤ ∑ z : V, G.adjMatrix ℝ v z * (if z = u ∨ z = v then 1 else 0) := by
      have hsingle := Finset.single_le_sum (f := fun z : V ↦
          G.adjMatrix ℝ v z * (if z = u ∨ z = v then 1 else 0))
        (fun z _ ↦ mul_nonneg (adjMatrix_nonneg_entry G v z) (by split_ifs <;> norm_num))
        (Finset.mem_univ u)
      simpa [adjMatrix_apply, huv.symm] using hsingle
    simp only [true_or, or_true, ↓reduceIte, one_mul] at hsub
    linarith
  exact G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne (r := 1) (by linarith)

/-- Any connected finite simple graph on a nontrivial vertex type (`|V| ≥ 2`) has
`1 ≤ G.adjSpectralRadius`. -/
theorem Connected.one_le_adjSpectralRadius [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    1 ≤ G.adjSpectralRadius := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hG u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ huz _ => exact one_le_adjSpectralRadius_of_adj G huz

/-- Any connected finite simple graph on a nontrivial vertex type has strictly positive
global epidemic threshold `0 < globalEpidemicThreshold G`. -/
theorem Connected.globalEpidemicThreshold_pos [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    0 < globalEpidemicThreshold G := by
  rw [globalEpidemicThreshold_def]
  exact inv_pos.mpr (zero_lt_one.trans_le (Connected.one_le_adjSpectralRadius hG))

/-- Any connected finite simple graph on a nontrivial vertex type satisfies
`globalEpidemicThreshold G ≤ 1`. -/
theorem Connected.globalEpidemicThreshold_le_one [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    globalEpidemicThreshold G ≤ 1 := by
  rw [globalEpidemicThreshold_def]
  exact inv_le_one_of_one_le₀ (Connected.one_le_adjSpectralRadius hG)

/-- Pointwise linear upper bound `sisStep G β δ p i ≤ (sisLinearMatrix G β δ *ᵥ p) i` on the
probability cube `[0, 1]^V` when `β, δ ∈ [0, 1]`. -/
theorem sisStep_le_sisLinearMatrix_mulVec [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {p : V → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : V) :
    sisStep G β δ p i ≤ (sisLinearMatrix G β δ *ᵥ p) i := by
  rw [sisStep_def, sisLinearMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hpi := hp i
  have hcoeff₀ : 0 ≤ (1 - p i) + δ * p i := by
    have : 0 ≤ δ * p i := mul_nonneg hδ₀ hpi.1
    linarith [hpi.2]
  have hcoeff₁ : (1 - p i) + δ * p i ≤ 1 := by nlinarith [hpi.1, hδ₁]
  have hzeta₁ := uninfectedAdjMatrixProb_le_one G hβ₀ hβ₁ hp i
  have hlin := one_sub_uninfectedAdjMatrixProb_le_mulVec G hβ₀ hβ₁ hp i
  have hstep : 1 - ((1 - p i) + δ * p i) * uninfectedAdjMatrixProb G β p i ≤
      (1 - δ) * p i + (1 - uninfectedAdjMatrixProb G β p i) := by nlinarith
  linarith

/-- Sub-threshold exponential extinction: on any connected finite simple graph on a nontrivial
vertex type, whenever `β / δ < 1 / λ₁(A)` with `0 ≤ β ≤ 1` and `0 < δ ≤ 1`, the discrete-time
SIS epidemic dies out exponentially for every initial state in `[0, 1]^V`. -/
theorem Connected.diesOutExponentially_of_lt_globalEpidemicThreshold [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G) :
    DiesOutExponentially G β δ := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  set ρ : ℝ := G.adjSpectralRadius
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le (Connected.one_le_adjSpectralRadius hG)
  have hβρ_lt_δ : β * ρ < δ := by
    rw [effectiveSpreadingRate_def, globalEpidemicThreshold_def, div_lt_iff₀ hδ₀] at hlt
    have h1 : β * ρ < ρ⁻¹ * δ * ρ := mul_lt_mul_of_pos_right hlt hρ_pos
    have h2 : ρ⁻¹ * δ * ρ = δ := by
      rw [mul_comm ρ⁻¹ δ, mul_assoc, inv_mul_cancel₀ hρ_pos.ne', mul_one]
    linarith
  set r : ℝ := (1 - δ) + β * ρ
  have hr₀ : 0 ≤ r := add_nonneg (sub_nonneg.mpr hδ₁) (mul_nonneg hβ₀ hρ_pos.le)
  have hr₁ : r < 1 := by linarith
  set vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  set vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hv_pos i
  have hvmax_pos : 0 < vmax := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact (hv_pos i₀).trans_le (Finset.le_sup' v (Finset.mem_univ i₀))
  rw [diesOutExponentially_iff]
  refine ⟨vmax / vmin, div_pos hvmax_pos hvmin_pos, r, ⟨hr₀, hr₁⟩, fun p₀ hp₀ t i ↦ ?_⟩
  have hbound : ∀ k j, sisTrajectory G β δ p₀ k j ≤ (vmin⁻¹ * r ^ k) * v j := by
    intro k
    induction k with
    | zero =>
      intro j
      rw [sisTrajectory_zero, pow_zero, mul_one]
      have hvmin_le : vmin ≤ v j := Finset.inf'_le v (Finset.mem_univ j)
      calc
        p₀ j ≤ 1 := (hp₀ j).2
        _ = vmin⁻¹ * vmin := (inv_mul_cancel₀ hvmin_pos.ne').symm
        _ ≤ vmin⁻¹ * v j := mul_le_mul_of_nonneg_left hvmin_le (inv_nonneg.mpr hvmin_pos.le)
    | succ k ih =>
      intro j
      rw [sisTrajectory_succ]
      have hp_mem := sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀.le hδ₁ hp₀ k
      have hstep := sisStep_le_sisLinearMatrix_mulVec G hβ₀ hβ₁ hδ₀.le hδ₁ hp_mem j
      rw [sisLinearMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at hstep
      have hAv : (G.adjMatrix ℝ *ᵥ v) j = ρ * v j := by
        simpa [ρ] using congrFun heig j
      have hmul_le : (G.adjMatrix ℝ *ᵥ sisTrajectory G β δ p₀ k) j ≤
          (vmin⁻¹ * r ^ k) * (G.adjMatrix ℝ *ᵥ v) j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hAnn := adjMatrix_nonneg_entry G j l
        have hl := ih l
        nlinarith
      have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
      calc
        sisStep G β δ (sisTrajectory G β δ p₀ k) j
            ≤ (1 - δ) * sisTrajectory G β δ p₀ k j +
                β * (G.adjMatrix ℝ *ᵥ sisTrajectory G β δ p₀ k) j := hstep
        _ ≤ (1 - δ) * ((vmin⁻¹ * r ^ k) * v j) +
              β * ((vmin⁻¹ * r ^ k) * (ρ * v j)) := by
            rw [hAv] at hmul_le
            nlinarith [ih j]
        _ = (vmin⁻¹ * r ^ (k + 1)) * v j := by
            simp only [r, pow_succ]
            ring
  have hv_le : v i ≤ vmax := Finset.le_sup' v (Finset.mem_univ i)
  have hcoeff_nonneg : 0 ≤ vmin⁻¹ * r ^ t :=
    mul_nonneg (inv_nonneg.mpr hvmin_pos.le) (pow_nonneg hr₀ t)
  calc
    sisTrajectory G β δ p₀ t i ≤ (vmin⁻¹ * r ^ t) * v i := hbound t i
    _ ≤ (vmin⁻¹ * r ^ t) * vmax := mul_le_mul_of_nonneg_left hv_le hcoeff_nonneg
    _ = vmax / vmin * r ^ t := by ring

/-- Asymptotic convergence to the disease-free equilibrium `0` (`p_i(t) → 0` for all `i ∈ V`
as `t → ∞`) whenever `β / δ < 1 / λ₁(A)` with `0 ≤ β ≤ 1` and `0 < δ ≤ 1`. -/
theorem Connected.tendsto_sisTrajectory_zero_of_lt_globalEpidemicThreshold [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlt : effectiveSpreadingRate β δ < globalEpidemicThreshold G)
    {p₀ : V → ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Icc 0 1) :
    Tendsto (fun t ↦ sisTrajectory G β δ p₀ t) atTop (nhds 0) := by
  obtain ⟨C, _, r, ⟨hr₀, hr₁⟩, hdecay⟩ :=
    (diesOutExponentially_iff G β δ).mp
      (Connected.diesOutExponentially_of_lt_globalEpidemicThreshold hG hβ₀ hβ₁ hδ₀ hδ₁ hlt)
  rw [tendsto_pi_nhds]
  intro i
  have hgeom : Tendsto (fun t : ℕ ↦ C * r ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
    (fun t ↦ (sisTrajectory_mem_Icc G hβ₀ hβ₁ hδ₀.le hδ₁ hp₀ t i).1)
    (fun t ↦ hdecay p₀ hp₀ t i)

/-- Super-threshold Perron–Frobenius subsolution: on any connected graph with `|V| ≥ 2`, when
`β / δ > 1 / λ₁(A)` there exists `u₀ ∈ (0, 1]^V` satisfying `u₀ ≤ sisStep G β δ u₀`. -/
theorem Connected.exists_pos_subsolution_sisStep [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ) :
    ∃ u₀ : V → ℝ, (∀ i, u₀ i ∈ Set.Ioc 0 1) ∧ (∀ i, u₀ i ≤ sisStep G β δ u₀ i) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  set ρ : ℝ := G.adjSpectralRadius
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le (Connected.one_le_adjSpectralRadius hG)
  have hδ_lt_βρ : δ < β * ρ := by
    rw [globalEpidemicThreshold_def, effectiveSpreadingRate_def, lt_div_iff₀ hδ₀] at hgt
    have h1 : ρ⁻¹ * δ * ρ < β * ρ := mul_lt_mul_of_pos_right hgt hρ_pos
    have h2 : ρ⁻¹ * δ * ρ = δ := by
      rw [mul_comm ρ⁻¹ δ, mul_assoc, inv_mul_cancel₀ hρ_pos.ne', mul_one]
    linarith
  set vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hvmax_pos : 0 < vmax := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact (hv_pos i₀).trans_le (Finset.le_sup' v (Finset.mem_univ i₀))
  set C : ℝ := (1 - δ) * (β * ρ) + (β * ρ) ^ 2
  have hC₀ : 0 ≤ C :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁) (mul_nonneg hβ₀ hρ_pos.le)) (sq_nonneg _)
  set ε : ℝ := min (vmax⁻¹) ((β * ρ - δ) / (vmax * (C + 1)))
  have hε_pos : 0 < ε := lt_min (inv_pos.mpr hvmax_pos)
    (div_pos (sub_pos.mpr hδ_lt_βρ) (mul_pos hvmax_pos (by linarith)))
  have hε_vmax : ε * vmax ≤ 1 := by
    calc
      ε * vmax ≤ vmax⁻¹ * vmax := mul_le_mul_of_nonneg_right (min_le_left _ _) hvmax_pos.le
      _ = 1 := inv_mul_cancel₀ hvmax_pos.ne'
  have hε_quad : ε * vmax * C ≤ β * ρ - δ := by
    have hle1 : ε ≤ (β * ρ - δ) / (vmax * (C + 1)) := min_le_right _ _
    have hpos1 : 0 < vmax * (C + 1) := mul_pos hvmax_pos (by linarith)
    have hle2 : ε * (vmax * (C + 1)) ≤ β * ρ - δ := (le_div_iff₀ hpos1).mp hle1
    have hle3 : ε * vmax * C ≤ ε * (vmax * (C + 1)) := by
      have : 0 ≤ ε * vmax := mul_nonneg hε_pos.le hvmax_pos.le
      nlinarith
    exact hle3.trans hle2
  let u₀ : V → ℝ := ε • v
  have hu₀_Ioc : ∀ i, u₀ i ∈ Set.Ioc 0 1 := by
    intro i
    have hv_le : v i ≤ vmax := Finset.le_sup' v (Finset.mem_univ i)
    refine ⟨mul_pos hε_pos (hv_pos i), ?_⟩
    calc
      u₀ i = ε * v i := rfl
      _ ≤ ε * vmax := mul_le_mul_of_nonneg_left hv_le hε_pos.le
      _ ≤ 1 := hε_vmax
  refine ⟨u₀, hu₀_Ioc, fun i ↦ ?_⟩
  have hu₀_Icc : ∀ j, u₀ j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hu₀_Ioc j).1.le, (hu₀_Ioc j).2⟩
  have hbonf := uninfectedAdjMatrixProb_le_bonferroni G hβ₀ hβ₁ hu₀_Icc i
  have hAu₀ : (G.adjMatrix ℝ *ᵥ u₀) i = ρ * u₀ i := by
    have hAv : (G.adjMatrix ℝ *ᵥ v) i = ρ * v i := by simpa [ρ] using congrFun heig i
    change (G.adjMatrix ℝ *ᵥ (ε • v)) i = ρ * (ε * v i)
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hAv]
    ring
  rw [hAu₀] at hbonf
  have hcoeff₀ : 0 ≤ (1 - u₀ i) + δ * u₀ i := by
    have : 0 ≤ δ * u₀ i := mul_nonneg hδ₀.le (hu₀_Icc i).1
    linarith [(hu₀_Icc i).2]
  have hmul := mul_le_mul_of_nonneg_left hbonf hcoeff₀
  have hsq_nonneg : 0 ≤ (β * (ρ * u₀ i)) ^ 2 := sq_nonneg _
  have hu_le_evmax : u₀ i ≤ ε * vmax :=
    mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ i)) hε_pos.le
  have hC_bound : C * u₀ i ≤ β * ρ - δ :=
    (mul_le_mul_of_nonneg_left hu_le_evmax hC₀).trans (by linarith [hε_quad])
  have hquad_step :
      ((1 - u₀ i) + δ * u₀ i) * (1 - β * (ρ * u₀ i) + (β * (ρ * u₀ i)) ^ 2) ≤ 1 - u₀ i := by
    have hid :
        ((1 - u₀ i) + δ * u₀ i) * (1 - β * (ρ * u₀ i) + (β * (ρ * u₀ i)) ^ 2) =
          1 - u₀ i - ((β * ρ - δ) - C * u₀ i) * u₀ i -
            ((1 - δ) * u₀ i) * (β * (ρ * u₀ i)) ^ 2 := by
      simp only [C]
      ring
    have ht1 : 0 ≤ ((β * ρ - δ) - C * u₀ i) * u₀ i :=
      mul_nonneg (sub_nonneg.mpr hC_bound) (hu₀_Icc i).1
    have ht2 : 0 ≤ ((1 - δ) * u₀ i) * (β * (ρ * u₀ i)) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁) (hu₀_Icc i).1) hsq_nonneg
    linarith
  rw [sisStep_def]
  linarith [hmul.trans hquad_step]

/-- Super-threshold epidemic persistence: on any connected finite simple graph with `|V| ≥ 2`,
whenever `τ = 1 / λ₁(A) < β / δ` with `β ∈ [0, 1]` and `δ ∈ (0, 1]`, the discrete-time SIS
epidemic persists over time (`PersistsOverTime G β δ`). -/
theorem Connected.persistsOverTime_of_gt_globalEpidemicThreshold [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {β δ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgt : globalEpidemicThreshold G < effectiveSpreadingRate β δ) :
    PersistsOverTime G β δ := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u₀, hu₀_Ioc, hu₀_step⟩ :=
    Connected.exists_pos_subsolution_sisStep hG hβ₀ hβ₁ hδ₀ hδ₁ hgt
  have hu₀_Icc : ∀ j, u₀ j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hu₀_Ioc j).1.le, (hu₀_Ioc j).2⟩
  rw [persistsOverTime_iff]
  refine ⟨u₀, hu₀_Icc, fun hlim ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hlim_i : Tendsto (fun t ↦ sisTrajectory G β δ u₀ t i₀) atTop (nhds 0) :=
    (tendsto_pi_nhds.mp hlim) i₀
  have hmono := sisTrajectory_mono_of_le_step G hβ₀ hβ₁ hδ₀.le hδ₁ hu₀_Icc hu₀_step i₀
  have hge : ∀ t : ℕ, u₀ i₀ ≤ sisTrajectory G β δ u₀ t i₀ := fun t ↦ by
    have h0 := hmono (Nat.zero_le t)
    dsimp only at h0
    rwa [sisTrajectory_zero] at h0
  have hle0 : u₀ i₀ ≤ 0 := ge_of_tendsto hlim_i (Eventually.of_forall hge)
  linarith [(hu₀_Ioc i₀).1]

/-- On any connected finite simple graph on a nontrivial vertex type (`|V| ≥ 2`),
`τ = 1 / λ₁(A)` satisfies the epidemic threshold property
`IsEpidemicThreshold G (globalEpidemicThreshold G)`. -/
theorem Connected.isEpidemicThreshold_globalEpidemicThreshold [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    IsEpidemicThreshold G (globalEpidemicThreshold G) := by
  rw [isEpidemicThreshold_iff]
  refine ⟨Connected.globalEpidemicThreshold_pos hG, ?_, ?_⟩
  · intro β δ hβ₀ hβ₁ hδ₀ hδ₁ hlt
    exact Connected.diesOutExponentially_of_lt_globalEpidemicThreshold hG hβ₀ hβ₁ hδ₀ hδ₁ hlt
  · intro β δ hβ₀ hβ₁ hδ₀ hδ₁ hgt
    exact Connected.persistsOverTime_of_gt_globalEpidemicThreshold hG hβ₀ hβ₁ hδ₀ hδ₁ hgt

end GlobalThreshold

end Papers.arxiv_2607_14048
