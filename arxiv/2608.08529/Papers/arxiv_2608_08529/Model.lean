module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2608_08529.ChernoffAndConnectivity
public import Papers.arxiv_2608_08529.GraphTree
public import Papers.arxiv_2608_08529.Quantile

/-!
# Bernoulli Random Geometric Graphs, Grid Tiling, and Connectivity Events

This module formalizes the planar domain `[0, 1]²`, bounded-density vertex laws, snake-ordered
sub-square tilings, and the canonical product probability space for Bernoulli Random Geometric
Graphs (BRGGs) with independent edge weights in Ghurumuruhan Ganesan, *Maximum Spanning Trees of
Random Geometric Graphs With Independent Edge Weights* (`arXiv:2608.08529v1`):

* **Planar geometry (`Point2`, `unitSquare`, `HasBoundedSquareDensity`)**: area bounds
  `r² / 2 ≤ volume.real (Metric.ball x r ∩ unitSquare) ≤ 4 * r²` and density-integrated ball
  probability bounds `ε₁ * r² / 2 ≤ μX.real (Metric.ball x r) ≤ 4 * ε₂ * r²`.
* **Snake grid tiling (`gridSideCount`, `cellSquare`, `cellOf`)**: partitions `[0, 1]²` into
  `N = k²` measurable sub-squares of side `1 / k ∈ (r / 5, r / 4]` ordered so consecutive cells
  share an edge, ensuring intra-cell and adjacent-cell Euclidean distances are strictly `< r`.
* **Canonical BRGG product model (`BRGGSample`, `brggMeasure`, `brggGraph`, `maxTreeWeight`)**:
  independent vertex locations `X : Fin n → Point2`, Bernoulli edge states `Z : EdgeIdx n → Bool`,
  and positive edge weights `W : EdgeIdx n → ℝ`, with `maxTreeWeight` representing `τ_n`.

## Main declarations

* `Papers.arxiv_2608_08529.Point2`, `Papers.arxiv_2608_08529.unitSquare`,
  `Papers.arxiv_2608_08529.volumeReal_ball_inter_unitSquare_bounds`,
  `Papers.arxiv_2608_08529.HasBoundedSquareDensity`.
* `Papers.arxiv_2608_08529.gridSideCount`, `Papers.arxiv_2608_08529.cellSquare`,
  `Papers.arxiv_2608_08529.cellOf`, `Papers.arxiv_2608_08529.dist_lt_of_mem_cellSquare`,
  `Papers.arxiv_2608_08529.dist_lt_of_mem_adj_cellSquare`.
* `Papers.arxiv_2608_08529.EdgeIdx`, `Papers.arxiv_2608_08529.bernoulliBoolMeasure`,
  `Papers.arxiv_2608_08529.BRGGSample`, `Papers.arxiv_2608_08529.brggMeasure`,
  `Papers.arxiv_2608_08529.brggGraph`, `Papers.arxiv_2608_08529.edgeWeight`,
  `Papers.arxiv_2608_08529.maxTreeWeight`, `Papers.arxiv_2608_08529.vertexDeletedGraph`,
  `Papers.arxiv_2608_08529.cellSubgraph`.

## Source correspondence

* Section 2 (`\label{sec_mst_max}`, eqs. `\eqref{x_dist}`–`\eqref{f_eq}`):
  `HasBoundedSquareDensity`, `brggGraph`, `edgeWeight`, `maxTreeWeight`.
* Section 2 proof of Theorem 1(a) (Figure 1 `\label{fig_squares}`):
  `gridSideCount`, `cellSquare`, `cellOf`, `dist_lt_of_mem_cellSquare`,
  `dist_lt_of_mem_adj_cellSquare`.
* Section 2 proof of Theorem 1(b):
  `volumeReal_ball_inter_unitSquare_bounds`, `HasBoundedSquareDensity.measureReal_ball_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Planar Domain `[0, 1]²` and Bounded-Density Vertex Laws -/

section PlanarGeometry

/-- The ambient Euclidean plane `ℝ²`. -/
abbrev Point2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit square `S = [0, 1]²` in `ℝ²`. -/
def unitSquare : Set Point2 :=
  {x : Point2 | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Unfolding lemma for `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {x : Point2 | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare (x : Point2) :
    x ∈ unitSquare ↔ x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

private lemma measurable_coord (i : Fin 2) : Measurable fun x : Point2 ↦ x.ofLp i :=
  (PiLp.continuous_apply 2 _ i).measurable

/-- `unitSquare` is a closed, hence Borel measurable, subset of `Point2`. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  (measurable_coord 0 measurableSet_Icc).inter (measurable_coord 1 measurableSet_Icc)

private lemma volume_box_pi {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume {x : Point2 | ∀ i, x.ofLp i ∈ Set.Ioo (a i) (b i)} =
      ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : e ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) =
      {x : Point2 | ∀ i, x.ofLp i ∈ Set.Ioo (a i) (b i)} := by
    ext x
    simp [e]
  rw [← hpre,
    mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo, Fin.prod_univ_two, ENNReal.ofReal_mul (sub_nonneg.mpr (hab 0))]

private lemma volume_icc_box_pi {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume {x : Point2 | ∀ i, x.ofLp i ∈ Set.Icc (a i) (b i)} =
      ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : e ⁻¹' (Set.Icc a b) = {x : Point2 | ∀ i, x.ofLp i ∈ Set.Icc (a i) (b i)} := by
    ext x
    simp only [e, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two]
    change (a 0 ≤ x.ofLp 0 ∧ a 1 ≤ x.ofLp 1) ∧ x.ofLp 0 ≤ b 0 ∧ x.ofLp 1 ≤ b 1 ↔
      (a 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ b 0) ∧ a 1 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ b 1
    tauto
  rw [← hpre, mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi,
    Fin.prod_univ_two, ENNReal.ofReal_mul (sub_nonneg.mpr (hab 0))]

/-- The Lebesgue area of `unitSquare` is `1`. -/
theorem volume_unitSquare : volume unitSquare = 1 := by
  have heq : unitSquare = {x : Point2 | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp [unitSquare, Fin.forall_fin_two]
  rw [heq, volume_icc_box_pi (fun _ ↦ zero_le_one)]
  norm_num

/-- For every `x ∈ [0, 1]²` and `0 < r < 1`, the area of `Metric.ball x r ∩ [0, 1]²` lies in
`[r² / 2, 4 * r²]`. -/
theorem volumeReal_ball_inter_unitSquare_bounds {x : Point2} (hx : x ∈ unitSquare)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ 2 / 2 ≤ volume.real (Metric.ball x r ∩ unitSquare) ∧
      volume.real (Metric.ball x r ∩ unitSquare) ≤ 4 * r ^ 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  let s : ℝ := r / Real.sqrt 2
  have hs_pos : 0 < s := div_pos hr0 hs2
  have hs_lt : s < r := div_lt_self hr0 hs2_gt1
  have hs_lt1 : s < 1 := hs_lt.trans hr1
  let a : Fin 2 → ℝ := fun i ↦
    if x.ofLp i ≤ s / 2 then 0
    else if 1 - s / 2 ≤ x.ofLp i then 1 - s
    else x.ofLp i - s / 2
  let b : Fin 2 → ℝ := fun i ↦ a i + s
  have hba : ∀ i, b i - a i = s := fun i ↦ by dsimp [b]; ring
  have hab : ∀ i, a i ≤ b i := fun i ↦ by linarith [hba i]
  let B_in : Set Point2 := {y : Point2 | ∀ i, y.ofLp i ∈ Set.Ioo (a i) (b i)}
  have hBin_sub : B_in ⊆ Metric.ball x r ∩ unitSquare := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have hcoord : ∀ i : Fin 2, dist (y.ofLp i) (x.ofLp i) ^ 2 < r ^ 2 / 2 := by
        intro i
        have hxi0 : 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := by
          fin_cases i
          · exact hx.1
          · exact hx.2
        have hyi := hy i
        dsimp [a, b] at hyi
        have habs : |y.ofLp i - x.ofLp i| < s := by
          split_ifs at hyi with h1 h2
          · rw [abs_lt]; constructor <;> linarith [hyi.1, hyi.2, hxi0.1, hs_pos]
          · rw [abs_lt]; constructor <;> linarith [hyi.1, hyi.2, hxi0.2, hs_pos]
          · rw [abs_lt]; constructor <;> linarith [hyi.1, hyi.2, hs_pos]
        have hsq : |y.ofLp i - x.ofLp i| ^ 2 < s ^ 2 := by
          nlinarith [abs_nonneg (y.ofLp i - x.ofLp i)]
        have hdiv : s ^ 2 = r ^ 2 / 2 := by
          dsimp [s]
          rw [div_pow, Real.sq_sqrt (by norm_num)]
        rw [Real.dist_eq]
        linarith
      have hsum : dist (y.ofLp 0) (x.ofLp 0) ^ 2 + dist (y.ofLp 1) (x.ofLp 1) ^ 2 < r ^ 2 := by
        linarith [hcoord 0, hcoord 1]
      calc
        Real.sqrt (dist (y.ofLp 0) (x.ofLp 0) ^ 2 + dist (y.ofLp 1) (x.ofLp 1) ^ 2) <
            Real.sqrt (r ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
        _ = r := Real.sqrt_sq hr0.le
    · have hxi_mem : ∀ i : Fin 2, y.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i
        have hyi := hy i
        dsimp [a, b] at hyi
        split_ifs at hyi with h1 h2
        · exact ⟨by linarith [hyi.1], by linarith [hyi.2, hs_lt1]⟩
        · exact ⟨by linarith [hyi.1, hs_lt1], by linarith [hyi.2]⟩
        · exact ⟨by linarith [hyi.1, h1], by linarith [hyi.2, h2]⟩
      exact ⟨hxi_mem 0, hxi_mem 1⟩
  let B_out : Set Point2 := {y : Point2 | ∀ i, y.ofLp i ∈ Set.Ioo (x.ofLp i - r) (x.ofLp i + r)}
  have hBout_sup : Metric.ball x r ∩ unitSquare ⊆ B_out := by
    intro y hy i
    have hdist : ‖y - x‖ < r := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hy.1
    have hnorm_le : |y.ofLp i - x.ofLp i| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
    have hci : |y.ofLp i - x.ofLp i| < r := hnorm_le.trans_lt hdist
    rw [abs_lt] at hci
    exact ⟨by linarith [hci.1], by linarith [hci.2]⟩
  have hvol_in : volume.real B_in = r ^ 2 / 2 := by
    rw [measureReal_def, volume_box_pi hab, hba 0, hba 1, ENNReal.toReal_ofReal (by positivity)]
    dsimp [s]
    calc
      r / Real.sqrt 2 * (r / Real.sqrt 2) = r ^ 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = r ^ 2 / 2 := by rw [Real.mul_self_sqrt (by norm_num)]
  have hvol_out : volume.real B_out = 4 * r ^ 2 := by
    rw [measureReal_def, volume_box_pi (fun i ↦ by dsimp; linarith),
      ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have hBout_ne_top : volume B_out ≠ ⊤ := by
    rw [volume_box_pi (fun i ↦ by dsimp; linarith)]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · rw [← hvol_in]
    exact measureReal_mono hBin_sub (ne_top_of_le_ne_top hBout_ne_top (measure_mono hBout_sup))
  · rw [← hvol_out]
    exact measureReal_mono hBout_sup hBout_ne_top

/-- A vertex-location probability measure `μX` on `Point2` supported on `unitSquare` with Borel
density bounded between `ε₁` and `ε₂` (`0 < ε₁ ≤ ε₂`), as in eq. `(2.2)`. -/
structure HasBoundedSquareDensity (μX : Measure Point2) (ε₁ ε₂ : ℝ) : Prop where
  ε₁_pos : 0 < ε₁
  ε₁_le_ε₂ : ε₁ ≤ ε₂
  isProb : IsProbabilityMeasure μX
  exists_density : ∃ f : Point2 → ℝ, Measurable f ∧
    (∀ x ∈ unitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂) ∧
    μX = (volume.restrict unitSquare).withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Under `HasBoundedSquareDensity μX ε₁ ε₂`, any measurable subset `S ⊆ unitSquare` has
`ε₁ * volume.real S ≤ μX.real S ≤ ε₂ * volume.real S`. -/
theorem HasBoundedSquareDensity.measureReal_subset_bounds {μX : Measure Point2} {ε₁ ε₂ : ℝ}
    (hX : HasBoundedSquareDensity μX ε₁ ε₂) {S : Set Point2}
    (hSm : MeasurableSet S) (hS : S ⊆ unitSquare) :
    ε₁ * volume.real S ≤ μX.real S ∧ μX.real S ≤ ε₂ * volume.real S := by
  have := hX.isProb
  obtain ⟨f, hfm, hfb, hμX⟩ := hX.exists_density
  have hvolS_ne_top : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hS)
  have hrest_S : (volume.restrict unitSquare) S = volume S := by
    rw [Measure.restrict_apply hSm, Set.inter_eq_left.mpr hS]
  have hlow_lint : ENNReal.ofReal ε₁ * volume S ≤ μX S := by
    rw [hμX, withDensity_apply _ hSm, ← hrest_S, ← setLIntegral_const S (ENNReal.ofReal ε₁)]
    exact setLIntegral_mono' hSm fun x hx ↦ ENNReal.ofReal_le_ofReal (hfb x (hS hx)).1
  have hhi_lint : μX S ≤ ENNReal.ofReal ε₂ * volume S := by
    rw [hμX, withDensity_apply _ hSm, ← hrest_S, ← setLIntegral_const S (ENNReal.ofReal ε₂)]
    exact setLIntegral_mono' hSm fun x hx ↦ ENNReal.ofReal_le_ofReal (hfb x (hS hx)).2
  have hε₁_nn : 0 ≤ ε₁ := hX.ε₁_pos.le
  have hε₂_nn : 0 ≤ ε₂ := hε₁_nn.trans hX.ε₁_le_ε₂
  refine ⟨?_, ?_⟩
  · have h1 := ENNReal.toReal_mono (measure_ne_top μX S) hlow_lint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₁_nn, ← measureReal_def,
      ← measureReal_def] at h1
    exact h1
  · have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolS_ne_top) hhi_lint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₂_nn, ← measureReal_def,
      ← measureReal_def] at h2
    exact h2

/-- Under `HasBoundedSquareDensity μX ε₁ ε₂`, `μX.real unitSquare = 1`. -/
theorem HasBoundedSquareDensity.measureReal_unitSquare {μX : Measure Point2} {ε₁ ε₂ : ℝ}
    (hX : HasBoundedSquareDensity μX ε₁ ε₂) : μX.real unitSquare = 1 := by
  have := hX.isProb
  obtain ⟨f, hfm, _, hμX⟩ := hX.exists_density
  have huniv : μX.real Set.univ = 1 := probReal_univ
  have hcompl0 : (volume.restrict unitSquare) unitSquareᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_unitSquare.compl, Set.compl_inter_self, measure_empty]
  have hcompl : μX unitSquareᶜ = 0 := by
    rw [hμX, withDensity_apply _ measurableSet_unitSquare.compl]
    exact setLIntegral_measure_zero unitSquareᶜ _ hcompl0
  have hreal_compl : μX.real unitSquareᶜ = 0 := by simp [measureReal_def, hcompl]
  have hadd := measureReal_add_measureReal_compl measurableSet_unitSquare (μ := μX)
  linarith

/-- Under `HasBoundedSquareDensity μX ε₁ ε₂`, for every `x ∈ unitSquare` and `0 < r < 1`,
`ε₁ * r² / 2 ≤ μX.real (Metric.ball x r) ≤ 4 * ε₂ * r²` (eq. after `\eqref{f_eq}`). -/
theorem HasBoundedSquareDensity.measureReal_ball_bounds {μX : Measure Point2} {ε₁ ε₂ : ℝ}
    (hX : HasBoundedSquareDensity μX ε₁ ε₂) {x : Point2} (hx : x ∈ unitSquare)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ε₁ * r ^ 2 / 2 ≤ μX.real (Metric.ball x r) ∧
      μX.real (Metric.ball x r) ≤ 4 * ε₂ * r ^ 2 := by
  have := hX.isProb
  obtain ⟨f, hfm, _, hμX⟩ := hX.exists_density
  have hball_eq : μX.real (Metric.ball x r) = μX.real (Metric.ball x r ∩ unitSquare) := by
    simp only [measureReal_def]
    congr 1
    rw [hμX, withDensity_apply _ Metric.isOpen_ball.measurableSet,
      withDensity_apply _ (Metric.isOpen_ball.measurableSet.inter measurableSet_unitSquare),
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict (Metric.isOpen_ball.measurableSet.inter measurableSet_unitSquare),
      Set.inter_assoc, Set.inter_self]
  rw [hball_eq]
  have hsub := hX.measureReal_subset_bounds (S := Metric.ball x r ∩ unitSquare)
    (Metric.isOpen_ball.measurableSet.inter measurableSet_unitSquare) Set.inter_subset_right
  have hvol := volumeReal_ball_inter_unitSquare_bounds hx hr0 hr1
  have hε₁ : 0 ≤ ε₁ := hX.ε₁_pos.le
  have hε₂ : 0 ≤ ε₂ := hε₁.trans hX.ε₁_le_ε₂
  refine ⟨?_, ?_⟩
  · calc
      ε₁ * r ^ 2 / 2 = ε₁ * (r ^ 2 / 2) := by ring
      _ ≤ ε₁ * volume.real (Metric.ball x r ∩ unitSquare) :=
          mul_le_mul_of_nonneg_left hvol.1 hε₁
      _ ≤ μX.real (Metric.ball x r ∩ unitSquare) := hsub.1
  · calc
      μX.real (Metric.ball x r ∩ unitSquare) ≤ ε₂ * volume.real (Metric.ball x r ∩ unitSquare) :=
        hsub.2
      _ ≤ ε₂ * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hvol.2 hε₂
      _ = 4 * ε₂ * r ^ 2 := by ring

end PlanarGeometry

/-! ### 2. Snake-Ordered Sub-Square Grid Tiling of `[0, 1]²` -/

section GridTiling

/-- Number of sub-intervals per axis in the tiling of `[0, 1]²`, chosen so the side length
`1 / gridSideCount r` lies in `(r / 5, r / 4)` whenever `0 < r < 1`. -/
noncomputable def gridSideCount (r : ℝ) : ℕ :=
  Nat.floor (4 / r) + 1

/-- For `0 < r < 1`, `4 ≤ gridSideCount r`. -/
theorem four_le_gridSideCount {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 4 ≤ gridSideCount r := by
  have h4 : (4 : ℝ) ≤ 4 / r := by
    rw [le_div_iff₀ hr0]
    nlinarith
  have hfl : 4 ≤ Nat.floor (4 / r) := Nat.le_floor h4
  dsimp [gridSideCount]
  omega

/-- For `0 < r < 1`, `1 / gridSideCount r` lies strictly in `(r / 5, r / 4)`. -/
theorem inv_gridSideCount_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r / 5 < 1 / (gridSideCount r : ℝ) ∧ 1 / (gridSideCount r : ℝ) < r / 4 := by
  have hk4 : 4 ≤ gridSideCount r := four_le_gridSideCount hr0 hr1
  have hk_pos : (0 : ℝ) < (gridSideCount r : ℝ) := by
    exact_mod_cast (by omega : 0 < gridSideCount r)
  have hgt : 4 / r < (gridSideCount r : ℝ) := by
    dsimp [gridSideCount]
    push_cast
    exact Nat.lt_floor_add_one (4 / r)
  have hle : (gridSideCount r : ℝ) ≤ 4 / r + 1 := by
    dsimp [gridSideCount]
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  have hlt5 : (gridSideCount r : ℝ) < 5 / r := by
    have h1r : (1 : ℝ) < 1 / r := (one_lt_div hr0).mpr hr1
    linarith [show 4 / r + 1 / r = 5 / r by ring]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hk_pos, one_mul]
    rw [lt_div_iff₀ hr0] at hlt5
    linarith
  · rw [div_lt_div_iff₀ hk_pos (by norm_num), one_mul]
    rw [div_lt_iff₀ hr0] at hgt
    linarith

/-- Row index `idx / k` of the `idx`-th cell in a `k × k` snake grid. -/
def rowOf (k : ℕ) (idx : Fin (k * k)) : ℕ :=
  idx.1 / k

/-- Unfolding lemma for `rowOf`. -/
theorem rowOf_def (k : ℕ) (idx : Fin (k * k)) : rowOf k idx = idx.1 / k :=
  rfl

/-- Column index of the `idx`-th cell in a `k × k` boustrophedon (snake) grid, reversing order on
odd rows so consecutive cells `idx` and `idx + 1` always share an edge. -/
def colOf (k : ℕ) (idx : Fin (k * k)) : ℕ :=
  if Even (idx.1 / k) then idx.1 % k else (k - 1) - (idx.1 % k)

/-- Unfolding lemma for `colOf`. -/
theorem colOf_def (k : ℕ) (idx : Fin (k * k)) :
    colOf k idx = if Even (idx.1 / k) then idx.1 % k else (k - 1) - (idx.1 % k) :=
  rfl

private lemma rowOf_lt {k : ℕ} (idx : Fin (k * k)) : rowOf k idx < k :=
  Nat.div_lt_of_lt_mul idx.2

private lemma colOf_lt (k : ℕ) (idx : Fin (k * k)) : colOf k idx < k := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hlt := idx.2
    simp [hk0] at hlt
  have hmod : idx.1 % k < k := Nat.mod_lt _ hk
  dsimp [colOf]
  split_ifs <;> omega

/-- One-dimensional half-open (or closed at the right boundary `j + 1 = k`) grid interval
`[j / k, (j + 1) / k)`. -/
noncomputable def halfOpenCell1D (k j : ℕ) : Set ℝ :=
  if j + 1 = k then Set.Icc ((j : ℝ) / (k : ℝ)) 1
  else Set.Ico ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ))

/-- Unfolding lemma for `halfOpenCell1D`. -/
theorem halfOpenCell1D_def (k j : ℕ) :
    halfOpenCell1D k j =
      if j + 1 = k then Set.Icc ((j : ℝ) / (k : ℝ)) 1
      else Set.Ico ((j : ℝ) / (k : ℝ)) (((j + 1 : ℕ) : ℝ) / (k : ℝ)) :=
  rfl

private lemma measurableSet_halfOpenCell1D (k j : ℕ) : MeasurableSet (halfOpenCell1D k j) := by
  dsimp [halfOpenCell1D]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

/-- The `idx`-th sub-square `R_idx ⊆ [0, 1]²` in the `k × k` snake grid tiling. -/
def cellSquare (k : ℕ) (idx : Fin (k * k)) : Set Point2 :=
  {x : Point2 | x.ofLp 0 ∈ halfOpenCell1D k (rowOf k idx) ∧
    x.ofLp 1 ∈ halfOpenCell1D k (colOf k idx)}

/-- Unfolding lemma for `cellSquare`. -/
theorem cellSquare_def (k : ℕ) (idx : Fin (k * k)) :
    cellSquare k idx = {x : Point2 | x.ofLp 0 ∈ halfOpenCell1D k (rowOf k idx) ∧
      x.ofLp 1 ∈ halfOpenCell1D k (colOf k idx)} :=
  rfl

/-- Membership characterization for `cellSquare`. -/
@[simp, grind =]
theorem mem_cellSquare (k : ℕ) (idx : Fin (k * k)) (x : Point2) :
    x ∈ cellSquare k idx ↔
      x.ofLp 0 ∈ halfOpenCell1D k (rowOf k idx) ∧ x.ofLp 1 ∈ halfOpenCell1D k (colOf k idx) :=
  Iff.rfl

/-- Each grid sub-square `cellSquare k idx` is Borel measurable. -/
theorem measurableSet_cellSquare (k : ℕ) (idx : Fin (k * k)) :
    MeasurableSet (cellSquare k idx) :=
  (measurable_coord 0 (measurableSet_halfOpenCell1D k (rowOf k idx))).inter
    (measurable_coord 1 (measurableSet_halfOpenCell1D k (colOf k idx)))

/-- For `0 < k`, every grid sub-square `cellSquare k idx` is contained in `unitSquare`. -/
theorem cellSquare_subset_unitSquare {k : ℕ} (hk : 0 < k) (idx : Fin (k * k)) :
    cellSquare k idx ⊆ unitSquare := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1d : ∀ j < k, halfOpenCell1D k j ⊆ Set.Icc (0 : ℝ) 1 := by
    intro j hj t ht
    dsimp [halfOpenCell1D] at ht
    split_ifs at ht with hlast
    · exact ⟨le_trans (by positivity) ht.1, ht.2⟩
    · refine ⟨le_trans (by positivity) ht.1, le_trans ht.2.le ?_⟩
      rw [div_le_one hk_pos]
      exact_mod_cast (by omega : j + 1 ≤ k)
  intro x hx
  simp only [cellSquare] at hx
  exact ⟨h1d (rowOf k idx) (rowOf_lt idx) hx.1, h1d (colOf k idx) (colOf_lt k idx) hx.2⟩

/-- Any two points in the same grid sub-square `cellSquare k idx` satisfy
`|x i - y i| ≤ 1 / k` for each coordinate `i : Fin 2`. -/
theorem abs_sub_le_inv_of_mem_cellSquare {k : ℕ} (hk : 0 < k) {idx : Fin (k * k)}
    {x y : Point2} (hx : x ∈ cellSquare k idx) (hy : y ∈ cellSquare k idx) (i : Fin 2) :
    |x.ofLp i - y.ofLp i| ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1d : ∀ j < k, ∀ u ∈ halfOpenCell1D k j, ∀ v ∈ halfOpenCell1D k j,
      |u - v| ≤ 1 / (k : ℝ) := by
    intro j hj u hu v hv
    dsimp [halfOpenCell1D] at hu hv
    split_ifs at hu hv with hlast
    · have hk_eq : (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hlast.symm
      rw [abs_le]
      constructor
      · have hsub : (j : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
          rw [hk_eq]; field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith [hu.1, hv.2]
      · have hsub : 1 - (j : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
          rw [hk_eq]; field_simp [show (j : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith [hu.2, hv.1]
    · rw [abs_le]
      constructor
      · have hsub : (j : ℝ) / (k : ℝ) - ((j + 1 : ℕ) : ℝ) / (k : ℝ) = -(1 / (k : ℝ)) := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith [hu.1, hv.2.le]
      · have hsub : ((j + 1 : ℕ) : ℝ) / (k : ℝ) - (j : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith [hu.2.le, hv.1]
  simp only [cellSquare] at hx hy
  fin_cases i
  · exact h1d (rowOf k idx) (rowOf_lt idx) (x.ofLp 0) hx.1 (y.ofLp 0) hy.1
  · exact h1d (colOf k idx) (colOf_lt k idx) (x.ofLp 1) hx.2 (y.ofLp 1) hy.2

/-- Any two points in the same grid sub-square of `k = gridSideCount r` (`0 < r < 1`) have
Euclidean distance strictly less than `r`. -/
theorem dist_lt_of_mem_cellSquare {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {idx : Fin (gridSideCount r * gridSideCount r)} {x y : Point2}
    (hx : x ∈ cellSquare (gridSideCount r) idx) (hy : y ∈ cellSquare (gridSideCount r) idx) :
    dist x y < r := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hinv : 1 / (k : ℝ) < r / 4 := (inv_gridSideCount_bounds hr0 hr1).2
  have h0 := abs_sub_le_inv_of_mem_cellSquare hk hx hy 0
  have h1 := abs_sub_le_inv_of_mem_cellSquare hk hx hy 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have hsq0 : |x.ofLp 0 - y.ofLp 0| ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by
    nlinarith [abs_nonneg (x.ofLp 0 - y.ofLp 0)]
  have hsq1 : |x.ofLp 1 - y.ofLp 1| ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by
    nlinarith [abs_nonneg (x.ofLp 1 - y.ofLp 1)]
  have hsum : |x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2 < r ^ 2 := by
    have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    have hlt : 2 * (1 / (k : ℝ)) ^ 2 < r ^ 2 := by nlinarith
    linarith
  calc
    Real.sqrt (|x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2) < Real.sqrt (r ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hsum
    _ = r := Real.sqrt_sq hr0.le

private lemma natAbs_sub_succ_left (a : ℕ) :
    Int.natAbs ((a : ℤ) - ((a + 1 : ℕ) : ℤ)) = 1 := by
  push_cast
  have h : (a : ℤ) - ((a : ℤ) + 1) = -1 := by ring
  rw [h]
  rfl

private lemma natAbs_sub_succ_right (a : ℕ) :
    Int.natAbs (((a + 1 : ℕ) : ℤ) - (a : ℤ)) = 1 := by
  push_cast
  have h : (a : ℤ) + 1 - (a : ℤ) = 1 := by ring
  rw [h]
  rfl

/-- Any two points in consecutive snake-ordered grid sub-squares `idx₁` and `idx₂`
(`idx₂ = idx₁ + 1`) have Euclidean distance strictly less than `r`. -/
theorem dist_lt_of_mem_adj_cellSquare {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {j : Fin (gridSideCount r * gridSideCount r - 1)} {x y : Point2}
    (hx : x ∈ cellSquare (gridSideCount r) ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
    (hy : y ∈ cellSquare (gridSideCount r)
      ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) :
    dist x y < r := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinv : 1 / (k : ℝ) < r / 4 := (inv_gridSideCount_bounds hr0 hr1).2
  let idx₁ : Fin (k * k) := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
  let idx₂ : Fin (k * k) := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
  have hmem_coord : ∀ m < k, ∀ u ∈ halfOpenCell1D k m,
      (m : ℝ) / (k : ℝ) ≤ u ∧ u ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro m hm u hu
    dsimp [halfOpenCell1D] at hu
    split_ifs at hu with hlast
    · have hk_eq : ((m + 1 : ℕ) : ℝ) / (k : ℝ) = 1 := by
        have : (m + 1 : ℕ) = k := hlast
        rw [this, div_self hk_pos.ne']
      rw [hk_eq]
      exact hu
    · exact ⟨hu.1, hu.2.le⟩
  have hdiff_bound : ∀ m₁ < k, ∀ m₂ < k,
      ∀ u ∈ halfOpenCell1D k m₁, ∀ v ∈ halfOpenCell1D k m₂,
      |u - v| ≤ ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro m₁ hm₁ m₂ hm₂ u hu v hv
    obtain ⟨hu1, hu2⟩ := hmem_coord m₁ hm₁ u hu
    obtain ⟨hv1, hv2⟩ := hmem_coord m₂ hm₂ v hv
    have hd : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℝ) := by
      rw [← Int.cast_natCast (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))), Int.natCast_natAbs,
        Int.cast_abs, Int.cast_sub]
      simp
    rw [abs_le] at hd ⊢
    push_cast
    rw [add_div]
    constructor
    · have hdiv := div_le_div_of_nonneg_right hd.1 hk_pos.le
      rw [sub_div, neg_div] at hdiv
      have h2 : ((m₂ + 1 : ℕ) : ℝ) / (k : ℝ) = (m₂ : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
        push_cast; rw [add_div]
      linarith
    · have hdiv := div_le_div_of_nonneg_right hd.2 hk_pos.le
      rw [sub_div] at hdiv
      have h2 : ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) = (m₁ : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
        push_cast; rw [add_div]
      linarith
  have hsnake : Int.natAbs ((rowOf k idx₁ : ℤ) - (rowOf k idx₂ : ℤ)) +
      Int.natAbs ((colOf k idx₁ : ℤ) - (colOf k idx₂ : ℤ)) = 1 := by
    dsimp only [rowOf, colOf, idx₁, idx₂]
    by_cases hmod : (j.1 + 1) % k = 0
    · have hq : (j.1 + 1) / k = j.1 / k + 1 := Nat.succ_div_of_mod_eq_zero hmod
      have hm_eq : j.1 % k = k - 1 := by
        have hdiv : k * (j.1 / k) + j.1 % k = j.1 := Nat.div_add_mod j.1 k
        have hdiv1 : k * ((j.1 + 1) / k) + (j.1 + 1) % k = j.1 + 1 := Nat.div_add_mod (j.1 + 1) k
        rw [hq, hmod, Nat.mul_add, mul_one, add_zero] at hdiv1
        omega
      rw [hq, hmod, hm_eq]
      by_cases hev : Even (j.1 / k)
      · have hodd : ¬ Even (j.1 / k + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hev
        rw [ite_eq_left hev, ite_eq_right hodd, natAbs_sub_succ_left]
        have hcol0 : k - 1 - 0 = k - 1 := by omega
        rw [hcol0, sub_self, Int.natAbs_zero]
      · have hev1 : Even (j.1 / k + 1) := Nat.even_add_one.mpr hev
        rw [ite_eq_right hev, ite_eq_left hev1, natAbs_sub_succ_left]
        have hcol0 : k - 1 - (k - 1) = 0 := by omega
        rw [hcol0, sub_self, Int.natAbs_zero]
    · have hq : (j.1 + 1) / k = j.1 / k := Nat.succ_div_of_mod_ne_zero hmod
      have hm_eq : (j.1 + 1) % k = j.1 % k + 1 := by
        have hdiv : k * (j.1 / k) + j.1 % k = j.1 := Nat.div_add_mod j.1 k
        have hdiv1 : k * ((j.1 + 1) / k) + (j.1 + 1) % k = j.1 + 1 := Nat.div_add_mod (j.1 + 1) k
        rw [hq] at hdiv1
        omega
      have hm_lt : j.1 % k + 1 ≤ k - 1 := by
        have hlt1 : (j.1 + 1) % k < k := Nat.mod_lt _ hk
        omega
      rw [hq, hm_eq, sub_self, Int.natAbs_zero, zero_add]
      by_cases hev : Even (j.1 / k)
      · rw [ite_eq_left hev, ite_eq_left hev, natAbs_sub_succ_left]
      · rw [ite_eq_right hev, ite_eq_right hev]
        have hsub_nat : (k - 1) - (j.1 % k + 1) + 1 = (k - 1) - j.1 % k := by omega
        rw [← hsub_nat, natAbs_sub_succ_right]
  simp only [cellSquare] at hx hy
  have hr_bound := hdiff_bound (rowOf k idx₁) (rowOf_lt idx₁) (rowOf k idx₂) (rowOf_lt idx₂)
    (x.ofLp 0) hx.1 (y.ofLp 0) hy.1
  have hc_bound := hdiff_bound (colOf k idx₁) (colOf_lt k idx₁) (colOf k idx₂) (colOf_lt k idx₂)
    (x.ofLp 1) hx.2 (y.ofLp 1) hy.2
  let dr := Int.natAbs ((rowOf k idx₁ : ℤ) - (rowOf k idx₂ : ℤ))
  let dc := Int.natAbs ((colOf k idx₁ : ℤ) - (colOf k idx₂ : ℤ))
  have hsq_sum_nat : (dr + 1) ^ 2 + (dc + 1) ^ 2 ≤ 5 := by
    have hcases : (dr = 0 ∧ dc = 1) ∨ (dr = 1 ∧ dc = 0) := by
      have hsum1 : dr + dc = 1 := hsnake
      omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [h0, h1]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  have hsq0 : |x.ofLp 0 - y.ofLp 0| ^ 2 ≤ (((dr + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 := by
    nlinarith [abs_nonneg (x.ofLp 0 - y.ofLp 0)]
  have hsq1 : |x.ofLp 1 - y.ofLp 1| ^ 2 ≤ (((dc + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 := by
    nlinarith [abs_nonneg (x.ofLp 1 - y.ofLp 1)]
  have hsq_sum_real : |x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2 ≤
      5 * (1 / (k : ℝ)) ^ 2 := by
    have hnat_real : (((dr + 1 : ℕ) : ℝ)) ^ 2 + (((dc + 1 : ℕ) : ℝ)) ^ 2 ≤ 5 := by
      exact_mod_cast hsq_sum_nat
    calc
      |x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2
        ≤ (((dr + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 + (((dc + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 :=
          add_le_add hsq0 hsq1
      _ = ((((dr + 1 : ℕ) : ℝ)) ^ 2 + (((dc + 1 : ℕ) : ℝ)) ^ 2) * (1 / (k : ℝ)) ^ 2 := by ring
      _ ≤ 5 * (1 / (k : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hnat_real (by positivity)
  have hlt_r2 : |x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2 < r ^ 2 := by
    have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    have h5 : 5 * (1 / (k : ℝ)) ^ 2 < r ^ 2 := by nlinarith
    linarith
  calc
    Real.sqrt (|x.ofLp 0 - y.ofLp 0| ^ 2 + |x.ofLp 1 - y.ofLp 1| ^ 2) < Real.sqrt (r ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hlt_r2
    _ = r := Real.sqrt_sq hr0.le

/-- The Lebesgue area of each sub-square `cellSquare k idx` (`0 < k`) is `1 / k²`. -/
theorem volumeReal_cellSquare {k : ℕ} (hk : 0 < k) (idx : Fin (k * k)) :
    volume.real (cellSquare k idx) = 1 / (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let a : Fin 2 → ℝ := fun i ↦
    if i = 0 then (rowOf k idx : ℝ) / (k : ℝ) else (colOf k idx : ℝ) / (k : ℝ)
  let b : Fin 2 → ℝ := fun i ↦
    if i = 0 then ((rowOf k idx + 1 : ℕ) : ℝ) / (k : ℝ) else ((colOf k idx + 1 : ℕ) : ℝ) / (k : ℝ)
  have hab : ∀ i, a i ≤ b i := by
    intro i
    fin_cases i <;> dsimp [a, b] <;>
      exact div_le_div_of_nonneg_right (by push_cast; linarith) hk_pos.le
  let B_open : Set Point2 := {x : Point2 | ∀ i, x.ofLp i ∈ Set.Ioo (a i) (b i)}
  let B_closed : Set Point2 := {x : Point2 | ∀ i, x.ofLp i ∈ Set.Icc (a i) (b i)}
  have hsub1 : B_open ⊆ cellSquare k idx := by
    have h1d : ∀ m < k, ∀ t ∈ Set.Ioo ((m : ℝ) / (k : ℝ)) (((m + 1 : ℕ) : ℝ) / (k : ℝ)),
        t ∈ halfOpenCell1D k m := by
      intro m hm t ht
      dsimp [halfOpenCell1D]
      split_ifs with hlast
      · have hk_eq : ((m + 1 : ℕ) : ℝ) / (k : ℝ) = 1 := by
          have : (m + 1 : ℕ) = k := hlast
          rw [this, div_self hk_pos.ne']
        rw [hk_eq] at ht
        exact ⟨ht.1.le, ht.2.le⟩
      · exact ⟨ht.1.le, ht.2⟩
    intro x hx
    simp only [B_open, cellSquare] at hx ⊢
    exact ⟨h1d (rowOf k idx) (rowOf_lt idx) (x.ofLp 0) (hx 0),
      h1d (colOf k idx) (colOf_lt k idx) (x.ofLp 1) (hx 1)⟩
  have hsub2 : cellSquare k idx ⊆ B_closed := by
    have h1d : ∀ m < k, ∀ t ∈ halfOpenCell1D k m,
        t ∈ Set.Icc ((m : ℝ) / (k : ℝ)) (((m + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      intro m hm t ht
      dsimp [halfOpenCell1D] at ht
      split_ifs at ht with hlast
      · have hk_eq : ((m + 1 : ℕ) : ℝ) / (k : ℝ) = 1 := by
          have : (m + 1 : ℕ) = k := hlast
          rw [this, div_self hk_pos.ne']
        rw [hk_eq]
        exact ht
      · exact ⟨ht.1, ht.2.le⟩
    intro x hx i
    simp only [cellSquare] at hx
    fin_cases i
    · exact h1d (rowOf k idx) (rowOf_lt idx) (x.ofLp 0) hx.1
    · exact h1d (colOf k idx) (colOf_lt k idx) (x.ofLp 1) hx.2
  have hvol_open : volume.real B_open = 1 / (k : ℝ) ^ 2 := by
    rw [measureReal_def, volume_box_pi hab]
    dsimp [a, b]
    have h0 : ((rowOf k idx + 1 : ℕ) : ℝ) / (k : ℝ) - (rowOf k idx : ℝ) / (k : ℝ) =
        1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
    have h1 : ((colOf k idx + 1 : ℕ) : ℝ) / (k : ℝ) - (colOf k idx : ℝ) / (k : ℝ) =
        1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
    rw [h0, h1, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hvol_closed : volume.real B_closed = 1 / (k : ℝ) ^ 2 := by
    rw [measureReal_def, volume_icc_box_pi hab]
    dsimp [a, b]
    have h0 : ((rowOf k idx + 1 : ℕ) : ℝ) / (k : ℝ) - (rowOf k idx : ℝ) / (k : ℝ) =
        1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
    have h1 : ((colOf k idx + 1 : ℕ) : ℝ) / (k : ℝ) - (colOf k idx : ℝ) / (k : ℝ) =
        1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']; ring
    rw [h0, h1, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hclosed_ne_top : volume B_closed ≠ ⊤ := by
    rw [volume_icc_box_pi hab]
    exact ENNReal.ofReal_ne_top
  have hle1 : volume.real B_open ≤ volume.real (cellSquare k idx) :=
    measureReal_mono hsub1 (ne_top_of_le_ne_top hclosed_ne_top (measure_mono hsub2))
  have hle2 : volume.real (cellSquare k idx) ≤ volume.real B_closed :=
    measureReal_mono hsub2 hclosed_ne_top
  linarith

/-- Under `HasBoundedSquareDensity μX ε₁ ε₂` and `0 < r < 1`, each grid cell `idx` in the
`gridSideCount r` tiling has probability in `[ε₁ * r² / 25, ε₂ * r² / 16]`. -/
theorem HasBoundedSquareDensity.measureReal_cellSquare_bounds {μX : Measure Point2}
    {ε₁ ε₂ : ℝ} (hX : HasBoundedSquareDensity μX ε₁ ε₂) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (idx : Fin (gridSideCount r * gridSideCount r)) :
    ε₁ * r ^ 2 / 25 ≤ μX.real (cellSquare (gridSideCount r) idx) ∧
      μX.real (cellSquare (gridSideCount r) idx) ≤ ε₂ * r ^ 2 / 16 := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hinv := inv_gridSideCount_bounds hr0 hr1
  have hsub := hX.measureReal_subset_bounds (measurableSet_cellSquare k idx)
    (cellSquare_subset_unitSquare hk idx)
  rw [volumeReal_cellSquare hk idx] at hsub
  have hε₁ : 0 ≤ ε₁ := hX.ε₁_pos.le
  have hε₂ : 0 ≤ ε₂ := hε₁.trans hX.ε₁_le_ε₂
  have hsq_low : r ^ 2 / 25 ≤ 1 / (k : ℝ) ^ 2 := by
    have h1 : (r / 5) ^ 2 ≤ (1 / (k : ℝ)) ^ 2 := by nlinarith [hinv.1]
    rw [one_div_pow] at h1
    linarith [show (r / 5) ^ 2 = r ^ 2 / 25 by ring]
  have hsq_hi : 1 / (k : ℝ) ^ 2 ≤ r ^ 2 / 16 := by
    have h1 : (1 / (k : ℝ)) ^ 2 ≤ (r / 4) ^ 2 := by nlinarith [hinv.2]
    rw [one_div_pow] at h1
    linarith [show (r / 4) ^ 2 = r ^ 2 / 16 by ring]
  refine ⟨?_, ?_⟩
  · calc
      ε₁ * r ^ 2 / 25 = ε₁ * (r ^ 2 / 25) := by ring
      _ ≤ ε₁ * (1 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq_low hε₁
      _ ≤ μX.real (cellSquare k idx) := hsub.1
  · calc
      μX.real (cellSquare k idx) ≤ ε₂ * (1 / (k : ℝ) ^ 2) := hsub.2
      _ ≤ ε₂ * (r ^ 2 / 16) := mul_le_mul_of_nonneg_left hsq_hi hε₂
      _ = ε₂ * r ^ 2 / 16 := by ring

/-- The grid sub-squares `cellSquare k idx` (`0 < k`) are pairwise disjoint. -/
theorem pairwiseDisjoint_cellSquare {k : ℕ} (hk : 0 < k) :
    Pairwise (Disjoint on cellSquare k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1d_disj : ∀ m₁ < k, ∀ m₂ < k, m₁ ≠ m₂ →
      Disjoint (halfOpenCell1D k m₁) (halfOpenCell1D k m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    dsimp [halfOpenCell1D] at ht1 ht2
    split_ifs at ht1 ht2 with h1 h2 h2
    · omega
    · have hk_eq : ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) = 1 := by
        have : (m₁ + 1 : ℕ) = k := h1; rw [this, div_self hk_pos.ne']
      have hm12 : m₂ + 1 ≤ m₁ := by omega
      have hle : ((m₂ + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (m₁ : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hm12) hk_pos.le
      linarith [ht1.1, ht2.2]
    · have hk_eq : ((m₂ + 1 : ℕ) : ℝ) / (k : ℝ) = 1 := by
        have : (m₂ + 1 : ℕ) = k := h2; rw [this, div_self hk_pos.ne']
      have hm21 : m₁ + 1 ≤ m₂ := by omega
      have hle : ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (m₂ : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hm21) hk_pos.le
      linarith [ht2.1, ht1.2]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m₁ + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (m₂ : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₁ + 1 ≤ m₂)) hk_pos.le
        linarith [ht1.2, ht2.1]
      · have hle : ((m₂ + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (m₁ : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m₂ + 1 ≤ m₁)) hk_pos.le
        linarith [ht2.2, ht1.1]
  intro idx₁ idx₂ hne
  change Disjoint (cellSquare k idx₁) (cellSquare k idx₂)
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [cellSquare] at hx1 hx2
  by_cases hr : rowOf k idx₁ = rowOf k idx₂
  · have hc : colOf k idx₁ ≠ colOf k idx₂ := by
      intro hc
      apply hne
      ext
      dsimp [rowOf, colOf] at hr hc
      rw [hr] at hc
      have hm1 : idx₁.1 % k < k := Nat.mod_lt _ hk
      have hm2 : idx₂.1 % k < k := Nat.mod_lt _ hk
      have hmod : idx₁.1 % k = idx₂.1 % k := by
        split_ifs at hc <;> omega
      set a := idx₁.1
      set b := idx₂.1
      have hdiv1 : k * (a / k) + a % k = a := Nat.div_add_mod a k
      have hdiv2 : k * (b / k) + b % k = b := Nat.div_add_mod b k
      rw [hr] at hdiv1
      omega
    exact Set.disjoint_left.mp
      (h1d_disj (colOf k idx₁) (colOf_lt k idx₁) (colOf k idx₂) (colOf_lt k idx₂) hc)
      hx1.2 hx2.2
  · exact Set.disjoint_left.mp
      (h1d_disj (rowOf k idx₁) (rowOf_lt idx₁) (rowOf k idx₂) (rowOf_lt idx₂) hr)
      hx1.1 hx2.1

/-- The grid sub-squares `cellSquare k idx` (`0 < k`) cover `unitSquare`. -/
theorem iUnion_cellSquare {k : ℕ} (hk : 0 < k) :
    (⋃ idx : Fin (k * k), cellSquare k idx) = unitSquare := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1d_cover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ m < k, t ∈ halfOpenCell1D k m := by
    intro t ht
    by_cases ht1 : t = 1
    · refine ⟨k - 1, by omega, ?_⟩
      dsimp [halfOpenCell1D]
      rw [ite_eq_left (by omega)]
      refine ⟨?_, ht1.le⟩
      rw [ht1, div_le_one hk_pos]
      exact_mod_cast (by omega : k - 1 ≤ k)
    · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have htk_nn : 0 ≤ t * (k : ℝ) := mul_nonneg ht.1 hk_pos.le
      let m := Nat.floor (t * (k : ℝ))
      have hm_lt : m < k := by
        rw [Nat.floor_lt htk_nn]
        nlinarith
      refine ⟨m, hm_lt, ?_⟩
      dsimp [halfOpenCell1D]
      have hlow : (m : ℝ) / (k : ℝ) ≤ t := by
        rw [div_le_iff₀ hk_pos]
        exact Nat.floor_le htk_nn
      have hhi : t < ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by
        rw [lt_div_iff₀ hk_pos]
        push_cast
        exact Nat.lt_floor_add_one (t * (k : ℝ))
      split_ifs with hlast
      · exact ⟨hlow, ht.2⟩
      · exact ⟨hlow, hhi⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨idx, hx⟩
    exact cellSquare_subset_unitSquare hk idx hx
  · intro hx
    obtain ⟨mr, hmr, hxr⟩ := h1d_cover (x.ofLp 0) hx.1
    obtain ⟨mc, hmc, hxc⟩ := h1d_cover (x.ofLp 1) hx.2
    let rem := if Even mr then mc else (k - 1) - mc
    have hrem : rem < k := by dsimp [rem]; split_ifs <;> omega
    let idx : Fin (k * k) := ⟨mr * k + rem, by nlinarith⟩
    refine ⟨idx, ?_⟩
    simp only [cellSquare]
    refine ⟨?_, ?_⟩
    · have hrow : rowOf k idx = mr := by
        dsimp [rowOf, idx]
        rw [Nat.mul_comm mr k, Nat.mul_add_div hk, Nat.div_eq_of_lt hrem, add_zero]
      rwa [hrow]
    · have hcol : colOf k idx = mc := by
        dsimp [colOf, idx]
        have hdiv : (mr * k + rem) / k = mr := by
          rw [Nat.mul_comm mr k, Nat.mul_add_div hk, Nat.div_eq_of_lt hrem, add_zero]
        have hmod : (mr * k + rem) % k = rem := by
          rw [Nat.mul_comm mr k, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        rw [hdiv, hmod]
        dsimp [rem]
        split_ifs <;> omega
      rwa [hcol]

/-- Measurable cell index assignment `cellOf k hk x : Fin (k * k)` mapping each point
`x ∈ cellSquare k idx` to `idx` (defaulting to `⟨0, ...⟩` outside `unitSquare`). -/
noncomputable def cellOf (k : ℕ) (hk : 0 < k) (x : Point2) : Fin (k * k) := by
  classical
  exact if hx : ∃ idx : Fin (k * k), x ∈ cellSquare k idx then hx.choose
  else ⟨0, Nat.mul_pos hk hk⟩

/-- For `x ∈ cellSquare k idx`, `cellOf k hk x = idx`. -/
theorem cellOf_eq_of_mem {k : ℕ} (hk : 0 < k) {idx : Fin (k * k)} {x : Point2}
    (hx : x ∈ cellSquare k idx) : cellOf k hk x = idx := by
  classical
  have hex : ∃ idx' : Fin (k * k), x ∈ cellSquare k idx' := ⟨idx, hx⟩
  simp only [cellOf, dite_eq_left hex]
  by_contra hne
  exact Set.disjoint_left.mp (pairwiseDisjoint_cellSquare hk hne) hex.choose_spec hx

/-- For `x ∈ unitSquare`, `x ∈ cellSquare k (cellOf k hk x)`. -/
theorem mem_cellSquare_cellOf {k : ℕ} (hk : 0 < k) {x : Point2} (hx : x ∈ unitSquare) :
    x ∈ cellSquare k (cellOf k hk x) := by
  have hx' : x ∈ ⋃ idx : Fin (k * k), cellSquare k idx := (iUnion_cellSquare hk).symm ▸ hx
  obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hx'
  rwa [cellOf_eq_of_mem hk hidx]

/-- `cellOf k hk` is Borel measurable. -/
theorem measurable_cellOf {k : ℕ} (hk : 0 < k) : Measurable (cellOf k hk) := by
  classical
  intro s _
  have hpre : cellOf k hk ⁻¹' s =
      (⋃ idx ∈ s, cellSquare k idx) ∪
        (if ⟨0, Nat.mul_pos hk hk⟩ ∈ s then unitSquareᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
    by_cases hxU : x ∈ unitSquare
    · have hmem := mem_cellSquare_cellOf hk hxU
      have hnotU : x ∉ unitSquareᶜ := not_not.mpr hxU
      have hite : x ∉ (if ⟨0, Nat.mul_pos hk hk⟩ ∈ s then unitSquareᶜ else ∅) := by
        split_ifs <;> simp [hnotU]
      constructor
      · intro hs
        exact Or.inl ⟨cellOf k hk x, hs, hmem⟩
      · rintro (⟨idx, hidxs, hxidx⟩ | hbad)
        · rwa [cellOf_eq_of_mem hk hxidx]
        · exact absurd hbad hite
    · have hnot : ¬ ∃ idx : Fin (k * k), x ∈ cellSquare k idx := by
        rintro ⟨idx, hidx⟩
        exact hxU (cellSquare_subset_unitSquare hk idx hidx)
      have hval : cellOf k hk x = ⟨0, Nat.mul_pos hk hk⟩ := by
        simp only [cellOf, dite_eq_right hnot]
      rw [hval]
      constructor
      · intro hs
        right
        rw [ite_eq_left hs]
        exact hxU
      · rintro (⟨idx, _, hxidx⟩ | hbad)
        · exact absurd ⟨idx, hxidx⟩ hnot
        · by_cases hs : ⟨0, Nat.mul_pos hk hk⟩ ∈ s
          · exact hs
          · rw [ite_eq_right hs] at hbad
            exact False.elim hbad
  rw [hpre]
  have hbi : MeasurableSet (⋃ idx ∈ s, cellSquare k idx) := by
    simpa only [Set.Finite.mem_toFinset] using
      Finset.measurableSet_biUnion (s.toFinite.toFinset) fun idx _ ↦ measurableSet_cellSquare k idx
  refine hbi.union ?_
  split_ifs
  · exact measurableSet_unitSquare.compl
  · exact MeasurableSet.empty

end GridTiling

/-! ### 3. Canonical BRGG Probability Space, Graph, and Spanning Tree Weight -/

section BRGGDefinitions

/-- Non-diagonal unordered pairs of vertices in `Fin n` (edges of `K_n`). -/
abbrev EdgeIdx (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- The number of edges of `K_n` is `n.choose 2`. -/
theorem card_edgeIdx (n : ℕ) : Fintype.card (EdgeIdx n) = n.choose 2 := by
  simpa [EdgeIdx] using Sym2.card_subtype_not_diag (α := Fin n)

/-- Bernoulli probability measure on `Bool` with parameter `p` (when `0 ≤ p ≤ 1`; `dirac false`
otherwise). -/
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  if h : 0 ≤ p ∧ p ≤ 1 then
    ProbabilityTheory.bernoulliMeasure true false ⟨p, ⟨h.1, h.2⟩⟩
  else
    Measure.dirac false

/-- `bernoulliBoolMeasure p` is always a probability measure. -/
instance instIsProbabilityMeasureBernoulliBoolMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  dsimp [bernoulliBoolMeasure]
  split_ifs <;> infer_instance

/-- For `0 ≤ p ≤ 1`, `(bernoulliBoolMeasure p).real {true} = p`. -/
theorem bernoulliBoolMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolMeasure p).real {true} = p := by
  dsimp [bernoulliBoolMeasure]
  rw [dite_eq_left ⟨hp0, hp1⟩]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    (⟨p, ⟨hp0, hp1⟩⟩ : unitInterval) (measurableSet_singleton true) rfl (by simp)

/-- For `0 ≤ p ≤ 1`, `(bernoulliBoolMeasure p).real {false} = 1 - p`. -/
theorem bernoulliBoolMeasure_real_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBoolMeasure p).real {false} = 1 - p := by
  dsimp [bernoulliBoolMeasure]
  rw [dite_eq_left ⟨hp0, hp1⟩]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
    (⟨p, ⟨hp0, hp1⟩⟩ : unitInterval) (measurableSet_singleton false) (by simp) rfl

/-- Sample configuration `(X, Z, W)` of vertex locations, Bernoulli edge states, and edge
weights on `Fin n`. -/
abbrev BRGGSample (n : ℕ) : Type :=
  (Fin n → Point2) × (EdgeIdx n → Bool) × (EdgeIdx n → ℝ)

/-- Canonical product probability measure on `BRGGSample n` with i.i.d. vertex locations `μX`,
i.i.d. `Bernoulli(p)` edge states, and i.i.d. edge weights `μW`. -/
noncomputable def brggMeasure (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ) :
    Measure (BRGGSample n) :=
  (Measure.pi fun _ : Fin n ↦ μX).prod
    ((Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p).prod
      (Measure.pi fun _ : EdgeIdx n ↦ μW))

/-- Unfolding lemma for `brggMeasure`. -/
theorem brggMeasure_def (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ) :
    brggMeasure n p μX μW =
      (Measure.pi fun _ : Fin n ↦ μX).prod
        ((Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p).prod
          (Measure.pi fun _ : EdgeIdx n ↦ μW)) :=
  rfl

/-- `brggMeasure n p μX μW` is a probability measure whenever `μX` and `μW` are. -/
instance instIsProbabilityMeasureBrggMeasure (n : ℕ) (p : ℝ) (μX : Measure Point2)
    (μW : Measure ℝ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μW] :
    IsProbabilityMeasure (brggMeasure n p μX μW) := by
  dsimp [brggMeasure]
  infer_instance

/-- The Bernoulli Random Geometric Graph `G(r)` on `Fin n` with adjacency `(u, v)` iff `u ≠ v`,
`dist (X u) (X v) < r`, and `Z s(u, v) = true`. -/
def brggGraph {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ huv : u ≠ v, dist (X u) (X v) < r ∧
    Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true
  symm := ⟨fun u v ⟨huv, hd, hz⟩ ↦ by
    refine ⟨huv.symm, ?_, ?_⟩
    · rw [_root_.dist_comm]; exact hd
    · have heq : (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr huv.symm⟩ : EdgeIdx n) =
          ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ := Subtype.ext Sym2.eq_swap
      rwa [heq]⟩
  loopless := ⟨fun u ⟨huu, _⟩ ↦ huu rfl⟩

/-- Unfolding lemma for `brggGraph`. -/
theorem brggGraph_def {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool) :
    brggGraph r X Z =
      { Adj := fun u v ↦ ∃ huv : u ≠ v, dist (X u) (X v) < r ∧
          Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true
        symm := ⟨fun u v ⟨huv, hd, hz⟩ ↦ by
          refine ⟨huv.symm, ?_, ?_⟩
          · rw [_root_.dist_comm]; exact hd
          · have heq : (⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr huv.symm⟩ : EdgeIdx n) =
                ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ := Subtype.ext Sym2.eq_swap
            rwa [heq]⟩
        loopless := ⟨fun u ⟨huu, _⟩ ↦ huu rfl⟩ } :=
  rfl

/-- Adjacency characterization for `brggGraph`. -/
@[simp, grind =]
theorem brggGraph_adj {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool) (u v : Fin n) :
    (brggGraph r X Z).Adj u v ↔
      ∃ huv : u ≠ v, dist (X u) (X v) < r ∧
        Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true :=
  Iff.rfl

/-- Adjacency characterization for `brggGraph` on distinct vertices. -/
theorem brggGraph_adj_of_ne {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    {u v : Fin n} (huv : u ≠ v) :
    (brggGraph r X Z).Adj u v ↔
      dist (X u) (X v) < r ∧ Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩

/-- Totalized symmetric edge weight on `Sym2 (Fin n)` extending `W : EdgeIdx n → ℝ` by `0` on the
diagonal. -/
def edgeWeight {n : ℕ} (W : EdgeIdx n → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  if h : ¬ e.IsDiag then W ⟨e, h⟩ else 0

/-- Unfolding lemma for `edgeWeight`. -/
theorem edgeWeight_def {n : ℕ} (W : EdgeIdx n → ℝ) (e : Sym2 (Fin n)) :
    edgeWeight W e = if h : ¬ e.IsDiag then W ⟨e, h⟩ else 0 :=
  rfl

/-- Evaluation of `edgeWeight W` on a non-diagonal edge `e : EdgeIdx n`. -/
@[simp, grind =]
theorem edgeWeight_coe {n : ℕ} (W : EdgeIdx n → ℝ) (e : EdgeIdx n) :
    edgeWeight W e.1 = W e := by
  dsimp [edgeWeight]
  rw [dite_eq_left e.2]

/-- Evaluation of `edgeWeight W` on `s(u, v)` for `u ≠ v`. -/
theorem edgeWeight_mk {n : ℕ} (W : EdgeIdx n → ℝ) {u v : Fin n} (huv : u ≠ v) :
    edgeWeight W s(u, v) = W ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ :=
  edgeWeight_coe W ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩

/-- Nonnegativity of `edgeWeight W` when all edge weights are nonnegative. -/
theorem edgeWeight_nonneg {n : ℕ} {W : EdgeIdx n → ℝ} (hW : ∀ e, 0 ≤ W e)
    (e : Sym2 (Fin n)) : 0 ≤ edgeWeight W e := by
  dsimp [edgeWeight]
  by_cases h : ¬ e.IsDiag
  · rw [dite_eq_left h]
    exact hW ⟨e, h⟩
  · rw [dite_eq_right h]

/-- Maximum weight `τ_n` of a spanning tree of a largest connected component of `brggGraph`. -/
noncomputable def maxTreeWeight {n : ℕ} (r : ℝ) (ω : BRGGSample n) : ℝ :=
  maxSpanningTreeWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2)

/-- Unfolding lemma for `maxTreeWeight`. -/
theorem maxTreeWeight_def {n : ℕ} (r : ℝ) (ω : BRGGSample n) :
    maxTreeWeight r ω = maxSpanningTreeWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2) :=
  rfl

/-- Induced subgraph `G(V)` obtained by deleting a set `Vdel` of vertices from `brggGraph`. -/
def vertexDeletedGraph {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (Vdel : Set (Fin n)) : SimpleGraph {v : Fin n // v ∉ Vdel} :=
  (brggGraph r X Z).induce {v : Fin n | v ∉ Vdel}

/-- Unfolding lemma for `vertexDeletedGraph`. -/
theorem vertexDeletedGraph_def {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (Vdel : Set (Fin n)) :
    vertexDeletedGraph r X Z Vdel = (brggGraph r X Z).induce {v : Fin n | v ∉ Vdel} :=
  rfl

/-- Adjacency characterization for `vertexDeletedGraph`. -/
@[simp, grind =]
theorem vertexDeletedGraph_adj {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (Vdel : Set (Fin n)) (u v : {v : Fin n // v ∉ Vdel}) :
    (vertexDeletedGraph r X Z Vdel).Adj u v ↔ (brggGraph r X Z).Adj u.1 v.1 :=
  Iff.rfl

/-- Induced subgraph `G_idx(V)` on vertices outside `Vdel` lying in grid cell `idx`. -/
def cellSubgraph {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k) (idx : Fin (k * k)) :
    SimpleGraph {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx} :=
  (brggGraph r X Z).induce {v : Fin n | v ∉ Vdel ∧ cellOf k hk (X v) = idx}

/-- Unfolding lemma for `cellSubgraph`. -/
theorem cellSubgraph_def {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k) (idx : Fin (k * k)) :
    cellSubgraph r X Z Vdel k hk idx =
      (brggGraph r X Z).induce {v : Fin n | v ∉ Vdel ∧ cellOf k hk (X v) = idx} :=
  rfl

/-- Adjacency characterization for `cellSubgraph`. -/
@[simp, grind =]
theorem cellSubgraph_adj {n : ℕ} (r : ℝ) (X : Fin n → Point2) (Z : EdgeIdx n → Bool)
    (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k) (idx : Fin (k * k))
    (u v : {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx}) :
    (cellSubgraph r X Z Vdel k hk idx).Adj u v ↔ (brggGraph r X Z).Adj u.1 v.1 :=
  Iff.rfl

/-- When all edge weights `W e` are nonnegative, `0 ≤ maxTreeWeight r ω`. -/
theorem maxTreeWeight_nonneg {n : ℕ} {r : ℝ} {ω : BRGGSample n} (hW : ∀ e, 0 ≤ ω.2.2 e) :
    0 ≤ maxTreeWeight r ω :=
  maxSpanningTreeWeight_nonneg fun e _ ↦ edgeWeight_nonneg hW e

/-- When all edge weights `W e` are nonnegative, `maxTreeWeight r ω` is at most the sum of
weights of all edges in `brggGraph r ω.1 ω.2.1`. -/
theorem maxTreeWeight_le_graphWeight {n : ℕ} {r : ℝ} {ω : BRGGSample n} (hW : ∀ e, 0 ≤ ω.2.2 e) :
    maxTreeWeight r ω ≤ graphWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2) :=
  maxSpanningTreeWeight_le_graphWeight fun e _ ↦ edgeWeight_nonneg hW e

/-- When all edge weights `W e` are nonnegative, `maxTreeWeight r ω ≤ ∑ e : EdgeIdx n, ω.2.2 e`. -/
theorem maxTreeWeight_le_sum_edgeWeight {n : ℕ} {r : ℝ} {ω : BRGGSample n}
    (hW : ∀ e, 0 ≤ ω.2.2 e) :
    maxTreeWeight r ω ≤ ∑ e : EdgeIdx n, ω.2.2 e := by
  have h1 := maxTreeWeight_le_graphWeight (r := r) hW
  have h2 : graphWeight (brggGraph r ω.1 ω.2.1) (edgeWeight ω.2.2) ≤
      graphWeight (⊤ : SimpleGraph (Fin n)) (edgeWeight ω.2.2) :=
    graphWeight_le_of_le le_top fun e _ ↦ edgeWeight_nonneg hW e
  have htop : graphWeight (⊤ : SimpleGraph (Fin n)) (edgeWeight ω.2.2) =
      ∑ e : EdgeIdx n, ω.2.2 e := by
    classical
    rw [graphWeight_eq_sum_edgeFinset, SimpleGraph.edgeFinset_top]
    symm
    refine Finset.sum_bij (fun (e : EdgeIdx n) _ ↦ e.1)
      (fun e _ ↦ Set.mem_toFinset.mpr e.2)
      (fun e₁ _ e₂ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, Set.mem_toFinset.mp he⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ ↦ ?_)
    simp [edgeWeight, e.2]
  linarith

end BRGGDefinitions

end Papers.arxiv_2608_08529

end
