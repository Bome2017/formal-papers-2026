module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.ParabolicPotentials

import TauCeti.Topology.MetricSpace.Holder

/-!
# Comparison of Euclidean and Parabolic Metrics, Diameters, and Hausdorff Dimensions

Covering infimum characterization of parabolic Hausdorff dimension, small-scale comparison of
Euclidean and parabolic distances and diameters, and ambient comparison inequalities between
Euclidean Hausdorff dimension `dimH` and parabolic Hausdorff dimension `parabolicDim` on
$\mathbb{P}^n$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.parabolicDim_eq_iInf_covering`: covering-sum infimum formula for
  `parabolicDim`.
- `Papers.arxiv_2606_27191.norm_le_parabolicNorm_of_parabolicNorm_le_one`,
  `Papers.arxiv_2606_27191.norm_le_parabolicNorm_of_le_one`,
  `Papers.arxiv_2606_27191.norm_le_parabolicNorm_of_lt_one`,
  `Papers.arxiv_2606_27191.parabolicNorm_le_two_mul_sqrt_norm`,
  `Papers.arxiv_2606_27191.isBounded_toParabolic_image_iff`,
  `Papers.arxiv_2606_27191.diam_le_parabolicDiam`,
  `Papers.arxiv_2606_27191.parabolicDiam_le_two_mul_sqrt_diam`: small-scale metric and diameter
  comparisons between Euclidean and parabolic distances.
- `Papers.arxiv_2606_27191.dimH_le_parabolicDim`,
  `Papers.arxiv_2606_27191.parabolicDim_le_two_mul_dimH`,
  `Papers.arxiv_2606_27191.parabolicDim_le_dimH_add_one`,
  `Papers.arxiv_2606_27191.two_mul_dimH_le_parabolicDim_add`,
  `Papers.arxiv_2606_27191.two_mul_dimH_sub_le_parabolicDim`: ambient comparison inequalities
  between `dimH` and `parabolicDim`.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 2 (`lines 224–225`): covering infimum formula for parabolic Hausdorff dimension.
  - Section 3 (`\label{dimcomp}`, `lines 341–363`): `\eqref{distcomp}`, `\eqref{comp1}`,
    `\eqref{comp2}`, and `\eqref{comp3}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private lemma le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

/-! ### 1. Covering Infimum Formula for Parabolic Hausdorff Dimension -/

section CoveringFormula

private lemma hausdorffMeasure_toParabolic_eq_zero_iff_covering {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) {s : ℝ} (hs : 0 < s) :
    μH[s] (toParabolic n '' A) = 0 ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))),
          A ⊆ ⋃ i, B i ∧ ∑' i, parabolicEDiam (B i) ^ s < ENNReal.ofReal ε := by
  constructor
  · intro h0 ε hε
    have hle : (⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : toParabolic n '' A ⊆ ⋃ i, t i)
        (_ : ∀ i, ediam (t i) ≤ 1), ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ s) <
          ENNReal.ofReal ε := by
      have h1 : (⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : toParabolic n '' A ⊆ ⋃ i, t i)
          (_ : ∀ i, ediam (t i) ≤ 1), ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ s) ≤
            μH[s] (toParabolic n '' A) := by
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
          ⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : toParabolic n '' A ⊆ ⋃ i, t i)
            (_ : ∀ i, ediam (t i) ≤ r), ∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ s)
          1 zero_lt_one
      exact h1.trans_lt (by rw [h0]; exact ENNReal.ofReal_pos.mpr hε)
    rcases iInf_lt_iff.mp hle with ⟨t, hle⟩
    rcases iInf_lt_iff.mp hle with ⟨ht_cov, hle⟩
    rcases iInf_lt_iff.mp hle with ⟨_, ht_sum⟩
    refine ⟨fun i ↦ (toParabolic n).symm '' t i, ?_, ?_⟩
    · intro p hp
      rcases mem_iUnion.mp (ht_cov (mem_image_of_mem _ hp)) with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨i, toParabolic n p, hi, (toParabolic n).left_inv p⟩
    · have heq : ∀ i, parabolicEDiam ((toParabolic n).symm '' t i) ^ s =
          ⨆ _ : (t i).Nonempty, ediam (t i) ^ s := fun i ↦ by
        have himg : toParabolic n '' ((toParabolic n).symm '' t i) = t i :=
          (toParabolic n).right_inv.image_image (t i)
        rw [parabolicEDiam_def, himg]
        rcases (t i).eq_empty_or_nonempty with he | hne
        · simp [he, ENNReal.zero_rpow_of_pos hs]
        · simp [hne]
      simpa only [heq] using ht_sum
  · intro hcov
    rw [Measure.hausdorffMeasure_apply, ← nonpos_iff_eq_zero]
    refine iSup₂_le fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    let r₀ : ℝ := if r = ⊤ then 1 else min 1 r.toReal
    have hr₀_pos : 0 < r₀ := by
      dsimp only [r₀]; split_ifs with htop
      exacts [zero_lt_one, lt_min zero_lt_one (ENNReal.toReal_pos hr.ne' htop)]
    have hr₀_le : ENNReal.ofReal r₀ ≤ r := by
      dsimp only [r₀]; split_ifs with htop
      exacts [htop ▸ le_top,
        (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal htop)]
    let δ : ℝ := min (η : ℝ) (r₀ ^ s)
    obtain ⟨B, hB_cov, hB_sum⟩ :=
      hcov δ (lt_min (NNReal.coe_pos.mpr hη) (Real.rpow_pos_of_pos hr₀_pos s))
    let t : ℕ → Set (ParabolicSpace n) := fun i ↦ toParabolic n '' B i
    have ht_cov : toParabolic n '' A ⊆ ⋃ i, t i := image_iUnion ▸ image_mono hB_cov
    have ht_diam : ∀ i, ediam (t i) ≤ r := fun i ↦ by
      have hi : ediam (t i) ^ s ≤ ENNReal.ofReal (r₀ ^ s) :=
        (congrArg (· ^ s) (parabolicEDiam_def (B i)).symm).le.trans <|
          (le_tsum (fun j ↦ parabolicEDiam (B j) ^ s) i).trans <|
            hB_sum.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      have h1 : (ediam (t i) ^ s) ^ s⁻¹ ≤ (ENNReal.ofReal r₀ ^ s) ^ s⁻¹ := by
        rw [← ENNReal.ofReal_rpow_of_pos hr₀_pos] at hi
        exact ENNReal.rpow_le_rpow hi (inv_nonneg.mpr hs.le)
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one,
        ENNReal.rpow_one] at h1
      exact h1.trans hr₀_le
    refine (iInf₂_le t ht_cov).trans ((iInf_le _ ht_diam).trans ?_)
    calc (∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ s)
        ≤ ∑' i, parabolicEDiam (B i) ^ s :=
          tsum_le_tsum fun i ↦ iSup_le fun _ ↦
            le_of_eq (congrArg (· ^ s) (parabolicEDiam_def (B i)).symm)
      _ ≤ ENNReal.ofReal δ := hB_sum.le
      _ ≤ (0 : ℝ≥0∞) + η := by
          rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (min_le_left (η : ℝ) (r₀ ^ s))

/-- Covering infimum formula for parabolic Hausdorff dimension: `parabolicDim A` equals the
infimum over all positive exponents $s > 0$ for which $A$ admits countable coverings of
arbitrarily small $s$-dimensional parabolic diameter sum. -/
theorem parabolicDim_eq_iInf_covering {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A =
      ⨅ (s : {s : ℝ // 0 < s})
        (_ : ∀ ε : ℝ, 0 < ε →
          ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))),
            A ⊆ ⋃ i, B i ∧ ∑' i, parabolicEDiam (B i) ^ s.1 < ENNReal.ofReal ε),
        ENNReal.ofReal s.1 := by
  rw [parabolicDim_def, dimH_eq_iInf]
  refine le_antisymm (le_iInf₂ fun s hs ↦ ?_) ?_
  · let d : ℝ≥0 := ⟨s.1, s.2.le⟩
    have hd0 := (hausdorffMeasure_toParabolic_eq_zero_iff_covering A s.2).mpr hs
    rw [ENNReal.ofReal_eq_coe_nnreal s.2.le]
    exact iInf₂_le d hd0
  · by_cases htop : (⨅ (d : ℝ≥0) (_ : μH[d] (toParabolic n '' A) = 0), (d : ℝ≥0∞)) = ⊤
    · exact htop ▸ le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set D := ⨅ (d : ℝ≥0) (_ : μH[d] (toParabolic n '' A) = 0), (d : ℝ≥0∞)
    have hlt : dimH (toParabolic n '' A) < ((D.toNNReal + ε : ℝ≥0) : ℝ≥0∞) := by
      rw [dimH_eq_iInf]
      change D < (D.toNNReal : ℝ≥0∞) + (ε : ℝ≥0∞)
      rw [ENNReal.coe_toNNReal htop]
      exact ENNReal.lt_add_right htop (ENNReal.coe_ne_zero.mpr hε.ne')
    let s : {s : ℝ // 0 < s} :=
      ⟨((D.toNNReal + ε : ℝ≥0) : ℝ), add_pos_of_nonneg_of_pos D.toNNReal.coe_nonneg hε⟩
    have hcov := (hausdorffMeasure_toParabolic_eq_zero_iff_covering A s.2).mp
      (hausdorffMeasure_of_dimH_lt hlt)
    refine (iInf₂_le s hcov).trans ?_
    simp [s, ENNReal.ofReal_add, ENNReal.coe_toNNReal htop]

end CoveringFormula

/-! ### 2. Small-Scale Metric and Diameter Comparisons -/

section MetricComparison

/-- When `parabolicNorm p ≤ 1`, the Euclidean norm `‖p‖` is bounded above by `parabolicNorm p`. -/
theorem norm_le_parabolicNorm_of_parabolicNorm_le_one {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : parabolicNorm p ≤ 1) :
    ‖p‖ ≤ parabolicNorm p := by
  have ht1 : |timePart p| ≤ 1 := by
    have := abs_timePart_le_parabolicNorm_sq p
    nlinarith [parabolicNorm_nonneg p]
  have ht_sq : (timePart p) ^ 2 ≤ |timePart p| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (timePart p)]
  refine le_of_sq_le_sq' (parabolicNorm_nonneg p) ?_
  rw [norm_sq_eq_spatial_add_time, parabolicNorm_sq]
  linarith

/-- When `‖p‖ ≤ 1`, the Euclidean norm `‖p‖` is bounded above by `parabolicNorm p`. -/
theorem norm_le_parabolicNorm_of_le_one {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ ≤ 1) :
    ‖p‖ ≤ parabolicNorm p := by
  have ht1 : |timePart p| ≤ 1 := (abs_timePart_le p).trans hp
  have ht_sq : (timePart p) ^ 2 ≤ |timePart p| := by
    rw [← sq_abs]; nlinarith [abs_nonneg (timePart p)]
  refine le_of_sq_le_sq' (parabolicNorm_nonneg p) ?_
  rw [norm_sq_eq_spatial_add_time, parabolicNorm_sq]
  linarith

/-- When `‖p‖ < 1`, the Euclidean norm `‖p‖` is bounded above by `parabolicNorm p`. -/
theorem norm_le_parabolicNorm_of_lt_one {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ < 1) :
    ‖p‖ ≤ parabolicNorm p :=
  norm_le_parabolicNorm_of_le_one hp.le

/-- When `‖p‖ ≤ 1`, the parabolic norm `parabolicNorm p` is at most `2 * √‖p‖`. -/
theorem parabolicNorm_le_two_mul_sqrt_norm {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ ≤ 1) :
    parabolicNorm p ≤ 2 * √‖p‖ := by
  have hx1 : ‖spatialPart p‖ ≤ 1 := (norm_spatialPart_le p).trans hp
  have hx_sq : ‖spatialPart p‖ ^ 2 ≤ ‖p‖ := by
    nlinarith [norm_spatialPart_le p, norm_nonneg (spatialPart p)]
  refine le_of_sq_le_sq' (by positivity) ?_
  rw [parabolicNorm_sq, mul_pow, Real.sq_sqrt (norm_nonneg p)]
  nlinarith [abs_timePart_le p]

/-- Boundedness in `ParabolicSpace n` is equivalent to Euclidean boundedness. -/
theorem isBounded_toParabolic_image_iff {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Bornology.IsBounded (toParabolic n '' A) ↔ Bornology.IsBounded A := by
  simp only [Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    let D : ℝ := max C 0
    refine ⟨D + D ^ 2, fun p hp q hq ↦ ?_⟩
    have hpq : parabolicNorm (p - q) ≤ D := by
      have := hC (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      exact (dist_toParabolic p q ▸ this).trans (le_max_left _ _)
    have hx2 : ‖spatialPart (p - q)‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_spatialPart_le_parabolicNorm _).trans hpq) 2
    have ht2 : (timePart (p - q)) ^ 2 ≤ (D ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_timePart_le_parabolicNorm_sq _).trans
          (pow_le_pow_left₀ (parabolicNorm_nonneg _) hpq 2)) 2
    rw [dist_eq_norm]
    refine le_of_sq_le_sq' (by dsimp [D]; positivity) ?_
    rw [norm_sq_eq_spatial_add_time]
    have hD0 : 0 ≤ D := le_max_right _ _
    nlinarith
  · rintro ⟨C, hC⟩
    let D : ℝ := max C 0
    refine ⟨D + 1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [dist_toParabolic]
    have hpq : ‖p - q‖ ≤ D := (dist_eq_norm p q ▸ hC hp hq).trans (le_max_left _ _)
    have hx2 : ‖spatialPart (p - q)‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_spatialPart_le _).trans hpq) 2
    refine le_of_sq_le_sq' (by dsimp [D]; positivity) ?_
    rw [parabolicNorm_sq]
    nlinarith [(abs_timePart_le _).trans hpq, le_max_right C 0]

/-- For any bounded subset $A \subseteq \mathbb{P}^n$ with `parabolicDiam A < 1`, the Euclidean
diameter `Metric.diam A` is bounded above by `parabolicDiam A`. -/
theorem diam_le_parabolicDiam {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hbdd : Bornology.IsBounded A) (hd : parabolicDiam A < 1) :
    Metric.diam A ≤ parabolicDiam A := by
  have hpbdd := (isBounded_toParabolic_image_iff A).mpr hbdd
  refine Metric.diam_le_of_forall_dist_le (parabolicDiam_nonneg A) fun p hp q hq ↦ ?_
  have hpq : parabolicNorm (p - q) ≤ parabolicDiam A := by
    rw [← dist_toParabolic, parabolicDiam_def]
    exact Metric.dist_le_diam_of_mem hpbdd (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  rw [dist_eq_norm]
  exact (norm_le_parabolicNorm_of_parabolicNorm_le_one (hpq.trans hd.le)).trans hpq

/-- For any bounded subset $A \subseteq \mathbb{P}^n$ with `parabolicDiam A < 1`, the parabolic
diameter `parabolicDiam A` is at most `2 * √(Metric.diam A)`. -/
theorem parabolicDiam_le_two_mul_sqrt_diam {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hbdd : Bornology.IsBounded A) (hd : parabolicDiam A < 1) :
    parabolicDiam A ≤ 2 * √(Metric.diam A) := by
  have hpbdd := (isBounded_toParabolic_image_iff A).mpr hbdd
  rw [parabolicDiam_def]
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [dist_toParabolic]
  have hpq_par : parabolicNorm (p - q) ≤ parabolicDiam A := by
    rw [← dist_toParabolic, parabolicDiam_def]
    exact Metric.dist_le_diam_of_mem hpbdd (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  have hpq_euc : ‖p - q‖ ≤ 1 :=
    (norm_le_parabolicNorm_of_parabolicNorm_le_one (hpq_par.trans hd.le)).trans
      (hpq_par.trans hd.le)
  have hpq_diam : ‖p - q‖ ≤ Metric.diam A :=
    dist_eq_norm p q ▸ Metric.dist_le_diam_of_mem hbdd hp hq
  exact (parabolicNorm_le_two_mul_sqrt_norm hpq_euc).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpq_diam) zero_le_two)

end MetricComparison

/-! ### 3. Euclidean and Parabolic Hausdorff Dimension Comparisons -/

section DimensionComparison

/-- Euclidean Hausdorff dimension is bounded above by parabolic Hausdorff dimension for every
subset $A \subseteq \mathbb{P}^n$. -/
theorem dimH_le_parabolicDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    dimH A ≤ parabolicDim A := by
  rw [parabolicDim_def]
  have himg : (toParabolic n).symm '' (toParabolic n '' A) = A :=
    (toParabolic n).left_inv.image_image A
  conv_lhs => rw [← himg]
  refine dimH_image_le_of_locally_lipschitzOn (f := (toParabolic n).symm)
      (s := toParabolic n '' A) fun x _ ↦
    ⟨1, Metric.ball x (1 / 2 : ℝ) ∩ (toParabolic n '' A),
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)))
        self_mem_nhdsWithin, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  simp only [NNReal.coe_one, one_mul, toParabolic_symm_apply, dist_eq_norm,
    dist_parabolicSpace_def]
  refine norm_le_parabolicNorm_of_parabolicNorm_le_one ?_
  rw [← dist_parabolicSpace_def]
  linarith [dist_triangle_right y z x, Metric.mem_ball.mp hy.1, Metric.mem_ball.mp hz.1]

/-- Parabolic Hausdorff dimension is at most twice the Euclidean Hausdorff dimension for every
subset $A \subseteq \mathbb{P}^n$. -/
theorem parabolicDim_le_two_mul_dimH {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A ≤ 2 * dimH A := by
  rw [parabolicDim_def]
  have hle : dimH (toParabolic n '' A) ≤ dimH A / ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine dimH_image_le_of_locally_holder_on (f := toParabolic n) (s := A) (r := 1 / 2)
      (by norm_num) fun x _ ↦
      ⟨2, Metric.ball x (1 / 2 : ℝ) ∩ A,
        inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)))
          self_mem_nhdsWithin, ?_⟩
    rw [holderOnWith_iff_dist_le]
    intro y hy z hz
    simp only [dist_toParabolic, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_div, dist_eq_norm,
      ← Real.sqrt_eq_rpow]
    refine parabolicNorm_le_two_mul_sqrt_norm ?_
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y z x, Metric.mem_ball.mp hy.1, Metric.mem_ball.mp hz.1]
  refine hle.trans_eq ?_
  have hinv : (((1 / 2 : ℝ≥0) : ℝ≥0∞))⁻¹ = 2 := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat,
      ENNReal.inv_div (Or.inl ENNReal.ofNat_ne_top) (Or.inl two_ne_zero), div_one]
  rw [div_eq_mul_inv, hinv, mul_comm]

private def intervalSlice (r : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (-r + (j : ℝ) * r ^ 2) (-r + ((j : ℝ) + 1) * r ^ 2)

private lemma exists_mem_intervalSlice {r : ℝ} (hr0 : 0 < r) {u : ℝ} (hu : |u| ≤ r) :
    ∃ j : Fin (⌊2 / r⌋₊ + 1), u ∈ intervalSlice r j.1 := by
  have hu_lo : 0 ≤ u + r := by linarith [(abs_le.mp hu).1]
  have hu_hi : u + r ≤ 2 * r := by linarith [(abs_le.mp hu).2]
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hdiv_nonneg : 0 ≤ (u + r) / r ^ 2 := div_nonneg hu_lo hr2_pos.le
  have hdiv_lt : (u + r) / r ^ 2 < ((⌊2 / r⌋₊ + 1 : ℕ) : ℝ) := by
    have hle : (u + r) / r ^ 2 ≤ 2 / r :=
      (div_le_div_of_nonneg_right hu_hi hr2_pos.le).trans_eq (by field_simp)
    exact hle.trans_lt (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (2 / r))
  refine ⟨⟨⌊(u + r) / r ^ 2⌋₊, (Nat.floor_lt hdiv_nonneg).mpr hdiv_lt⟩, ?_, ?_⟩
  · linarith [(le_div_iff₀ hr2_pos).mp (Nat.floor_le hdiv_nonneg)]
  · linarith [(div_le_iff₀ hr2_pos).mp (Nat.lt_floor_add_one ((u + r) / r ^ 2)).le]

private lemma abs_sub_le_of_mem_intervalSlice {r : ℝ} {j : ℕ} {u v : ℝ}
    (hu : u ∈ intervalSlice r j) (hv : v ∈ intervalSlice r j) :
    |u - v| ≤ r ^ 2 :=
  abs_sub_le_iff.mpr ⟨by linarith [hu.2, hv.1], by linarith [hv.2, hu.1]⟩

private lemma card_intervalSlice_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ((⌊2 / r⌋₊ + 1 : ℕ) : ℝ) ≤ 3 / r := by
  have hfloor : (⌊2 / r⌋₊ : ℝ) ≤ 2 / r := Nat.floor_le (by positivity)
  have hone : (1 : ℝ) ≤ 1 / r := (le_div_iff₀ hr0).mpr (by linarith)
  have hsum : 2 / r + 1 / r = 3 / r := by ring
  rw [Nat.cast_add, Nat.cast_one]
  linarith

private lemma rpow_add_le_mul_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (a + b) ^ s
      ≤ (2 * max a b) ^ s := Real.rpow_le_rpow (add_nonneg ha hb) hmax hs.le
    _ = 2 ^ s * (max a b) ^ s := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ s * (a ^ s + b ^ s) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha s]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb s]

/-- General Hausdorff-null transfer under small-scale finite subdivisions. -/
private lemma hausdorffMeasure_eq_zero_of_scale_refine
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} {T : Set Y} {s α C K p : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K) (hp : 0 < p)
    (f : X → Y) (hT : T ⊆ f '' S) (hH0 : μH[s] S = 0)
    (hrefine : ∀ (E : Set X) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ E, ∀ y ∈ E, dist x y ≤ r) →
      ∃ (ι : Type) (_ : Fintype ι) (P : ι → Set Y),
        (f '' E ⊆ ⋃ j, P j) ∧
        (∀ j, ediam (P j) ≤ ENNReal.ofReal (C * r ^ p)) ∧
        (∑ j, ediam (P j) ^ α) ≤ ENNReal.ofReal (K * r ^ s)) :
    μH[α] T = 0 := by
  have hcov_k : ∀ k : ℕ, ∃ B : ℕ → Set X, (S ⊆ ⋃ i, B i) ∧
      (∀ i, ediam (B i) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))) ∧
      (∑' i, ediam (B i) ^ s) < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    let δ : ℝ := (1 / 2 : ℝ) ^ (k + 2)
    have h1 : (⨅ (B : ℕ → Set X) (_ : S ⊆ ⋃ i, B i)
        (_ : ∀ i, ediam (B i) ≤ ENNReal.ofReal δ),
          ∑' i, ⨆ _ : (B i).Nonempty, ediam (B i) ^ s) < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      calc _ ≤ μH[s] S := by
              rw [Measure.hausdorffMeasure_apply]
              exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦
                ⨅ (B : ℕ → Set X) (_ : S ⊆ ⋃ i, B i) (_ : ∀ i, ediam (B i) ≤ r),
                  ∑' i, ⨆ _ : (B i).Nonempty, ediam (B i) ^ s)
                (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr (by positivity))
        _ < ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
              rw [hH0]; exact ENNReal.ofReal_pos.mpr (by positivity)
    rcases iInf_lt_iff.mp h1 with ⟨B, h1⟩
    rcases iInf_lt_iff.mp h1 with ⟨hcov, h1⟩
    rcases iInf_lt_iff.mp h1 with ⟨hdiam, hsum⟩
    refine ⟨B, hcov, hdiam, ?_⟩
    have heq : ∀ i, (⨆ _ : (B i).Nonempty, ediam (B i) ^ s) = ediam (B i) ^ s := fun i ↦ by
      rcases (B i).eq_empty_or_nonempty with he | hne
      · simp [he, ENNReal.zero_rpow_of_pos hs]
      · simp [hne]
    simpa only [heq] using hsum
  choose B hB_cov hB_diam hB_sum using hcov_k
  let r : ℕ → ℕ → ℝ := fun k i ↦
    (ediam (B k i)).toReal + (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (i + 1)
  have hr_pos : ∀ k i, 0 < r k i := fun k i ↦ by dsimp only [r]; positivity
  have hr_le : ∀ k i, r k i ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k i ↦ by
    have hd : (ediam (B k i)).toReal ≤ (1 / 2 : ℝ) ^ (k + 2) := by
      have hnt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB_diam k i)
      exact ((ENNReal.toReal_le_toReal hnt ENNReal.ofReal_ne_top).mpr (hB_diam k i)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hi : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (Nat.succ_pos i)
    dsimp only [r]
    have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) / 2 := by ring
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)]
  have hB_dist : ∀ k i, ∀ x ∈ B k i, ∀ y ∈ B k i, dist x y ≤ r k i := fun k i x hx y hy ↦ by
    have hnt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB_diam k i)
    have h1 : edist x y ≤ ediam (B k i) := edist_le_ediam_of_mem hx hy
    rw [edist_dist] at h1
    have h2 : dist x y ≤ (ediam (B k i)).toReal := by
      rw [← ENNReal.toReal_ofReal dist_nonneg]
      exact ENNReal.toReal_mono hnt h1
    exact h2.trans (le_add_of_nonneg_right (by positivity))
  have hex_ref := fun k i ↦ hrefine (B k i) (r k i) (hr_pos k i)
    ((hr_le k i).trans (pow_le_one₀ (by norm_num) (by norm_num))) (hB_dist k i)
  choose ι instFintype P hP_cov hP_diam hP_sum using hex_ref
  let piece : ∀ k : ℕ, (Σ i : ℕ, ι k i) → Set Y := fun k ⟨i, j⟩ ↦ P k i j
  have hpiece_diam : ∀ k idx,
      ediam (piece k idx) ≤ ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ (k + 1)) ^ p) := by
    rintro k ⟨i, j⟩
    exact (hP_diam k i j).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr_pos k i).le (hr_le k i) hp.le) hC))
  have hpiece_cov : ∀ k, T ⊆ ⋃ idx, piece k idx := fun k y hy ↦ by
    rcases hT hy with ⟨x, hxS, rfl⟩
    rcases mem_iUnion.mp (hB_cov k hxS) with ⟨i, hxB⟩
    rcases mem_iUnion.mp (hP_cov k i (mem_image_of_mem f hxB)) with ⟨j, hj⟩
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hj⟩
  have hr_tend : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ (k + 1)) ^ p)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hp0 : Tendsto (fun k : ℕ ↦ C * ((1 / 2 : ℝ) ^ (k + 1)) ^ p) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)) ^ p) atTop (𝓝 0) := by
        rw [← Real.zero_rpow hp.ne']
        exact ((Real.continuous_rpow_const hp.le).tendsto 0).comp h0
      simpa using h1.const_mul C
    exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hp0
  have hle_lim := Measure.hausdorffMeasure_le_liminf_tsum α T _ hr_tend piece
    (Eventually.of_forall hpiece_diam) (Eventually.of_forall hpiece_cov)
  set C₀ : ℝ≥0∞ := ENNReal.ofReal (K * 2 ^ s)
  let q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ s)
  have hq_lt1 : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one (by norm_num) (by norm_num) hs)
  set G : ℝ≥0∞ := ∑' i : ℕ, q ^ (i + 1)
  have hG_top : G ≠ ⊤ := by
    have h1 : G = q * ∑' i : ℕ, q ^ i := by
      dsimp only [G]; simp_rw [pow_succ', ENNReal.tsum_mul_left]
    rw [h1, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq_lt1).ne')
  have hq_pow : ∀ m : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ s) = q ^ m := fun m ↦ by
    dsimp only [q]
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ s),
      ← Real.rpow_mul (by norm_num), mul_comm s, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsum_k : ∀ k : ℕ,
      (∑' idx : Σ i : ℕ, ι k i, ediam (piece k idx) ^ α) ≤
        C₀ * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) + q ^ (k + 2) * G) := fun k ↦ by
    rw [tsum_sigma']
    simp_rw [tsum_fintype]
    have hi : ∀ i : ℕ, (∑ j : ι k i, ediam (P k i j) ^ α) ≤
        C₀ * (ediam (B k i) ^ s + q ^ (k + 2) * q ^ (i + 1)) := fun i ↦ by
      refine (hP_sum k i).trans ?_
      have hreal : K * (r k i) ^ s ≤ (K * 2 ^ s) *
          ((ediam (B k i)).toReal ^ s +
            ((1 / 2 : ℝ) ^ (k + 2)) ^ s * ((1 / 2 : ℝ) ^ (i + 1)) ^ s) := by
        dsimp only [r]
        calc K * ((ediam (B k i)).toReal + (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (i + 1)) ^ s
            ≤ K * (2 ^ s * ((ediam (B k i)).toReal ^ s +
              ((1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ (i + 1)) ^ s)) :=
              mul_le_mul_of_nonneg_left
                (rpow_add_le_mul_add ENNReal.toReal_nonneg (by positivity) hs) hK
          _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      have hnt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB_diam k i)
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hK (by positivity))]
      change C₀ * ENNReal.ofReal ((ediam (B k i)).toReal ^ s +
        ((1 / 2 : ℝ) ^ (k + 2)) ^ s * ((1 / 2 : ℝ) ^ (i + 1)) ^ s) = _
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs.le,
        ENNReal.ofReal_toReal hnt, hq_pow (k + 2), hq_pow (i + 1)]
    calc (∑' i : ℕ, ∑ j : ι k i, ediam (P k i j) ^ α)
        ≤ ∑' i : ℕ, C₀ * (ediam (B k i) ^ s + q ^ (k + 2) * q ^ (i + 1)) := tsum_le_tsum hi
      _ = C₀ * ((∑' i : ℕ, ediam (B k i) ^ s) + q ^ (k + 2) * G) := by
          simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]; rfl
      _ ≤ C₀ * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) + q ^ (k + 2) * G) := by
          gcongr; exact (hB_sum k).le
  have hlim0 : Tendsto (fun k : ℕ ↦ C₀ * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) + q ^ (k + 2) * G))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have ht2 : Tendsto (fun k : ℕ ↦ q ^ (k + 2) * G) atTop (𝓝 0) := by
      have hq0 := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt1).comp
        (tendsto_add_atTop_nat 2)
      simpa using ENNReal.Tendsto.mul_const hq0 (Or.inr hG_top)
    have ht_add : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) + q ^ (k + 2) * G)
        atTop (𝓝 0) := by simpa using ht1.add ht2
    simpa using ENNReal.Tendsto.const_mul ht_add (Or.inr ENNReal.ofReal_ne_top)
  exact nonpos_iff_eq_zero.mp
    (hle_lim.trans ((liminf_le_liminf (Eventually.of_forall hsum_k)).trans_eq hlim0.liminf_eq))

/-- Parabolic Hausdorff dimension is at most `dimH A + 1` for every subset $A \subseteq
\mathbb{P}^n$. -/
theorem parabolicDim_le_dimH_add_one {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A ≤ dimH A + 1 := by
  have hfin : dimH A ≠ ⊤ := Real.dimH_ne_top A
  rw [parabolicDim_def]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set d₀ : ℝ≥0 := (dimH A).toNNReal
  let s : ℝ≥0 := d₀ + ε
  have hs_pos : 0 < (s : ℝ) := add_pos_of_nonneg_of_pos d₀.coe_nonneg hε
  have hdim_lt : dimH A < (s : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hfin]
    exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right d₀ hε)
  suffices hpar0 : μH[((s + 1 : ℝ≥0) : ℝ)] (toParabolic n '' A) = 0 by
    refine (dimH_le_of_hausdorffMeasure_ne_top (s := toParabolic n '' A)
      (d := s + 1) (hpar0 ▸ ENNReal.zero_ne_top)).trans_eq ?_
    dsimp only [s, d₀]; push_cast; rw [ENNReal.coe_toNNReal hfin]; abel
  refine hausdorffMeasure_eq_zero_of_scale_refine (C := 3) (K := (3 : ℝ) ^ ((s : ℝ) + 2))
    (p := 1) hs_pos (by norm_num) (by positivity) zero_lt_one (toParabolic n) Subset.rfl
    (hausdorffMeasure_of_dimH_lt hdim_lt) fun E r hr0 hr1 hEdist ↦ ?_
  let N : ℕ := ⌊2 / r⌋₊ + 1
  rcases E.eq_empty_or_nonempty with rfl | hne
  · refine ⟨Unit, inferInstance, fun _ ↦ ∅, by simp, fun _ ↦ by simp, ?_⟩
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    simp [ENNReal.zero_rpow_of_pos hs1]
  let P : Fin N → Set (ParabolicSpace n) := fun j ↦
    toParabolic n '' {p ∈ E | timePart p - timePart hne.some ∈ intervalSlice r j.1}
  have hP_diam : ∀ j : Fin N, ediam (P j) ≤ ENNReal.ofReal (3 * r ^ (1 : ℝ)) := fun j ↦ by
    rw [Real.rpow_one]
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro _ ⟨p, ⟨hpE, hpt⟩, rfl⟩ _ ⟨q, ⟨hqE, hqt⟩, rfl⟩
    rw [dist_toParabolic]
    refine le_of_sq_le_sq' (by positivity) ?_
    have hsp : ‖spatialPart (p - q)‖ ≤ 2 * r := by
      have hpq : ‖p - q‖ ≤ 2 * r := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_right p q hne.some, hEdist p hpE hne.some hne.some_mem,
          hEdist q hqE hne.some hne.some_mem]
      exact (norm_spatialPart_le _).trans hpq
    have htm : |timePart (p - q)| ≤ r ^ 2 := by
      have heq : timePart (p - q) =
          (timePart p - timePart hne.some) - (timePart q - timePart hne.some) := by
        rw [map_sub]; ring
      exact heq ▸ abs_sub_le_of_mem_intervalSlice hpt hqt
    rw [parabolicNorm_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsp 2]
  refine ⟨Fin N, inferInstance, P, ?_, hP_diam, ?_⟩
  · rintro _ ⟨p, hpE, rfl⟩
    have hp0 : |timePart p - timePart hne.some| ≤ r := by
      rw [← map_sub]
      exact (abs_timePart_le _).trans
        (dist_eq_norm p hne.some ▸ hEdist p hpE hne.some hne.some_mem)
    obtain ⟨j, hj⟩ := exists_mem_intervalSlice hr0 hp0
    exact mem_iUnion.mpr ⟨j, mem_image_of_mem _ ⟨hpE, hj⟩⟩
  · calc (∑ j : Fin N, ediam (P j) ^ ((s + 1 : ℝ≥0) : ℝ))
        ≤ ∑ _ : Fin N, (ENNReal.ofReal (3 * r)) ^ ((s : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          push_cast
          exact ENNReal.rpow_le_rpow (by simpa using hP_diam j) (by positivity)
      _ = ENNReal.ofReal ((N : ℝ) * (3 * r) ^ ((s : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((s : ℝ) + 2) * r ^ (s : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hN : (N : ℝ) ≤ 3 / r := card_intervalSlice_le hr0 hr1
          calc (N : ℝ) * (3 * r) ^ ((s : ℝ) + 1)
              ≤ (3 / r) * ((3 : ℝ) ^ ((s : ℝ) + 1) * (r ^ (s : ℝ) * r)) := by
                rw [Real.mul_rpow (by norm_num) hr0.le, Real.rpow_add hr0, Real.rpow_one]
                exact mul_le_mul_of_nonneg_right hN (by positivity)
            _ = ((3 : ℝ) ^ ((s : ℝ) + 1) * (3 : ℝ) ^ (1 : ℝ)) * r ^ (s : ℝ) := by
                rw [Real.rpow_one]; field_simp [hr0.ne']
            _ = (3 : ℝ) ^ ((s : ℝ) + 2) * r ^ (s : ℝ) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; ring_nf

/-- Twice the Euclidean Hausdorff dimension of any subset $A \subseteq \mathbb{P}^n$ is at most
`parabolicDim A + n`. -/
theorem two_mul_dimH_le_parabolicDim_add {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    2 * dimH A ≤ parabolicDim A + n := by
  by_cases htop : parabolicDim A = ⊤
  · rw [htop, top_add]; exact le_top
  suffices hdiv : dimH A ≤ (parabolicDim A + n) / 2 by
    calc 2 * dimH A = dimH A * 2 := mul_comm _ _
      _ ≤ ((parabolicDim A + n) / 2) * 2 := by gcongr
      _ = parabolicDim A + n := ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set d₀ : ℝ≥0 := (parabolicDim A).toNNReal
  let s : ℝ≥0 := d₀ + 2 * ε
  have hs_pos : 0 < (s : ℝ) :=
    add_pos_of_nonneg_of_pos d₀.coe_nonneg (NNReal.coe_pos.mpr (mul_pos zero_lt_two hε))
  have hdim_lt : dimH (toParabolic n '' A) < (s : ℝ≥0∞) := by
    rw [← parabolicDim_def, ← ENNReal.coe_toNNReal htop]
    exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right d₀ (mul_pos zero_lt_two hε))
  let α : ℝ≥0 := (s + n) / 2
  have hα_pos : 0 < (α : ℝ) := by dsimp only [α]; push_cast; positivity
  suffices heuc0 : μH[(α : ℝ)] A = 0 by
    refine (dimH_le_of_hausdorffMeasure_ne_top (s := A) (d := α)
      (heuc0 ▸ ENNReal.zero_ne_top)).trans_eq ?_
    dsimp only [α, s, d₀]
    push_cast
    rw [show ((parabolicDim A).toNNReal : ℝ≥0∞) + 2 * ε + n =
        (((parabolicDim A).toNNReal : ℝ≥0∞) + n) + 2 * ε by abel,
      ENNReal.add_div, mul_comm (2 : ℝ≥0∞) ε,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top, ENNReal.coe_toNNReal htop]
  have hsubA : A ⊆ (toParabolic n).symm '' (toParabolic n '' A) :=
    fun x hx ↦ ⟨toParabolic n x, mem_image_of_mem _ hx, (toParabolic n).left_inv x⟩
  refine hausdorffMeasure_eq_zero_of_scale_refine (C := (n : ℝ) + 2)
    (K := (3 : ℝ) ^ n * ((n : ℝ) + 2) ^ (α : ℝ)) (p := 2) hs_pos (by positivity) (by positivity)
    zero_lt_two (toParabolic n).symm hsubA (hausdorffMeasure_of_dimH_lt hdim_lt)
    fun E r hr0 hr1 hEdist ↦ ?_
  let N : ℕ := ⌊2 / r⌋₊ + 1
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Unit, inferInstance, fun _ ↦ ∅, by simp, fun _ ↦ by simp,
      by simp [ENNReal.zero_rpow_of_pos hα_pos]⟩
  let P : (Fin n → Fin N) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun g ↦
    {p : EuclideanSpace ℝ (Fin (n + 1)) | toParabolic n p ∈ E ∧
      ∀ ℓ : Fin n, (spatialPart (p - hne.some.toEuclid)).ofLp ℓ ∈ intervalSlice r (g ℓ).1}
  have hP_diam : ∀ g : Fin n → Fin N,
      ediam (P g) ≤ ENNReal.ofReal (((n : ℝ) + 2) * r ^ (2 : ℝ)) := fun g ↦ by
    rw [Real.rpow_ofNat]
    refine Metric.ediam_le_of_forall_dist_le fun p ⟨hpE, hpg⟩ q ⟨hqE, hqg⟩ ↦ ?_
    rw [dist_eq_norm]
    refine le_of_sq_le_sq' (by positivity) ?_
    have hp0 : parabolicNorm (p - hne.some.toEuclid) ≤ r := by
      have := hEdist (toParabolic n p) hpE hne.some hne.some_mem
      rwa [dist_parabolicSpace_def, toEuclid_toParabolic] at this
    have hq0 : parabolicNorm (q - hne.some.toEuclid) ≤ r := by
      have := hEdist (toParabolic n q) hqE hne.some hne.some_mem
      rwa [dist_parabolicSpace_def, toEuclid_toParabolic] at this
    have hsp_sq : ‖spatialPart (p - q)‖ ^ 2 ≤ (n : ℝ) * r ^ 4 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc (∑ ℓ : Fin n, ‖(spatialPart (p - q)).ofLp ℓ‖ ^ 2)
          ≤ ∑ _ : Fin n, (r ^ 2) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            rw [Real.norm_eq_abs]
            have hsub : (spatialPart (p - q)).ofLp ℓ =
                (spatialPart (p - hne.some.toEuclid)).ofLp ℓ -
                  (spatialPart (q - hne.some.toEuclid)).ofLp ℓ := by simp [spatialPart_apply]
            rw [hsub]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_sub_le_of_mem_intervalSlice (hpg ℓ) (hqg ℓ)) 2
        _ = (n : ℝ) * r ^ 4 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have htm_abs : |timePart (p - q)| ≤ 2 * r ^ 2 := by
      have hsub : timePart (p - q) =
          timePart (p - hne.some.toEuclid) - timePart (q - hne.some.toEuclid) := by
        rw [map_sub, map_sub, map_sub]; ring
      have ht1 := (abs_timePart_le_parabolicNorm_sq _).trans
        (pow_le_pow_left₀ (parabolicNorm_nonneg _) hp0 2)
      have ht2 := (abs_timePart_le_parabolicNorm_sq _).trans
        (pow_le_pow_left₀ (parabolicNorm_nonneg _) hq0 2)
      exact hsub ▸ (abs_sub _ _).trans (by linarith)
    have htm_sq : (timePart (p - q)) ^ 2 ≤ 4 * r ^ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) htm_abs 2
      rw [sq_abs] at h1; linarith
    rw [norm_sq_eq_spatial_add_time]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, pow_nonneg hr0.le 4]
  refine ⟨Fin n → Fin N, inferInstance, P, ?_, hP_diam, ?_⟩
  · rintro _ ⟨y, hyE, rfl⟩
    rw [toParabolic_symm_apply]
    have hy0 : parabolicNorm (y.toEuclid - hne.some.toEuclid) ≤ r := by
      have := hEdist y hyE hne.some hne.some_mem
      rwa [dist_parabolicSpace_def] at this
    have hex : ∀ ℓ : Fin n, ∃ j : Fin N,
        (spatialPart (y.toEuclid - hne.some.toEuclid)).ofLp ℓ ∈ intervalSlice r j.1 := fun ℓ ↦ by
      refine exists_mem_intervalSlice hr0 ?_
      calc |(spatialPart (y.toEuclid - hne.some.toEuclid)).ofLp ℓ|
          = ‖(spatialPart (y.toEuclid - hne.some.toEuclid)).ofLp ℓ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖spatialPart (y.toEuclid - hne.some.toEuclid)‖ := PiLp.norm_apply_le _ ℓ
        _ ≤ parabolicNorm (y.toEuclid - hne.some.toEuclid) := norm_spatialPart_le_parabolicNorm _
        _ ≤ r := hy0
    have hy_mem : toParabolic n y.toEuclid ∈ E := by
      rwa [← toParabolic_symm_apply, (toParabolic n).apply_symm_apply]
    exact mem_iUnion.mpr ⟨fun ℓ ↦ (hex ℓ).choose, hy_mem, fun ℓ ↦ (hex ℓ).choose_spec⟩
  · calc (∑ g : Fin n → Fin N, ediam (P g) ^ (α : ℝ))
        ≤ ∑ _ : Fin n → Fin N, (ENNReal.ofReal (((n : ℝ) + 2) * r ^ 2)) ^ (α : ℝ) :=
          Finset.sum_le_sum fun g _ ↦
            ENNReal.rpow_le_rpow (by simpa [Real.rpow_ofNat] using hP_diam g) hα_pos.le
      _ = ENNReal.ofReal (((N : ℝ) ^ n) * (((n : ℝ) + 2) * r ^ 2) ^ (α : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_rpow_of_pos (mul_pos (by positivity) (sq_pos_of_pos hr0)),
            ← ENNReal.ofReal_natCast, Nat.cast_pow, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (((3 : ℝ) ^ n * ((n : ℝ) + 2) ^ (α : ℝ)) * r ^ (s : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hNr : (N : ℝ) * r ≤ 3 :=
            (mul_le_mul_of_nonneg_right (card_intervalSlice_le hr0 hr1) hr0.le).trans_eq
              (div_mul_cancel₀ 3 hr0.ne')
          have hNr_pow : (N : ℝ) ^ n * r ^ n ≤ 3 ^ n :=
            mul_pow (N : ℝ) r n ▸ pow_le_pow_left₀ (by positivity) hNr n
          have h2α : 2 * (α : ℝ) = (s : ℝ) + n := by dsimp only [α]; push_cast; ring
          have hr2α : (((n : ℝ) + 2) * r ^ 2) ^ (α : ℝ) =
              ((n : ℝ) + 2) ^ (α : ℝ) * (r ^ n * r ^ (s : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 2,
              ← Real.rpow_mul hr0.le, Nat.cast_ofNat, h2α, Real.rpow_add hr0, Real.rpow_natCast,
              mul_comm (r ^ (s : ℝ))]
          rw [hr2α]
          calc (N : ℝ) ^ n * (((n : ℝ) + 2) ^ (α : ℝ) * (r ^ n * r ^ (s : ℝ)))
              = ((N : ℝ) ^ n * r ^ n) * (((n : ℝ) + 2) ^ (α : ℝ) * r ^ (s : ℝ)) := by ring
            _ ≤ 3 ^ n * (((n : ℝ) + 2) ^ (α : ℝ) * r ^ (s : ℝ)) :=
                mul_le_mul_of_nonneg_right hNr_pow (by positivity)
            _ = _ := by ring

/-- Lower bound `2 * dimH A - n ≤ parabolicDim A` for every subset $A \subseteq \mathbb{P}^n$. -/
theorem two_mul_dimH_sub_le_parabolicDim {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    2 * dimH A - n ≤ parabolicDim A :=
  tsub_le_iff_right.mpr (two_mul_dimH_le_parabolicDim_add A)

end DimensionComparison

end Papers.arxiv_2606_27191
