module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Guo Lu, Li Song,
   Feng Yang, Meixia Tao, Wenjun Zhang, "Joint Source-Channel-Generation Coding: From
   Distortion-oriented Reconstruction to Semantic-consistent Generation", arXiv:2601.12808 (v1),
   https://arxiv.org/abs/2601.12808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real

/-!
# Manifold Assumption and Kolmogorov Covering Numbers in JSCGC

Formalizes Assumption 1 and Lemma 1 of Section III.C of Wu et al., *Joint
Source-Channel-Generation Coding: From Distortion-oriented Reconstruction to Semantic-consistent
Generation* (`arXiv:2601.12808v1`), unconditionally under standard Lean axioms:

1. **Assumption 1** (`JSCGC-arxiv.tex`, lines 202–204): `AhlforsDataManifold` models a
   $d$-Ahlfors-regular embedded data manifold
   $\mathcal{M} \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;m)$ ($0 < d < m$)
   via `IsAhlforsRegularUpTo` with finite positive mass, normalized uniform probability measure
   `AhlforsDataManifold.uniformMeasure`, derived covering/packing constants, and an explicit
   ball-mass constant `AhlforsDataManifold.ballMassConst` bridging Ahlfors regularity directly
   to the Theorem 1 ball-mass bound. Witnessed by `coordUnitCubeManifold`.
2. **Lemma 1** (`\label{lemma:covering_number}`, Eq. 15, lines 206–213): first-principles
   lower/upper bounds for `Metric.coveringNumber` and `Metric.packingNumber` on any
   Ahlfors-regular set, yielding the exact Kolmogorov $\epsilon$-entropy limits $\to d$.

## Source correspondence

- `JSCGC-arxiv.tex`, Section III.C, lines 202–204 (Assumption 1):
  `AhlforsDataManifold`, `AhlforsDataManifold.uniformMeasure`,
  `AhlforsDataManifold.isProbabilityMeasure_uniformMeasure`,
  `AhlforsDataManifold.ballMassConst`, `AhlforsDataManifold.uniformMeasure_ball_le`,
  `AhlforsDataManifold.exists_uniformMeasure_ball_le`, `coordEmbed`, `coordUnitCubeManifold`.
- Lines 206–213 (`\label{lemma:covering_number}`, Lemma 1, Eq. 15): `kolmogorovBallCount`,
  `kolmogorovCapacityRatio`, `ahlfors_coveringNumber_ge`, `ahlfors_packingNumber_le`,
  `tendsto_kolmogorovCapacityRatio_coveringNumber`, `tendsto_kolmogorovCapacityRatio_packingNumber`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Real Set

namespace Papers.arxiv_2601_12808

/-! ### 1. Assumption 1: Ahlfors-regular low-dimensional data manifold in $\mathbb{R}^m$ -/

section ManifoldAssumption

/-- **Ahlfors-regular low-dimensional data manifold** (Section III.C, Assumption 1): a subset
$\mathcal{M} \subseteq \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;m)$ ($0 < d < m$)
equipped with an Ahlfors $d$-regular measure of finite positive total mass. -/
structure AhlforsDataManifold (m d : ℕ) where
  /-- Positive intrinsic dimension $0 < d$. -/
  dim_pos : 0 < d
  /-- Intrinsic dimension is strictly smaller than ambient dimension: $d < m$. -/
  dim_lt_ambient : d < m
  /-- Embedded data manifold $\mathcal{M} \subseteq \mathbb{R}^m$. -/
  manifold : Set (EuclideanSpace ℝ (Fin m))
  /-- Intrinsic volume measure on $\mathcal{M}$. -/
  measure : Measure (EuclideanSpace ℝ (Fin m))
  /-- Lower Ahlfors regularity constant $c_1 > 0$. -/
  c₁ : ℝ
  /-- Upper Ahlfors regularity constant $c_2 > 0$. -/
  c₂ : ℝ
  /-- Regularity scale horizon $R_0 > 0$. -/
  scale : ℝ≥0∞
  /-- Ahlfors $d$-regularity of `measure` on `manifold` up to `scale`. -/
  ahlfors : IsAhlforsRegularUpTo measure (d : ℝ) c₁ c₂ scale manifold
  /-- Positive total mass $0 < \mu(\mathcal{M})$. -/
  measure_pos : 0 < measure manifold
  /-- Finite total mass $\mu(\mathcal{M}) \neq \infty$. -/
  measure_ne_top : measure manifold ≠ ⊤

/-- Any `AhlforsDataManifold` is nonempty. -/
theorem AhlforsDataManifold.manifold_nonempty {m d : ℕ} (M : AhlforsDataManifold m d) :
    M.manifold.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact lt_irrefl 0 (by simpa [h] using M.measure_pos)

/-- Positivity of the real-valued total manifold volume $\mu_{\mathbb{R}}(\mathcal{M})$. -/
theorem AhlforsDataManifold.measureReal_pos {m d : ℕ} (M : AhlforsDataManifold m d) :
    0 < M.measure.real M.manifold :=
  ENNReal.toReal_pos M.measure_pos.ne' M.measure_ne_top

/-- Derived lower covering constant $C_{\mathrm{low}} = \mu_{\mathbb{R}}(\mathcal{M}) / c_2$. -/
def AhlforsDataManifold.lowerCoveringConst {m d : ℕ} (M : AhlforsDataManifold m d) : ℝ :=
  M.measure.real M.manifold / M.c₂

/-- Definitional unfolding of `AhlforsDataManifold.lowerCoveringConst`. -/
lemma AhlforsDataManifold.lowerCoveringConst_def {m d : ℕ} (M : AhlforsDataManifold m d) :
    M.lowerCoveringConst = M.measure.real M.manifold / M.c₂ := by rfl

/-- Positivity of `AhlforsDataManifold.lowerCoveringConst`. -/
theorem AhlforsDataManifold.lowerCoveringConst_pos {m d : ℕ} (M : AhlforsDataManifold m d) :
    0 < M.lowerCoveringConst :=
  div_pos M.measureReal_pos M.ahlfors.c₂_pos

/-- Derived upper packing constant $C_{\mathrm{up}} = 3^d \mu_{\mathbb{R}}(\mathcal{M}) / c_1$. -/
def AhlforsDataManifold.upperPackingConst {m d : ℕ} (M : AhlforsDataManifold m d) : ℝ :=
  (3 : ℝ) ^ (d : ℝ) * M.measure.real M.manifold / M.c₁

/-- Definitional unfolding of `AhlforsDataManifold.upperPackingConst`. -/
lemma AhlforsDataManifold.upperPackingConst_def {m d : ℕ} (M : AhlforsDataManifold m d) :
    M.upperPackingConst = (3 : ℝ) ^ (d : ℝ) * M.measure.real M.manifold / M.c₁ := by rfl

/-- Positivity of `AhlforsDataManifold.upperPackingConst`. -/
theorem AhlforsDataManifold.upperPackingConst_pos {m d : ℕ} (M : AhlforsDataManifold m d) :
    0 < M.upperPackingConst :=
  div_pos (mul_pos (rpow_pos_of_pos (by norm_num) _) M.measureReal_pos) M.ahlfors.c₁_pos

/-- Normalized **uniform probability measure** on an `AhlforsDataManifold`:
$\mu_{\mathrm{unif}}(A) = \mu(\mathcal{M})^{-1} \mu(A \cap \mathcal{M})$. -/
def AhlforsDataManifold.uniformMeasure {m d : ℕ} (M : AhlforsDataManifold m d) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  (M.measure M.manifold)⁻¹ • M.measure.restrict M.manifold

/-- Definitional unfolding of `AhlforsDataManifold.uniformMeasure`. -/
lemma AhlforsDataManifold.uniformMeasure_def {m d : ℕ} (M : AhlforsDataManifold m d) :
    M.uniformMeasure = (M.measure M.manifold)⁻¹ • M.measure.restrict M.manifold := by rfl

/-- The normalized uniform measure on an `AhlforsDataManifold` is a probability measure. -/
theorem AhlforsDataManifold.isProbabilityMeasure_uniformMeasure {m d : ℕ}
    (M : AhlforsDataManifold m d) : IsProbabilityMeasure M.uniformMeasure := by
  refine ⟨?_⟩
  rw [uniformMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel M.measure_pos.ne' M.measure_ne_top

/-- Explicit positive radius strictly below the Ahlfors regularity horizon `M.scale`. -/
def AhlforsDataManifold.regularityRadius {m d : ℕ} (M : AhlforsDataManifold m d) : ℝ :=
  if M.scale = ⊤ then 1 else M.scale.toReal / 2

/-- Definitional unfolding of `AhlforsDataManifold.regularityRadius`. -/
lemma AhlforsDataManifold.regularityRadius_def {m d : ℕ} (M : AhlforsDataManifold m d) :
    M.regularityRadius = if M.scale = ⊤ then 1 else M.scale.toReal / 2 := by rfl

/-- Positivity of `AhlforsDataManifold.regularityRadius`. -/
theorem AhlforsDataManifold.regularityRadius_pos {m d : ℕ} (M : AhlforsDataManifold m d) :
    0 < M.regularityRadius := by
  rw [regularityRadius_def]
  split_ifs with htop
  · exact zero_lt_one
  · exact half_pos (ENNReal.toReal_pos M.ahlfors.R₀_pos.ne' htop)

/-- `AhlforsDataManifold.regularityRadius` lies strictly below `M.scale`. -/
theorem AhlforsDataManifold.ofReal_regularityRadius_lt_scale {m d : ℕ}
    (M : AhlforsDataManifold m d) : ENNReal.ofReal M.regularityRadius < M.scale := by
  rw [regularityRadius_def]
  split_ifs with htop
  · rw [htop]; exact ENNReal.ofReal_lt_top
  · have hpos : 0 < M.scale.toReal := ENNReal.toReal_pos M.ahlfors.R₀_pos.ne' htop
    calc ENNReal.ofReal (M.scale.toReal / 2)
        < ENNReal.ofReal M.scale.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
      _ = M.scale := ENNReal.ofReal_toReal htop

/-- Explicit geometric constant $C_{\mathcal{M}} > 0$ depending solely on `M`, controlling the
uniform-measure mass of every Euclidean ball across all radii $r > 0$. -/
def AhlforsDataManifold.ballMassConst {m d : ℕ} (M : AhlforsDataManifold m d) : ℝ :=
  min (M.lowerCoveringConst / (2 : ℝ) ^ (d : ℝ)) ((M.regularityRadius / 2) ^ (d : ℝ))

/-- Definitional unfolding of `AhlforsDataManifold.ballMassConst`. -/
lemma AhlforsDataManifold.ballMassConst_def {m d : ℕ} (M : AhlforsDataManifold m d) :
    M.ballMassConst =
      min (M.lowerCoveringConst / (2 : ℝ) ^ (d : ℝ)) ((M.regularityRadius / 2) ^ (d : ℝ)) := by
  rfl

/-- Positivity of `AhlforsDataManifold.ballMassConst`. -/
theorem AhlforsDataManifold.ballMassConst_pos {m d : ℕ} (M : AhlforsDataManifold m d) :
    0 < M.ballMassConst := by
  rw [ballMassConst_def]
  exact lt_min
    (div_pos M.lowerCoveringConst_pos (rpow_pos_of_pos two_pos _))
    (rpow_pos_of_pos (half_pos M.regularityRadius_pos) _)

/-- **Direct geometric ball-mass bound on an `AhlforsDataManifold`**: for every center
$\hat{\mathbf{x}} \in \mathbb{R}^m$ and every radius $r > 0$,
$\mu_{\mathrm{unif}}(\mathcal{B}(\hat{\mathbf{x}}, r)) \le C_{\mathcal{M}}^{-1} r^d$. -/
theorem AhlforsDataManifold.uniformMeasure_ball_le {m d : ℕ} (M : AhlforsDataManifold m d)
    (xHat : EuclideanSpace ℝ (Fin m)) (r : ℝ) (hr : 0 < r) :
    M.uniformMeasure.real (Metric.ball xHat r) ≤ M.ballMassConst⁻¹ * r ^ (d : ℝ) := by
  have _ : IsProbabilityMeasure M.uniformMeasure := M.isProbabilityMeasure_uniformMeasure
  have hC_pos : 0 < M.ballMassConst := M.ballMassConst_pos
  by_cases hsmall : 2 * r < M.regularityRadius
  · by_cases hne : (M.manifold ∩ Metric.ball xHat r).Nonempty
    · obtain ⟨y, hyM, hyBall⟩ := hne
      have hsub : Metric.ball xHat r ⊆ Metric.closedBall y (2 * r) := by
        intro z hz
        rw [Metric.mem_closedBall]
        rw [Metric.mem_ball] at hyBall hz
        have htri : dist z y ≤ dist z xHat + dist xHat y := dist_triangle z xHat y
        rw [dist_comm xHat y] at htri
        linarith
      have h2r_pos : 0 < 2 * r := by linarith
      have h2r_lt : ENNReal.ofReal (2 * r) < M.scale :=
        (ENNReal.ofReal_le_ofReal hsmall.le).trans_lt M.ofReal_regularityRadius_lt_scale
      have hrest_le : (M.measure.restrict M.manifold) (Metric.ball xHat r) ≤
          ENNReal.ofReal (M.c₂ * (2 * r) ^ (d : ℝ)) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
        exact (measure_mono (Set.inter_subset_inter_right M.manifold hsub)).trans
          (M.ahlfors.measure_inter_closedBall_le hyM h2r_pos h2r_lt)
      have hrest_real : (M.measure.restrict M.manifold).real (Metric.ball xHat r) ≤
          M.c₂ * (2 * r) ^ (d : ℝ) :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrest_le).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg M.ahlfors.c₂_pos.le (rpow_nonneg h2r_pos.le _)))
      have hunif_real : M.uniformMeasure.real (Metric.ball xHat r) =
          (M.measure.real M.manifold)⁻¹ *
            (M.measure.restrict M.manifold).real (Metric.ball xHat r) := by
        rw [Measure.real, uniformMeasure_def, smul_apply, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real]
      have hinv_le : (M.lowerCoveringConst / (2 : ℝ) ^ (d : ℝ))⁻¹ ≤ M.ballMassConst⁻¹ :=
        inv_anti₀ hC_pos (M.ballMassConst_def ▸ min_le_left _ _)
      have halg : (M.measure.real M.manifold)⁻¹ * (M.c₂ * (2 * r) ^ (d : ℝ)) =
          (M.lowerCoveringConst / (2 : ℝ) ^ (d : ℝ))⁻¹ * r ^ (d : ℝ) := by
        rw [lowerCoveringConst_def, mul_rpow two_pos.le hr.le]
        have hM : M.measure.real M.manifold ≠ 0 := M.measureReal_pos.ne'
        have hc₂ : M.c₂ ≠ 0 := M.ahlfors.c₂_pos.ne'
        have h2d : (2 : ℝ) ^ (d : ℝ) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
        field_simp [hM, hc₂, h2d]
      calc M.uniformMeasure.real (Metric.ball xHat r)
          = (M.measure.real M.manifold)⁻¹ *
              (M.measure.restrict M.manifold).real (Metric.ball xHat r) := hunif_real
        _ ≤ (M.measure.real M.manifold)⁻¹ * (M.c₂ * (2 * r) ^ (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hrest_real (inv_nonneg.mpr M.measureReal_pos.le)
        _ = (M.lowerCoveringConst / (2 : ℝ) ^ (d : ℝ))⁻¹ * r ^ (d : ℝ) := halg
        _ ≤ M.ballMassConst⁻¹ * r ^ (d : ℝ) :=
            mul_le_mul_of_nonneg_right hinv_le (rpow_nonneg hr.le _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hzero : M.uniformMeasure.real (Metric.ball xHat r) = 0 := by
        rw [Measure.real, uniformMeasure_def, smul_apply, smul_eq_mul,
          Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm, hne,
          measure_empty, mul_zero, ENNReal.toReal_zero]
      rw [hzero]
      exact mul_nonneg (inv_nonneg.mpr hC_pos.le) (rpow_nonneg hr.le _)
  · have hge : M.regularityRadius / 2 ≤ r := by linarith
    have hpow : (M.regularityRadius / 2) ^ (d : ℝ) ≤ r ^ (d : ℝ) :=
      rpow_le_rpow (half_pos M.regularityRadius_pos).le hge (Nat.cast_nonneg d)
    have hCle : M.ballMassConst ≤ r ^ (d : ℝ) :=
      (M.ballMassConst_def ▸ min_le_right _ _).trans hpow
    have hone_le : 1 ≤ M.ballMassConst⁻¹ * r ^ (d : ℝ) := by
      calc (1 : ℝ) = M.ballMassConst⁻¹ * M.ballMassConst := (inv_mul_cancel₀ hC_pos.ne').symm
        _ ≤ M.ballMassConst⁻¹ * r ^ (d : ℝ) :=
          mul_le_mul_of_nonneg_left hCle (inv_nonneg.mpr hC_pos.le)
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hone_le

/-- Existential form of `AhlforsDataManifold.uniformMeasure_ball_le`: there exists a geometric
constant $C > 0$ depending only on `M` such that every radius-$r$ ball has uniform mass at most
$C^{-1} r^d$. -/
theorem AhlforsDataManifold.exists_uniformMeasure_ball_le {m d : ℕ}
    (M : AhlforsDataManifold m d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xHat : EuclideanSpace ℝ (Fin m)) (r : ℝ), 0 < r →
      M.uniformMeasure.real (Metric.ball xHat r) ≤ C⁻¹ * r ^ (d : ℝ) :=
  ⟨M.ballMassConst, M.ballMassConst_pos, M.uniformMeasure_ball_le⟩

/-- Canonical coordinate embedding $\mathbb{R}^d \hookrightarrow \mathbb{R}^m$ for $d < m$. -/
def coordEmbed {m d : ℕ} (_hdm : d < m) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if h : i.1 < d then u.ofLp ⟨i.1, h⟩ else 0

/-- Definitional unfolding of `coordEmbed`. -/
lemma coordEmbed_def {m d : ℕ} (hdm : d < m) (u : EuclideanSpace ℝ (Fin d)) :
    coordEmbed hdm u =
      WithLp.toLp 2 fun i : Fin m ↦ if h : i.1 < d then u.ofLp ⟨i.1, h⟩ else 0 := by rfl

/-- `coordEmbed` is an isometry. -/
theorem isometry_coordEmbed {m d : ℕ} (hdm : d < m) : Isometry (coordEmbed hdm) := by
  refine Isometry.of_dist_eq fun u₁ u₂ ↦ ?_
  rw [coordEmbed_def, coordEmbed_def, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  let emb : Fin d ↪ Fin m :=
    ⟨fun j ↦ ⟨j.1, j.2.trans hdm⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change dist (if h : j.1 < d then u₁.ofLp ⟨j.1, h⟩ else 0)
      (if h : j.1 < d then u₂.ofLp ⟨j.1, h⟩ else 0) ^ 2 = dist (u₁.ofLp j) (u₂.ofLp j) ^ 2
    simp [j.2]
  · intro i _ hi
    have hnot : ¬ i.1 < d := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    change dist (if h : i.1 < d then u₁.ofLp ⟨i.1, h⟩ else 0)
      (if h : i.1 < d then u₂.ofLp ⟨i.1, h⟩ else 0) ^ 2 = 0
    simp [hnot]

/-- `coordEmbed` is measurable. -/
theorem measurable_coordEmbed {m d : ℕ} (hdm : d < m) : Measurable (coordEmbed hdm) :=
  (isometry_coordEmbed hdm).continuous.measurable

private lemma euclideanUnitCube_eq_preimage (d : ℕ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x; exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩

private lemma measurableSet_euclideanUnitCube (d : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
  euclideanUnitCube_eq_preimage d ▸ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma volume_euclideanUnitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  rw [euclideanUnitCube_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc]

private lemma map_coordEmbed_unitCube_eq_one {m d : ℕ} (hdm : d < m) :
    (Measure.map (coordEmbed hdm) (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (coordEmbed hdm '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}) = 1 := by
  have hf_iso := isometry_coordEmbed hdm
  have hf_emb := hf_iso.isClosedEmbedding.measurableEmbedding
  rw [Measure.map_apply hf_emb.measurable
      (hf_emb.measurableSet_image.mpr (measurableSet_euclideanUnitCube d)),
    hf_iso.injective.preimage_image]
  exact volume_euclideanUnitCube d

/-- Concrete witness for Assumption 1: the unit cube $[0, 1]^d$ embedded isometrically into
`EuclideanSpace ℝ (Fin m)` ($0 < d < m$) via `coordEmbed`, with pushed-forward Lebesgue mass. -/
def coordUnitCubeManifold {m d : ℕ} (hd : 0 < d) (hdm : d < m) : AhlforsDataManifold m d :=
  let Q : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let f := coordEmbed hdm
  have hf_iso : Isometry f := isometry_coordEmbed hdm
  have hf_emb : MeasurableEmbedding f := hf_iso.isClosedEmbedding.measurableEmbedding
  have hfQ_meas : MeasurableSet (f '' Q) :=
    hf_emb.measurableSet_image.mpr (measurableSet_euclideanUnitCube d)
  { dim_pos := hd
    dim_lt_ambient := hdm
    manifold := f '' Q
    measure := Measure.map f (volume : Measure (EuclideanSpace ℝ (Fin d)))
    c₁ := (Real.sqrt (max (d : ℝ) 1))⁻¹ ^ d
    c₂ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    scale := 1
    ahlfors := by
      have hcube := isAhlforsRegularUpTo_volume_euclideanUnitCube d
      refine ⟨hcube.nonneg_dim, hcube.c₁_pos, hcube.c₂_pos, hcube.R₀_pos, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ r hr hr1
      rw [Measure.map_apply hf_emb.measurable (hfQ_meas.inter measurableSet_closedBall)]
      have hpre : f ⁻¹' (f '' Q ∩ Metric.closedBall (f u) r) = Q ∩ Metric.closedBall u r := by
        ext y; simp only [mem_preimage, mem_inter_iff, hf_iso.injective.mem_set_image,
          Metric.mem_closedBall, hf_iso.dist_eq]
      rw [hpre]
      exact ⟨hcube.le_measure_inter_closedBall hu hr hr1,
        hcube.measure_inter_closedBall_le hu hr hr1⟩
    measure_pos := by rw [map_coordEmbed_unitCube_eq_one hdm]; exact zero_lt_one
    measure_ne_top := by rw [map_coordEmbed_unitCube_eq_one hdm]; exact ENNReal.one_ne_top }

/-- The carrier set of `coordUnitCubeManifold` is the embedded unit cube $[0, 1]^d$. -/
@[simp]
theorem coordUnitCubeManifold_manifold {m d : ℕ} (hd : 0 < d) (hdm : d < m) :
    (coordUnitCubeManifold hd hdm).manifold =
      coordEmbed hdm '' {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- The pushed-forward Lebesgue mass of `coordUnitCubeManifold` equals $1$. -/
theorem coordUnitCubeManifold_measure {m d : ℕ} (hd : 0 < d) (hdm : d < m) :
    (coordUnitCubeManifold hd hdm).measure (coordUnitCubeManifold hd hdm).manifold = 1 :=
  map_coordEmbed_unitCube_eq_one hdm

end ManifoldAssumption

/-! ### 2. Lemma 1: Kolmogorov $\epsilon$-entropy bounds for covering and packing numbers -/

section KolmogorovCovering

/-- The **Kolmogorov semantic ball count** $K(\epsilon) = C \cdot \epsilon^{-d}$ (Lemma 1). -/
def kolmogorovBallCount (C d ε : ℝ) : ℝ :=
  C * ε ^ (-d)

/-- Definitional unfolding of `kolmogorovBallCount`. -/
lemma kolmogorovBallCount_def (C d ε : ℝ) :
    kolmogorovBallCount C d ε = C * ε ^ (-d) := by rfl

/-- Positivity of `kolmogorovBallCount` for $C > 0$ and $\epsilon > 0$. -/
theorem kolmogorovBallCount_pos {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (d : ℝ) :
    0 < kolmogorovBallCount C d ε :=
  mul_pos hC (rpow_pos_of_pos hε (-d))

/-- The **Kolmogorov logarithmic capacity ratio** $\frac{\log K(\epsilon)}{-\log \epsilon}$. -/
def kolmogorovCapacityRatio (K : ℝ → ℝ) (ε : ℝ) : ℝ :=
  Real.log (K ε) / (-Real.log ε)

/-- Definitional unfolding of `kolmogorovCapacityRatio`. -/
lemma kolmogorovCapacityRatio_def (K : ℝ → ℝ) (ε : ℝ) :
    kolmogorovCapacityRatio K ε = Real.log (K ε) / (-Real.log ε) := by rfl

/-- Algebraic evaluation $\frac{\log(C \epsilon^{-d})}{-\log \epsilon} = d - \frac{\log C}{\log
\epsilon}$ for $C > 0$, $\epsilon > 0$, $\epsilon \neq 1$. -/
theorem kolmogorovCapacityRatio_eq {C d ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≠ 1) :
    kolmogorovCapacityRatio (kolmogorovBallCount C d) ε = d - Real.log C / Real.log ε := by
  have hlog_ne : Real.log ε ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hε hε1
  rw [kolmogorovCapacityRatio_def, kolmogorovBallCount_def,
    Real.log_mul hC.ne' (rpow_pos_of_pos hε (-d)).ne', Real.log_rpow hε]
  field_simp [hlog_ne]; ring

/-- **Kolmogorov $\epsilon$-entropy limit** for $K(\epsilon) = C \epsilon^{-d}$ (Lemma 1). -/
theorem tendsto_kolmogorovCapacityRatio {C : ℝ} (hC : 0 < C) (d : ℝ) :
    Tendsto (kolmogorovCapacityRatio (kolmogorovBallCount C d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
  have h_inv : Tendsto (fun ε : ℝ ↦ (Real.log ε)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have h_lim : Tendsto (fun ε : ℝ ↦ d - Real.log C / Real.log ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inv)
  refine h_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hε0 hε1
  exact (kolmogorovCapacityRatio_eq hC hε0 (ne_of_lt hε1)).symm

/-- **Two-sided Kolmogorov $\epsilon$-entropy sandwich limit** (Lemma 1). -/
theorem tendsto_kolmogorovCapacityRatio_of_sandwich {K : ℝ → ℝ} {C₁ C₂ d : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlow : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), kolmogorovBallCount C₁ d ε ≤ K ε)
    (hhigh : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), K ε ≤ kolmogorovBallCount C₂ d ε) :
    Tendsto (kolmogorovCapacityRatio K) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_kolmogorovCapacityRatio hC₁ d) (tendsto_kolmogorovCapacityRatio hC₂ d) ?_ ?_
  · filter_upwards [hlow, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hle hε0 hε1
    rw [kolmogorovCapacityRatio_def, kolmogorovCapacityRatio_def]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (kolmogorovBallCount_pos hC₁ hε0 d) hle)
      (neg_pos.mpr (Real.log_neg hε0 hε1)).le
  · filter_upwards [hlow, hhigh, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε hle₁ hle₂ hε0 hε1
    rw [kolmogorovCapacityRatio_def, kolmogorovCapacityRatio_def]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log ((kolmogorovBallCount_pos hC₁ hε0 d).trans_le hle₁) hle₂)
      (neg_pos.mpr (Real.log_neg hε0 hε1)).le

/-- **Covering-number lower bound on Ahlfors-regular sets** (`\label{lemma:covering_number}`,
Lemma 1): $(\mu_{\mathbb{R}}(M) / c_2)\,\epsilon^{-d} \le N(\epsilon, M)$ for $0 < \epsilon <
R_0$. -/
theorem ahlfors_coveringNumber_ge {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (htop : μ M ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεR : ENNReal.ofReal (ε : ℝ) < R₀) :
    ENNReal.ofReal ((μ.real M / c₂) * (ε : ℝ) ^ (-d)) ≤
      (Metric.coveringNumber ε M : ℝ≥0∞) := by
  by_cases hcov : Metric.coveringNumber ε M = ⊤
  · rw [hcov, ENat.toENNReal_top]; exact le_top
  obtain ⟨C, hCM, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber hcov
  let F : Finset X := hCfin.toFinset
  have hF_set : (F : Set X) = C := hCfin.coe_toFinset
  have hF_card : (F.card : ℕ∞) = Metric.coveringNumber ε M := by
    rw [← hCcard, ← hF_set, Set.encard_coe_eq_coe_finsetCard]
  have hsub : M ⊆ ⋃ x ∈ F, M ∩ Metric.closedBall x (ε : ℝ) := by
    intro y hy
    obtain ⟨x, hxC, hxy⟩ := hCcov hy
    refine Set.mem_iUnion₂.mpr ⟨x, hCfin.mem_toFinset.mpr hxC, hy, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_edist]
    exact ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg ε)
      (ENNReal.ofReal_coe_nnreal.symm ▸ hxy)
  have hsum_le : μ M ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (c₂ * (ε : ℝ) ^ d) := by
    calc μ M ≤ μ (⋃ x ∈ F, M ∩ Metric.closedBall x (ε : ℝ)) := measure_mono hsub
      _ ≤ ∑ x ∈ F, μ (M ∩ Metric.closedBall x (ε : ℝ)) := measure_biUnion_finset_le F _
      _ ≤ ∑ _x ∈ F, ENNReal.ofReal (c₂ * (ε : ℝ) ^ d) :=
          Finset.sum_le_sum fun x hx ↦
            hA.measure_inter_closedBall_le (hCM (hF_set ▸ hx)) hε0 hεR
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (c₂ * (ε : ℝ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hden_pos : 0 < c₂ * (ε : ℝ) ^ d := mul_pos hA.c₂_pos (rpow_pos_of_pos hε0 d)
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_le
  have hreal_le : μ.real M ≤ (F.card : ℝ) * (c₂ * (ε : ℝ) ^ d) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) hden_pos.le)).mp hsum_le
  have hbound : (μ.real M / c₂) * (ε : ℝ) ^ (-d) ≤ (F.card : ℝ) := by
    have h1 : μ.real M / (c₂ * (ε : ℝ) ^ d) ≤ (F.card : ℝ) := (div_le_iff₀ hden_pos).mpr hreal_le
    have heq : (μ.real M / c₂) * (ε : ℝ) ^ (-d) = μ.real M / (c₂ * (ε : ℝ) ^ d) := by
      rw [rpow_neg hε0.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rwa [heq]
  calc ENNReal.ofReal ((μ.real M / c₂) * (ε : ℝ) ^ (-d))
      ≤ ENNReal.ofReal (F.card : ℝ) := ENNReal.ofReal_le_ofReal hbound
    _ = (F.card : ℝ≥0∞) := ENNReal.ofReal_natCast F.card
    _ = (Metric.coveringNumber ε M : ℝ≥0∞) := by rw [← hF_card, ENat.toENNReal_coe]

private lemma ahlfors_finset_card_le_of_isSeparated {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (htop : μ M ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεR : ENNReal.ofReal ((ε : ℝ) / 3) < R₀)
    {C : Set X} (hCM : C ⊆ M) (hsep : Metric.IsSeparated ε C)
    (F : Finset X) (hFC : (F : Set X) ⊆ C) :
    (F.card : ℝ) ≤ (3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d) := by
  have hε3_pos : 0 < (ε : ℝ) / 3 := by linarith
  have hdisj : Set.PairwiseDisjoint (F : Set X) fun x ↦ Metric.closedBall x ((ε : ℝ) / 3) := by
    intro x hx y hy hne
    refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
    have hgt : (ε : ℝ) < dist x y := by
      rw [dist_edist, ← ENNReal.coe_toReal]
      exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top x y)).mpr
        (hsep (hFC hx) (hFC hy) hne)
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [Metric.mem_closedBall, dist_comm] at hzx
    rw [Metric.mem_closedBall] at hzy
    linarith
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * ((ε : ℝ) / 3) ^ d) ≤
      ENNReal.ofReal (μ.real M) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (c₁ * ((ε : ℝ) / 3) ^ d)
        = ∑ _x ∈ F, ENNReal.ofReal (c₁ * ((ε : ℝ) / 3) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, μ (M ∩ Metric.closedBall x ((ε : ℝ) / 3)) :=
          Finset.sum_le_sum fun x hx ↦
            hA.le_measure_inter_closedBall (hCM (hFC hx)) hε3_pos hεR
      _ = ∑ x ∈ F, (μ.restrict M) (Metric.closedBall x ((ε : ℝ) / 3)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_comm]
      _ = (μ.restrict M) (⋃ x ∈ F, Metric.closedBall x ((ε : ℝ) / 3)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ (μ.restrict M) Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (μ.real M) := by
          rw [Measure.restrict_apply_univ, Measure.real, ENNReal.ofReal_toReal htop]
  have hball_pos : 0 < c₁ * ((ε : ℝ) / 3) ^ d := mul_pos hA.c₁_pos (rpow_pos_of_pos hε3_pos d)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum
  have h1 : (F.card : ℝ) ≤ μ.real M / (c₁ * ((ε : ℝ) / 3) ^ d) :=
    (le_div_iff₀ hball_pos).mpr ((ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp hsum)
  have heq : μ.real M / (c₁ * ((ε : ℝ) / 3) ^ d) = (3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d) := by
    rw [div_rpow hε0.le (by norm_num : (0 : ℝ) ≤ 3), rpow_neg hε0.le]
    have h3 : (3 : ℝ) ^ d ≠ 0 := (rpow_pos_of_pos (by norm_num) d).ne'
    have hc₁ : c₁ ≠ 0 := hA.c₁_pos.ne'
    have hεd : (ε : ℝ) ^ d ≠ 0 := (rpow_pos_of_pos hε0 d).ne'
    field_simp [h3, hc₁, hεd]
  rwa [heq] at h1

private lemma ahlfors_packingNumber_le_floor {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (htop : μ M ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεR : ENNReal.ofReal ((ε : ℝ) / 3) < R₀) :
    Metric.packingNumber ε M ≤
      (Nat.floor ((3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d)) : ℕ∞) := by
  let N : ℕ := Nat.floor ((3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d))
  rw [Metric.packingNumber]
  refine iSup_le fun C ↦ iSup_le fun hCM ↦ iSup_le fun hsep ↦ ?_
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨F, hFC, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hleN : F.card ≤ N :=
      Nat.le_floor (ahlfors_finset_card_le_of_isSeparated hA htop hε0 hεR hCM hsep F hFC)
    omega
  calc C.encard = (hfin.toFinset.card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
    _ ≤ (N : ℕ∞) := Nat.cast_le.mpr <| Nat.le_floor <|
        ahlfors_finset_card_le_of_isSeparated hA htop hε0 hεR hCM hsep
          hfin.toFinset (by rw [hfin.coe_toFinset])

/-- **Packing-number upper bound on Ahlfors-regular sets** (`\label{lemma:covering_number}`,
Lemma 1): $M(\epsilon, M) \le (3^d \mu_{\mathbb{R}}(M) / c_1)\,\epsilon^{-d}$ for $\epsilon / 3
< R_0$. -/
theorem ahlfors_packingNumber_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (htop : μ M ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεR : ENNReal.ofReal ((ε : ℝ) / 3) < R₀) :
    (Metric.packingNumber ε M : ℝ≥0∞) ≤
      ENNReal.ofReal ((3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d)) := by
  have hrhs_nn : 0 ≤ (3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d) :=
    mul_nonneg (div_nonneg (mul_nonneg (rpow_nonneg (by norm_num) d) measureReal_nonneg)
      hA.c₁_pos.le) (rpow_nonneg hε0.le (-d))
  calc (Metric.packingNumber ε M : ℝ≥0∞)
      ≤ ((Nat.floor ((3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d)) : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_mono (ahlfors_packingNumber_le_floor hA htop hε0 hεR)
    _ = ENNReal.ofReal (Nat.floor ((3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d)) : ℝ) := by
        rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((3 ^ d * μ.real M / c₁) * (ε : ℝ) ^ (-d)) :=
        ENNReal.ofReal_le_ofReal (Nat.floor_le hrhs_nn)

/-- Finiteness of `Metric.packingNumber ε M` on an Ahlfors-regular set for $\epsilon / 3 < R_0$. -/
theorem ahlfors_packingNumber_ne_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (htop : μ M ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεR : ENNReal.ofReal ((ε : ℝ) / 3) < R₀) :
    Metric.packingNumber ε M ≠ ⊤ :=
  lt_top_iff_ne_top.mp
    ((ahlfors_packingNumber_le_floor hA htop hε0 hεR).trans_lt (ENat.natCast_lt_top _))

/-- Finiteness of `Metric.coveringNumber ε M` on an Ahlfors-regular set for $\epsilon / 3 < R_0$. -/
theorem ahlfors_coveringNumber_ne_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (htop : μ M ≠ ⊤)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεR : ENNReal.ofReal ((ε : ℝ) / 3) < R₀) :
    Metric.coveringNumber ε M ≠ ⊤ :=
  ne_top_of_le_ne_top (ahlfors_packingNumber_ne_top hA htop hε0 hεR)
    (Metric.coveringNumber_le_packingNumber ε M)

private lemma tendsto_kolmogorovCapacityRatio_of_ahlfors_enat
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (hpos : 0 < μ M) (htop : μ M ≠ ⊤)
    (f : ℝ≥0 → ℕ∞)
    (hge : ∀ ε : ℝ≥0, Metric.coveringNumber ε M ≤ f ε)
    (hle : ∀ ε : ℝ≥0, f ε ≤ Metric.packingNumber ε M) :
    Tendsto (kolmogorovCapacityRatio fun ε ↦ ((f (Real.toNNReal ε)).toNat : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
  obtain ⟨r₀, -, hr₀_pos, hr₀R⟩ := ENNReal.lt_iff_exists_real_btwn.mp hA.R₀_pos
  have hr₀ : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos
  have hM_pos : 0 < μ.real M := ENNReal.toReal_pos hpos.ne' htop
  have hC₁ : 0 < μ.real M / c₂ := div_pos hM_pos hA.c₂_pos
  have hC₂ : 0 < 3 ^ d * μ.real M / c₁ :=
    div_pos (mul_pos (rpow_pos_of_pos (by norm_num) d) hM_pos) hA.c₁_pos
  refine tendsto_kolmogorovCapacityRatio_of_sandwich hC₁ hC₂ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with ε ⟨hε0, hεr₀⟩
    have hεR : ENNReal.ofReal (Real.toNNReal ε : ℝ) < R₀ := by
      rw [Real.coe_toNNReal ε hε0.le]; exact (ENNReal.ofReal_le_ofReal hεr₀.le).trans_lt hr₀R
    have hε3R : ENNReal.ofReal ((Real.toNNReal ε : ℝ) / 3) < R₀ := by
      rw [Real.coe_toNNReal ε hε0.le]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr₀R
    have hfin : f (Real.toNNReal ε) ≠ ⊤ := ne_top_of_le_ne_top
      (ahlfors_packingNumber_ne_top hA htop (by rwa [Real.coe_toNNReal ε hε0.le]) hε3R) (hle _)
    have h1 := (ahlfors_coveringNumber_ge hA htop (by rwa [Real.coe_toNNReal ε hε0.le]) hεR).trans
      (ENat.toENNReal_mono (hge _))
    rw [Real.coe_toNNReal ε hε0.le, ← ENat.natCast_toNat hfin, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h1
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with ε ⟨hε0, hεr₀⟩
    have hε3R : ENNReal.ofReal ((Real.toNNReal ε : ℝ) / 3) < R₀ := by
      rw [Real.coe_toNNReal ε hε0.le]; exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr₀R
    have hfin : f (Real.toNNReal ε) ≠ ⊤ := ne_top_of_le_ne_top
      (ahlfors_packingNumber_ne_top hA htop (by rwa [Real.coe_toNNReal ε hε0.le]) hε3R) (hle _)
    have h1 := (ENat.toENNReal_mono (hle _)).trans
      (ahlfors_packingNumber_le hA htop (by rwa [Real.coe_toNNReal ε hε0.le]) hε3R)
    rw [Real.coe_toNNReal ε hε0.le, ← ENat.natCast_toNat hfin, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (kolmogorovBallCount_pos hC₂ hε0 d).le).mp h1

/-- **Genuine Kolmogorov $\epsilon$-entropy limit for `Metric.coveringNumber`** (Lemma 1, Eq. 15).
-/
theorem tendsto_kolmogorovCapacityRatio_coveringNumber
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (hpos : 0 < μ M) (htop : μ M ≠ ⊤) :
    Tendsto (kolmogorovCapacityRatio fun ε ↦
      ((Metric.coveringNumber (Real.toNNReal ε) M).toNat : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
  tendsto_kolmogorovCapacityRatio_of_ahlfors_enat hA hpos htop
    (fun ε ↦ Metric.coveringNumber ε M) (fun _ ↦ le_rfl)
    (fun ε ↦ Metric.coveringNumber_le_packingNumber ε M)

/-- **Genuine Kolmogorov $\epsilon$-entropy limit for `Metric.packingNumber`** (Lemma 1, Eq. 15).
-/
theorem tendsto_kolmogorovCapacityRatio_packingNumber
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {d c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {M : Set X}
    (hA : IsAhlforsRegularUpTo μ d c₁ c₂ R₀ M) (hpos : 0 < μ M) (htop : μ M ≠ ⊤) :
    Tendsto (kolmogorovCapacityRatio fun ε ↦
      ((Metric.packingNumber (Real.toNNReal ε) M).toNat : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
  tendsto_kolmogorovCapacityRatio_of_ahlfors_enat hA hpos htop
    (fun ε ↦ Metric.packingNumber ε M) (fun ε ↦ Metric.coveringNumber_le_packingNumber ε M)
    (fun _ ↦ le_rfl)

end KolmogorovCovering

end Papers.arxiv_2601_12808

end
