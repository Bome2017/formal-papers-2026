module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2610_10813.Defs
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.MeasureTheory.Measure.MeasureTheory.PreciseRepresentative
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Algebraic Preliminaries, Frame Invariance, and Essential Infimum (`arXiv:2610.10813`)

Formalization of the Lebesgue-point, essential-infimum, trilinear Lie-bracket, rank/sign
nondegeneracy, and change-of-frame invariance results of Boarotto (*Strong Legendre regularity
and short-time analysis of abnormal curves*, `arXiv:2610.10813`), using standard Lean axioms.

## Main results

* `ae_isLebesguePointOn_of_memLp`, `norm_eq_one_of_isLebesguePointOn`,
  `isLebesguePointOn_of_continuousOn`: full-measure Lebesgue points on `[0, 1]` and unit-speed
  evaluation at Lebesgue points.
* `contMDiff_controlField`, `bracketTrilinear_antisymm_left`,
  `legendreMatrix_transpose_mulVec_self`, `bracketTrilinear_jacobi`, `gohMap_eq_zero_iff`,
  `gohMap_eq_zero_iff_isSymm`: smooth control fields, trilinear bracket identities, and
  characterization of the differentiated Goh kernel.
* `xiMin`, `xiMin_attained`, `xiMin_nonneg_iff`, `proposition_essmin`: essential infimum of
  Legendre minima.
* `gohMap_eq_zero_iff_span`, `isSymm_legendreMatrix_of_gohMap_eq_zero`,
  `legendreMatrix_mulVec_eq_zero_iff`: kernel line and symmetry.
* `unique_unit_gohMap_of_pos`, `isUnit_borderedMatrix`, `borderedCLM`,
  `isInvertible_borderedCLM`, `borderedEquiv`, `borderedProdMap`,
  `isInvertible_borderedProdMap`, `borderedProdEquiv`: uniqueness of the unit control direction
  and invertibility of the bordered matrix.
* `frameChangeField`, `contMDiffOn_matrix_of_entries`, `lam_mlieBracket_frameChange`,
  `lam_iteratedBracket_frameChange`, `satisfiesGoh_frameChange`,
  `satisfiesStrongLegendre_frameChange`: invariance of Goh and strong Legendre conditions under
  smooth orthogonal frame changes.

## Source correspondence

* `Legendre_paper.tex`: `\label{prop:essmin}`, `\label{lem:frameinv}`.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

public section

/-! ### 1. Lebesgue points on `[0, 1]` and unit speed -/

section LebesguePoints

private lemma norm_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  refine (congrArg norm hv).trans_le
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

private lemma measure_restrict_Icc_ball_pos {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    0 < (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball t r) := by
  rw [Measure.restrict_apply measurableSet_ball]
  have hab : max (0 : ℝ) (t - r) < min (1 : ℝ) (t + r) :=
    max_lt (lt_min zero_lt_one (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hsub : Ioo (max (0 : ℝ) (t - r)) (min (1 : ℝ) (t + r)) ⊆ Metric.ball t r ∩ Icc 0 1 := by
    intro τ hτ; simp only [mem_Ioo, lt_min_iff, max_lt_iff] at hτ
    exact ⟨Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩), ⟨hτ.1.1.le, hτ.2.1.le⟩⟩
  refine (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le ?_
  rw [← Real.volume_Ioo]; exact measure_mono hsub

private lemma measure_restrict_Icc_ball_lt_top (t r : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball t r) < ⊤ := by
  rw [Measure.restrict_apply measurableSet_ball]
  exact (measure_mono Set.inter_subset_right).trans_lt isCompact_Icc.measure_lt_top

private lemma setAverage_mono_ae_real {μ : Measure ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ) (hfg : f ≤ᵐ[μ.restrict s] g) :
    ⨍ τ in s, f τ ∂μ ≤ ⨍ τ in s, g τ ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg hfg)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Almost every point of `[0, 1]` is an intrinsic Lebesgue point of any
`u ∈ L²([0, 1], ℝ^d)`. -/
theorem ae_isLebesguePointOn_of_memLp {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), IsLebesguePointOn u t := by
  have hu_int : IntegrableOn u (Icc (0 : ℝ) 1) volume := hu.integrable (by norm_num)
  let ui : Fin d → ℝ → ℝ := fun i ↦ (Icc (0 : ℝ) 1).indicator (fun τ ↦ u τ i)
  have hui_int : ∀ i : Fin d, Integrable (ui i) volume := fun i ↦
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hu_int)
  have hae_coord : ∀ᵐ t ∂volume, ∀ i : Fin d,
      PaperLib.MeasureTheory.IsLebesguePoint volume (ui i) t ∧
        PaperLib.MeasureTheory.preciseRep volume (ui i) t = ui i t := ae_all_iff.mpr fun i ↦
    (PaperLib.MeasureTheory.ae_isLebesguePoint volume (hui_int i).locallyIntegrable).and
      (PaperLib.MeasureTheory.preciseRep_ae_eq volume (hui_int i).locallyIntegrable)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [(ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hae_coord)] with
    t ⟨ht_Ioo, ht_coord⟩
  rw [isLebesguePointOn_iff]; refine ⟨Ioo_subset_Icc_self ht_Ioo, ?_⟩
  have hcoord_tend : Tendsto
      (fun r : ℝ ↦ ∑ i : Fin d, ⨍ τ in Metric.ball t r, |ui i τ - u t i| ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    have htend := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦ by
      have hpi : ui i t = u t i := indicator_of_mem (Ioo_subset_Icc_self ht_Ioo) _
      simpa only [(ht_coord i).2, hpi] using
        PaperLib.MeasureTheory.isLebesguePoint_iff.mp (ht_coord i).1
    simpa only [Finset.sum_const, smul_zero] using htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcoord_tend
    (.of_forall fun _ ↦ average_nonneg fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht_Ioo.1 (sub_pos.mpr ht_Ioo.2))] with r hr
  have hball_sub : Metric.ball t r ⊆ Icc (0 : ℝ) 1 := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have hlt := lt_min_iff.mp hr.2; exact ⟨by linarith, by linarith⟩
  have hrestr : (volume.restrict (Icc (0 : ℝ) 1)).restrict (Metric.ball t r) =
      volume.restrict (Metric.ball t r) := by
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_self_of_subset_left hball_sub]
  rw [show ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂volume.restrict (Icc (0 : ℝ) 1) =
      ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂volume by simp only [average, hrestr]]
  have hint_lhs : IntegrableOn (fun τ ↦ ‖u τ - u t‖) (Metric.ball t r) volume :=
    ((hu_int.mono_set hball_sub).sub (integrableOn_const (C := u t) measure_ball_lt_top.ne)).norm
  have hint_each : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun τ ↦ |ui i τ - u t i|) (volume.restrict (Metric.ball t r)) := fun i _ ↦
    ((hui_int i).integrableOn.sub (integrableOn_const (C := u t i) measure_ball_lt_top.ne)).abs
  refine (setAverage_mono_ae_real hint_lhs (integrable_finsetSum Finset.univ hint_each)
    ?_).trans_eq (by simpa only [Finset.sum_apply] using average_finsetSum hint_each)
  filter_upwards [ae_restrict_mem measurableSet_ball] with τ hτ
  refine (norm_le_sum_abs (u τ - u t)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [PiLp.sub_apply, ui, indicator_of_mem (hball_sub hτ)]

/-- If `u` is unit-speed a.e. on `[0, 1]` and `AEStronglyMeasurable` on `[0, 1]`, then
`‖u t‖ = 1` at every Lebesgue point `t` of `u`. -/
theorem norm_eq_one_of_isLebesguePointOn {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)))
    (hu : IsUnitSpeedOn u 0 1) {t : ℝ} (ht : IsLebesguePointOn u t) : ‖u t‖ = 1 := by
  rw [isLebesguePointOn_iff] at ht; rw [isUnitSpeedOn_iff] at hu
  let μs : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hint : ∀ r : ℝ, IntegrableOn (fun τ ↦ ‖u τ - u t‖) (Metric.ball t r) μs := fun r ↦ by
    refine Integrable.of_bound ((hu_meas.restrict.sub aestronglyMeasurable_const).norm)
      (1 + ‖u t‖) ?_
    filter_upwards [ae_restrict_of_ae hu] with τ hτ
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans_eq (by rw [hτ])
  have hle_const : (fun _ : ℝ ↦ |1 - ‖u t‖|) ≤ᶠ[𝓝[>] (0 : ℝ)]
      fun r : ℝ ↦ ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂μs := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : μs (Metric.ball t r) ≠ 0 := (measure_restrict_Icc_ball_pos ht.1 hr).ne'
    have hr_top : μs (Metric.ball t r) ≠ ⊤ := (measure_restrict_Icc_ball_lt_top t r).ne
    rw [← setAverage_const hr0 hr_top |1 - ‖u t‖|]
    refine setAverage_mono_ae_real (integrableOn_const hr_top) (hint r) ?_
    filter_upwards [ae_restrict_of_ae hu] with τ hτ; rw [← hτ]; exact abs_norm_sub_norm_le _ _
  linarith [abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds ht.2 hle_const) (abs_nonneg _))]

/-- Every point `t ∈ [0, 1]` of a continuous control on `[0, 1]` is an intrinsic Lebesgue
point. -/
theorem isLebesguePointOn_of_continuousOn {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn u (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLebesguePointOn u t := by
  rw [isLebesguePointOn_iff]; refine ⟨ht, ?_⟩
  let μs : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hmeas : AEStronglyMeasurable u μs := hcont.aestronglyMeasurable measurableSet_Icc
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hr0 : μs (Metric.ball t r) ≠ 0 := (measure_restrict_Icc_ball_pos ht hr.1).ne'
  have hr_top : μs (Metric.ball t r) ≠ ⊤ := (measure_restrict_Icc_ball_lt_top t r).ne
  have hae : ∀ᵐ τ ∂μs.restrict (Metric.ball t r), ‖u τ - u t‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with τ hτb hτi
    rw [← dist_eq_norm]; exact (hball hτi ((Metric.mem_ball.mp hτb).trans hr.2)).le
  have hint : IntegrableOn (fun τ ↦ ‖u τ - u t‖) (Metric.ball t r) μs :=
    Integrable.of_bound ((hmeas.restrict.sub aestronglyMeasurable_const).norm) (ε / 2)
      (hae.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hle : ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂μs ≤ ε / 2 := by
    rw [← setAverage_const hr0 hr_top (ε / 2)]
    exact setAverage_mono_ae_real hint (integrableOn_const (C := ε / 2) hr_top) hae
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _)]
  exact hle.trans_lt (half_lt_self hε)

end LebesguePoints

/-! ### 2. Trilinear bracket identities, `legendreMatrix`, and `gohMap` -/

section TrilinearBrackets

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A constant-coefficient control field `X_w = ∑ i, w_i X_i` of smooth vector fields is
smooth. -/
theorem contMDiff_controlField [IsManifold I 1 M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (w : EuclideanSpace ℝ (Fin d)) :
    ContMDiff I I.tangent ∞ (T% (controlField X w)) := by
  have heq : (fun x ↦ (controlField X w x : TangentBundle I M)) =
      T% fun x ↦ ∑ i : Fin d, (w i • X i) x := funext fun x ↦ by simp [controlField_apply]
  rw [heq]; exact ContMDiff.sum_section fun i _ ↦ (hX i).const_smul_section

/-- Left antisymmetry of the trilinear bracket form. -/
theorem bracketTrilinear_antisymm_left {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b c = -bracketTrilinear X z b a c := by
  rw [bracketTrilinear_def, bracketTrilinear_def,
    VectorField.mlieBracket_swap (V := controlField X a) (W := controlField X b),
    VectorField.mlieBracket_neg_left, map_neg]

/-- Diagonal vanishing of the trilinear bracket form in the first two slots. -/
theorem bracketTrilinear_self_left {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a a c = 0 := by
  rw [bracketTrilinear_def, VectorField.mlieBracket_self, VectorField.mlieBracket_zero_left,
    Pi.zero_apply, map_zero]

@[simp]
theorem bracketTrilinear_zero_left {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z 0 b c = 0 := by
  rw [bracketTrilinear_def, show controlField X 0 = 0 from funext (controlField_zero X),
    VectorField.mlieBracket_zero_left, VectorField.mlieBracket_zero_left, Pi.zero_apply, map_zero]

@[simp]
theorem bracketTrilinear_zero_mid {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a 0 c = 0 := by
  rw [bracketTrilinear_def, show controlField X 0 = 0 from funext (controlField_zero X),
    VectorField.mlieBracket_zero_right, VectorField.mlieBracket_zero_left, Pi.zero_apply, map_zero]

@[simp]
theorem bracketTrilinear_zero_right {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a b : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b 0 = 0 := by
  rw [bracketTrilinear_def, show controlField X 0 = 0 from funext (controlField_zero X),
    VectorField.mlieBracket_zero_right, Pi.zero_apply, map_zero]

@[simp]
theorem legendreFormAt_zero {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (u₀ : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt X z u₀ 0 = 0 := by rw [legendreFormAt_def, bracketTrilinear_zero_mid]

theorem gohMap_eq_zero_iff_isSymm {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (a : EuclideanSpace ℝ (Fin d)) :
    gohMap X z a = 0 ↔ (legendreMatrix X z a).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [gohMap_apply, Matrix.zero_apply, Matrix.transpose_apply, legendreMatrix_apply,
    sub_eq_zero]
  exact forall₂_congr fun _ _ ↦ eq_comm

section Multilinear

variable [CompleteSpace E] [IsManifold I ∞ M]

private lemma contMDiff_mlieBracket_controlField {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (a b : EuclideanSpace ℝ (Fin d)) : ContMDiff I I.tangent ∞
      (T% (VectorField.mlieBracket I (controlField X a) (controlField X b))) :=
  VectorField.contMDiff_mlieBracket (contMDiff_controlField hX a) (contMDiff_controlField hX b)

theorem bracketTrilinear_add_left {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a₁ a₂ b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z (a₁ + a₂) b c =
      bracketTrilinear X z a₁ b c + bracketTrilinear X z a₂ b c := by
  have hsum : VectorField.mlieBracket I (controlField X (a₁ + a₂)) (controlField X b) =
      VectorField.mlieBracket I (controlField X a₁) (controlField X b) +
        VectorField.mlieBracket I (controlField X a₂) (controlField X b) := funext fun x ↦ by
    rw [show controlField X (a₁ + a₂) = controlField X a₁ + controlField X a₂ from
        funext (controlField_add X a₁ a₂)]
    exact VectorField.mlieBracket_add_left
      ((contMDiff_controlField hX a₁).mdifferentiable (by simp) x)
      ((contMDiff_controlField hX a₂).mdifferentiable (by simp) x)
  rw [bracketTrilinear_def, hsum, VectorField.mlieBracket_add_left
      ((contMDiff_mlieBracket_controlField hX a₁ b).mdifferentiable (by simp) z.proj)
      ((contMDiff_mlieBracket_controlField hX a₂ b).mdifferentiable (by simp) z.proj),
    map_add, bracketTrilinear_def, bracketTrilinear_def]

theorem bracketTrilinear_add_mid {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a b₁ b₂ c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a (b₁ + b₂) c =
      bracketTrilinear X z a b₁ c + bracketTrilinear X z a b₂ c := by
  rw [bracketTrilinear_antisymm_left X z a (b₁ + b₂) c, bracketTrilinear_add_left hX,
    bracketTrilinear_antisymm_left X z b₁ a c, bracketTrilinear_antisymm_left X z b₂ a c]; ring

theorem bracketTrilinear_add_right {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a b c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b (c₁ + c₂) =
      bracketTrilinear X z a b c₁ + bracketTrilinear X z a b c₂ := by
  rw [bracketTrilinear_def,
    show controlField X (c₁ + c₂) = controlField X c₁ + controlField X c₂ from
      funext (controlField_add X c₁ c₂),
    VectorField.mlieBracket_add_right
      ((contMDiff_controlField hX c₁).mdifferentiable (by simp) z.proj)
      ((contMDiff_controlField hX c₂).mdifferentiable (by simp) z.proj),
    map_add, bracketTrilinear_def, bracketTrilinear_def]

theorem bracketTrilinear_smul_left {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (r : ℝ) (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z (r • a) b c = r * bracketTrilinear X z a b c := by
  have hs : VectorField.mlieBracket I (controlField X (r • a)) (controlField X b) =
      r • VectorField.mlieBracket I (controlField X a) (controlField X b) := funext fun x ↦ by
    rw [show controlField X (r • a) = r • controlField X a from funext (controlField_smul X r a)]
    exact VectorField.mlieBracket_const_smul_left
      ((contMDiff_controlField hX a).mdifferentiable (by simp) x)
  rw [bracketTrilinear_def, hs, VectorField.mlieBracket_const_smul_left
      ((contMDiff_mlieBracket_controlField hX a b).mdifferentiable (by simp) z.proj),
    map_smul, smul_eq_mul, bracketTrilinear_def]

theorem bracketTrilinear_smul_mid {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (r : ℝ) (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a (r • b) c = r * bracketTrilinear X z a b c := by
  rw [bracketTrilinear_antisymm_left X z a (r • b) c, bracketTrilinear_smul_left hX,
    bracketTrilinear_antisymm_left X z b a c]; ring

theorem bracketTrilinear_smul_right {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (r : ℝ) (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b (r • c) = r * bracketTrilinear X z a b c := by
  rw [bracketTrilinear_def,
    show controlField X (r • c) = r • controlField X c from funext (controlField_smul X r c),
    VectorField.mlieBracket_const_smul_right
      ((contMDiff_controlField hX c).mdifferentiable (by simp) z.proj),
    map_smul, smul_eq_mul, bracketTrilinear_def]

theorem bracketTrilinear_neg_left {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z (-a) b c = -bracketTrilinear X z a b c := by
  rw [← neg_one_smul ℝ a, bracketTrilinear_smul_left hX, neg_one_mul]

theorem bracketTrilinear_sum_left {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    {ι : Type*} (s : Finset ι) (a : ι → EuclideanSpace ℝ (Fin d))
    (b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z (∑ i ∈ s, a i) b c = ∑ i ∈ s, bracketTrilinear X z (a i) b c :=
  map_sum ({ toFun := fun u ↦ bracketTrilinear X z u b c
             map_add' := fun u₁ u₂ ↦ bracketTrilinear_add_left hX z u₁ u₂ b c
             map_smul' := fun r u ↦ bracketTrilinear_smul_left hX z r u b c } :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) a s

theorem bracketTrilinear_sum_mid {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    {ι : Type*} (s : Finset ι) (a : EuclideanSpace ℝ (Fin d))
    (b : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a (∑ i ∈ s, b i) c = ∑ i ∈ s, bracketTrilinear X z a (b i) c :=
  map_sum ({ toFun := fun v ↦ bracketTrilinear X z a v c
             map_add' := fun v₁ v₂ ↦ bracketTrilinear_add_mid hX z a v₁ v₂ c
             map_smul' := fun r v ↦ bracketTrilinear_smul_mid hX z r a v c } :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) b s

theorem bracketTrilinear_sum_right {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    {ι : Type*} (s : Finset ι) (a b : EuclideanSpace ℝ (Fin d))
    (c : ι → EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b (∑ i ∈ s, c i) = ∑ i ∈ s, bracketTrilinear X z a b (c i) :=
  map_sum ({ toFun := fun w ↦ bracketTrilinear X z a b w
             map_add' := fun w₁ w₂ ↦ bracketTrilinear_add_right hX z a b w₁ w₂
             map_smul' := fun r w ↦ bracketTrilinear_smul_right hX z r a b w } :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) c s

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [EuclideanSpace.single, Pi.single_apply]

theorem legendreFormAt_smul {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (u₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt X z u₀ (r • w) = r ^ 2 * legendreFormAt X z u₀ w := by
  rw [legendreFormAt_def, bracketTrilinear_smul_mid hX, bracketTrilinear_smul_right hX,
    legendreFormAt_def]; ring

theorem legendreFormAt_neg_left {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (u₀ w : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt X z (-u₀) w = -legendreFormAt X z u₀ w := by
  rw [legendreFormAt_def, bracketTrilinear_neg_left hX, legendreFormAt_def]

theorem legendreFormAt_eq_sum {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (u₀ w : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt X z u₀ w =
      ∑ i : Fin d, ∑ j : Fin d, w i * w j * legendreMatrix X z u₀ i j := by
  rw [legendreFormAt_def]; conv_lhs => rw [euclideanSpace_eq_sum_single w]
  rw [bracketTrilinear_sum_mid hX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bracketTrilinear_smul_mid hX, bracketTrilinear_sum_right hX, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [bracketTrilinear_smul_right hX, legendreMatrix_apply]; ring

theorem continuous_legendreFormAt {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (u₀ : EuclideanSpace ℝ (Fin d)) : Continuous (legendreFormAt X z u₀) := by
  rw [show legendreFormAt X z u₀ = fun w ↦
      ∑ i : Fin d, ∑ j : Fin d, w i * w j * legendreMatrix X z u₀ i j from
    funext (legendreFormAt_eq_sum hX z u₀)]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).mul
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).mul continuous_const

theorem sum_mul_legendreMatrix_eq_zero {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∑ i : Fin d, w i * legendreMatrix X z w i j = 0 := by
  have hsum : ∑ i : Fin d, w i * legendreMatrix X z w i j =
      bracketTrilinear X z w (∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
    rw [bracketTrilinear_sum_mid hX]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [bracketTrilinear_smul_mid hX, legendreMatrix_apply]
  rw [hsum, ← euclideanSpace_eq_sum_single w, bracketTrilinear_self_left]

/-- Left-kernel identity for the Legendre matrix: `R(q, λ, w)^T w = 0`. -/
theorem legendreMatrix_transpose_mulVec_self {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (w : EuclideanSpace ℝ (Fin d)) : (legendreMatrix X z w)ᵀ *ᵥ w.ofLp = 0 := by
  ext j; simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply]
  simpa only [mul_comm] using sum_mul_legendreMatrix_eq_zero hX z w j

theorem legendreMatrix_mulVec_apply {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a b : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((legendreMatrix X z a) *ᵥ b.ofLp) i =
      bracketTrilinear X z a (EuclideanSpace.single i (1 : ℝ)) b := by
  rw [Matrix.mulVec, dotProduct]; conv_rhs => rw [euclideanSpace_eq_sum_single b]
  rw [bracketTrilinear_sum_right hX]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [bracketTrilinear_smul_right hX, legendreMatrix_apply, mul_comm]

theorem inner_legendreMatrix_mulVec {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a b c : EuclideanSpace ℝ (Fin d)) :
    ⟪b, WithLp.toLp 2 ((legendreMatrix X z a) *ᵥ c.ofLp)⟫_ℝ = bracketTrilinear X z a b c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  conv_rhs => rw [euclideanSpace_eq_sum_single b]; rw [bracketTrilinear_sum_mid hX]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [WithLp.ofLp_toLp, legendreMatrix_mulVec_apply hX, bracketTrilinear_smul_mid hX, mul_comm]

theorem legendreFormAt_eq_inner_legendreMatrix {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (u₀ y : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt X z u₀ y = ⟪y, WithLp.toLp 2 ((legendreMatrix X z u₀) *ᵥ y.ofLp)⟫_ℝ := by
  rw [legendreFormAt_def, inner_legendreMatrix_mulVec hX]

/-- Jacobi identity expressing the differentiated Goh bracket via `bracketTrilinear`. -/
theorem bracketTrilinear_jacobi {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a b c : EuclideanSpace ℝ (Fin d)) :
    z.2 (VectorField.mlieBracket I (controlField X a)
      (VectorField.mlieBracket I (controlField X b) (controlField X c)) z.proj) =
      bracketTrilinear X z a b c - bracketTrilinear X z a c b := by
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hle : minSmoothness ℝ 2 ≤ ∞ := by simp
  have ha := ((contMDiff_controlField hX a).contMDiffAt (x := z.proj)).of_le hle
  have hb := ((contMDiff_controlField hX b).contMDiffAt (x := z.proj)).of_le hle
  have hc := ((contMDiff_controlField hX c).contMDiffAt (x := z.proj)).of_le hle
  rw [VectorField.leibniz_identity_mlieBracket_apply ha hb hc, map_add,
    VectorField.mlieBracket_swap (V := controlField X b), Pi.neg_apply, map_neg,
    bracketTrilinear_def, bracketTrilinear_def, sub_eq_add_neg]

theorem gohMap_eq_zero_iff {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a : EuclideanSpace ℝ (Fin d)) :
    gohMap X z a = 0 ↔ ∀ b c, bracketTrilinear X z a b c = bracketTrilinear X z a c b := by
  refine ⟨fun h b c ↦ ?_, fun h ↦ by ext i j; rw [gohMap_apply, h, sub_self, Matrix.zero_apply]⟩
  conv_lhs => rw [euclideanSpace_eq_sum_single b, euclideanSpace_eq_sum_single c]
  conv_rhs => rw [euclideanSpace_eq_sum_single c, euclideanSpace_eq_sum_single b]
  rw [bracketTrilinear_sum_mid hX, bracketTrilinear_sum_mid hX]
  simp_rw [bracketTrilinear_smul_mid hX, bracketTrilinear_sum_right hX,
    bracketTrilinear_smul_right hX, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : gohMap X z a i j = 0 := by rw [h]; rfl
  rw [gohMap_apply, sub_eq_zero] at hij; rw [hij]; ring

theorem gohMap_add {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a₁ a₂ : EuclideanSpace ℝ (Fin d)) :
    gohMap X z (a₁ + a₂) = gohMap X z a₁ + gohMap X z a₂ := by
  ext i j; simp only [gohMap_apply, Matrix.add_apply, bracketTrilinear_add_left hX]; ring

theorem gohMap_smul {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (r : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    gohMap X z (r • a) = r • gohMap X z a := by
  ext i j
  simp only [gohMap_apply, Matrix.smul_apply, smul_eq_mul, bracketTrilinear_smul_left hX]; ring

theorem gohMap_sub {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) (z : TauCeti.CotangentBundle I M)
    (a₁ a₂ : EuclideanSpace ℝ (Fin d)) :
    gohMap X z (a₁ - a₂) = gohMap X z a₁ - gohMap X z a₂ := by
  rw [sub_eq_add_neg, gohMap_add hX, ← neg_one_smul ℝ a₂, gohMap_smul hX, neg_one_smul,
    sub_eq_add_neg]

end Multilinear

end TrilinearBrackets

/-! ### 3. Minimum of the Legendre form on `u(t)⊥ ∩ S^{d-1}` -/

section EssMin

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Minimal Legendre value `ξ_min(t) = min { Q^t(w) | w ∈ u(t)⊥, |w| = 1 }`. -/
def xiMin {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (t : ℝ) : ℝ :=
  sInf ((fun w ↦ legendreFormAt X (lam t) (u t) w) ''
    {w : EuclideanSpace ℝ (Fin d) | ⟪w, u t⟫_ℝ = 0 ∧ ‖w‖ = 1})

lemma xiMin_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (t : ℝ) :
    xiMin X u lam t = sInf ((fun w ↦ legendreFormAt X (lam t) (u t) w) ''
      {w : EuclideanSpace ℝ (Fin d) | ⟪w, u t⟫_ℝ = 0 ∧ ‖w‖ = 1}) := by rfl

lemma isCompact_orthogonalUnitSphere {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsCompact {w : EuclideanSpace ℝ (Fin d) | ⟪w, v⟫_ℝ = 0 ∧ ‖w‖ = 1} := by
  rw [show {w : EuclideanSpace ℝ (Fin d) | ⟪w, v⟫_ℝ = 0 ∧ ‖w‖ = 1} =
      {w : EuclideanSpace ℝ (Fin d) | ⟪w, v⟫_ℝ = 0} ∩ Metric.sphere 0 1 by ext w; simp]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).inter_left
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

lemma nonempty_orthogonalUnitSphere {d : ℕ} (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    {w : EuclideanSpace ℝ (Fin d) | ⟪w, v⟫_ℝ = 0 ∧ ‖w‖ = 1}.Nonempty := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hspan : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hv]
  obtain ⟨y, hy0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ)
  have hy_ne : (y : EuclideanSpace ℝ (Fin d)) ≠ 0 := mt (fun h ↦ Subtype.ext h) hy0
  refine ⟨‖(y : EuclideanSpace ℝ (Fin d))‖⁻¹ • (y : EuclideanSpace ℝ (Fin d)), ?_,
    norm_smul_inv_norm hy_ne⟩
  rw [real_inner_smul_left, real_inner_comm, y.2 v (Submodule.mem_span_singleton_self v), mul_zero]

theorem xiMin_attained {d : ℕ} (hd : 2 ≤ d) [CompleteSpace E] [IsManifold I ∞ M]
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (t : ℝ) :
    ∃ w₀ : EuclideanSpace ℝ (Fin d), ⟪w₀, u t⟫_ℝ = 0 ∧ ‖w₀‖ = 1 ∧
      legendreFormAt X (lam t) (u t) w₀ = xiMin X u lam t := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {w | ⟪w, u t⟫_ℝ = 0 ∧ ‖w‖ = 1}
  have hS_comp : IsCompact S := isCompact_orthogonalUnitSphere (u t)
  have hS_ne : S.Nonempty := nonempty_orthogonalUnitSphere hd (u t)
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hS_comp.exists_isMinOn hS_ne
    (continuous_legendreFormAt hX (lam t) (u t)).continuousOn
  have hbdd : BddBelow ((fun w ↦ legendreFormAt X (lam t) (u t) w) '' S) :=
    (hS_comp.image (continuous_legendreFormAt hX (lam t) (u t))).bddBelow
  refine ⟨w₀, hw₀_mem.1, hw₀_mem.2, ?_⟩
  rw [xiMin_def]
  exact le_antisymm (le_csInf (hS_ne.image _) fun _ ⟨w, hw, h⟩ ↦ h ▸ hw₀_min hw)
    (csInf_le hbdd ⟨w₀, hw₀_mem, rfl⟩)

theorem xiMin_nonneg_iff {d : ℕ} (hd : 2 ≤ d) [CompleteSpace E] [IsManifold I ∞ M]
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (t : ℝ) :
    0 ≤ xiMin X u lam t ↔ ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, u t⟫_ℝ = 0 → 0 ≤ legendreFormAt X (lam t) (u t) w := by
  constructor
  · intro hxi w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · let w₁ : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
      have hw₁_perp : ⟪w₁, u t⟫_ℝ = 0 := by rw [real_inner_smul_left, hw, mul_zero]
      have hbdd : BddBelow ((fun v ↦ legendreFormAt X (lam t) (u t) v) ''
          {v : EuclideanSpace ℝ (Fin d) | ⟪v, u t⟫_ℝ = 0 ∧ ‖v‖ = 1}) :=
        ((isCompact_orthogonalUnitSphere (u t)).image
          (continuous_legendreFormAt hX (lam t) (u t))).bddBelow
      have hmin_le : xiMin X u lam t ≤ legendreFormAt X (lam t) (u t) w₁ := by
        rw [xiMin_def]; exact csInf_le hbdd ⟨w₁, ⟨hw₁_perp, norm_smul_inv_norm hw0⟩, rfl⟩
      rw [show w = ‖w‖ • w₁ by simp only [w₁, smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0)],
        legendreFormAt_smul hX]
      exact mul_nonneg (sq_nonneg _) (hxi.trans hmin_le)
  · intro hle; rw [xiMin_def]
    refine le_csInf ((nonempty_orthogonalUnitSphere hd (u t)).image _) ?_
    rintro _ ⟨w, hw, rfl⟩; exact hle w hw.1

/-- If `2 ≤ d`, `u ∈ L²([0, 1], ℝ^d)`, and `Q^t ≥ 0` on `u(t)⊥` at every Lebesgue point `t`
of `u`, then `essInf (xiMin X u lam) ≥ 0` on `[0, 1]`. -/
theorem proposition_essmin {d : ℕ} (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hle : ∀ t : ℝ, IsLebesguePointOn u t → ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪w, u t⟫_ℝ = 0 → 0 ≤ legendreFormAt X (lam t) (u t) w) :
    0 ≤ essInf (xiMin X u lam) (volume.restrict (Icc (0 : ℝ) 1)) := by
  let μs : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hae : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[μs] xiMin X u lam := by
    filter_upwards [ae_isLebesguePointOn_of_memLp hu] with t ht
    rw [xiMin_def]; refine le_csInf ((nonempty_orthogonalUnitSphere hd (u t)).image _) ?_
    rintro _ ⟨w, hw, rfl⟩; exact hle t ht w hw.1
  have hcob : IsCoboundedUnder (· ≥ ·) (ae μs) (xiMin X u lam) := by
    by_contra hnot
    have hgt : ∀ n : ℕ, ∀ᵐ t ∂μs, (n : ℝ) < xiMin X u lam t := fun n ↦ by
      by_contra hfreq; rw [Filter.not_eventually] at hfreq
      exact hnot (IsCoboundedUnder.of_frequently_le (a := (n : ℝ))
        (by simpa only [not_lt] using hfreq))
    have hfalse : ∀ᵐ _ : ℝ ∂μs, False := by
      filter_upwards [ae_all_iff.mpr hgt] with t ht
      obtain ⟨n, hn⟩ := exists_nat_gt (xiMin X u lam t); exact (ht n).not_ge hn.le
    have hnull : μs univ = 0 := by simpa using ae_iff.mp hfalse
    have hvol : μs univ = 1 := by simp [μs, Real.volume_Icc]
    exact one_ne_zero (hvol ▸ hnull)
  exact le_essInf_of_ae_le 0 hae hcob

end EssMin

/-! ### 4 & 5. Kernel line, symmetry, sign uniqueness, and bordered invertibility -/

section RankAndSign

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem isSymm_legendreMatrix_of_gohMap_eq_zero {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} {z : TauCeti.CotangentBundle I M}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hgoh₀ : gohMap X z w₀ = 0) :
    (legendreMatrix X z w₀).IsSymm := (gohMap_eq_zero_iff_isSymm X z w₀).mp hgoh₀

/-- Continuous linear map on `EuclideanSpace ℝ (Fin d ⊕ Fin 1)` induced by `borderedMatrix`. -/
def borderedCLM {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin 1) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (borderedMatrix X z w))

lemma borderedCLM_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) :
    borderedCLM X z w =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (borderedMatrix X z w)) := by rfl

@[simp]
lemma borderedCLM_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    borderedCLM X z w x = WithLp.toLp 2 ((borderedMatrix X z w) *ᵥ x.ofLp) := by
  rw [borderedCLM_def, LinearMap.coe_toContinuousLinearMap']; rfl

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin d ⊕ Fin 1)` induced by an
invertible bordered matrix. -/
def borderedEquiv {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (borderedMatrix X z w₀)) :
    EuclideanSpace ℝ (Fin d ⊕ Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin 1) :=
  let uinv : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := ↑(hunit.unit⁻¹)
  ContinuousLinearEquiv.equivOfInverse' (borderedCLM X z w₀)
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin uinv))
    (by
      ext x i; have h1 : borderedMatrix X z w₀ * uinv = 1 := hunit.mul_val_inv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, borderedCLM_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.coe_toContinuousLinearMap',
        WithLp.ofLp_toLp, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec])
    (by
      ext x i; have h2 : uinv * borderedMatrix X z w₀ = 1 := hunit.val_inv_mul
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, borderedCLM_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.coe_toContinuousLinearMap',
        WithLp.ofLp_toLp, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec])

@[simp]
lemma borderedEquiv_toContinuousLinearMap {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (borderedMatrix X z w₀)) :
    (borderedEquiv hunit : EuclideanSpace ℝ (Fin d ⊕ Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin d ⊕ Fin 1)) = borderedCLM X z w₀ := by rfl

@[simp]
lemma borderedEquiv_apply {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (borderedMatrix X z w₀)) (x : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    borderedEquiv hunit x = WithLp.toLp 2 ((borderedMatrix X z w₀) *ᵥ x.ofLp) := by
  change (borderedEquiv hunit).toContinuousLinearMap x = _
  rw [borderedEquiv_toContinuousLinearMap, borderedCLM_apply]

/-- Canonical continuous linear equivalence
`EuclideanSpace ℝ (Fin d ⊕ Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ`. -/
def sumFinOneEquivProd (d : ℕ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
  let e : EuclideanSpace ℝ (Fin d ⊕ Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    { toFun := fun x ↦ (WithLp.toLp 2 (fun i ↦ x (Sum.inl i)), x (Sum.inr 0))
      invFun := fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp (fun _ ↦ p.2))
      left_inv := fun x ↦ by
        ext a; rcases a with i | k
        · rfl
        · fin_cases k; rfl
      right_inv := fun _ ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl }
  { e with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

@[simp]
lemma sumFinOneEquivProd_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :
    sumFinOneEquivProd d x = (WithLp.toLp 2 (fun i ↦ x (Sum.inl i)), x (Sum.inr 0)) := by rfl

@[simp]
lemma sumFinOneEquivProd_symm_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    (sumFinOneEquivProd d).symm p = WithLp.toLp 2 (Sum.elim p.1.ofLp (fun _ ↦ p.2)) := by rfl

/-- Bordered operator `(y, α) ↦ (R(z, w) y + α w, ⟪w, y⟫)` on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
def borderedProdMap {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (sumFinOneEquivProd d : _ →L[ℝ] _) ∘L
    (borderedCLM X z w) ∘L ((sumFinOneEquivProd d).symm : _ →L[ℝ] _)

lemma borderedProdMap_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) :
    borderedProdMap X z w = (sumFinOneEquivProd d : _ →L[ℝ] _) ∘L
      (borderedCLM X z w) ∘L ((sumFinOneEquivProd d).symm : _ →L[ℝ] _) := by rfl

@[simp]
lemma borderedProdMap_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    borderedProdMap X z w p =
      (WithLp.toLp 2 ((legendreMatrix X z w) *ᵥ p.1.ofLp) + p.2 • w, ⟪w, p.1⟫_ℝ) := by
  rw [borderedProdMap_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sumFinOneEquivProd_symm_apply, borderedCLM_apply, sumFinOneEquivProd_apply]
  ext i
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, borderedMatrix_inl_inl,
      borderedMatrix_inl_inr, mul_comm]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, borderedMatrix_inr_inl,
      borderedMatrix_inr_inr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mul_comm]

/-- Continuous linear equivalence on `EuclideanSpace ℝ (Fin d) × ℝ` induced by an invertible
bordered matrix. -/
def borderedProdEquiv {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (borderedMatrix X z w₀)) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (sumFinOneEquivProd d).symm.trans ((borderedEquiv hunit).trans (sumFinOneEquivProd d))

@[simp]
lemma borderedProdEquiv_toContinuousLinearMap {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} {z : TauCeti.CotangentBundle I M}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (borderedMatrix X z w₀)) :
    (borderedProdEquiv hunit : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × ℝ)) = borderedProdMap X z w₀ :=
  ContinuousLinearMap.ext fun _ ↦ by rfl

@[simp]
lemma borderedProdEquiv_apply {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (borderedMatrix X z w₀)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    borderedProdEquiv hunit p =
      (WithLp.toLp 2 ((legendreMatrix X z w₀) *ᵥ p.1.ofLp) + p.2 • w₀, ⟪w₀, p.1⟫_ℝ) := by
  change (borderedProdEquiv hunit).toContinuousLinearMap p = _
  rw [borderedProdEquiv_toContinuousLinearMap, borderedProdMap_apply]

section RankSignTheorems

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- Under strong Legendre coercivity at `(z, w₀)`, `ker B(z) = span{w₀}`. -/
theorem gohMap_eq_zero_iff_span {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) {z : TauCeti.CotangentBundle I M}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1) (hgoh₀ : gohMap X z w₀ = 0)
    {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y)
    (w : EuclideanSpace ℝ (Fin d)) : gohMap X z w = 0 ↔ ∃ α : ℝ, w = α • w₀ := by
  constructor
  · intro hgoh
    let y : EuclideanSpace ℝ (Fin d) := w - ⟪w, w₀⟫_ℝ • w₀
    have hy_perp : ⟪y, w₀⟫_ℝ = 0 := by
      simp only [y, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw₀]; ring
    have hgoh_y : gohMap X z y = 0 := by
      simp only [y, gohMap_sub hX, gohMap_smul hX, hgoh, hgoh₀, smul_zero, sub_zero]
    have hleg0 : legendreFormAt X z w₀ y = 0 := by
      rw [legendreFormAt_def, ← neg_neg (bracketTrilinear X z w₀ y y),
        ← bracketTrilinear_antisymm_left, (gohMap_eq_zero_iff hX z y).mp hgoh_y w₀ y,
        bracketTrilinear_self_left, neg_zero]
    have hsq : ‖y‖ ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right ((hLeg y hy_perp).trans_eq hleg0) hc) (sq_nonneg _)
    exact ⟨⟪w, w₀⟫_ℝ, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))⟩
  · rintro ⟨α, rfl⟩; rw [gohMap_smul hX, hgoh₀, smul_zero]

/-- Under strong Legendre coercivity at `(z, w₀)`, `ker R(q, λ, w₀) = span{w₀}`. -/
theorem legendreMatrix_mulVec_eq_zero_iff {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) {z : TauCeti.CotangentBundle I M}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1) (hgoh₀ : gohMap X z w₀ = 0)
    {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y)
    (y : EuclideanSpace ℝ (Fin d)) :
    (legendreMatrix X z w₀) *ᵥ y.ofLp = 0 ↔ ∃ α : ℝ, y = α • w₀ := by
  have hw₀_ker : (legendreMatrix X z w₀) *ᵥ w₀.ofLp = 0 := by
    rw [← isSymm_legendreMatrix_of_gohMap_eq_zero hgoh₀]
    exact legendreMatrix_transpose_mulVec_self hX z w₀
  constructor
  · intro hy
    let v : EuclideanSpace ℝ (Fin d) := y - ⟪y, w₀⟫_ℝ • w₀
    have hv_perp : ⟪v, w₀⟫_ℝ = 0 := by
      simp only [v, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw₀]; ring
    have hv_ker : (legendreMatrix X z w₀) *ᵥ v.ofLp = 0 := by
      change (legendreMatrix X z w₀) *ᵥ (y.ofLp - ⟪y, w₀⟫_ℝ • w₀.ofLp) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy, hw₀_ker, smul_zero, sub_zero]
    have hleg0 : legendreFormAt X z w₀ v = 0 := by
      rw [legendreFormAt_eq_inner_legendreMatrix hX, hv_ker]; simp [inner_zero_right]
    have hsq : ‖v‖ ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right ((hLeg v hv_perp).trans_eq hleg0) hc) (sq_nonneg _)
    exact ⟨⟪y, w₀⟫_ℝ, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))⟩
  · rintro ⟨α, rfl⟩
    change (legendreMatrix X z w₀) *ᵥ (α • w₀.ofLp) = 0
    rw [Matrix.mulVec_smul, hw₀_ker, smul_zero]

/-- Uniqueness of the unit control direction in `ker B(z)` with positive Legendre form on
`w⊥`. -/
theorem unique_unit_gohMap_of_pos {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1)
    (hgoh₀ : gohMap X z w₀ = 0) {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hgoh : gohMap X z w = 0)
    (hpos : ∀ y : EuclideanSpace ℝ (Fin d), y ≠ 0 → ⟪y, w⟫_ℝ = 0 →
      0 < legendreFormAt X z w y) : w = w₀ := by
  obtain ⟨α, rfl⟩ := (gohMap_eq_zero_iff_span hX hw₀ hgoh₀ hc hLeg w).mp hgoh
  have habs : |α| = 1 := by simpa [norm_smul, hw₀, Real.norm_eq_abs] using hw
  rcases abs_eq zero_le_one |>.mp habs with rfl | rfl
  · exact one_smul ℝ w₀
  · exfalso; obtain ⟨y, hy_perp, hy_norm⟩ := nonempty_orthogonalUnitSphere hd w₀
    have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy_norm
    have hgt := hpos y hy0 (by rw [real_inner_smul_right, hy_perp, mul_zero])
    have hneg : legendreFormAt X z ((-1 : ℝ) • w₀) y = -legendreFormAt X z w₀ y := by
      rw [neg_one_smul, legendreFormAt_neg_left hX]
    have hle := hLeg y hy_perp; rw [hy_norm, one_pow, mul_one] at hle; linarith

theorem borderedMatrix_mulVec_injective {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1)
    (hgoh₀ : gohMap X z w₀ = 0) {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y) :
    Function.Injective (borderedMatrix X z w₀).mulVec := by
  change Function.Injective (borderedMatrix X z w₀).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro v hv
  change (borderedMatrix X z w₀) *ᵥ v = 0 at hv
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
  let α : ℝ := v (Sum.inr 0)
  have hy_perp : ⟪y, w₀⟫_ℝ = 0 := by
    have hrow := congrFun hv (Sum.inr 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      borderedMatrix_inr_inl, borderedMatrix_inr_inr, zero_mul, add_zero, Pi.zero_apply] at hrow
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simpa [y, mul_comm] using hrow
  have hrow_inl : ∀ i : Fin d, ((legendreMatrix X z w₀) *ᵥ y.ofLp) i + α * w₀ i = 0 := fun i ↦ by
    have hrow := congrFun hv (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      borderedMatrix_inl_inl, borderedMatrix_inl_inr, Pi.zero_apply] at hrow
    simpa [y, α, Matrix.mulVec, dotProduct, mul_comm] using hrow
  have hα : α = 0 := by
    have hsum : ∑ i : Fin d, w₀ i * (((legendreMatrix X z w₀) *ᵥ y.ofLp) i + α * w₀ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hrow_inl i, mul_zero]
    have hquad : ∑ i : Fin d, w₀ i * ((legendreMatrix X z w₀) *ᵥ y.ofLp) i = 0 := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      calc ∑ i : Fin d, w₀ i * (legendreMatrix X z w₀ i j * y j)
          = (∑ i : Fin d, w₀ i * legendreMatrix X z w₀ i j) * y j := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [sum_mul_legendreMatrix_eq_zero hX z w₀ j, zero_mul]
    have hnorm : ∑ i : Fin d, w₀ i * (α * w₀ i) = α * ‖w₀‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [mul_add, Finset.sum_add_distrib, hquad, zero_add, hnorm, hw₀, one_pow, mul_one]
      at hsum
    exact hsum
  have hy_ker : (legendreMatrix X z w₀) *ᵥ y.ofLp = 0 :=
    funext fun i ↦ by have h := hrow_inl i; rwa [hα, zero_mul, add_zero] at h
  obtain ⟨β, hβ⟩ := (legendreMatrix_mulVec_eq_zero_iff hX hw₀ hgoh₀ hc hLeg y).mp hy_ker
  have hβ0 : β = 0 := by
    rwa [hβ, real_inner_smul_left, real_inner_self_eq_norm_sq, hw₀, one_pow, mul_one] at hy_perp
  have hy0 : y = 0 := by rw [hβ, hβ0, zero_smul]
  ext x; rcases x with i | k
  · exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hy0
  · fin_cases k; exact hα

/-- Under strong Legendre coercivity at `(z, w₀)`, the bordered matrix is a unit. -/
theorem isUnit_borderedMatrix {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1)
    (hgoh₀ : gohMap X z w₀ = 0) {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y) : IsUnit (borderedMatrix X z w₀) :=
  Matrix.mulVec_injective_iff_isUnit.mp (borderedMatrix_mulVec_injective hX hw₀ hgoh₀ hc hLeg)

theorem borderedMatrix_det_ne_zero {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1)
    (hgoh₀ : gohMap X z w₀ = 0) {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y) : (borderedMatrix X z w₀).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_borderedMatrix hX hw₀ hgoh₀ hc hLeg) |>.ne_zero

theorem isInvertible_borderedCLM {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1)
    (hgoh₀ : gohMap X z w₀ = 0) {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y) :
    (borderedCLM X z w₀).IsInvertible := by
  let e := borderedEquiv (isUnit_borderedMatrix hX hw₀ hgoh₀ hc hLeg)
  rw [← borderedEquiv_toContinuousLinearMap (isUnit_borderedMatrix hX hw₀ hgoh₀ hc hLeg)]
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := e.symm)
    (ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x)
    (ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x)

theorem isInvertible_borderedProdMap {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : ‖w₀‖ = 1)
    (hgoh₀ : gohMap X z w₀ = 0) {c : ℝ} (hc : 0 < c)
    (hLeg : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, w₀⟫_ℝ = 0 →
      c * ‖y‖ ^ 2 ≤ legendreFormAt X z w₀ y) :
    (borderedProdMap X z w₀).IsInvertible := by
  rw [borderedProdMap_def, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]
  exact isInvertible_borderedCLM hX hw₀ hgoh₀ hc hLeg

end RankSignTheorems

end RankAndSign

/-! ### 6. Frame-change invariance -/

section FrameInvariance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Transformed frame `Y_a(x) = ∑ i, R(x)_{ia} X_i(x)`. -/
def frameChangeField {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (R : M → Matrix (Fin d) (Fin d) ℝ) (a : Fin d) (x : M) : TangentSpace I x :=
  ∑ i : Fin d, R x i a • X i x

lemma frameChangeField_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (R : M → Matrix (Fin d) (Fin d) ℝ) :
    frameChangeField X R = fun a x ↦ ∑ i : Fin d, R x i a • X i x := by rfl

@[simp, grind =]
lemma frameChangeField_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (R : M → Matrix (Fin d) (Fin d) ℝ) (a : Fin d) (x : M) :
    frameChangeField X R a x = ∑ i : Fin d, R x i a • X i x := by rfl

private lemma contMDiffAt_sum_vf [IsManifold I ∞ M] {ι : Type*} (s : Finset ι)
    {V : ι → (x : M) → TangentSpace I x} {x : M}
    (hV : ∀ i ∈ s, ContMDiffAt I I.tangent ∞ (T% (V i)) x) :
    ContMDiffAt I I.tangent ∞ (T% (∑ i ∈ s, V i)) x := by
  have hsec : (T% (∑ i ∈ s, V i)) = fun y ↦ ⟨y, ∑ i ∈ s, V i y⟩ :=
    funext fun y ↦ congrArg (Bundle.TotalSpace.mk' E y) (Finset.sum_apply y s V)
  rw [hsec]; exact ContMDiffAt.sum_section (V := TangentSpace I) hV

private lemma frameChangeField_eq_sum {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (R : M → Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    frameChangeField X R a = ∑ i : Fin d, (fun y ↦ R y i a) • X i := by
  ext x; rw [frameChangeField_apply, Finset.sum_apply]; rfl

private lemma controlField_eq_sum {d : ℕ} (Z : Fin d → (x : M) → TangentSpace I x)
    (u : EuclideanSpace ℝ (Fin d)) :
    controlField Z u = ∑ p : Fin d, u p • Z p := by
  ext x; rw [controlField_apply, Finset.sum_apply]; rfl

section FrameHelpers

variable [CompleteSpace E] [IsManifold I ∞ M]

private lemma contMDiffAt_mlieBracket {U V : (x : M) → TangentSpace I x} {x : M}
    (hU : ContMDiffAt I I.tangent ∞ (T% U) x) (hV : ContMDiffAt I I.tangent ∞ (T% V) x) :
    ContMDiffAt I I.tangent ∞ (T% (VectorField.mlieBracket I U V)) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I (↑(⊤ : ℕ∞) + 1) M := by convert ‹IsManifold I ∞ M›; simp
  exact hU.mlieBracket_vectorField (m := ⊤) (n := ⊤) hV (by simp)

private lemma mlieBracket_sum_left_of_contMDiffAt {ι : Type*} (s : Finset ι)
    {V : ι → (x : M) → TangentSpace I x} {W : (x : M) → TangentSpace I x} {x : M}
    (hV : ∀ i ∈ s, ContMDiffAt I I.tangent ∞ (T% (V i)) x) :
    VectorField.mlieBracket I (∑ i ∈ s, V i) W x =
      ∑ i ∈ s, VectorField.mlieBracket I (V i) W x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact congrFun VectorField.mlieBracket_zero_left x
  | insert i s hi ih =>
    have hVi := (hV i (Finset.mem_insert_self i s)).mdifferentiableAt (by simp)
    have hVs := (contMDiffAt_sum_vf s fun j hj ↦
      hV j (Finset.mem_insert_of_mem hj)).mdifferentiableAt (by simp)
    rw [Finset.sum_insert hi, VectorField.mlieBracket_add_left hVi hVs, Finset.sum_insert hi,
      ih fun j hj ↦ hV j (Finset.mem_insert_of_mem hj)]

private lemma mlieBracket_sum_right_of_contMDiffAt {ι : Type*} (s : Finset ι)
    {V : (x : M) → TangentSpace I x} {W : ι → (x : M) → TangentSpace I x} {x : M}
    (hW : ∀ i ∈ s, ContMDiffAt I I.tangent ∞ (T% (W i)) x) :
    VectorField.mlieBracket I V (∑ i ∈ s, W i) x =
      ∑ i ∈ s, VectorField.mlieBracket I V (W i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact congrFun VectorField.mlieBracket_zero_right x
  | insert i s hi ih =>
    have hWi := (hW i (Finset.mem_insert_self i s)).mdifferentiableAt (by simp)
    have hWs := (contMDiffAt_sum_vf s fun j hj ↦
      hW j (Finset.mem_insert_of_mem hj)).mdifferentiableAt (by simp)
    rw [Finset.sum_insert hi, VectorField.mlieBracket_add_right hWi hWs, Finset.sum_insert hi,
      ih fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)]

private lemma lam_mlieBracket_smul_left {q : M} (lam_q : TangentSpace I q →L[ℝ] ℝ)
    {f : M → ℝ} {A B : (x : M) → TangentSpace I x}
    (hf : MDiffAt f q) (hA : MDiffAt (T% A) q) (hlamA : lam_q (A q) = 0) :
    lam_q (VectorField.mlieBracket I (f • A) B q) =
      f q * lam_q (VectorField.mlieBracket I A B q) := by
  rw [VectorField.mlieBracket_smul_left hf hA, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, hlamA, mul_zero, zero_add]

private lemma lam_mlieBracket_smul_right {q : M} (lam_q : TangentSpace I q →L[ℝ] ℝ)
    {f : M → ℝ} {A B : (x : M) → TangentSpace I x}
    (hf : MDiffAt f q) (hB : MDiffAt (T% B) q) (hlamB : lam_q (B q) = 0) :
    lam_q (VectorField.mlieBracket I A (f • B) q) =
      f q * lam_q (VectorField.mlieBracket I A B q) := by
  rw [VectorField.mlieBracket_smul_right hf hB, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, hlamB, mul_zero, zero_add]

private lemma lam_iteratedBracket_smul_left {O : Set M} (hO : IsOpen O) {q : M} (hq : q ∈ O)
    (lam_q : TangentSpace I q →L[ℝ] ℝ) {f : M → ℝ} {A B C : (x : M) → TangentSpace I x}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f O) (hA : ContMDiffOn I I.tangent ∞ (T% A) O)
    (hB : ContMDiffOn I I.tangent ∞ (T% B) O) (hlamA : lam_q (A q) = 0)
    (hlamAB : lam_q (VectorField.mlieBracket I A B q) = 0)
    (hlamAC : lam_q (VectorField.mlieBracket I A C q) = 0) :
    lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I (f • A) B) C q) =
      f q * lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I A B) C q) := by
  have hev : VectorField.mlieBracket I (f • A) B =ᶠ[𝓝 q]
      ((fun x ↦ -mvfderiv I f x (B x)) • A) + (f • VectorField.mlieBracket I A B) := by
    filter_upwards [hO.mem_nhds hq] with x hx
    exact VectorField.mlieBracket_smul_left
      ((hf.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hA.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
  have hfq := hf.contMDiffAt (hO.mem_nhds hq)
  have hAq := hA.contMDiffAt (hO.mem_nhds hq)
  have hBq := hB.contMDiffAt (hO.mem_nhds hq)
  have hder : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ -mvfderiv I f x (B x)) q :=
    ((hfq.contMDiffAt_mvfderiv_apply (by simp)).comp q hBq).neg
  have hABq := contMDiffAt_mlieBracket hAq hBq
  refine (congrArg lam_q (hev.mlieBracket_vectorField_eq .rfl)).trans ?_
  rw [VectorField.mlieBracket_add_left ((hder.smul_section hAq).mdifferentiableAt (by simp))
      ((hfq.smul_section hABq).mdifferentiableAt (by simp)), map_add,
    lam_mlieBracket_smul_left lam_q (hder.mdifferentiableAt (by simp))
      (hAq.mdifferentiableAt (by simp)) hlamA,
    lam_mlieBracket_smul_left lam_q (hfq.mdifferentiableAt (by simp))
      (hABq.mdifferentiableAt (by simp)) hlamAB, hlamAC, mul_zero, zero_add]

private lemma lam_iteratedBracket_smul_mid {O : Set M} (hO : IsOpen O) {q : M} (hq : q ∈ O)
    (lam_q : TangentSpace I q →L[ℝ] ℝ) {g : M → ℝ} {A B C : (x : M) → TangentSpace I x}
    (hg : ContMDiffOn I 𝓘(ℝ) ∞ g O) (hA : ContMDiffOn I I.tangent ∞ (T% A) O)
    (hB : ContMDiffOn I I.tangent ∞ (T% B) O) (hlamB : lam_q (B q) = 0)
    (hlamBA : lam_q (VectorField.mlieBracket I B A q) = 0)
    (hlamBC : lam_q (VectorField.mlieBracket I B C q) = 0) :
    lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I A (g • B)) C q) =
      g q * lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I A B) C q) := by
  rw [VectorField.mlieBracket_swap (V := A) (W := g • B), VectorField.mlieBracket_neg_left,
    map_neg, lam_iteratedBracket_smul_left hO hq lam_q hg hB hA hlamB hlamBA hlamBC,
    VectorField.mlieBracket_swap (V := A) (W := B), VectorField.mlieBracket_neg_left, map_neg]
  ring

private lemma lam_mlieBracket_frameChange_aux {d : ℕ} {O : Set M} (hO : IsOpen O) {q : M}
    (hq : q ∈ O) (lam_q : TangentSpace I q →L[ℝ] ℝ)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ R x i j) O)
    (hlam₁ : ∀ i, lam_q (X i q) = 0) (a b : Fin d) :
    lam_q (VectorField.mlieBracket I (frameChangeField X R a)
      (frameChangeField X R b) q) = ∑ i : Fin d, ∑ j : Fin d,
        R q i a * R q j b * lam_q (VectorField.mlieBracket I (X i) (X j) q) := by
  have hterm : ∀ k c, ContMDiffAt I I.tangent ∞ (T% ((fun x ↦ R x k c) • X k)) q := fun k c ↦
    ((hR k c).contMDiffAt (hO.mem_nhds hq)).smul_section ((hX k).contMDiffAt (hO.mem_nhds hq))
  rw [frameChangeField_eq_sum X R a, frameChangeField_eq_sum X R b,
    mlieBracket_sum_left_of_contMDiffAt Finset.univ (fun i _ ↦ hterm i a), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mlieBracket_sum_right_of_contMDiffAt Finset.univ (fun j _ ↦ hterm j b), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lam_mlieBracket_smul_left lam_q
      (((hR i a).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
      (((hX i).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) (hlam₁ i),
    lam_mlieBracket_smul_right lam_q
      (((hR j b).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
      (((hX j).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) (hlam₁ j),
    mul_assoc, mul_left_comm]

private lemma lam_iteratedBracket_frameChange_aux {d : ℕ} {O : Set M} (hO : IsOpen O) {q : M}
    (hq : q ∈ O) (lam_q : TangentSpace I q →L[ℝ] ℝ)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ R x i j) O)
    (hlam₁ : ∀ i, lam_q (X i q) = 0)
    (hlam₂ : ∀ i j, lam_q (VectorField.mlieBracket I (X i) (X j) q) = 0) (a b c : Fin d) :
    lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I (frameChangeField X R a)
      (frameChangeField X R b)) (frameChangeField X R c) q) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, R q i a * R q j b * R q k c *
        lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I (X i) (X j)) (X k) q) := by
  have htermOn : ∀ i c', ContMDiffOn I I.tangent ∞ (T% ((fun x ↦ R x i c') • X i)) O :=
    fun i c' ↦ (hR i c').smul_section (hX i)
  let P : Fin d → Fin d → (x : M) → TangentSpace I x := fun i j ↦
    VectorField.mlieBracket I ((fun y ↦ R y i a) • X i) ((fun y ↦ R y j b) • X j)
  have hpairOn : ∀ i j, ContMDiffOn I I.tangent ∞ (T% (P i j)) O :=
    fun i j x hx ↦ (contMDiffAt_mlieBracket ((htermOn i a).contMDiffAt (hO.mem_nhds hx))
      ((htermOn j b).contMDiffAt (hO.mem_nhds hx))).contMDiffWithinAt
  have hev : VectorField.mlieBracket I (frameChangeField X R a) (frameChangeField X R b) =ᶠ[𝓝 q]
      ∑ i : Fin d, ∑ j : Fin d, P i j := by
    filter_upwards [hO.mem_nhds hq] with x hx
    refine (by rw [frameChangeField_eq_sum X R a, frameChangeField_eq_sum X R b,
      mlieBracket_sum_left_of_contMDiffAt Finset.univ
        (fun i _ ↦ (htermOn i a).contMDiffAt (hO.mem_nhds hx))] :
      VectorField.mlieBracket I (frameChangeField X R a) (frameChangeField X R b) x = _).trans ?_
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_apply x Finset.univ _).symm
    exact (mlieBracket_sum_right_of_contMDiffAt Finset.univ
      (fun j _ ↦ (htermOn j b).contMDiffAt (hO.mem_nhds hx))).trans
      (Finset.sum_apply x Finset.univ (P i)).symm
  refine (congrArg lam_q ((hev.mlieBracket_vectorField_eq .rfl).trans
    (mlieBracket_sum_left_of_contMDiffAt Finset.univ fun i _ ↦ contMDiffAt_sum_vf Finset.univ
      fun j _ ↦ (hpairOn i j).contMDiffAt (hO.mem_nhds hq)))).trans ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (congrArg lam_q (mlieBracket_sum_left_of_contMDiffAt Finset.univ
    fun j _ ↦ (hpairOn i j).contMDiffAt (hO.mem_nhds hq))).trans ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [P]
  rw [frameChangeField_eq_sum X R c, mlieBracket_sum_right_of_contMDiffAt Finset.univ
      (fun k _ ↦ (htermOn k c).contMDiffAt (hO.mem_nhds hq)), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lam_mlieBracket_smul_right lam_q
    (((hR k c).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
    (((hX k).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) (hlam₁ k)]
  have hlam_iBj : lam_q (VectorField.mlieBracket I (X i) ((fun y ↦ R y j b) • X j) q) = 0 := by
    rw [lam_mlieBracket_smul_right lam_q
      (((hR j b).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
      (((hX j).contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) (hlam₁ j),
      hlam₂ i j, mul_zero]
  rw [lam_iteratedBracket_smul_left hO hq lam_q (hR i a) (hX i) (htermOn j b)
      (hlam₁ i) hlam_iBj (hlam₂ i k),
    lam_iteratedBracket_smul_mid hO hq lam_q (hR j b) (hX i) (hX j)
      (hlam₁ j) (hlam₂ j i) (hlam₂ j k)]; ring

private lemma bracketTrilinear_eq_sum_of_contMDiffOn {d : ℕ} {O : Set M} (hO : IsOpen O)
    {z : TauCeti.CotangentBundle I M} (hz : z.proj ∈ O)
    {Z : Fin d → (x : M) → TangentSpace I x}
    (hZ : ∀ i, ContMDiffOn I I.tangent ∞ (T% (Z i)) O) (u v w : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear Z z u v w = ∑ p : Fin d, ∑ q' : Fin d, ∑ r : Fin d, u p * v q' * w r *
      z.2 (VectorField.mlieBracket I (VectorField.mlieBracket I (Z p) (Z q')) (Z r) z.proj) := by
  have hZ_pair : ∀ p q', ContMDiffOn I I.tangent ∞
      (T% (VectorField.mlieBracket I (Z p) (Z q'))) O := fun p q' x hx ↦
    (contMDiffAt_mlieBracket ((hZ p).contMDiffAt (hO.mem_nhds hx))
      ((hZ q').contMDiffAt (hO.mem_nhds hx))).contMDiffWithinAt
  let Q : Fin d → Fin d → (x : M) → TangentSpace I x := fun p q' ↦
    (u p * v q') • VectorField.mlieBracket I (Z p) (Z q')
  have hev : VectorField.mlieBracket I (controlField Z u) (controlField Z v) =ᶠ[𝓝 z.proj]
      ∑ p : Fin d, ∑ q' : Fin d, Q p q' := by
    filter_upwards [hO.mem_nhds hz] with x hx
    refine (by rw [controlField_eq_sum Z u, controlField_eq_sum Z v,
      mlieBracket_sum_left_of_contMDiffAt Finset.univ
        (fun p _ ↦ ((hZ p).contMDiffAt (hO.mem_nhds hx)).const_smul_section)] :
      VectorField.mlieBracket I (controlField Z u) (controlField Z v) x = _).trans ?_
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (Finset.sum_apply x Finset.univ _).symm
    refine (mlieBracket_sum_right_of_contMDiffAt Finset.univ
      (fun q' _ ↦ ((hZ q').contMDiffAt (hO.mem_nhds hx)).const_smul_section)).trans ?_
    refine (Finset.sum_congr rfl fun q' _ ↦ ?_).trans (Finset.sum_apply x Finset.univ (Q p)).symm
    exact (VectorField.mlieBracket_const_smul_left
        (((hZ p).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))).trans
      ((congrArg (u p • ·) (VectorField.mlieBracket_const_smul_right
        (((hZ q').contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)))).trans
        (smul_smul (u p) (v q') (VectorField.mlieBracket I (Z p) (Z q') x)))
  rw [bracketTrilinear_def]
  refine (congrArg z.2 ((hev.mlieBracket_vectorField_eq .rfl).trans
    (mlieBracket_sum_left_of_contMDiffAt Finset.univ fun p _ ↦ contMDiffAt_sum_vf Finset.univ
      fun q' _ ↦ ((hZ_pair p q').contMDiffAt (hO.mem_nhds hz)).const_smul_section))).trans ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine (congrArg z.2 (mlieBracket_sum_left_of_contMDiffAt Finset.univ
    fun q' _ ↦ ((hZ_pair p q').contMDiffAt (hO.mem_nhds hz)).const_smul_section)).trans ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
  dsimp only [Q]
  rw [VectorField.mlieBracket_const_smul_left
      (((hZ_pair p q').contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)),
    map_smul, smul_eq_mul, controlField_eq_sum Z w,
    mlieBracket_sum_right_of_contMDiffAt Finset.univ
      (fun r _ ↦ ((hZ r).contMDiffAt (hO.mem_nhds hz)).const_smul_section),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [VectorField.mlieBracket_const_smul_right
      (((hZ r).contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)),
    map_smul, smul_eq_mul]; ring

private lemma sum_sum3_comm {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ i, ∑ j, ∑ k, f a i j k) = ∑ i, ∑ j, ∑ k, ∑ a, f a i j k := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private lemma inner_mulVec_of_transpose_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ * A = 1) (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (A *ᵥ v.ofLp), WithLp.toLp 2 (A *ᵥ w.ofLp)⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

private lemma norm_mulVec_of_transpose_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ * A = 1) (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  exact inner_mulVec_of_transpose_mul_self hA v v

end FrameHelpers

section MatrixFrameInvariance

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace

/-- Entrywise `C^∞` matrix-valued maps are `C^∞` for `Matrix.Norms.Operator`. -/
theorem contMDiffOn_matrix_of_entries {d : ℕ} {O : Set M} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hR : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ R x i j) O) :
    ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact L.contMDiff.comp_contMDiffOn
    (contMDiffOn_pi_module_iff.mpr fun i ↦ contMDiffOn_pi_module_iff.mpr fun j ↦ hR i j)

private lemma entries_contMDiffOn_of_matrix {d : ℕ} {O : Set M} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O) :
    ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ R x i j) O := fun i j ↦ by
  let Lij : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Lij.contMDiff.comp_contMDiffOn hR

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- Transformation law for first-order Lie brackets under a smooth change of frame when the
covector annihilates the frame at `q`. -/
theorem lam_mlieBracket_frameChange {d : ℕ} {O : Set M} (hO : IsOpen O) {q : M} (hq : q ∈ O)
    (lam_q : TangentSpace I q →L[ℝ] ℝ) {X : Fin d → (x : M) → TangentSpace I x}
    {R : M → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ i, lam_q (X i q) = 0) (a b : Fin d) :
    lam_q (VectorField.mlieBracket I (frameChangeField X R a)
      (frameChangeField X R b) q) = ∑ i : Fin d, ∑ j : Fin d,
        R q i a * R q j b * lam_q (VectorField.mlieBracket I (X i) (X j) q) :=
  lam_mlieBracket_frameChange_aux hO hq lam_q hX (entries_contMDiffOn_of_matrix hR) hlam₁ a b

/-- Transformation law for length-three Lie brackets under a smooth change of frame when the
covector annihilates the frame and its pairwise brackets at `q`. -/
theorem lam_iteratedBracket_frameChange {d : ℕ} {O : Set M} (hO : IsOpen O) {q : M} (hq : q ∈ O)
    (lam_q : TangentSpace I q →L[ℝ] ℝ) {X : Fin d → (x : M) → TangentSpace I x}
    {R : M → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ i, lam_q (X i q) = 0)
    (hlam₂ : ∀ i j, lam_q (VectorField.mlieBracket I (X i) (X j) q) = 0) (a b c : Fin d) :
    lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I (frameChangeField X R a)
      (frameChangeField X R b)) (frameChangeField X R c) q) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, R q i a * R q j b * R q k c *
        lam_q (VectorField.mlieBracket I (VectorField.mlieBracket I (X i) (X j)) (X k) q) :=
  lam_iteratedBracket_frameChange_aux hO hq lam_q hX
    (entries_contMDiffOn_of_matrix hR) hlam₁ hlam₂ a b c

theorem bracketTrilinear_frameChange {d : ℕ} {O : Set M} (hO : IsOpen O)
    {z : TauCeti.CotangentBundle I M} (hz : z.proj ∈ O)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ i, z.2 (X i z.proj) = 0)
    (hlam₂ : ∀ i j, z.2 (VectorField.mlieBracket I (X i) (X j) z.proj) = 0)
    (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear (frameChangeField X R) z a b c =
      bracketTrilinear X z (WithLp.toLp 2 (R z.proj *ᵥ a.ofLp))
        (WithLp.toLp 2 (R z.proj *ᵥ b.ofLp)) (WithLp.toLp 2 (R z.proj *ᵥ c.ofLp)) := by
  have hRe := entries_contMDiffOn_of_matrix hR
  have hY : ∀ k, ContMDiffOn I I.tangent ∞ (T% (frameChangeField X R k)) O := fun k ↦ by
    have heq : (fun x ↦ (frameChangeField X R k x : TangentBundle I M)) =
        T% fun x ↦ ∑ i, ((fun y ↦ R y i k) • X i) x :=
      funext fun x ↦ by simp [frameChangeField_apply]
    rw [heq]; exact ContMDiffOn.sum_section fun i _ ↦ (hRe i k).smul_section (hX i)
  rw [bracketTrilinear_eq_sum_of_contMDiffOn hO hz hY,
    bracketTrilinear_eq_sum_of_contMDiffOn hO hz hX]
  let T : Fin d → Fin d → Fin d → ℝ := fun i j k ↦
    z.2 (VectorField.mlieBracket I (VectorField.mlieBracket I (X i) (X j)) (X k) z.proj)
  let F : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℝ := fun p q' r i j k ↦
    a p * b q' * c r * (R z.proj i p * R z.proj j q' * R z.proj k r * T i j k)
  have hRhs : ∀ i j k, (∑ p, R z.proj i p * a p) * (∑ q', R z.proj j q' * b q') *
      (∑ r, R z.proj k r * c r) * T i j k = ∑ p, ∑ q', ∑ r, F p q' r i j k := fun i j k ↦ by
    have h1 : (∑ p, R z.proj i p * a p) * (∑ q', R z.proj j q' * b q') =
        ∑ p, ∑ q', (R z.proj i p * a p) * (R z.proj j q' * b q') := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [h1, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by dsimp [F]; ring
  have hLhs : (∑ p, ∑ q', ∑ r, a p * b q' * c r *
      ∑ i, ∑ j, ∑ k, R z.proj i p * R z.proj j q' * R z.proj k r * T i j k) =
      ∑ p, ∑ q', ∑ r, ∑ i, ∑ j, ∑ k, F p q' r i j k :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦
      Finset.sum_congr rfl fun r _ ↦ by simp only [Finset.mul_sum]; rfl
  have hRhs_sum : (∑ i, ∑ j, ∑ k, (∑ p, R z.proj i p * a p) * (∑ q', R z.proj j q' * b q') *
      (∑ r, R z.proj k r * c r) * T i j k) = ∑ i, ∑ j, ∑ k, ∑ p, ∑ q', ∑ r, F p q' r i j k :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ hRhs i j k
  simp only [lam_iteratedBracket_frameChange_aux hO hz z.2 hX hRe hlam₁ hlam₂]
  change (∑ p, ∑ q', ∑ r, a p * b q' * c r *
      ∑ i, ∑ j, ∑ k, R z.proj i p * R z.proj j q' * R z.proj k r * T i j k) =
    ∑ i, ∑ j, ∑ k, (∑ p, R z.proj i p * a p) * (∑ q', R z.proj j q' * b q') *
      (∑ r, R z.proj k r * c r) * T i j k
  rw [hLhs, hRhs_sum]
  exact (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ sum_sum3_comm _).trans
    ((Finset.sum_congr rfl fun p _ ↦ sum_sum3_comm _).trans (sum_sum3_comm _))

theorem legendreFormAt_frameChange {d : ℕ} {O : Set M} (hO : IsOpen O)
    {z : TauCeti.CotangentBundle I M} (hz : z.proj ∈ O)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ i, z.2 (X i z.proj) = 0)
    (hlam₂ : ∀ i j, z.2 (VectorField.mlieBracket I (X i) (X j) z.proj) = 0)
    (u₀ w : EuclideanSpace ℝ (Fin d)) :
    legendreFormAt (frameChangeField X R) z u₀ w =
      legendreFormAt X z (WithLp.toLp 2 (R z.proj *ᵥ u₀.ofLp))
        (WithLp.toLp 2 (R z.proj *ᵥ w.ofLp)) := by
  rw [legendreFormAt_def, legendreFormAt_def, bracketTrilinear_frameChange hO hz hX hR hlam₁ hlam₂]

/-- Invariance of the Goh condition under a smooth change of frame. -/
theorem satisfiesGoh_frameChange {d : ℕ} {O : Set M} (hO : IsOpen O)
    {q : ℝ → M} (hqO : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ O)
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam_proj : ∀ t ∈ Icc (0 : ℝ) 1, (lam t).proj = q t)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (lam t).2 (X i (q t)) = 0)
    (hgoh : SatisfiesGoh X q lam) : SatisfiesGoh (frameChangeField X R) q lam := by
  rw [satisfiesGoh_iff] at hgoh ⊢; intro t ht a b
  have hlam₁' : ∀ i, (lam t).2 (X i (lam t).proj) = 0 := fun i ↦
    (congrArg (fun x : M ↦ (lam t).2 (X i x)) (hlam_proj t ht)).trans (hlam₁ t ht i)
  have hgoh' : ∀ i j, (lam t).2 (VectorField.mlieBracket I (X i) (X j) (lam t).proj) = 0 :=
    fun i j ↦ (congrArg (fun x : M ↦ (lam t).2 (VectorField.mlieBracket I (X i) (X j) x))
      (hlam_proj t ht)).trans (hgoh t ht i j)
  have hmain := lam_mlieBracket_frameChange hO (hlam_proj t ht ▸ hqO t ht) (lam t).2
    hX hR hlam₁' a b
  simp_rw [hgoh', mul_zero, Finset.sum_const_zero] at hmain
  exact (congrArg (fun x : M ↦ (lam t).2 (VectorField.mlieBracket I
    (frameChangeField X R a) (frameChangeField X R b) x)) (hlam_proj t ht).symm).trans hmain

theorem satisfiesStrongLegendre_frameChange_of_control {d : ℕ} {O : Set M} (hO : IsOpen O)
    {q : ℝ → M} (hqO : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ O)
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam_proj : ∀ t ∈ Icc (0 : ℝ) 1, (lam t).proj = q t)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (lam t).2 (X i (q t)) = 0)
    (hgoh : SatisfiesGoh X q lam)
    (hR_orth : ∀ t ∈ Icc (0 : ℝ) 1, (R (q t))ᵀ * R (q t) = 1)
    {u u' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hRu : ∀ t ∈ Icc (0 : ℝ) 1, R (q t) *ᵥ (u' t).ofLp = (u t).ofLp)
    (hu_leb : ∀ t : ℝ, IsLebesguePointOn u' t → IsLebesguePointOn u t)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    SatisfiesStrongLegendre (frameChangeField X R) u' lam c := by
  rw [satisfiesStrongLegendre_def] at hLeg ⊢; rw [satisfiesGoh_iff] at hgoh
  refine ⟨hLeg.1, fun t ht w hw ↦ ?_⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := (isLebesguePointOn_iff u' t).mp ht |>.1
  have hlam₁' : ∀ i, (lam t).2 (X i (lam t).proj) = 0 := fun i ↦
    (congrArg (fun x : M ↦ (lam t).2 (X i x)) (hlam_proj t ht_Icc)).trans (hlam₁ t ht_Icc i)
  have hgoh' : ∀ i j, (lam t).2 (VectorField.mlieBracket I (X i) (X j) (lam t).proj) = 0 :=
    fun i j ↦ (congrArg (fun x : M ↦ (lam t).2 (VectorField.mlieBracket I (X i) (X j) x))
      (hlam_proj t ht_Icc)).trans (hgoh t ht_Icc i j)
  let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (R (q t) *ᵥ w.ofLp)
  have hw'_perp : ⟪w', u t⟫_ℝ = 0 := by
    have hu_eq : u t = WithLp.toLp 2 (R (q t) *ᵥ (u' t).ofLp) := by rw [hRu t ht_Icc]
    rw [hu_eq, inner_mulVec_of_transpose_mul_self (hR_orth t ht_Icc) w (u' t), hw]
  have hw'_norm : ‖w'‖ = ‖w‖ := norm_mulVec_of_transpose_mul_self (hR_orth t ht_Icc) w
  have hform : legendreFormAt (frameChangeField X R) (lam t) (u' t) w =
      legendreFormAt X (lam t) (u t) w' := by
    rw [legendreFormAt_frameChange hO (hlam_proj t ht_Icc ▸ hqO t ht_Icc) hX hR hlam₁' hgoh',
      hlam_proj t ht_Icc, hRu t ht_Icc]
  rw [hform, ← hw'_norm]; exact hLeg.2 t (hu_leb t ht) w' hw'_perp

/-- Invariance of the strong Legendre condition (preserving the constant `c`) under a smooth
orthogonal change of frame aligning the first frame vector with the reference control. -/
theorem satisfiesStrongLegendre_frameChange {d : ℕ} {O : Set M} (hO : IsOpen O)
    {q : ℝ → M} (hqO : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ O)
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam_proj : ∀ t ∈ Icc (0 : ℝ) 1, (lam t).proj = q t)
    {X : Fin d → (x : M) → TangentSpace I x} {R : M → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i, ContMDiffOn I I.tangent ∞ (T% (X i)) O)
    (hR : ContMDiffOn I 𝓘(ℝ, Matrix (Fin d) (Fin d) ℝ) ∞ R O)
    (hlam₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (lam t).2 (X i (q t)) = 0)
    (hgoh : SatisfiesGoh X q lam)
    (hR_orth : ∀ t ∈ Icc (0 : ℝ) 1, (R (q t))ᵀ * R (q t) = 1)
    {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hRu : ∀ t ∈ Icc (0 : ℝ) 1, R (q t) *ᵥ (e1Vec d).ofLp = (u t).ofLp)
    (hu_leb : ∀ t ∈ Icc (0 : ℝ) 1, IsLebesguePointOn u t)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    SatisfiesStrongLegendre (frameChangeField X R) (fun _ ↦ e1Vec d) lam c :=
  satisfiesStrongLegendre_frameChange_of_control hO hqO hlam_proj hX hR hlam₁ hgoh hR_orth
    hRu (fun t ht ↦ hu_leb t ((isLebesguePointOn_iff _ t).mp ht).1) hLeg

end MatrixFrameInvariance

end FrameInvariance

end
end Papers.arxiv_2610_10813
