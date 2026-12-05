module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Papers.arxiv_2601_04490.MetricAndWeights
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Distributions.StudentT.Quantile

/-!
# Multivariate Metric, Benchmarks, Trade-Off Exponents, and Operational Rules

Formalizes the operational calibration, hybrid acceptance, and grid-robustness rules of
`esson_born.tex` (`arXiv:2601.04490v2`), together with the
Student-$t$ and Pareto sub-cubic moment witnesses, trade-off rate exponent analysis, and
multivariate metric properties retained from `arXiv:2601.04490v1` (Appendix A), in
`namespace Papers.arxiv_2601_04490`.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Section 6 (`\label{sec:practice}`, `esson_born.tex:536-553`) & Appendix A Item 8
  (`esson_born.tex:602-606`, retaining `arXiv:2601.04490v1` Section 8): hybrid acceptance,
  grid robustness, VaR centering, and parametric bootstrap calibration.
* Section 1.2 (`\label{ass:moment}`, `esson_born.tex:142-145`) & Section 5 (`477-485`):
  Student-$t$ and Pareto sub-cubic moment witnesses.
* Section 2 (`\label{sec:empty}`, `esson_born.tex:174-211`) & Appendix A Item 2
  (`esson_born.tex:578-583`, retracting `arXiv:2601.04490v1` Proposition 4.2): trade-off upper
  exponent and $n^{-1/2}$ obstruction.
* Appendix A Item 4 (`esson_born.tex:589-590`, retracting `arXiv:2601.04490v1` Section 6):
  multivariate weighted Kolmogorov metric & joint-CDF uniqueness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2601_04490

/-! ### Multivariate Weighted Kolmogorov Metric -/

private lemma mv_term_le_one {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : ∀ x, 0 ≤ h x) {q : ℝ}
    (hq : 0 ≤ q) {F G : (Fin d → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) (x : Fin d → ℝ) :
    (1 + h x) ^ (-q) * |F x - G x| ≤ 1 :=
  (mul_le_mul ((Real.rpow_neg (by linarith [hh x] : 0 ≤ 1 + h x) q).symm ▸
      inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hh x]) hq))
    (abs_sub_le_iff.mpr ⟨by linarith [hF1 x, hG0 x], by linarith [hG1 x, hF0 x]⟩)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Boundedness above of the multivariate weighted discrepancy range for `[0, 1]` functions. -/
theorem bddAbove_multivariateWeightedKolmogorovDist_range {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) {q : ℝ} (hq : 0 ≤ q) {F G : (Fin d → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) :
    BddAbove (Set.range fun x : Fin d → ℝ ↦ (1 + h x) ^ (-q) * |F x - G x|) :=
  ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ mv_term_le_one hh hq hF0 hF1 hG0 hG1 x⟩

/-- Pointwise domination by `multivariateWeightedKolmogorovDist` under `BddAbove`. -/
theorem mul_abs_sub_le_multivariateWeightedKolmogorovDist {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (q : ℝ) {F G : (Fin d → ℝ) → ℝ}
    (hbdd : BddAbove (Set.range fun x : Fin d → ℝ ↦ (1 + h x) ^ (-q) * |F x - G x|))
    (x : Fin d → ℝ) :
    (1 + h x) ^ (-q) * |F x - G x| ≤ multivariateWeightedKolmogorovDist h q F G :=
  (multivariateWeightedKolmogorovDist_def h q F G).symm ▸ le_csSup hbdd ⟨x, rfl⟩

/-- Least-upper-bound characterization of `multivariateWeightedKolmogorovDist`. -/
theorem multivariateWeightedKolmogorovDist_le_iff {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) {q : ℝ} (hq : 0 ≤ q) {F G : (Fin d → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) {c : ℝ} :
    multivariateWeightedKolmogorovDist h q F G ≤ c ↔
      ∀ x : Fin d → ℝ, (1 + h x) ^ (-q) * |F x - G x| ≤ c :=
  ⟨fun hle x ↦ (mul_abs_sub_le_multivariateWeightedKolmogorovDist q
    (bddAbove_multivariateWeightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1) x).trans hle,
    fun hle ↦ (multivariateWeightedKolmogorovDist_def h q F G).symm ▸
      csSup_le ⟨_, 0, rfl⟩ (fun _ ⟨x, hx⟩ ↦ hx ▸ hle x)⟩

/-- Nonnegativity of `multivariateWeightedKolmogorovDist` when `0 ≤ h`. -/
theorem multivariateWeightedKolmogorovDist_nonneg {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) (q : ℝ) (F G : (Fin d → ℝ) → ℝ) :
    0 ≤ multivariateWeightedKolmogorovDist h q F G :=
  (multivariateWeightedKolmogorovDist_def h q F G).symm ▸ Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦
    hx ▸ mul_nonneg (Real.rpow_pos_of_pos (by linarith [hh x]) (-q)).le (abs_nonneg _)

/-- Upper bound `multivariateWeightedKolmogorovDist ≤ 1` for `[0, 1]`-valued functions. -/
theorem multivariateWeightedKolmogorovDist_le_one {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) {q : ℝ} (hq : 0 ≤ q) {F G : (Fin d → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) :
    multivariateWeightedKolmogorovDist h q F G ≤ 1 :=
  (multivariateWeightedKolmogorovDist_le_iff hh hq hF0 hF1 hG0 hG1).mpr
    (mv_term_le_one hh hq hF0 hF1 hG0 hG1)

/-- Reflexivity of `multivariateWeightedKolmogorovDist`. -/
@[simp] theorem multivariateWeightedKolmogorovDist_self {d : ℕ} (h : (Fin d → ℝ) → ℝ) (q : ℝ)
    (F : (Fin d → ℝ) → ℝ) : multivariateWeightedKolmogorovDist h q F F = 0 := by
  simp [multivariateWeightedKolmogorovDist_def]

/-- Symmetry of `multivariateWeightedKolmogorovDist`. -/
theorem multivariateWeightedKolmogorovDist_comm {d : ℕ} (h : (Fin d → ℝ) → ℝ) (q : ℝ)
    (F G : (Fin d → ℝ) → ℝ) : multivariateWeightedKolmogorovDist h q F G =
      multivariateWeightedKolmogorovDist h q G F := by
  simp_rw [multivariateWeightedKolmogorovDist_def, abs_sub_comm]

/-- Triangle inequality for `multivariateWeightedKolmogorovDist` on `[0, 1]`-valued functions. -/
theorem multivariateWeightedKolmogorovDist_triangle {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) {q : ℝ} (hq : 0 ≤ q) {F G H : (Fin d → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) (hH0 : ∀ x, 0 ≤ H x)
    (hH1 : ∀ x, H x ≤ 1) : multivariateWeightedKolmogorovDist h q F H ≤
      multivariateWeightedKolmogorovDist h q F G +
        multivariateWeightedKolmogorovDist h q G H := by
  rw [multivariateWeightedKolmogorovDist_le_iff hh hq hF0 hF1 hH0 hH1]; intro x
  exact ((mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
    (Real.rpow_pos_of_pos (by linarith [hh x]) (-q)).le).trans_eq (mul_add _ _ _)).trans
    (add_le_add (mul_abs_sub_le_multivariateWeightedKolmogorovDist q
      (bddAbove_multivariateWeightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1) x)
      (mul_abs_sub_le_multivariateWeightedKolmogorovDist q
      (bddAbove_multivariateWeightedKolmogorovDist_range hh hq hG0 hG1 hH0 hH1) x))

/-- Identity of indiscernibles for `multivariateWeightedKolmogorovDist` on `[0, 1]` functions. -/
theorem multivariateWeightedKolmogorovDist_eq_zero_iff {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) {q : ℝ} (hq : 0 ≤ q) {F G : (Fin d → ℝ) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1) :
    multivariateWeightedKolmogorovDist h q F G = 0 ↔ F = G :=
  ⟨fun h0 ↦ funext fun x ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right
    ((mul_abs_sub_le_multivariateWeightedKolmogorovDist q
      (bddAbove_multivariateWeightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1) x).trans_eq h0)
    (Real.rpow_pos_of_pos (by linarith [hh x]) (-q)))),
    fun hEq ↦ hEq ▸ multivariateWeightedKolmogorovDist_self h q F⟩

/-- Explicit `MetricSpace` on `[0, 1]`-valued functions `(Fin d → ℝ) → ℝ`. -/
@[instance_reducible] def multivariateWeightedKolmogorovFunMetricSpace {d : ℕ}
    (h : (Fin d → ℝ) → ℝ) (hh : ∀ x, 0 ≤ h x) (q : ℝ) (hq : 0 ≤ q) :
    MetricSpace {F : (Fin d → ℝ) → ℝ // (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1)} where
  dist F G := multivariateWeightedKolmogorovDist h q F.1 G.1
  dist_self F := multivariateWeightedKolmogorovDist_self h q F.1
  dist_comm F G := multivariateWeightedKolmogorovDist_comm h q F.1 G.1
  dist_triangle F G H :=
    multivariateWeightedKolmogorovDist_triangle hh hq F.2.1 F.2.2 G.2.1 G.2.2 H.2.1 H.2.2
  eq_of_dist_eq_zero {F G} hdist := Subtype.ext
    ((multivariateWeightedKolmogorovDist_eq_zero_iff hh hq F.2.1 F.2.2 G.2.1 G.2.2).mp hdist)

/-- Distance formula for `multivariateWeightedKolmogorovFunMetricSpace`. -/
theorem multivariateWeightedKolmogorovFunMetricSpace_dist {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (hh : ∀ x, 0 ≤ h x) (q : ℝ) (hq : 0 ≤ q)
    (F G : {F : (Fin d → ℝ) → ℝ // (∀ x, 0 ≤ F x) ∧ (∀ x, F x ≤ 1)}) :
    @Dist.dist _ (multivariateWeightedKolmogorovFunMetricSpace h hh q hq).toDist F G =
      multivariateWeightedKolmogorovDist h q F.1 G.1 := by rfl

/-- Uniqueness of joint CDFs for Borel probability measures on `Fin d → ℝ`. -/
theorem jointCdf_eq_iff_eq {d : ℕ} (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : jointCdf μ = jointCdf ν ↔ μ = ν := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
  let Pμ : ProbabilityMeasure (Fin d → ℝ) := ⟨μ, inferInstance⟩
  let Pν : ProbabilityMeasure (Fin d → ℝ) := ⟨ν, inferInstance⟩
  have hconv : Tendsto (fun _ : ℕ ↦ Pμ) atTop (𝓝 Pν) :=
    (tendsto_probabilityMeasure_iff_tendsto_jointCdf (d := d)).mpr fun x _ ↦ by
      simpa only [Pμ, Pν, ProbabilityMeasure.coe_mk, hEq] using tendsto_const_nhds
  exact congrArg (fun p : ProbabilityMeasure (Fin d → ℝ) ↦ (p : Measure (Fin d → ℝ)))
    (tendsto_nhds_unique tendsto_const_nhds hconv)

/-- Identity of indiscernibles for `multivariateWeightedKolmogorovMeasureDist`. -/
theorem multivariateWeightedKolmogorovMeasureDist_eq_zero_iff {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : ∀ x, 0 ≤ h x) {q : ℝ} (hq : 0 ≤ q) (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    multivariateWeightedKolmogorovMeasureDist h q μ ν = 0 ↔ μ = ν := by
  rw [multivariateWeightedKolmogorovMeasureDist_def,
    multivariateWeightedKolmogorovDist_eq_zero_iff hh hq (jointCdf_nonneg μ)
      (jointCdf_le_one μ) (jointCdf_nonneg ν) (jointCdf_le_one ν), jointCdf_eq_iff_eq]

/-- Explicit `MetricSpace` structure on `ProbabilityMeasure (Fin d → ℝ)`. -/
@[instance_reducible] def multivariateWeightedKolmogorovProbabilityMeasureMetricSpace {d : ℕ}
    (h : (Fin d → ℝ) → ℝ) (hh : ∀ x, 0 ≤ h x) (q : ℝ) (hq : 0 ≤ q) :
    MetricSpace (ProbabilityMeasure (Fin d → ℝ)) where
  dist μ ν := multivariateWeightedKolmogorovMeasureDist h q (μ : Measure _) (ν : Measure _)
  dist_self μ := (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
    multivariateWeightedKolmogorovDist_self h q (jointCdf (μ : Measure _))
  dist_comm μ ν := (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
    (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
      multivariateWeightedKolmogorovDist_comm h q (jointCdf (μ : Measure _))
        (jointCdf (ν : Measure _))
  dist_triangle μ ν ρ := (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
    (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
      (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
        multivariateWeightedKolmogorovDist_triangle hh hq (jointCdf_nonneg _) (jointCdf_le_one _)
          (jointCdf_nonneg _) (jointCdf_le_one _) (jointCdf_nonneg _) (jointCdf_le_one _)
  eq_of_dist_eq_zero {μ ν} hdist := ProbabilityMeasure.toMeasure_injective
    ((multivariateWeightedKolmogorovMeasureDist_eq_zero_iff hh hq
      (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin d → ℝ))).mp hdist)

/-- Distance formula for `multivariateWeightedKolmogorovProbabilityMeasureMetricSpace`. -/
theorem multivariateWeightedKolmogorovProbabilityMeasureMetricSpace_dist {d : ℕ}
    (h : (Fin d → ℝ) → ℝ) (hh : ∀ x, 0 ≤ h x) (q : ℝ) (hq : 0 ≤ q)
    (μ ν : ProbabilityMeasure (Fin d → ℝ)) : @Dist.dist _
      (multivariateWeightedKolmogorovProbabilityMeasureMetricSpace h hh q hq).toDist μ ν =
      multivariateWeightedKolmogorovMeasureDist h q (μ : Measure _) (ν : Measure _) := by rfl

/-- Non-degeneracy witness for `multivariateWeightedKolmogorovMeasureDist` with `norm`. -/
theorem multivariateWeightedKolmogorovMeasureDist_norm_dirac_zero_dirac_one {d : ℕ} (hd : 0 < d)
    {q : ℝ} (hq : 0 ≤ q) : multivariateWeightedKolmogorovMeasureDist (fun x : Fin d → ℝ ↦ ‖x‖) q
      (Measure.dirac 0) (Measure.dirac fun _ ↦ 1) = 1 := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.dirac 0
  let μ₁ : Measure (Fin d → ℝ) := Measure.dirac fun _ ↦ 1
  refine le_antisymm ((multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
    multivariateWeightedKolmogorovDist_le_one (fun _ ↦ norm_nonneg _) hq (jointCdf_nonneg μ₀)
      (jointCdf_le_one μ₀) (jointCdf_nonneg μ₁) (jointCdf_le_one μ₁)) ?_
  have hpi : MeasurableSet (Set.univ.pi fun x : Fin d ↦ Set.Iic ((0 : Fin d → ℝ) x)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have h0 : jointCdf μ₀ 0 = 1 := by
    rw [jointCdf_apply, measureReal_def, Measure.dirac_apply' _ hpi,
      Set.indicator_of_mem (fun _ _ ↦ le_rfl)]; simp
  have h1 : jointCdf μ₁ 0 = 0 := by
    rw [jointCdf_apply, measureReal_def, Measure.dirac_apply' _ hpi, Set.indicator_of_notMem
      (fun h ↦ by have h0 := Set.mem_Iic.mp (h ⟨0, hd⟩ (Set.mem_univ _)); norm_num at h0)]; simp
  have hlow := mul_abs_sub_le_multivariateWeightedKolmogorovDist (h := fun x : Fin d → ℝ ↦ ‖x‖)
    q (bddAbove_multivariateWeightedKolmogorovDist_range (fun _ ↦ norm_nonneg _) hq
      (jointCdf_nonneg μ₀) (jointCdf_le_one μ₀) (jointCdf_nonneg μ₁) (jointCdf_le_one μ₁)) 0
  rw [norm_zero, add_zero, Real.one_rpow, h0, h1, sub_zero, abs_one, mul_one] at hlow
  exact (multivariateWeightedKolmogorovMeasureDist_def _ _ _ _).symm ▸ hlow

/-! ### Sub-Cubic Moment Witnesses for Student-t and Pareto Laws -/

/-- Every Student-$t$ distribution with `2 < ν` satisfies `HasSubCubicMoment` for `2 + δ < ν`. -/
theorem hasSubCubicMoment_studentTMeasure_of_lt {ν δ : ℝ} (hν : 2 < ν) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδν : 2 + δ < ν) : HasSubCubicMoment id (studentTMeasure ν) δ := by
  have hνpos : 0 < ν := by linarith
  have : IsProbabilityMeasure (studentTMeasure ν) := isProbabilityMeasure_studentTMeasure hνpos
  let r : ℝ := ν - 1 - δ
  let c : ℝ := Real.Gamma ((ν + 1) / 2) / (√(ν * Real.pi) * Real.Gamma (ν / 2))
  refine hasSubCubicMoment_iff.mpr ⟨hδ0, hδ1, aemeasurable_id, ?_,
    by rw [variance_id_studentTMeasure hν]; exact div_pos hνpos (by linarith)⟩
  simp only [id_eq, integral_id_studentTMeasure, sub_zero, integrable_studentTMeasure_iff]
  refine ((integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (by simp [r]; linarith : (Module.finrank ℝ ℝ : ℝ) < r)).const_mul
    (c * ν ^ ((ν + 1) / 2))).mono' ((measurable_studentTPDFReal ν).smul
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (smul_nonneg (studentTPDFReal_nonneg ν x)
    (Real.rpow_nonneg (abs_nonneg _) _)), smul_eq_mul, studentTPDFReal_of_pos hνpos x]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hpow1 : (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤
      ν ^ ((ν + 1) / 2) * (1 + x ^ 2) ^ (-((ν + 1) / 2)) := by
    have hle : (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) ≤ (ν⁻¹ * (1 + x ^ 2)) ^ (-((ν + 1) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hνpos) h1x) (by
        have hinv : ν⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [mul_add, mul_one, ← div_eq_inv_mul]; linarith) (by linarith)
    rwa [Real.mul_rpow (inv_nonneg.mpr hνpos.le) h1x.le, Real.inv_rpow hνpos.le,
      Real.rpow_neg hνpos.le, inv_inv] at hle
  have hpow2 : |x| ^ (2 + δ) ≤ (1 + x ^ 2) ^ ((2 + δ) / 2) :=
    (show |x| ^ (2 + δ) = (x ^ 2) ^ ((2 + δ) / 2) by rw [← sq_abs x, ← Real.rpow_natCast |x| 2,
      Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg x)]; congr 1; ring) ▸
      Real.rpow_le_rpow (sq_nonneg x) (by linarith) (by linarith)
  calc c * (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) * |x| ^ (2 + δ)
      ≤ (c * ν ^ ((ν + 1) / 2)) * ((1 + x ^ 2) ^ (-((ν + 1) / 2)) *
          (1 + x ^ 2) ^ ((2 + δ) / 2)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul hpow1 hpow2
          (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)) (studentT_const_pos hνpos).le
        linarith
    _ = (c * ν ^ ((ν + 1) / 2)) * ((1 : ℝ) + ‖x‖ ^ 2) ^ (-r / 2) := by
        rw [← Real.rpow_add h1x, Real.norm_eq_abs, sq_abs]; congr 2; dsimp [r]; ring

/-- Student-$t$ with `2 < ν` satisfies `HasSubCubicMoment` at `δ = min (1 / 2) ((ν - 2) / 2)`. -/
theorem hasSubCubicMoment_studentTMeasure {ν : ℝ} (hν : 2 < ν) :
    HasSubCubicMoment id (studentTMeasure ν) (min (1 / 2) ((ν - 2) / 2)) :=
  hasSubCubicMoment_studentTMeasure_of_lt hν (lt_min (by norm_num) (by linarith))
    ((min_le_left _ _).trans (by norm_num)) (by linarith [min_le_right (1 / 2 : ℝ) ((ν - 2) / 2)])

/-- Benchmark: `studentTMeasure (5 / 2)` satisfies `HasSubCubicMoment` with `δ = 1 / 4`. -/
theorem hasSubCubicMoment_studentTMeasure_five_halves :
    HasSubCubicMoment id (studentTMeasure (5 / 2)) (1 / 4) :=
  hasSubCubicMoment_studentTMeasure_of_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Every Pareto law with `0 < t`, `2 < r` satisfies `HasSubCubicMoment` for `2 + δ < r`. -/
theorem hasSubCubicMoment_paretoMeasure {t r δ : ℝ} (ht : 0 < t) (hr : 2 < r) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδr : 2 + δ < r) : HasSubCubicMoment id (paretoMeasure t r) δ := by
  have hrpos : 0 < r := by linarith
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hrpos
  let μ₀ : ℝ := (paretoMeasure t r)[id]
  refine hasSubCubicMoment_iff.mpr ⟨hδ0, hδ1, aemeasurable_id, ?_, by
    rw [variance_id_paretoMeasure ht hr]; exact div_pos (mul_pos hrpos (sq_pos_of_pos ht))
      (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))⟩
  refine (((((integrable_rpow_paretoMeasure_iff ht hrpos (2 + δ)).mpr hδr).add
    (integrable_const (|μ₀| ^ (2 + δ)))).const_mul ((2 : ℝ) ^ (2 + δ)))).mono'
    ((continuous_id.sub continuous_const).abs.rpow_const
      fun _ ↦ Or.inr (by linarith)).measurable.aestronglyMeasurable ?_
  filter_upwards [ae_paretoMeasure_mem_Ici t r] with x hx
  have hx0 : 0 ≤ x := ht.le.trans hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), id_eq]
  have hmax : (max x |μ₀|) ^ (2 + δ) ≤ x ^ (2 + δ) + |μ₀| ^ (2 + δ) := by
    rcases le_total x |μ₀| with hle | hle <;> [rw [max_eq_right hle]; rw [max_eq_left hle]] <;>
      linarith [Real.rpow_nonneg hx0 (2 + δ), Real.rpow_nonneg (abs_nonneg μ₀) (2 + δ)]
  exact ((Real.rpow_le_rpow (abs_nonneg _) (by
    have h1 := abs_sub x μ₀; rw [abs_of_nonneg hx0] at h1
    linarith [le_max_left x |μ₀|, le_max_right x |μ₀|]) (by linarith)).trans_eq
    (Real.mul_rpow (by norm_num) (le_max_of_le_left hx0))).trans
    (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _))

/-- Benchmark: `paretoMeasure 1 (14 / 5)` satisfies `HasSubCubicMoment` with `δ = 1 / 2`. -/
theorem hasSubCubicMoment_paretoMeasure_fourteen_fifths :
    HasSubCubicMoment id (paretoMeasure 1 (14 / 5)) (1 / 2) :=
  hasSubCubicMoment_paretoMeasure one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Repaired Trade-Off Rate Exponent -/

/-- Combined asymptotic exponent of `n` in `(1 + n^β)^(1-δ) / √n`, `n^(-βη)`, and `n^(-βq)`. -/
def tradeoffUpperExponent (δ η q β : ℝ) : ℝ :=
  max (β * (1 - δ) - 1 / 2) (max (-(β * η)) (-(β * q)))

/-- Unfolding identity for `tradeoffUpperExponent`. -/
lemma tradeoffUpperExponent_def (δ η q β : ℝ) : tradeoffUpperExponent δ η q β =
    max (β * (1 - δ) - 1 / 2) (max (-(β * η)) (-(β * q))) := by rfl

/-- Balanced `β = (2 * (1 - δ + min η q))⁻¹` attains `-(min η q) / (2 * (1 - δ + min η q))`. -/
theorem tradeoffUpperExponent_opt {δ η q : ℝ} (hδ1 : δ ≤ 1) (hη : 0 < η) (hq : 0 < q) :
    tradeoffUpperExponent δ η q (2 * (1 - δ + min η q))⁻¹ =
      -(min η q) / (2 * (1 - δ + min η q)) := by
  rw [tradeoffUpperExponent_def]; set m : ℝ := min η q; set D : ℝ := 2 * (1 - δ + m)
  have hm_pos : 0 < m := lt_min hη hq; have hD_pos : 0 < D := by dsimp [D]; linarith
  have h1 : D⁻¹ * (1 - δ) - 1 / 2 = -m / D := by field_simp [hD_pos.ne']; dsimp [D]; ring
  have hle : ∀ u, m ≤ u → -(D⁻¹ * u) ≤ -m / D := fun u hu ↦ by
    rw [neg_div, neg_le_neg_iff, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hu hD_pos.le
  rw [h1, max_eq_left (max_le (hle η (min_le_left _ _)) (hle q (min_le_right _ _)))]

/-- Sharp optimality: `-(min η q) / (2 * (1 - δ + min η q)) ≤ tradeoffUpperExponent δ η q β`. -/
theorem tradeoffUpperExponent_opt_le {δ η q : ℝ} (hδ1 : δ ≤ 1) (hη : 0 < η) (hq : 0 < q) (β : ℝ) :
    -(min η q) / (2 * (1 - δ + min η q)) ≤ tradeoffUpperExponent δ η q β := by
  rw [tradeoffUpperExponent_def]; set m : ℝ := min η q; set D : ℝ := 2 * (1 - δ + m)
  have hm_pos : 0 < m := lt_min hη hq; have hD_pos : 0 < D := by dsimp [D]; linarith
  rcases le_total D⁻¹ β with hle | hle
  · have h1 : D⁻¹ * (1 - δ) - 1 / 2 = -m / D := by field_simp [hD_pos.ne']; dsimp [D]; ring
    have : 0 ≤ 1 - δ := by linarith
    exact le_max_of_le_left (h1.symm.trans_le (by gcongr))
  · refine le_max_of_le_right ?_
    have hstep : ∀ u, m = u → 0 ≤ u → -m / D ≤ -(β * u) := fun u hmu hu ↦ by
      rw [hmu, neg_div, neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_right hle hu).trans_eq (inv_mul_eq_div _ _)
    rcases min_cases η q with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · exact le_max_of_le_left (hstep η hm_eq hη.le)
    · exact le_max_of_le_right (hstep q hm_eq hq.le)

/-- Exact `n^(-1/2)` rate obstruction: iff `δ = 1`, `1 / 2 ≤ β * η`, and `1 / 2 ≤ β * q`. -/
theorem tradeoffUpperExponent_le_neg_half_iff {δ η q β : ℝ} (hδ1 : δ ≤ 1) (hβ : 0 < β) :
    tradeoffUpperExponent δ η q β ≤ -1 / 2 ↔ δ = 1 ∧ 1 / 2 ≤ β * η ∧ 1 / 2 ≤ β * q := by
  rw [tradeoffUpperExponent_def, max_le_iff, max_le_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, by linarith, by linarith⟩, fun ⟨hδ, h2, h3⟩ ↦ ?_⟩
  · have h1δ := nonpos_of_mul_nonpos_right (by linarith : β * (1 - δ) ≤ 0) hβ; linarith
  · subst hδ; exact ⟨by norm_num, by linarith, by linarith⟩

/-! ### Operational Validation Framework: Hybrid Acceptance -/

/-- Outcome of the two-stage hybrid model validation decision tree. -/
inductive HybridDecision | accept | rejectCore | rejectTail deriving DecidableEq

/-- Sequential hybrid decision: check `d_{K,h,q} ≤ εCore`, then `tailDiag ≤ εTail`. -/
def evalHybridDecision (h : ℝ → ℝ) (q : ℝ) (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) : HybridDecision :=
  if weightedKolmogorovDist h q Fhat Fmodel ≤ εCore then
    if tailDiag Fhat Fmodel ≤ εTail then .accept else .rejectTail
  else .rejectCore

/-- Unfolding identity for `evalHybridDecision`. -/
lemma evalHybridDecision_def (h : ℝ → ℝ) (q : ℝ) (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) : evalHybridDecision h q tailDiag εCore εTail Fhat
      Fmodel = if weightedKolmogorovDist h q Fhat Fmodel ≤ εCore then
        if tailDiag Fhat Fmodel ≤ εTail then .accept else .rejectTail else .rejectCore := by rfl

/-- Characterization of `.accept` in terms of `hybridAccept`. -/
@[simp] theorem evalHybridDecision_eq_accept_iff (h : ℝ → ℝ) (q : ℝ)
    (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) :
    evalHybridDecision h q tailDiag εCore εTail Fhat Fmodel = .accept ↔
      hybridAccept h q tailDiag εCore εTail Fhat Fmodel := by
  rw [evalHybridDecision_def, hybridAccept_iff]
  by_cases hc : weightedKolmogorovDist h q Fhat Fmodel ≤ εCore <;>
    by_cases ht : tailDiag Fhat Fmodel ≤ εTail <;> simp [hc, ht]

/-- Characterization of `.rejectCore`. -/
@[simp] theorem evalHybridDecision_eq_rejectCore_iff (h : ℝ → ℝ) (q : ℝ)
    (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) :
    evalHybridDecision h q tailDiag εCore εTail Fhat Fmodel = .rejectCore ↔
      εCore < weightedKolmogorovDist h q Fhat Fmodel := by
  rw [evalHybridDecision_def]
  by_cases hc : weightedKolmogorovDist h q Fhat Fmodel ≤ εCore <;>
    by_cases ht : tailDiag Fhat Fmodel ≤ εTail <;> simp [hc, ht, not_lt] <;> linarith

/-- Characterization of `.rejectTail`. -/
@[simp] theorem evalHybridDecision_eq_rejectTail_iff (h : ℝ → ℝ) (q : ℝ)
    (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) :
    evalHybridDecision h q tailDiag εCore εTail Fhat Fmodel = .rejectTail ↔
      weightedKolmogorovDist h q Fhat Fmodel ≤ εCore ∧ εTail < tailDiag Fhat Fmodel := by
  rw [evalHybridDecision_def]
  by_cases hc : weightedKolmogorovDist h q Fhat Fmodel ≤ εCore <;>
    by_cases ht : tailDiag Fhat Fmodel ≤ εTail <;> simp [hc, ht, not_lt]; linarith

/-- Monotonicity of `hybridAccept` with respect to relaxing thresholds `εCore` and `εTail`. -/
theorem hybridAccept_mono {h : ℝ → ℝ} {q : ℝ} {tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ}
    {εCore εCore' εTail εTail' : ℝ} {Fhat Fmodel : ℝ → ℝ} (hCore : εCore ≤ εCore')
    (hTail : εTail ≤ εTail') (hAcc : hybridAccept h q tailDiag εCore εTail Fhat Fmodel) :
    hybridAccept h q tailDiag εCore' εTail' Fhat Fmodel := by
  rw [hybridAccept_iff] at hAcc ⊢; exact ⟨hAcc.1.trans hCore, hAcc.2.trans hTail⟩

private lemma cdf_dirac_eq (a t : ℝ) : cdf (Measure.dirac a) t = if a ≤ t then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h <;> simp [Set.mem_Iic, h]

private lemma weightedKolmogorovMeasureDist_abs_dirac_le {a b q : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hq : 0 ≤ q) :
    weightedKolmogorovMeasureDist abs q (Measure.dirac a) (Measure.dirac b) ≤ (1 + a) ^ (-q) := by
  rw [weightedKolmogorovMeasureDist_le_iff (fun _ ↦ abs_nonneg _) hq]; intro t
  rw [cdf_dirac_eq, cdf_dirac_eq]
  by_cases ht1 : a ≤ t <;> by_cases ht2 : b ≤ t
  · simp only [ht1, ht2, ↓reduceIte, sub_self, abs_zero, mul_zero]; positivity
  · simpa [ht1, ht2, exhaustionWeight_apply] using Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [ht1.trans (le_abs_self t)]) (neg_nonpos.mpr hq)
  · exact False.elim (ht1 (hab.trans ht2))
  · simp only [ht1, ht2, ↓reduceIte, sub_self, abs_zero, mul_zero]; positivity

/-- Decoupling witness (core pass, tail breach): `(dirac R, dirac (2 * R))` is `.rejectTail`. -/
theorem exists_hybridDecision_rejectTail_of_core_pass {q εCore εTail : ℝ} (hq : 0 < q)
    (hCore : 0 < εCore) (hTail : εTail < 1) : ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧ weightedKolmogorovMeasureDist abs q μ ν ≤ εCore ∧
      evalHybridDecision abs q (fun F G ↦ sSup (Set.range fun t ↦ |F t - G t|))
        εCore εTail (cdf μ) (cdf ν) = .rejectTail := by
  obtain ⟨M, hM⟩ := ((tendsto_rpow_atTop hq).eventually
    (eventually_ge_atTop εCore⁻¹)).exists_forall_of_atTop
  let R : ℝ := max M 1; have hRpos : 0 < R := by positivity
  have hd : weightedKolmogorovMeasureDist abs q (Measure.dirac R) (Measure.dirac (2 * R)) ≤
      εCore := by
    refine (weightedKolmogorovMeasureDist_abs_dirac_le hRpos.le (by linarith) hq.le).trans ?_
    rw [Real.rpow_neg (by positivity)]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos (by positivity) q) hCore).mpr
      ((hM R (le_max_left M 1)).trans (Real.rpow_le_rpow (by linarith) (by linarith) hq.le))
  have hbdd : BddAbove (Set.range fun t : ℝ ↦
      |cdf (Measure.dirac R) t - cdf (Measure.dirac (2 * R)) t|) :=
    ⟨1, fun _ ⟨t, ht⟩ ↦ ht ▸ abs_sub_le_iff.mpr
      ⟨by linarith [cdf_le_one (Measure.dirac R) t, cdf_nonneg (Measure.dirac (2 * R)) t],
        by linarith [cdf_le_one (Measure.dirac (2 * R)) t, cdf_nonneg (Measure.dirac R) t]⟩⟩
  refine ⟨Measure.dirac R, Measure.dirac (2 * R), inferInstance, inferInstance, hd, ?_⟩
  rw [evalHybridDecision_eq_rejectTail_iff, ← weightedKolmogorovMeasureDist_def]
  have h1 : (1 : ℝ) ≤ sSup (Set.range fun t ↦
      |cdf (Measure.dirac R) t - cdf (Measure.dirac (2 * R)) t|) := by
    simpa [cdf_dirac_eq, show ¬ (2 * R ≤ R) by linarith] using le_csSup hbdd ⟨R, rfl⟩
  exact ⟨hd, hTail.trans_le h1⟩

/-- Decoupling witness (tail pass, core misfit): `dirac 0` and `dirac 1` trigger `.rejectCore`. -/
theorem exists_hybridDecision_rejectCore_of_tail_pass {q εCore εTail : ℝ} (hq : 0 ≤ q)
    (hCore : εCore < 1) (hTail : 0 ≤ εTail) : ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧ |cdf μ 2 - cdf ν 2| ≤ εTail ∧
      evalHybridDecision abs q (fun F G ↦ |F 2 - G 2|) εCore εTail (cdf μ) (cdf ν) =
        .rejectCore :=
  ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance,
    by simpa [cdf_dirac_eq] using hTail, by
      rw [evalHybridDecision_eq_rejectCore_iff, ← weightedKolmogorovMeasureDist_def,
        weightedKolmogorovMeasureDist_abs_dirac_zero_dirac_one hq]; exact hCore⟩

/-! ### Operational Validation Framework: Grid Robustness and Stability–Power Monotonicity -/

/-- Least-upper-bound characterization of `gridRobustnessDist` over a nonempty grid `Q`. -/
theorem gridRobustnessDist_le_iff {h : ℝ → ℝ} {Q : Finset ℝ} (hQ : Q.Nonempty) (F G : ℝ → ℝ)
    {ε : ℝ} : gridRobustnessDist h Q F G ≤ ε ↔ ∀ q ∈ Q, weightedKolmogorovDist h q F G ≤ ε := by
  rw [gridRobustnessDist_eq_sup' hQ, Finset.sup'_le_iff]

/-- Every grid element bounds `gridRobustnessDist` from below. -/
theorem le_gridRobustnessDist_of_mem {h : ℝ → ℝ} {Q : Finset ℝ} {q : ℝ} (hq : q ∈ Q)
    (F G : ℝ → ℝ) : weightedKolmogorovDist h q F G ≤ gridRobustnessDist h Q F G :=
  (gridRobustnessDist_eq_sup' ⟨q, hq⟩ F G).symm ▸
    Finset.le_sup' (fun q' ↦ weightedKolmogorovDist h q' F G) hq

/-- Nonnegativity of `gridRobustnessDist` over a nonempty grid when `0 ≤ h`. -/
theorem gridRobustnessDist_nonneg {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hQ : Q.Nonempty) (F G : ℝ → ℝ) : 0 ≤ gridRobustnessDist h Q F G :=
  let ⟨_, hq⟩ := hQ
  (weightedKolmogorovDist_nonneg hh _ F G).trans (le_gridRobustnessDist_of_mem hq F G)

/-- Boundedness of `gridRobustnessDist` by `1` for `[0, 1]`-valued functions. -/
theorem gridRobustnessDist_le_one {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t)
    (hF1 : ∀ t, F t ≤ 1) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    gridRobustnessDist h Q F G ≤ 1 :=
  (gridRobustnessDist_le_iff hne F G).mpr fun q hq ↦
    weightedKolmogorovDist_le_one hh (hQ q hq) hF0 hF1 hG0 hG1

/-- Reflexivity of `gridRobustnessDist` over a nonempty grid. -/
theorem gridRobustnessDist_self (h : ℝ → ℝ) {Q : Finset ℝ} (hQ : Q.Nonempty) (F : ℝ → ℝ) :
    gridRobustnessDist h Q F F = 0 := by rw [gridRobustnessDist_eq_sup' hQ]; simp

/-- Symmetry of `gridRobustnessDist` over a nonempty grid. -/
theorem gridRobustnessDist_comm (h : ℝ → ℝ) {Q : Finset ℝ} (hQ : Q.Nonempty) (F G : ℝ → ℝ) :
    gridRobustnessDist h Q F G = gridRobustnessDist h Q G F :=
  (gridRobustnessDist_eq_sup' hQ F G).symm ▸ (gridRobustnessDist_eq_sup' hQ G F).symm ▸
    Finset.sup'_congr hQ rfl fun q _ ↦ weightedKolmogorovDist_comm h q F G

/-- Triangle inequality for `gridRobustnessDist` on `[0, 1]`-valued functions. -/
theorem gridRobustnessDist_triangle {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) {F G H : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t)
    (hF1 : ∀ t, F t ≤ 1) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) (hH0 : ∀ t, 0 ≤ H t)
    (hH1 : ∀ t, H t ≤ 1) :
    gridRobustnessDist h Q F H ≤ gridRobustnessDist h Q F G + gridRobustnessDist h Q G H :=
  (gridRobustnessDist_le_iff hne F H).mpr fun q hq ↦
    (weightedKolmogorovDist_triangle hh (hQ q hq) hF0 hF1 hG0 hG1 hH0 hH1).trans
      (add_le_add (le_gridRobustnessDist_of_mem hq F G) (le_gridRobustnessDist_of_mem hq G H))

/-- Identity of indiscernibles for `gridRobustnessDist` over nonempty nonnegative grids. -/
theorem gridRobustnessDist_eq_zero_iff {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t)
    (hF1 : ∀ t, F t ≤ 1) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    gridRobustnessDist h Q F G = 0 ↔ F = G :=
  ⟨fun h0 ↦ let ⟨q, hq⟩ := hne
    (weightedKolmogorovDist_eq_zero_iff hh (hQ q hq) hF0 hF1 hG0 hG1).mp
      (le_antisymm ((le_gridRobustnessDist_of_mem hq F G).trans_eq h0)
        (weightedKolmogorovDist_nonneg hh q F G)),
    fun hEq ↦ hEq ▸ gridRobustnessDist_self h hne F⟩

/-- Explicit `MetricSpace` on `{F : ℝ → ℝ // IsCdf F}` induced by `gridRobustnessDist`. -/
@[instance_reducible] def gridRobustnessCdfMetricSpace (h : ℝ → ℝ) (hh : ∀ t, 0 ≤ h t)
    (Q : Finset ℝ) (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) :
    MetricSpace {F : ℝ → ℝ // IsCdf F} where
  dist F G := gridRobustnessDist h Q F.1 G.1
  dist_self F := gridRobustnessDist_self h hne F.1
  dist_comm F G := gridRobustnessDist_comm h hne F.1 G.1
  dist_triangle F G H := gridRobustnessDist_triangle hh hne hQ
    F.2.nonneg F.2.le_one G.2.nonneg G.2.le_one H.2.nonneg H.2.le_one
  eq_of_dist_eq_zero {F G} hdist := Subtype.ext ((gridRobustnessDist_eq_zero_iff hh hne hQ
    F.2.nonneg F.2.le_one G.2.nonneg G.2.le_one).mp hdist)

/-- Distance formula for `gridRobustnessCdfMetricSpace`. -/
theorem gridRobustnessCdfMetricSpace_dist (h : ℝ → ℝ) (hh : ∀ t, 0 ≤ h t) (Q : Finset ℝ)
    (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) (F G : {F : ℝ → ℝ // IsCdf F}) :
    @Dist.dist _ (gridRobustnessCdfMetricSpace h hh Q hne hQ).toDist F G =
      gridRobustnessDist h Q F.1 G.1 := by rfl

/-- Measure-level grid robustness distance via `ProbabilityTheory.cdf`. -/
def gridRobustnessMeasureDist (h : ℝ → ℝ) (Q : Finset ℝ) (μ ν : Measure ℝ) : ℝ :=
  gridRobustnessDist h Q (cdf μ) (cdf ν)

/-- Unfolding identity for `gridRobustnessMeasureDist`. -/
lemma gridRobustnessMeasureDist_def (h : ℝ → ℝ) (Q : Finset ℝ) (μ ν : Measure ℝ) :
    gridRobustnessMeasureDist h Q μ ν = gridRobustnessDist h Q (cdf μ) (cdf ν) := by rfl

/-- Identity of indiscernibles for `gridRobustnessMeasureDist` on Borel probability measures. -/
theorem gridRobustnessMeasureDist_eq_zero_iff {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : gridRobustnessMeasureDist h Q μ ν = 0 ↔ μ = ν := by
  rw [gridRobustnessMeasureDist_def, gridRobustnessDist_eq_zero_iff hh hne hQ
    (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν)]
  exact ⟨fun hEq ↦ (Measure.cdf_eq_iff μ ν).mp (StieltjesFunction.ext (congr_fun hEq)),
    fun hEq ↦ congrArg (fun m : Measure ℝ ↦ (cdf m : ℝ → ℝ)) hEq⟩

/-- Explicit `MetricSpace` on `ProbabilityMeasure ℝ` for `gridRobustnessMeasureDist`. -/
@[instance_reducible] def gridRobustnessProbabilityMeasureMetricSpace (h : ℝ → ℝ)
    (hh : ∀ t, 0 ≤ h t) (Q : Finset ℝ) (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) :
    MetricSpace (ProbabilityMeasure ℝ) where
  dist μ ν := gridRobustnessMeasureDist h Q (μ : Measure ℝ) (ν : Measure ℝ)
  dist_self μ := gridRobustnessDist_self h hne (cdf (μ : Measure ℝ))
  dist_comm μ ν := gridRobustnessDist_comm h hne (cdf (μ : Measure ℝ)) (cdf (ν : Measure ℝ))
  dist_triangle μ ν ρ := gridRobustnessDist_triangle hh hne hQ
    (cdf_nonneg _) (cdf_le_one _) (cdf_nonneg _) (cdf_le_one _) (cdf_nonneg _) (cdf_le_one _)
  eq_of_dist_eq_zero {μ ν} hdist := ProbabilityMeasure.toMeasure_injective
    ((gridRobustnessMeasureDist_eq_zero_iff hh hne hQ (μ : Measure ℝ) (ν : Measure ℝ)).mp hdist)

/-- Distance formula for `gridRobustnessProbabilityMeasureMetricSpace`. -/
theorem gridRobustnessProbabilityMeasureMetricSpace_dist (h : ℝ → ℝ) (hh : ∀ t, 0 ≤ h t)
    (Q : Finset ℝ) (hne : Q.Nonempty) (hQ : ∀ q ∈ Q, 0 ≤ q) (μ ν : ProbabilityMeasure ℝ) :
    @Dist.dist _ (gridRobustnessProbabilityMeasureMetricSpace h hh Q hne hQ).toDist μ ν =
      gridRobustnessMeasureDist h Q (μ : Measure ℝ) (ν : Measure ℝ) := by rfl

/-- Stability–power monotonicity: `weightedKolmogorovDist` is antitone in `q ≥ 0`. -/
theorem weightedKolmogorovDist_anti_exponent {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {q₁ q₂ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    weightedKolmogorovDist h q₂ F G ≤ weightedKolmogorovDist h q₁ F G :=
  (weightedKolmogorovDist_le_iff hh (hq₁.trans hq) hF0 hF1 hG0 hG1).mpr fun t ↦
    (mul_le_mul_of_nonneg_right (exhaustionWeight_anti_exponent (hh t) hq) (abs_nonneg _)).trans
      (exhaustionWeight_mul_abs_sub_le_weightedKolmogorovDist hh hq₁ hF0 hF1 hG0 hG1 t)

/-- Measure-level stability–power monotonicity in `q ≥ 0`. -/
theorem weightedKolmogorovMeasureDist_anti_exponent {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) (μ ν : Measure ℝ) :
    weightedKolmogorovMeasureDist h q₂ μ ν ≤ weightedKolmogorovMeasureDist h q₁ μ ν :=
  (weightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
    (weightedKolmogorovMeasureDist_def _ _ _ _).symm ▸
      weightedKolmogorovDist_anti_exponent hh hq₁ hq
        (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν)

/-- On any nonempty nonnegative grid `Q`, `gridRobustnessDist` attains its value at `Q.min'`. -/
theorem gridRobustnessDist_eq_min {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hQ : Q.Nonempty) (hQ0 : ∀ q ∈ Q, 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t)
    (hF1 : ∀ t, F t ≤ 1) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    gridRobustnessDist h Q F G = weightedKolmogorovDist h (Q.min' hQ) F G :=
  le_antisymm ((gridRobustnessDist_le_iff hQ F G).mpr fun q hq ↦
    weightedKolmogorovDist_anti_exponent hh (hQ0 _ (Q.min'_mem hQ)) (Q.min'_le q hq)
      hF0 hF1 hG0 hG1) (le_gridRobustnessDist_of_mem (Q.min'_mem hQ) F G)

/-- Measure-level reduction of `gridRobustnessMeasureDist` to `Q.min' hQ`. -/
theorem gridRobustnessMeasureDist_eq_min {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {Q : Finset ℝ}
    (hQ : Q.Nonempty) (hQ0 : ∀ q ∈ Q, 0 ≤ q) (μ ν : Measure ℝ) :
    gridRobustnessMeasureDist h Q μ ν = weightedKolmogorovMeasureDist h (Q.min' hQ) μ ν :=
  (gridRobustnessMeasureDist_def _ _ _ _).symm ▸
    (weightedKolmogorovMeasureDist_def _ _ _ _).symm ▸ gridRobustnessDist_eq_min hh hQ hQ0
      (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν)

/-- Anti-gaming witness: `(dirac 1, dirac 2)` passes at `q = 2` yet fails `gridRobustness`. -/
theorem exists_pass_large_exponent_fail_gridRobustness :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      weightedKolmogorovMeasureDist abs 2 μ ν ≤ 1 / 2 ∧
      1 / 2 < gridRobustnessMeasureDist abs {1 / 2, 2} μ ν := by
  refine ⟨Measure.dirac 1, Measure.dirac 2, inferInstance, inferInstance,
    (weightedKolmogorovMeasureDist_abs_dirac_le zero_le_one (by norm_num)
      (by norm_num)).trans (by norm_num), ?_⟩
  have hlow := (weightedKolmogorovMeasureDist_pos_of_cdf_ne (h := abs) (q := 1 / 2)
    (fun _ ↦ abs_nonneg _) (by norm_num) (μ := Measure.dirac 1) (ν := Measure.dirac 2)
    (t := 1) (by simp only [cdf_dirac_eq]; norm_num)).2
  have hval : 1 / 2 < exhaustionWeight abs (1 / 2) 1 *
      |cdf (Measure.dirac 1) 1 - cdf (Measure.dirac 2) 1| := by
    simp only [cdf_dirac_eq, le_rfl, ↓reduceIte, show ¬ ((2 : ℝ) ≤ 1) by norm_num, sub_zero,
      abs_one, mul_one, exhaustionWeight_apply, show (1 + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (√2)⁻¹ by
        norm_num [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]]
    exact (lt_inv_comm₀ (by positivity) (by positivity)).mpr
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  exact hval.trans_le ((weightedKolmogorovMeasureDist_def _ _ _ _ ▸ hlow).trans
    (gridRobustnessMeasureDist_def _ _ _ _ ▸ le_gridRobustnessDist_of_mem (by simp) _ _))

/-! ### Operational Validation Framework: VaR-Centered Exhaustion and Robust Centering -/

/-- Every shifted exhaustion `t ↦ |t - c|` is continuous. -/
theorem continuous_abs_sub (c : ℝ) : Continuous (fun t : ℝ ↦ |t - c|) :=
  (continuous_id.sub continuous_const).abs

/-- Every shifted exhaustion `t ↦ |t - c|` is locally bounded. -/
theorem isLocallyBoundedExhaustion_abs_sub (c : ℝ) :
    IsLocallyBoundedExhaustion (fun t : ℝ ↦ |t - c|) :=
  isLocallyBoundedExhaustion_of_continuous (continuous_abs_sub c)

/-- Every shifted exhaustion `t ↦ |t - c|` satisfies `IsRegularExhaustion`. -/
theorem isRegularExhaustion_abs_sub (c : ℝ) :
    IsRegularExhaustion (fun t : ℝ ↦ |t - c|) (1 / 2) 2 (2 * |c| + 1) :=
  isRegularExhaustion_iff.mpr ⟨(continuous_abs_sub c).measurable, fun _ ↦ abs_nonneg _,
    tendsto_atTop_mono (fun t ↦ by linarith [abs_sub_abs_le_abs_sub t c])
      (((cocompact_eq_atBot_atTop (α := ℝ)) ▸ tendsto_sup.mpr
        ⟨tendsto_atTop_mono neg_le_abs tendsto_neg_atBot_atTop,
          tendsto_atTop_mono le_abs_self tendsto_id⟩).atTop_add
        (tendsto_const_nhds (x := -|c|))),
    by norm_num, by norm_num, by positivity, fun t ht ↦
      ⟨by linarith [abs_sub_abs_le_abs_sub t c], by linarith [abs_sub t c, abs_nonneg t]⟩⟩

/-- Every shifted exhaustion `t ↦ |t - c|` satisfies `AsympInf ... abs`. -/
theorem asympInf_abs_sub_abs (c : ℝ) : AsympInf (fun t : ℝ ↦ |t - c|) abs :=
  (isRegularExhaustion_abs_sub c).asympInf

/-- Explicit pointwise weight equivalence between `t ↦ |t - c|` and `abs` for `q ≥ 0`. -/
theorem weight_equiv_abs_sub (c : ℝ) {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    (1 + |c|) ^ (-q) * exhaustionWeight abs q t ≤ exhaustionWeight (fun s ↦ |s - c|) q t ∧
      exhaustionWeight (fun s ↦ |s - c|) q t ≤ (1 + |c|) ^ q * exhaustionWeight abs q t := by
  have hc1 : 0 < 1 + |c| := by positivity
  have hpow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 + a ≤ (1 + |c|) * (1 + b)) :
      (1 + |c|) ^ (-q) * (1 + b) ^ (-q) ≤ (1 + a) ^ (-q) := by
    simpa [Real.mul_rpow hc1.le (by linarith : 0 ≤ 1 + b)] using
      Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 + a) hab (neg_nonpos.mpr hq)
  rw [exhaustionWeight_apply, exhaustionWeight_apply]
  refine ⟨hpow |t - c| |t| (abs_nonneg _) (abs_nonneg _) (by
    nlinarith [abs_sub t c, mul_nonneg (abs_nonneg c) (abs_nonneg t)]), ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hpow |t| |t - c| (abs_nonneg _) (abs_nonneg _) (by
    have := abs_add_le (t - c) c; simp only [sub_add_cancel] at this
    nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg (t - c))])) (Real.rpow_nonneg hc1.le q)
  rwa [← mul_assoc, ← Real.rpow_add hc1, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

/-- Continuity of `varCenteredExhaustion F α`. -/
theorem continuous_varCenteredExhaustion (F : ℝ → ℝ) (α : ℝ) :
    Continuous (varCenteredExhaustion F α) :=
  (funext (varCenteredExhaustion_apply F α)).symm ▸ continuous_abs_sub (genInvCdf F α)

/-- Local boundedness of `varCenteredExhaustion F α`. -/
theorem isLocallyBoundedExhaustion_varCenteredExhaustion (F : ℝ → ℝ) (α : ℝ) :
    IsLocallyBoundedExhaustion (varCenteredExhaustion F α) :=
  isLocallyBoundedExhaustion_of_continuous (continuous_varCenteredExhaustion F α)

/-- Regularity of `varCenteredExhaustion F α`. -/
theorem isRegularExhaustion_varCenteredExhaustion (F : ℝ → ℝ) (α : ℝ) :
    IsRegularExhaustion (varCenteredExhaustion F α) (1 / 2) 2 (2 * |genInvCdf F α| + 1) :=
  (funext (varCenteredExhaustion_apply F α)).symm ▸ isRegularExhaustion_abs_sub (genInvCdf F α)

/-- Asymptotic comparability `AsympInf (varCenteredExhaustion F α) abs`. -/
theorem asympInf_varCenteredExhaustion_abs (F : ℝ → ℝ) (α : ℝ) :
    AsympInf (varCenteredExhaustion F α) abs :=
  (isRegularExhaustion_varCenteredExhaustion F α).asympInf

/-- Pointwise weight equivalence between `varCenteredExhaustion F α` and `abs`. -/
theorem varCenteredExhaustion_weight_equiv_abs (F : ℝ → ℝ) (α : ℝ) {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    (1 + |genInvCdf F α|) ^ (-q) * exhaustionWeight abs q t ≤
        exhaustionWeight (varCenteredExhaustion F α) q t ∧
      exhaustionWeight (varCenteredExhaustion F α) q t ≤
        (1 + |genInvCdf F α|) ^ q * exhaustionWeight abs q t :=
  (funext (varCenteredExhaustion_apply F α)).symm ▸ weight_equiv_abs_sub (genInvCdf F α) hq t

/-- Metric equivalence between `weightedKolmogorovDist` for `varCenteredExhaustion` and `abs`. -/
theorem varCenteredExhaustion_equiv_abs (F : ℝ → ℝ) (α : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ G₁ G₂ : ℝ → ℝ, (∀ t, 0 ≤ G₁ t) → (∀ t, G₁ t ≤ 1) →
      (∀ t, 0 ≤ G₂ t) → (∀ t, G₂ t ≤ 1) → C₁ * weightedKolmogorovDist abs q G₁ G₂ ≤
        weightedKolmogorovDist (varCenteredExhaustion F α) q G₁ G₂ ∧
      weightedKolmogorovDist (varCenteredExhaustion F α) q G₁ G₂ ≤
        C₂ * weightedKolmogorovDist abs q G₁ G₂ :=
  weightedKolmogorovDist_equiv_abs_of_isRegularExhaustion
    (isRegularExhaustion_varCenteredExhaustion F α)
    (isLocallyBoundedExhaustion_varCenteredExhaustion F α) hq

/-- Measure-level metric equivalence for `varCenteredExhaustion F α` vs `abs`. -/
theorem varCenteredExhaustion_measureDist_equiv_abs (F : ℝ → ℝ) (α : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ μ ν : Measure ℝ, C₁ * weightedKolmogorovMeasureDist abs q μ ν ≤
        weightedKolmogorovMeasureDist (varCenteredExhaustion F α) q μ ν ∧
      weightedKolmogorovMeasureDist (varCenteredExhaustion F α) q μ ν ≤
        C₂ * weightedKolmogorovMeasureDist abs q μ ν :=
  weightedKolmogorovMeasureDist_equiv_abs_of_isRegularExhaustion
    (isRegularExhaustion_varCenteredExhaustion F α)
    (isLocallyBoundedExhaustion_varCenteredExhaustion F α) hq

/-- Robust centering witness: `studentTMeasure 1` lacks a mean yet median centering is `abs`. -/
theorem cauchy_median_varCenteredExhaustion_valid :
    ¬ Integrable id (studentTMeasure 1) ∧ genInvCdf (cdf (studentTMeasure 1)) (1 / 2) = 0 ∧
      varCenteredExhaustion (cdf (studentTMeasure 1)) (1 / 2) = abs ∧
      IsRegularExhaustion (varCenteredExhaustion (cdf (studentTMeasure 1)) (1 / 2)) (1 / 2) 2 1 ∧
      IsLocallyBoundedExhaustion (varCenteredExhaustion (cdf (studentTMeasure 1)) (1 / 2)) := by
  have hmed : genInvCdf (cdf (studentTMeasure 1)) (1 / 2) = 0 := by
    rw [genInvCdf_cdf, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, quantile_studentTMeasure_half]
  have hreg := isRegularExhaustion_varCenteredExhaustion (cdf (studentTMeasure 1)) (1 / 2)
  rw [hmed, abs_zero, mul_zero, zero_add] at hreg
  exact ⟨by rw [integrable_id_studentTMeasure_iff one_pos]; exact lt_irrefl 1, hmed,
    funext fun t ↦ by rw [varCenteredExhaustion_apply, hmed, sub_zero], hreg,
    isLocallyBoundedExhaustion_varCenteredExhaustion (cdf (studentTMeasure 1)) (1 / 2)⟩

/-! ### Operational Validation Framework: Parametric Bootstrap Critical Values and p-values -/

/-- Empirical cumulative distribution function of `B` bootstrap statistics `dBoot : Fin B → ℝ`. -/
def empBootstrapCdf {B : ℕ} (dBoot : Fin B → ℝ) (x : ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0

/-- Unfolding identity for `empBootstrapCdf`. -/
lemma empBootstrapCdf_def {B : ℕ} (dBoot : Fin B → ℝ) : empBootstrapCdf dBoot =
    fun x ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0 := by rfl

/-- Evaluation lemma for `empBootstrapCdf`. -/
@[simp] lemma empBootstrapCdf_apply {B : ℕ} (dBoot : Fin B → ℝ) (x : ℝ) :
    empBootstrapCdf dBoot x = (B : ℝ)⁻¹ * ∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0 := by
  rfl

/-- Every `empBootstrapCdf dBoot` with `1 ≤ B` satisfies `IsCdf`. -/
theorem isCdf_empBootstrapCdf {B : ℕ} (hB : 1 ≤ B) (dBoot : Fin B → ℝ) :
    IsCdf (empBootstrapCdf dBoot) := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [empBootstrapCdf_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (inv_nonneg.mpr hBpos.le)
    split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (h1.trans hxy) h2; exact zero_le_one;
      exact le_rfl]
  · intro t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let S : Finset (Fin B) := Finset.univ.filter fun b ↦ t < dBoot b
    by_cases hS : S.Nonempty
    · let δ : ℝ := S.inf' hS (fun b ↦ dBoot b - t)
      have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr fun b hb ↦
        sub_pos.mpr (Finset.mem_filter.mp hb).2
      refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
      have hxt : t ≤ x := hx
      have hlt : x < t + δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxt)] at hdist; linarith
      have heq : empBootstrapCdf dBoot x = empBootstrapCdf dBoot t := by
        simp only [empBootstrapCdf_apply]; congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hb : dBoot b ≤ t
        · simp [hb, hb.trans hxt]
        · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_le.mp hb⟩
          have hδle : δ ≤ dBoot b - t := Finset.inf'_le (fun b ↦ dBoot b - t) hbS
          have hnot : ¬ dBoot b ≤ x := not_le.mpr (by linarith)
          simp [hb, hnot]
      rw [heq, dist_self]; exact hε
    · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
      have hxt : t ≤ x := hx
      have heq : empBootstrapCdf dBoot x = empBootstrapCdf dBoot t := by
        simp only [empBootstrapCdf_apply]; congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb : dBoot b ≤ t := by
          by_contra h
          exact hS ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, not_le.mp h⟩⟩
        simp [hb, hb.trans hxt]
      rw [heq, dist_self]; exact hε
  · refine tendsto_atBot_of_eventually_const (i₀ := Finset.univ.inf' ⟨⟨0, hB⟩, by simp⟩ dBoot - 1)
      fun x hx ↦ ?_
    simp only [empBootstrapCdf_apply]
    have hsum : (∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have hle := Finset.inf'_le dBoot (Finset.mem_univ b)
        linarith
    rw [hsum, mul_zero]
  · refine tendsto_atTop_of_eventually_const (i₀ := Finset.univ.sup' ⟨⟨0, hB⟩, by simp⟩ dBoot)
      fun x hx ↦ ?_
    simp only [empBootstrapCdf_apply]
    have hsum : (∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0) = (B : ℝ) := by
      have : ∀ b ∈ (Finset.univ : Finset (Fin B)),
          (if dBoot b ≤ x then (1 : ℝ) else 0) = 1 := fun b _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ((Finset.le_sup' dBoot (Finset.mem_univ b)).trans hx) h
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hsum, inv_mul_cancel₀ hBpos.ne']

/-- Bridge from `bootstrapCriticalValue` to `genInvCdf`. -/
theorem bootstrapCriticalValue_eq_genInvCdf {B : ℕ} (dBoot : Fin B → ℝ) (α : ℝ) :
    bootstrapCriticalValue dBoot α = genInvCdf (empBootstrapCdf dBoot) (1 - α) := by
  rw [bootstrapCriticalValue_def, genInvCdf_apply]; simp_rw [empBootstrapCdf_apply]

/-- Boundedness below of `{x | 1 - α ≤ empBootstrapCdf dBoot x}` when `1 ≤ B` and `α < 1`. -/
theorem bddBelow_bootstrapQuantileSet {B : ℕ} (hB : 1 ≤ B) (dBoot : Fin B → ℝ) {α : ℝ}
    (hα1 : α < 1) : BddBelow {x : ℝ | 1 - α ≤ empBootstrapCdf dBoot x} := by
  refine ⟨Finset.univ.inf' ⟨⟨0, hB⟩, by simp⟩ dBoot, fun x hx ↦ ?_⟩; by_contra hlt
  have hsum : (∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
      (not_le.mpr ((not_le.mp hlt).trans_le (Finset.inf'_le dBoot (by simp))))
  change 1 - α ≤ empBootstrapCdf dBoot x at hx; rw [empBootstrapCdf_apply, hsum, mul_zero] at hx
  linarith

/-- Nonemptiness of `{x | 1 - α ≤ empBootstrapCdf dBoot x}` when `1 ≤ B` and `0 ≤ α`. -/
theorem nonempty_bootstrapQuantileSet {B : ℕ} (hB : 1 ≤ B) (dBoot : Fin B → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) : {x : ℝ | 1 - α ≤ empBootstrapCdf dBoot x}.Nonempty := by
  have hne : (Finset.univ : Finset (Fin B)).Nonempty := ⟨⟨0, hB⟩, by simp⟩
  refine ⟨Finset.univ.sup' hne dBoot, ?_⟩
  change 1 - α ≤ empBootstrapCdf dBoot (Finset.univ.sup' hne dBoot)
  rw [empBootstrapCdf_apply, Finset.sum_congr rfl fun b hb ↦ ite_eq_left_iff.mpr fun h ↦
    absurd (Finset.le_sup' dBoot hb) h, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]; linarith

/-- Attainment of `1 - α ≤ empBootstrapCdf dBoot (bootstrapCriticalValue dBoot α)`. -/
theorem le_empBootstrapCdf_bootstrapCriticalValue {B : ℕ} (hB : 1 ≤ B) (dBoot : Fin B → ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    1 - α ≤ empBootstrapCdf dBoot (bootstrapCriticalValue dBoot α) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp ((isCdf_empBootstrapCdf hB dBoot)
    |>.right_continuous (bootstrapCriticalValue dBoot α)) ε hε
  have hsInf : bootstrapCriticalValue dBoot α =
      sInf {x : ℝ | 1 - α ≤ empBootstrapCdf dBoot x} := by
    rw [bootstrapCriticalValue_def]; simp_rw [empBootstrapCdf_apply]
  obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt (nonempty_bootstrapQuantileSet hB dBoot hα0)
    (hsInf ▸ lt_add_of_pos_right (bootstrapCriticalValue dBoot α) hδ)
  have hcx : bootstrapCriticalValue dBoot α ≤ x :=
    hsInf ▸ csInf_le (bddBelow_bootstrapQuantileSet hB dBoot hα1) hxS
  have hfc := abs_lt.mp (by
    simpa only [Real.dist_eq] using hball hcx
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcx)]; linarith))
  have hle : 1 - α ≤ empBootstrapCdf dBoot x := hxS; linarith

/-- Galois characterization of `bootstrapCriticalValue` for `1 ≤ B` and `0 ≤ α < 1`. -/
theorem bootstrapCriticalValue_le_iff {B : ℕ} (hB : 1 ≤ B) (dBoot : Fin B → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : ℝ) :
    bootstrapCriticalValue dBoot α ≤ x ↔ 1 - α ≤ empBootstrapCdf dBoot x :=
  ⟨fun hle ↦ (le_empBootstrapCdf_bootstrapCriticalValue hB dBoot hα0 hα1).trans
    ((isCdf_empBootstrapCdf hB dBoot).mono hle), fun hx ↦
    (bootstrapCriticalValue_def dBoot α).symm ▸
      csInf_le (bddBelow_bootstrapQuantileSet hB dBoot hα1) hx⟩

/-- Nonnegativity of `bootstrapPValue`. -/
theorem bootstrapPValue_nonneg {B : ℕ} (dBoot : Fin B → ℝ) (dObs : ℝ) :
    0 ≤ bootstrapPValue dBoot dObs :=
  (bootstrapPValue_def dBoot dObs).symm ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Upper bound `bootstrapPValue ≤ 1`. -/
theorem bootstrapPValue_le_one {B : ℕ} (dBoot : Fin B → ℝ) (dObs : ℝ) :
    bootstrapPValue dBoot dObs ≤ 1 := by
  by_cases hB : B = 0
  · subst hB; simp [bootstrapPValue_def]
  · have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    rw [bootstrapPValue_def]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
      split_ifs <;> norm_num).trans_eq (by simp)) (inv_nonneg.mpr hBpos.le)).trans_eq
      (inv_mul_cancel₀ hBpos.ne')

/-- Antitonicity of `bootstrapPValue` in `dObs`. -/
theorem bootstrapPValue_antitone {B : ℕ} (dBoot : Fin B → ℝ) :
    Antitone (bootstrapPValue dBoot) := by
  intro d₁ d₂ hd; simp only [bootstrapPValue_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg B))
  by_cases h2 : d₂ ≤ dBoot b
  · simp [hd.trans h2, h2]
  · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num

/-- Critical-value / p-value duality: `α < bootstrapPValue dBoot dObs ↔ dObs ≤ c_{1-α}`. -/
theorem lt_bootstrapPValue_iff_le_bootstrapCriticalValue {B : ℕ} (hB : 1 ≤ B)
    (dBoot : Fin B → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (dObs : ℝ) :
    α < bootstrapPValue dBoot dObs ↔ dObs ≤ bootstrapCriticalValue dBoot α := by
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have h1eq : (B : ℝ)⁻¹ * ∑ _ : Fin B, (1 : ℝ) = 1 := by simp [inv_mul_cancel₀ hBpos.ne']
  constructor
  · intro hp; by_contra hlt
    have hc := le_empBootstrapCdf_bootstrapCriticalValue hB dBoot hα0 hα1
    have hsum : empBootstrapCdf dBoot (bootstrapCriticalValue dBoot α) +
        bootstrapPValue dBoot dObs ≤ 1 := by
      rw [empBootstrapCdf_apply, bootstrapPValue_def, ← mul_add, ← Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ by split_ifs <;> linarith)
        (inv_nonneg.mpr hBpos.le)).trans_eq h1eq
    linarith
  · intro hd; by_cases hlt : ∃ b : Fin B, dBoot b < bootstrapCriticalValue dBoot α
    · let s := Finset.univ.filter fun b : Fin B ↦ dBoot b < bootstrapCriticalValue dBoot α
      have hs : s.Nonempty := let ⟨b, hb⟩ := hlt; ⟨b, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩
      have hm : empBootstrapCdf dBoot (s.sup' hs dBoot) < 1 - α := not_le.mp fun hm ↦
        ((Finset.sup'_lt_iff hs).mpr fun b hb ↦ (Finset.mem_filter.mp hb).2).not_ge
          ((bootstrapCriticalValue_def dBoot α).symm ▸
            csInf_le (bddBelow_bootstrapQuantileSet hB dBoot hα1) hm)
      have hsum : 1 ≤ empBootstrapCdf dBoot (s.sup' hs dBoot) + bootstrapPValue dBoot dObs := by
        rw [empBootstrapCdf_apply, bootstrapPValue_def, ← mul_add, ← Finset.sum_add_distrib]
        refine h1eq.symm.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_)
          (inv_nonneg.mpr hBpos.le))
        by_cases hb : dBoot b < bootstrapCriticalValue dBoot α
        · simp only [Finset.le_sup' (s := s) dBoot (Finset.mem_filter.mpr ⟨by simp, hb⟩),
            ↓reduceIte]; split_ifs <;> linarith
        · simp only [hd.trans (not_lt.mp hb), ↓reduceIte]; split_ifs <;> linarith
      linarith
    · push Not at hlt
      rw [show bootstrapPValue dBoot dObs = 1 from by
        rw [bootstrapPValue_def, Finset.sum_congr rfl fun b _ ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (hd.trans (hlt b)) h]; exact h1eq]; exact hα1

/-- Contrapositive duality: `bootstrapCriticalValue dBoot α < dObs ↔ bootstrapPValue ≤ α`. -/
theorem bootstrapCriticalValue_lt_iff_bootstrapPValue_le {B : ℕ} (hB : 1 ≤ B)
    (dBoot : Fin B → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (dObs : ℝ) :
    bootstrapCriticalValue dBoot α < dObs ↔ bootstrapPValue dBoot dObs ≤ α := by
  simpa only [not_lt, not_le] using
    (lt_bootstrapPValue_iff_le_bootstrapCriticalValue hB dBoot hα0 hα1 dObs).not.symm

end Papers.arxiv_2601_04490
