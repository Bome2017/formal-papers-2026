module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2603_06019.BallVariational

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Spectral.FormPerturbation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Directional Derivatives of Simple MDE Eigenvalues and Euler–Lagrange Stationarity

Formalization of the Gateaux directional derivatives of the first two Dirichlet eigenvalues
`λ₁(μ + ε ν)` and `λ₂(μ + ε ν)` (`0`-indexed `m = 0, 1`), the Gateaux derivative of the
`L^p([0, 1])` norm functional `∫_0^1 |q + ε h|^p dt` (`1 < p < ∞`), and the Euler–Lagrange
stationarity condition for maximizers of `λ₁(q) + λ₂(q)` on `S_p[r]` from `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.hasDerivAt_mdeEigenvalue_zero`
* `Papers.arxiv_2603_06019.hasDerivAt_mdeEigenvalue_one`
* `Papers.arxiv_2603_06019.hasDerivAt_integral_rpow_lp`
* `Papers.arxiv_2603_06019.exists_lagrangeMultiplier_of_isMaxOn_lpSphere`

## Source correspondence

* `sum-max-v1.tex`: Section 2.2 (`\label{Mrp}`, `(E)`, lines
  470–495) and directional derivative of simple eigenvalues (Section 2.2).

## Formalization Notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsProbabilityMeasureIcc' :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

private abbrev H10 := TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

/-! ### Perturbation of `ODE.sturmForm` and Rayleigh–Ritz Upper Bounds -/

private def repPairing (ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) (u v : H10) : ℝ :=
  ODE.mdeIntegral ν
    (fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
      ODE.h10RepL zero_lt_one v (Set.projIcc 0 1 zero_le_one t)) (Icc (0 : ℝ) 1)

private lemma repPairing_self_eq_sq (ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) (u : H10) :
    repPairing ν u u =
      ODE.mdeIntegral ν
        (fun t ↦ (ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t)) ^ 2)
        (Icc (0 : ℝ) 1) :=
  ODE.mdeIntegral_congr_Icc ν (fun _ _ ↦ (sq _).symm) (Icc (0 : ℝ) 1)

private lemma repPairing_symm (ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) (u v : H10) :
    repPairing ν u v = repPairing ν v u :=
  ODE.mdeIntegral_congr_Icc ν (fun _ _ ↦ mul_comm _ _) (Icc (0 : ℝ) 1)

private lemma abs_repPairing_le (ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) (u v : H10) :
    |repPairing ν u v| ≤ ‖ODE.h10RepL zero_lt_one u‖ * ‖ODE.h10RepL zero_lt_one v‖ * ‖ν‖ := by
  refine ODE.abs_mdeIntegral_le_of_bound ν measurableSet_Icc
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun t ht ↦ ?_
  rw [abs_mul, Set.projIcc_of_mem zero_le_one ht.1]
  exact mul_le_mul ((ODE.h10RepL zero_lt_one u).norm_coe_le_norm _)
    ((ODE.h10RepL zero_lt_one v).norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)

private lemma sturmForm_add_smul_eq (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1))
    (ε : ℝ) (u v : H10) :
    ODE.sturmForm zero_lt_one (μ + ε • ν) u v =
      ODE.sturmForm zero_lt_one μ u v - ε * repPairing ν u v := by
  have hcont : ContinuousOn
      (fun t ↦ ODE.h10RepL zero_lt_one u (Set.projIcc 0 1 zero_le_one t) *
        ODE.h10RepL zero_lt_one v (Set.projIcc 0 1 zero_le_one t)) (Icc (0 : ℝ) 1) :=
    (((ODE.h10RepL zero_lt_one u).continuous.comp continuous_projIcc).mul
      ((ODE.h10RepL zero_lt_one v).continuous.comp continuous_projIcc)).continuousOn
  rw [ODE.sturmForm_def, ODE.sturmForm_def, ODE.mdeIntegral_add μ (ε • ν) hcont measurableSet_Icc,
    ODE.mdeIntegral_smul ε ν _ (Icc (0 : ℝ) 1)]
  dsimp only [repPairing]
  ring

private lemma sturmForm_sub_measure_eq (μ₁ μ₂ : RadonSignedMeasure (Icc (0 : ℝ) 1)) (u v : H10) :
    ODE.sturmForm zero_lt_one μ₁ u v =
      ODE.sturmForm zero_lt_one μ₂ u v - repPairing (μ₁ - μ₂) u v := by
  have h := sturmForm_add_smul_eq μ₂ (μ₁ - μ₂) 1 u v
  simpa only [one_smul, add_sub_cancel, one_mul] using h

private lemma linearIndependent_of_orthonormal_valueL {u₀ u₁ : H10}
    (hu₀ : ‖TauCeti.W1p0.valueL u₀‖ = 1) (hu₁ : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (horth : ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL u₁⟫_ℝ = 0) :
    LinearIndependent ℝ ![u₀, u₁] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : TauCeti.W1p0.valueL (∑ i : Fin 2, g i • ![u₀, u₁] i) = 0 := by rw [hg, map_zero]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul] at h0
  intro i
  fin_cases i
  · have hi0 := congrArg (fun x ↦ ⟪TauCeti.W1p0.valueL u₀, x⟫_ℝ) h0
    simp only [inner_add_right, inner_smul_right, inner_zero_right, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one] at hi0
    exact hi0
  · have hi1 := congrArg (fun x ↦ ⟪TauCeti.W1p0.valueL u₁, x⟫_ℝ) h0
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one] at hi1
    rwa [real_inner_comm, horth, mul_zero, zero_add] at hi1

private lemma mem_sup_singleton_iff {u₀ u₁ w : H10} :
    w ∈ (Submodule.span ℝ {u₀} : Submodule ℝ H10) ⊔ Submodule.span ℝ {u₁} ↔
      ∃ c₀ c₁ : ℝ, w = c₀ • u₀ + c₁ • u₁ := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c₀, c₁, rfl⟩
  · rintro ⟨c₀, c₁, rfl⟩
    exact ⟨c₀ • u₀, Submodule.mem_span_singleton.mpr ⟨c₀, rfl⟩,
      c₁ • u₁, Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩, rfl⟩

private lemma finrank_sup_singleton_eq_two {u₀ u₁ : H10}
    (hli : LinearIndependent ℝ ![u₀, u₁]) :
    Module.finrank ℝ ↥((Submodule.span ℝ {u₀} : Submodule ℝ H10) ⊔ Submodule.span ℝ {u₁}) = 2 := by
  have hspan : Submodule.span ℝ (Set.range ![u₀, u₁]) =
      (Submodule.span ℝ {u₀} : Submodule ℝ H10) ⊔ Submodule.span ℝ {u₁} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Submodule.span_union]
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma l2Form_linearComb_of_orthonormal {u₀ u₁ : H10}
    (hu₀ : ‖TauCeti.W1p0.valueL u₀‖ = 1) (hu₁ : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (horth : ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL u₁⟫_ℝ = 0) (c₀ c₁ : ℝ) :
    ⟪TauCeti.W1p0.valueL (c₀ • u₀ + c₁ • u₁), TauCeti.W1p0.valueL (c₀ • u₀ + c₁ • u₁)⟫_ℝ =
      c₀ ^ 2 + c₁ ^ 2 := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, hu₀, hu₁, one_pow, mul_one]
  rw [real_inner_comm (TauCeti.W1p0.valueL u₀) (TauCeti.W1p0.valueL u₁), horth]
  ring

private lemma sturmForm_linearComb_of_eigenpair {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)}
    {u₀ u₁ : H10} {lam₀ lam₁ : ℝ}
    (hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1) (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (horth : ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL u₁⟫_ℝ = 0)
    (hu₀_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one μ u₀ v = lam₀ * ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ)
    (hu₁_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one μ u₁ v = lam₁ * ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v⟫_ℝ)
    (c₀ c₁ : ℝ) :
    ODE.sturmForm zero_lt_one μ (c₀ • u₀ + c₁ • u₁) (c₀ • u₀ + c₁ • u₁) =
      c₀ ^ 2 * lam₀ + c₁ ^ 2 * lam₁ := by
  rw [← ODE.sturmFormL_apply]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, ODE.sturmFormL_apply, hu₀_eq, hu₁_eq, real_inner_self_eq_norm_sq, hu₀_norm,
    hu₁_norm, one_pow, mul_one]
  rw [real_inner_comm (TauCeti.W1p0.valueL u₀) (TauCeti.W1p0.valueL u₁), horth]
  ring

private lemma repPairing_linearComb (ν : RadonSignedMeasure (Icc (0 : ℝ) 1))
    (u₀ u₁ : H10) (c₀ c₁ : ℝ) :
    repPairing ν (c₀ • u₀ + c₁ • u₁) (c₀ • u₀ + c₁ • u₁) =
      c₀ ^ 2 * repPairing ν u₀ u₀ + 2 * c₀ * c₁ * repPairing ν u₀ u₁ +
        c₁ ^ 2 * repPairing ν u₁ u₁ := by
  let z0 : RadonSignedMeasure (Icc (0 : ℝ) 1) := 0
  have hrep1 (x y : H10) :
      ODE.sturmFormL zero_lt_one (z0 + (1 : ℝ) • ν) x y =
        ODE.sturmFormL zero_lt_one z0 x y - repPairing ν x y := by
    rw [ODE.sturmFormL_apply, ODE.sturmFormL_apply, sturmForm_add_smul_eq, one_mul]
  have hrep (x y : H10) :
      repPairing ν x y =
        ODE.sturmFormL zero_lt_one z0 x y - ODE.sturmFormL zero_lt_one (z0 + (1 : ℝ) • ν) x y := by
    rw [hrep1]; ring
  rw [hrep]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hrep1, repPairing_symm ν u₁ u₀]
  ring

private lemma mdeEigenvalue_zero_add_smul_le
    (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) {u₀ : H10}
    (hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1)
    (hu₀_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one μ u₀ v =
        ODE.mdeEigenvalue zero_lt_one μ 0 *
          ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ) (ε : ℝ) :
    ODE.mdeEigenvalue zero_lt_one (μ + ε • ν) 0 ≤
      ODE.mdeEigenvalue zero_lt_one μ 0 - ε * repPairing ν u₀ u₀ := by
  calc ODE.mdeEigenvalue zero_lt_one (μ + ε • ν) 0
      ≤ ODE.sturmForm zero_lt_one (μ + ε • ν) u₀ u₀ :=
        ODE.mdeEigenvalue_zero_le_sturmForm zero_lt_one (μ + ε • ν) hu₀_norm
    _ = ODE.sturmForm zero_lt_one μ u₀ u₀ - ε * repPairing ν u₀ u₀ :=
        sturmForm_add_smul_eq μ ν ε u₀ u₀
    _ = ODE.mdeEigenvalue zero_lt_one μ 0 - ε * repPairing ν u₀ u₀ := by
        rw [hu₀_eq u₀, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one]

private lemma quad_gap_bound {gap B I₀₀ I₀₁ I₁₁ ε c₀ c₁ : ℝ}
    (hgap : 0 < gap) (hB_nn : 0 ≤ B)
    (hB00 : |I₀₀| ≤ B) (hB01 : |I₀₁| ≤ B) (hB11 : |I₁₁| ≤ B)
    (hε : |ε| ≤ gap / (4 * (B + 1))) :
    0 ≤ c₀ ^ 2 * (gap + ε * (I₀₀ - I₁₁)) + 2 * ε * I₀₁ * c₀ * c₁ +
      (2 * B ^ 2 / gap + 1) * ε ^ 2 * (c₀ ^ 2 + c₁ ^ 2) := by
  let δ : ℝ := gap / (4 * (B + 1))
  let C : ℝ := 2 * B ^ 2 / gap + 1
  have hdiff_bd : |ε * (I₀₀ - I₁₁)| ≤ gap / 2 := by
    rw [abs_mul]
    have h1 : |I₀₀ - I₁₁| ≤ 2 * B := by
      calc |I₀₀ - I₁₁| ≤ |I₀₀| + |I₁₁| := abs_sub _ _
        _ ≤ B + B := add_le_add hB00 hB11
        _ = 2 * B := by ring
    calc |ε| * |I₀₀ - I₁₁|
        ≤ δ * (2 * B) := mul_le_mul hε h1 (abs_nonneg _) (by positivity)
      _ = (gap / 2) * (B / (B + 1)) := by dsimp [δ]; field_simp; ring
      _ ≤ (gap / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ = gap / 2 := mul_one _
  have hsq : 0 ≤ ((gap / 2) * c₀ + ε * I₀₁ * c₁) ^ 2 := sq_nonneg _
  have hI01_sq : I₀₁ ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hB_nn])
  have hC_ge : 2 * I₀₁ ^ 2 / gap ≤ C := by
    dsimp [C]
    have hdiv : 2 * I₀₁ ^ 2 / gap ≤ 2 * B ^ 2 / gap :=
      div_le_div_of_nonneg_right (by linarith) hgap.le
    linarith
  have hquad : 0 ≤ (gap / 2) * c₀ ^ 2 + 2 * ε * I₀₁ * c₀ * c₁ + C * ε ^ 2 * c₁ ^ 2 := by
    have h1 : (gap / 2) * ((gap / 2) * c₀ ^ 2 + 2 * ε * I₀₁ * c₀ * c₁ +
        (2 * I₀₁ ^ 2 / gap) * ε ^ 2 * c₁ ^ 2) = ((gap / 2) * c₀ + ε * I₀₁ * c₁) ^ 2 := by
      field_simp [hgap.ne']; ring
    have h2 : 0 ≤ (gap / 2) * c₀ ^ 2 + 2 * ε * I₀₁ * c₀ * c₁ +
        (2 * I₀₁ ^ 2 / gap) * ε ^ 2 * c₁ ^ 2 := by nlinarith
    have h3 : (2 * I₀₁ ^ 2 / gap) * ε ^ 2 * c₁ ^ 2 ≤ C * ε ^ 2 * c₁ ^ 2 := by gcongr
    linarith
  have hgap_lb : gap / 2 ≤ gap + ε * (I₀₀ - I₁₁) := by linarith [(abs_le.mp hdiff_bd).1]
  have hc₀_nonneg : 0 ≤ c₀ ^ 2 := sq_nonneg c₀
  have hCε_nonneg : 0 ≤ C * ε ^ 2 * c₀ ^ 2 := by positivity
  dsimp [C] at hquad hCε_nonneg
  nlinarith

private lemma quad_eigen_bound {lam₀ lam₁ C_coerc M h10sq normsq c₀ c₁ : ℝ}
    (hmono : lam₀ ≤ lam₁) (h1 : (1 / 2 : ℝ) * normsq ≤ c₀ ^ 2 * lam₀ + c₁ ^ 2 * lam₁ +
      C_coerc * (c₀ ^ 2 + c₁ ^ 2))
    (h2 : h10sq ≤ (1 / 2 : ℝ) * normsq) (h3 : lam₁ + C_coerc ≤ M) :
    h10sq ≤ M * (c₀ ^ 2 + c₁ ^ 2) := by
  nlinarith [sq_nonneg c₀, sq_nonneg c₁]

private lemma exists_mdeEigenvalue_one_add_smul_le
    (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) {u₁ : H10}
    (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (hu₁_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one μ u₁ v =
        ODE.mdeEigenvalue zero_lt_one μ 1 *
          ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ δ →
      ODE.mdeEigenvalue zero_lt_one (μ + ε • ν) 1 ≤
        ODE.mdeEigenvalue zero_lt_one μ 1 - ε * repPairing ν u₁ u₁ + C * ε ^ 2 := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ
  let u₀ : H10 := eigvec 0
  have hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1 := by rw [hval 0]; exact basis.orthonormal.1 0
  have hlt : ODE.mdeEigenvalue zero_lt_one μ 0 < ODE.mdeEigenvalue zero_lt_one μ 1 :=
    ODE.mdeEigenvalue_strictMono zero_lt_one μ zero_lt_one
  have horth : ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL u₁⟫_ℝ = 0 := by
    have h01 := heig 0 u₁
    have h10 := hu₁_eq u₀
    rw [ODE.sturmForm_symm, real_inner_comm] at h10
    have hsub : (ODE.mdeEigenvalue zero_lt_one μ 0 - ODE.mdeEigenvalue zero_lt_one μ 1) *
        ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL u₁⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlt.ne)
  let gap : ℝ := ODE.mdeEigenvalue zero_lt_one μ 1 - ODE.mdeEigenvalue zero_lt_one μ 0
  have hgap : 0 < gap := sub_pos.mpr hlt
  let B : ℝ := max (‖ODE.h10RepL zero_lt_one u₀‖ ^ 2 * ‖ν‖)
    (max (‖ODE.h10RepL zero_lt_one u₀‖ * ‖ODE.h10RepL zero_lt_one u₁‖ * ‖ν‖)
      (‖ODE.h10RepL zero_lt_one u₁‖ ^ 2 * ‖ν‖))
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hB00 : |repPairing ν u₀ u₀| ≤ B := by
    calc |repPairing ν u₀ u₀| ≤ ‖ODE.h10RepL zero_lt_one u₀‖ * ‖ODE.h10RepL zero_lt_one u₀‖ * ‖ν‖ :=
          abs_repPairing_le ν u₀ u₀
      _ = ‖ODE.h10RepL zero_lt_one u₀‖ ^ 2 * ‖ν‖ := by ring
      _ ≤ B := le_max_left _ _
  have hB01 : |repPairing ν u₀ u₁| ≤ B :=
    (abs_repPairing_le ν u₀ u₁).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hB11 : |repPairing ν u₁ u₁| ≤ B := by
    calc |repPairing ν u₁ u₁| ≤ ‖ODE.h10RepL zero_lt_one u₁‖ * ‖ODE.h10RepL zero_lt_one u₁‖ * ‖ν‖ :=
          abs_repPairing_le ν u₁ u₁
      _ = ‖ODE.h10RepL zero_lt_one u₁‖ ^ 2 * ‖ν‖ := by ring
      _ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let δ : ℝ := gap / (4 * (B + 1))
  let C : ℝ := 2 * B ^ 2 / gap + 1
  refine ⟨δ, C, by positivity, by positivity, fun ε hε ↦ ?_⟩
  let W : Submodule ℝ H10 := (Submodule.span ℝ {u₀}) ⊔ (Submodule.span ℝ {u₁})
  have hDim : Module.finrank ℝ W = 1 + 1 :=
    finrank_sup_singleton_eq_two (linearIndependent_of_orthonormal_valueL hu₀_norm hu₁_norm horth)
  rw [ODE.mdeEigenvalue_def]
  refine LinearMap.BilinForm.courantFischer_le_of_subspace (k := 1) le_top hDim
    (ODE.isPosDefOn_l2FormL 0 1) (ODE.mdeEigenvalue_bddBelow zero_lt_one (μ + ε • ν) 1) ?_
  intro w hw
  obtain ⟨c₀, c₁, rfl⟩ := mem_sup_singleton_iff.mp hw
  simp only [ContinuousLinearMap.toBilinForm_apply, ODE.sturmFormL_apply, ODE.l2FormL_apply,
    sturmForm_add_smul_eq,
    sturmForm_linearComb_of_eigenpair hu₀_norm hu₁_norm horth (heig 0) hu₁_eq,
    repPairing_linearComb, l2Form_linearComb_of_orthonormal hu₀_norm hu₁_norm horth]
  have hq := quad_gap_bound (c₀ := c₀) (c₁ := c₁) hgap hB_nn hB00 hB01 hB11 hε
  dsimp [gap, C] at hq ⊢
  linarith

private lemma exists_lipschitz_potEigSum_on_closedBall (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)]
      {q₁ q₂ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))},
      ‖q₁‖ ≤ R → ‖q₂‖ ≤ R → |potEigSum q₁ - potEigSum q₂| ≤ K * ‖q₁ - q₂‖ := by
  let R₀ : ℝ := max R 0
  obtain ⟨C_sum, hC_sum⟩ := mdeEigSum_le_const_of_norm_le R₀
  let C_coerc : ℝ := (R₀ + 1) * R₀ / 2 + 1
  let M : ℝ := max (C_sum + C_coerc) 0 + C_coerc + 1
  have hM_nn : 0 ≤ M := by positivity
  have hhalf : ∀ {μ₁ μ₂ : RadonSignedMeasure (Icc (0 : ℝ) 1)},
      ‖μ₁‖ ≤ R₀ → ‖μ₂‖ ≤ R₀ → mdeEigSum μ₁ ≤ mdeEigSum μ₂ + 2 * M * ‖μ₁ - μ₂‖ := by
    intro μ₁ μ₂ hμ₁ hμ₂
    obtain ⟨basis, eigvec, hval, heig, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ₂
    let v₀ : H10 := eigvec 0
    let v₁ : H10 := eigvec 1
    have hv₀_norm : ‖TauCeti.W1p0.valueL v₀‖ = 1 := by rw [hval 0]; exact basis.orthonormal.1 0
    have hv₁_norm : ‖TauCeti.W1p0.valueL v₁‖ = 1 := by rw [hval 1]; exact basis.orthonormal.1 1
    have horth : ⟪TauCeti.W1p0.valueL v₀, TauCeti.W1p0.valueL v₁⟫_ℝ = 0 := by
      rw [hval 0, hval 1]; exact basis.orthonormal.2 (by decide)
    have hv₀_eig : ∀ v : H10,
        ODE.sturmForm zero_lt_one μ₂ v₀ v =
          ODE.mdeEigenvalue zero_lt_one μ₂ 0 *
            ⟪TauCeti.W1p0.valueL v₀, TauCeti.W1p0.valueL v⟫_ℝ := heig 0
    have hv₁_eig : ∀ v : H10,
        ODE.sturmForm zero_lt_one μ₂ v₁ v =
          ODE.mdeEigenvalue zero_lt_one μ₂ 1 *
            ⟪TauCeti.W1p0.valueL v₁, TauCeti.W1p0.valueL v⟫_ℝ := heig 1
    have hcoerc_bound : (‖μ₂‖ + 1) * ‖μ₂‖ / 2 + 1 ≤ C_coerc := by dsimp [C_coerc]; gcongr
    have hlam₀_lb : -C_coerc ≤ ODE.mdeEigenvalue zero_lt_one μ₂ 0 := by
      have h1 := ODE.sturmFormL_add_smul_coercive_bound zero_lt_one μ₂ hcoerc_bound v₀
      simp only [add_apply, smul_apply, smul_eq_mul, ODE.sturmFormL_apply, ODE.l2FormL_apply] at h1
      rw [hv₀_eig v₀, real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one] at h1
      linarith [sq_nonneg ‖v₀‖]
    have hlam₁_ub : ODE.mdeEigenvalue zero_lt_one μ₂ 1 ≤ C_sum + C_coerc := by
      have hsum := hC_sum μ₂ (mem_measureBall_iff.mpr hμ₂)
      rw [mdeEigSum_def] at hsum; linarith
    have hrep_bd (w : H10) :
        |repPairing (μ₁ - μ₂) w w| ≤ ‖ODE.h10RepL zero_lt_one w‖ ^ 2 * ‖μ₁ - μ₂‖ := by
      calc |repPairing (μ₁ - μ₂) w w|
          ≤ ‖ODE.h10RepL zero_lt_one w‖ * ‖ODE.h10RepL zero_lt_one w‖ * ‖μ₁ - μ₂‖ :=
            abs_repPairing_le (μ₁ - μ₂) w w
        _ = ‖ODE.h10RepL zero_lt_one w‖ ^ 2 * ‖μ₁ - μ₂‖ := by ring
    have hnorm_rep_w (c₀ c₁ : ℝ) :
        ‖ODE.h10RepL zero_lt_one (c₀ • v₀ + c₁ • v₁)‖ ^ 2 ≤ M * (c₀ ^ 2 + c₁ ^ 2) := by
      have h1 := ODE.sturmFormL_add_smul_coercive_bound zero_lt_one μ₂ hcoerc_bound
        (c₀ • v₀ + c₁ • v₁)
      simp only [add_apply, smul_apply, smul_eq_mul, ODE.sturmFormL_apply, ODE.l2FormL_apply] at h1
      rw [sturmForm_linearComb_of_eigenpair hv₀_norm hv₁_norm horth hv₀_eig hv₁_eig,
        l2Form_linearComb_of_orthonormal hv₀_norm hv₁_norm horth] at h1
      exact quad_eigen_bound (ODE.mdeEigenvalue_monotone zero_lt_one μ₂ zero_le_one) h1
        (ODE.norm_h10RepL_sq_le_half_norm_sq zero_lt_one (c₀ • v₀ + c₁ • v₁))
        (by dsimp [M]; linarith [le_max_left (C_sum + C_coerc) 0])
    have h0_le : ODE.mdeEigenvalue zero_lt_one μ₁ 0 ≤
        ODE.mdeEigenvalue zero_lt_one μ₂ 0 + M * ‖μ₁ - μ₂‖ := by
      calc ODE.mdeEigenvalue zero_lt_one μ₁ 0
          ≤ ODE.sturmForm zero_lt_one μ₁ v₀ v₀ :=
            ODE.mdeEigenvalue_zero_le_sturmForm zero_lt_one μ₁ hv₀_norm
        _ = ODE.sturmForm zero_lt_one μ₂ v₀ v₀ - repPairing (μ₁ - μ₂) v₀ v₀ :=
            sturmForm_sub_measure_eq μ₁ μ₂ v₀ v₀
        _ ≤ ODE.mdeEigenvalue zero_lt_one μ₂ 0 + M * ‖μ₁ - μ₂‖ := by
            have hnr : ‖ODE.h10RepL zero_lt_one v₀‖ ^ 2 ≤ M := by
              simpa [one_smul, zero_smul] using hnorm_rep_w 1 0
            have hb1 : -repPairing (μ₁ - μ₂) v₀ v₀ ≤ ‖ODE.h10RepL zero_lt_one v₀‖ ^ 2 * ‖μ₁ - μ₂‖ :=
              (neg_le_abs _).trans (hrep_bd v₀)
            have hb2 := mul_le_mul_of_nonneg_right hnr (norm_nonneg (μ₁ - μ₂))
            rw [heig 0 v₀, real_inner_self_eq_norm_sq, hv₀_norm, one_pow, mul_one]
            linarith
    have h1_le : ODE.mdeEigenvalue zero_lt_one μ₁ 1 ≤
        ODE.mdeEigenvalue zero_lt_one μ₂ 1 + M * ‖μ₁ - μ₂‖ := by
      let W : Submodule ℝ H10 := (Submodule.span ℝ {v₀} : Submodule ℝ H10) ⊔ Submodule.span ℝ {v₁}
      have hDim : Module.finrank ℝ W = 1 + 1 :=
        finrank_sup_singleton_eq_two
          (linearIndependent_of_orthonormal_valueL hv₀_norm hv₁_norm horth)
      rw [ODE.mdeEigenvalue_def]
      refine LinearMap.BilinForm.courantFischer_le_of_subspace (k := 1) le_top hDim
        (ODE.isPosDefOn_l2FormL 0 1) (ODE.mdeEigenvalue_bddBelow zero_lt_one μ₁ 1) ?_
      intro w hw
      obtain ⟨c₀, c₁, rfl⟩ := mem_sup_singleton_iff.mp hw
      simp only [ContinuousLinearMap.toBilinForm_apply, ODE.sturmFormL_apply, ODE.l2FormL_apply,
        sturmForm_sub_measure_eq μ₁ μ₂,
        sturmForm_linearComb_of_eigenpair hv₀_norm hv₁_norm horth (heig 0) (heig 1),
        l2Form_linearComb_of_orthonormal hv₀_norm hv₁_norm horth]
      have hmono := ODE.mdeEigenvalue_monotone zero_lt_one μ₂ zero_le_one
      have hb1 : -repPairing (μ₁ - μ₂) (c₀ • v₀ + c₁ • v₁) (c₀ • v₀ + c₁ • v₁) ≤
          ‖ODE.h10RepL zero_lt_one (c₀ • v₀ + c₁ • v₁)‖ ^ 2 * ‖μ₁ - μ₂‖ :=
        (neg_le_abs _).trans (hrep_bd _)
      have hb2 := mul_le_mul_of_nonneg_right (hnorm_rep_w c₀ c₁) (norm_nonneg (μ₁ - μ₂))
      have hcomb : c₀ ^ 2 * ODE.mdeEigenvalue zero_lt_one μ₂ 0 +
          c₁ ^ 2 * ODE.mdeEigenvalue zero_lt_one μ₂ 1 ≤
          ODE.mdeEigenvalue zero_lt_one μ₂ 1 * (c₀ ^ 2 + c₁ ^ 2) := by
        nlinarith [sq_nonneg c₀, sq_nonneg c₁]
      linarith
    rw [mdeEigSum_def, mdeEigSum_def]; linarith
  refine ⟨2 * M, by positivity, fun {p} _ {q₁ q₂} hq₁ hq₂ ↦ ?_⟩
  rw [potEigSum_of_one_le, potEigSum_of_one_le]
  have hm₁ : ‖radonMeasureOfLp q₁‖ ≤ R₀ :=
    (norm_radonMeasureOfLp_le q₁).trans (hq₁.trans (le_max_left R 0))
  have hm₂ : ‖radonMeasureOfLp q₂‖ ≤ R₀ :=
    (norm_radonMeasureOfLp_le q₂).trans (hq₂.trans (le_max_left R 0))
  have hsub_meas : radonMeasureOfLp q₁ - radonMeasureOfLp q₂ = radonMeasureOfLp (q₁ - q₂) := by
    ext s hs
    change (radonMeasureOfLp q₁ - radonMeasureOfLp q₂) s = (radonMeasureOfLp (q₁ - q₂)) s
    rw [RadonSignedMeasure.sub_apply, radonMeasureOfLp_apply _ hs, radonMeasureOfLp_apply _ hs,
      radonMeasureOfLp_apply _ hs,
      ← integral_sub ((integrableOn_of_lp q₁).mono_set (Subtype.coe_image_subset _ _))
        ((integrableOn_of_lp q₂).mono_set (Subtype.coe_image_subset _ _))]
    refine setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hs) ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_sub q₁ q₂)] with t ht hts
    exact (ht (Subtype.coe_image_subset _ _ hts)).symm
  have hnorm_sub : ‖radonMeasureOfLp q₁ - radonMeasureOfLp q₂‖ ≤ ‖q₁ - q₂‖ := by
    rw [hsub_meas]; exact norm_radonMeasureOfLp_le (q₁ - q₂)
  have hub1 := hhalf hm₁ hm₂
  have hub2 := hhalf hm₂ hm₁
  rw [norm_sub_rev] at hub2
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### Directional Derivatives of Simple MDE Eigenvalues (`m ∈ {0, 1}`) -/

private lemma eigenpair_of_tendsto_weakSpace_and_h10RepL
    (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) (m : ℕ)
    {δ : ℕ → ℝ} (hδ_zero : Tendsto δ atTop (𝓝 0))
    {u : ℕ → H10} (hu_norm : ∀ n, ‖TauCeti.W1p0.valueL (u n)‖ = 1)
    (hu_eq : ∀ n (z : H10),
      ODE.sturmForm zero_lt_one (μ + δ n • ν) (u n) z =
        ODE.mdeEigenvalue zero_lt_one (μ + δ n • ν) m *
          ⟪TauCeti.W1p0.valueL (u n), TauCeti.W1p0.valueL z⟫_ℝ)
    (hlam : Tendsto (fun n ↦ ODE.mdeEigenvalue zero_lt_one (μ + δ n • ν) m) atTop
      (𝓝 (ODE.mdeEigenvalue zero_lt_one μ m)))
    {w₀ : H10}
    (hw₀_weak : Tendsto (fun n ↦ toWeakSpace ℝ H10 (u n)) atTop (𝓝 (toWeakSpace ℝ H10 w₀)))
    (hunif : Tendsto (fun n ↦ ODE.h10RepL zero_lt_one (u n)) atTop
      (𝓝 (ODE.h10RepL zero_lt_one w₀))) :
    ‖TauCeti.W1p0.valueL w₀‖ = 1 ∧
      ∀ z : H10, ODE.sturmForm zero_lt_one μ w₀ z =
        ODE.mdeEigenvalue zero_lt_one μ m *
          ⟪TauCeti.W1p0.valueL w₀, TauCeti.W1p0.valueL z⟫_ℝ := by
  have hw₀_norm : ‖TauCeti.W1p0.valueL w₀‖ = 1 := by
    have hinner : Tendsto (fun n ↦ ⟪TauCeti.W1p0.valueL (u n), TauCeti.W1p0.valueL (u n)⟫_ℝ)
        atTop (𝓝 ⟪TauCeti.W1p0.valueL w₀, TauCeti.W1p0.valueL w₀⟫_ℝ) := by
      have hint (z : H10) : ⟪TauCeti.W1p0.valueL z, TauCeti.W1p0.valueL z⟫_ℝ =
          ∫ t in (0 : ℝ)..1,
            (ODE.h10RepL zero_lt_one z * ODE.h10RepL zero_lt_one z)
              (Set.projIcc 0 1 zero_le_one t) :=
        ODE.inner_valueL_eq_intervalIntegral_h10RepL zero_lt_one z z
      simp_rw [hint]
      have hprod := hunif.mul hunif
      rw [Metric.tendsto_nhds] at hprod ⊢
      intro r hr
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hprod r hr)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hd := hN n hn
      rw [dist_eq_norm] at hd
      have h1 : IntervalIntegrable
          (fun t ↦ (ODE.h10RepL zero_lt_one (u n) * ODE.h10RepL zero_lt_one (u n))
            (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
        ((ODE.h10RepL zero_lt_one (u n) * ODE.h10RepL zero_lt_one (u n)).continuous.comp
          continuous_projIcc).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun t ↦ (ODE.h10RepL zero_lt_one w₀ * ODE.h10RepL zero_lt_one w₀)
            (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
        ((ODE.h10RepL zero_lt_one w₀ * ODE.h10RepL zero_lt_one w₀).continuous.comp
          continuous_projIcc).intervalIntegrable _ _
      rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub h1 h2]
      calc ‖∫ t in (0 : ℝ)..1,
            ((ODE.h10RepL zero_lt_one (u n) * ODE.h10RepL zero_lt_one (u n))
              (Set.projIcc 0 1 zero_le_one t) -
            (ODE.h10RepL zero_lt_one w₀ * ODE.h10RepL zero_lt_one w₀)
              (Set.projIcc 0 1 zero_le_one t))‖
          ≤ ‖ODE.h10RepL zero_lt_one (u n) * ODE.h10RepL zero_lt_one (u n) -
              ODE.h10RepL zero_lt_one w₀ * ODE.h10RepL zero_lt_one w₀‖ * |(1 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
              rw [Real.norm_eq_abs]
              exact (ODE.h10RepL zero_lt_one (u n) * ODE.h10RepL zero_lt_one (u n) -
                ODE.h10RepL zero_lt_one w₀ * ODE.h10RepL zero_lt_one w₀).norm_coe_le_norm _
        _ < r := by simpa using hd
    have hconst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (‖TauCeti.W1p0.valueL w₀‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq, hu_norm, one_pow] using hinner
    have hsq1 : ‖TauCeti.W1p0.valueL w₀‖ ^ 2 = 1 := tendsto_nhds_unique hconst tendsto_const_nhds
    nlinarith [norm_nonneg (TauCeti.W1p0.valueL w₀)]
  refine ⟨hw₀_norm, fun z ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ ODE.sturmForm zero_lt_one (μ + δ n • ν) (u n) z) atTop
      (𝓝 (ODE.sturmForm zero_lt_one μ w₀ z)) := by
    let hgrad_clm : H10 →L[ℝ] ℝ :=
      (innerSL ℝ (TauCeti.W1p.gradient z.1)).comp
        (TauCeti.W1p.gradientL.comp (Submodule.subtypeL _))
    have hgrad : Tendsto (fun n ↦ ⟪TauCeti.W1p.gradient (u n).1, TauCeti.W1p.gradient z.1⟫_ℝ)
        atTop (𝓝 ⟪TauCeti.W1p.gradient w₀.1, TauCeti.W1p.gradient z.1⟫_ℝ) := by
      have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₀_weak) hgrad_clm
      have heval (x : H10) :
          hgrad_clm x = ⟪TauCeti.W1p.gradient x.1, TauCeti.W1p.gradient z.1⟫_ℝ := by
        simp only [hgrad_clm, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          TauCeti.W1p.gradientL_apply, innerSL_apply_apply]
        exact real_inner_comm _ _
      simpa only [heval] using h0
    have hmde_μ : Tendsto (fun n ↦ repPairing μ (u n) z) atTop (𝓝 (repPairing μ w₀ z)) :=
      ODE.tendsto_mdeIntegral_of_tendsto_weakDualIcc zero_lt_one tendsto_const_nhds
        (hunif.mul tendsto_const_nhds)
    have hmde_ν : Tendsto (fun n ↦ repPairing ν (u n) z) atTop (𝓝 (repPairing ν w₀ z)) :=
      ODE.tendsto_mdeIntegral_of_tendsto_weakDualIcc zero_lt_one tendsto_const_nhds
        (hunif.mul tendsto_const_nhds)
    have hsub := (hgrad.sub hmde_μ).sub (hδ_zero.mul hmde_ν)
    have hlim_eq : ⟪TauCeti.W1p.gradient w₀.1, TauCeti.W1p.gradient z.1⟫_ℝ -
        repPairing μ w₀ z - 0 * repPairing ν w₀ z = ODE.sturmForm zero_lt_one μ w₀ z := by
      rw [ODE.sturmForm_def]; dsimp only [repPairing]; ring
    rw [hlim_eq] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [sturmForm_add_smul_eq, ODE.sturmForm_def]
    dsimp only [repPairing]
  have h2 : Tendsto (fun n ↦ ODE.sturmForm zero_lt_one (μ + δ n • ν) (u n) z) atTop
      (𝓝 (ODE.mdeEigenvalue zero_lt_one μ m *
        ⟪TauCeti.W1p0.valueL w₀, TauCeti.W1p0.valueL z⟫_ℝ)) := by
    let hval_clm : H10 →L[ℝ] ℝ :=
      (innerSL ℝ (TauCeti.W1p0.valueL z)).comp TauCeti.W1p0.valueL
    have hinner_z : Tendsto (fun n ↦ ⟪TauCeti.W1p0.valueL (u n), TauCeti.W1p0.valueL z⟫_ℝ)
        atTop (𝓝 ⟪TauCeti.W1p0.valueL w₀, TauCeti.W1p0.valueL z⟫_ℝ) := by
      have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₀_weak) hval_clm
      have heval (x : H10) : hval_clm x = ⟪TauCeti.W1p0.valueL x, TauCeti.W1p0.valueL z⟫_ℝ := by
        simp only [hval_clm, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact real_inner_comm _ _
      simpa only [heval] using h0
    exact (hlam.mul hinner_z).congr fun n ↦ (hu_eq n z).symm
  exact tendsto_nhds_unique h1 h2

private lemma exists_subseq_tendsto_repPairing_of_eigenpair
    (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1)) (m : ℕ)
    {u_m : H10} (hu_norm : ‖TauCeti.W1p0.valueL u_m‖ = 1)
    (hu_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one μ u_m v =
        ODE.mdeEigenvalue zero_lt_one μ m *
          ⟪TauCeti.W1p0.valueL u_m, TauCeti.W1p0.valueL v⟫_ℝ)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {v : ℕ → H10} (hv_norm : ∀ n, ‖TauCeti.W1p0.valueL (v n)‖ = 1)
    (hv_eq : ∀ n (w : H10),
      ODE.sturmForm zero_lt_one (μ + ε n • ν) (v n) w =
        ODE.mdeEigenvalue zero_lt_one (μ + ε n • ν) m *
          ⟪TauCeti.W1p0.valueL (v n), TauCeti.W1p0.valueL w⟫_ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ repPairing ν (v (φ n)) (v (φ n))) atTop (𝓝 (repPairing ν u_m u_m)) := by
  have hμ_weak : Tendsto (fun n ↦ ODE.toWeakDualIcc (μ + ε n • ν)) atTop
      (𝓝 (ODE.toWeakDualIcc μ)) := by
    have h1 : Tendsto (fun n ↦ ODE.toWeakDualIcc μ + ε n • ODE.toWeakDualIcc ν) atTop
        (𝓝 (ODE.toWeakDualIcc μ + (0 : ℝ) • ODE.toWeakDualIcc ν)) :=
      tendsto_const_nhds.add (hε.smul tendsto_const_nhds)
    simpa [ODE.toWeakDualIcc_add, ODE.toWeakDualIcc_smul] using h1
  have hlam_tendsto : Tendsto (fun n ↦ ODE.mdeEigenvalue zero_lt_one (μ + ε n • ν) m) atTop
      (𝓝 (ODE.mdeEigenvalue zero_lt_one μ m)) := by
    simpa only [ODE.mdeEigenvalue_def] using
      ODE.tendsto_courantFischer_sturmForm_of_tendsto_weakDualIcc zero_lt_one hμ_weak m
  obtain ⟨M_meas, hM_meas⟩ := ODE.norm_le_of_tendsto_weakDualIcc hμ_weak
  let M₀ : ℝ := max M_meas 0
  obtain ⟨Λ_max, hΛ_max⟩ :=
    isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hlam_tendsto)
  let C_coerc : ℝ := (M₀ + 1) * M₀ / 2 + 1
  let R : ℝ := Real.sqrt (2 * (Λ_max + C_coerc) + 1)
  have hv_bdd : ∀ n, ‖v n‖ ≤ R := by
    intro n
    have hcoerc : (‖μ + ε n • ν‖ + 1) * ‖μ + ε n • ν‖ / 2 + 1 ≤ C_coerc := by
      have hn : ‖μ + ε n • ν‖ ≤ M₀ := (hM_meas n).trans (le_max_left _ _)
      dsimp [C_coerc]; gcongr
    have h1 := ODE.sturmFormL_add_smul_coercive_bound zero_lt_one (μ + ε n • ν) hcoerc (v n)
    simp only [add_apply, smul_apply, smul_eq_mul, ODE.sturmFormL_apply, ODE.l2FormL_apply] at h1
    rw [hv_eq n (v n), real_inner_self_eq_norm_sq, hv_norm n, one_pow, mul_one] at h1
    have hlam_le : ODE.mdeEigenvalue zero_lt_one (μ + ε n • ν) m ≤ Λ_max := by
      have hb := hΛ_max _ (mem_range_self n)
      rw [Real.norm_eq_abs] at hb
      exact (le_abs_self _).trans hb
    have hsq : ‖v n‖ ^ 2 ≤ R ^ 2 := by
      have hpos : 0 ≤ 2 * (Λ_max + C_coerc) + 1 := by linarith [sq_nonneg ‖v n‖]
      rw [Real.sq_sqrt hpos]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  have hrange_bdd : Bornology.IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨n, rfl⟩; exact hv_bdd n⟩
  have hp2_lt : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨w₀, φ₁, hφ₁, hw₀_weak⟩ :=
    TauCeti.W1p0.exists_subseq_tendsto_toWeakSpace hp2_lt hp2_top hrange_bdd
  obtain ⟨g₀, φ₂, hφ₂, hg₀_unif⟩ :=
    ODE.exists_tendsto_h10RepL_of_bounded zero_lt_one (u := v ∘ φ₁) (R := R) fun n ↦ hv_bdd _
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  let w₀' : H10 := w₀
  have hw₀_weak' : Tendsto (fun n ↦ toWeakSpace ℝ H10 (v (φ n))) atTop
      (𝓝 (toWeakSpace ℝ H10 w₀')) := hw₀_weak.comp hφ₂.tendsto_atTop
  have hg₀_eq : g₀ = ODE.h10RepL zero_lt_one w₀' := by
    ext x
    let ev : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
      { toFun := fun f ↦ f x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_eval_const x }
    have h1 : Tendsto (fun n ↦ ev (ODE.h10RepL zero_lt_one (v (φ n)))) atTop (𝓝 (ev g₀)) :=
      (ev.continuous.tendsto g₀).comp hg₀_unif
    have h2 : Tendsto (fun n ↦ (ev.comp (ODE.h10RepL zero_lt_one)) (v (φ n))) atTop
        (𝓝 ((ev.comp (ODE.h10RepL zero_lt_one)) w₀')) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₀_weak')
        (ev.comp (ODE.h10RepL zero_lt_one))
    exact tendsto_nhds_unique h1 h2
  have hg₀_unif' : Tendsto (fun n ↦ ODE.h10RepL zero_lt_one (v (φ n))) atTop
      (𝓝 (ODE.h10RepL zero_lt_one w₀')) := by
    simpa only [hg₀_eq, Function.comp_apply, φ] using hg₀_unif
  obtain ⟨hw₀_norm, hw₀_eq⟩ := eigenpair_of_tendsto_weakSpace_and_h10RepL μ ν m
    (hε.comp hφ.tendsto_atTop) (fun n ↦ hv_norm (φ n)) (fun n z ↦ hv_eq (φ n) z)
    (hlam_tendsto.comp hφ.tendsto_atTop) hw₀_weak' hg₀_unif'
  have hu_ne : u_m ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hu_norm; norm_num at hu_norm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (ODE.mde_eigenspace_le_span zero_lt_one μ
      (ODE.mdeEigenvalue zero_lt_one μ m) hu_ne hu_eq hw₀_eq)
  have hc_sq : c ^ 2 = 1 := by
    have h1 := hw₀_norm
    rw [← hc, map_smul, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at h1
    rw [← sq_abs, h1, one_pow]
  have hrep_sq : (ODE.h10RepL zero_lt_one w₀') ^ 2 = (ODE.h10RepL zero_lt_one u_m) ^ 2 := by
    ext x
    simp only [ContinuousMap.pow_apply, ← hc, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    linear_combination (ODE.h10RepL zero_lt_one u_m x) ^ 2 * hc_sq
  refine ⟨φ, hφ, ?_⟩
  simp_rw [repPairing_self_eq_sq]
  have hsq_tendsto : Tendsto (fun n ↦ (ODE.h10RepL zero_lt_one (v (φ n))) ^ 2) atTop
      (𝓝 ((ODE.h10RepL zero_lt_one u_m) ^ 2)) := by
    rw [← hrep_sq]; exact hg₀_unif'.pow 2
  exact ODE.tendsto_mdeIntegral_of_tendsto_weakDualIcc zero_lt_one tendsto_const_nhds hsq_tendsto

/-- Directional derivative of the first Dirichlet MDE eigenvalue `λ₁(μ + ε ν)` (`0`-indexed
`m = 0`) at `ε = 0` (`arXiv:2603.06019`, Section 2.2). -/
theorem hasDerivAt_mdeEigenvalue_zero
    (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1))
    {u₀ : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1)
    (hu₀_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      ODE.sturmForm zero_lt_one μ u₀ v =
        ODE.mdeEigenvalue zero_lt_one μ 0 *
          ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ODE.mdeEigenvalue zero_lt_one (μ + ε • ν) 0)
      (-ODE.mdeIntegral ν
        (fun t ↦ (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
        (Icc (0 : ℝ) 1)) 0 := by
  rw [← repPairing_self_eq_sq, hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_of_subseq_tendsto fun ε hε_tendsto ↦ ?_
  have hε_ne : ∀ᶠ n in atTop, ε n ≠ 0 := (tendsto_nhdsWithin_iff.mp hε_tendsto).2
  have hε_nhds : Tendsto ε atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hε_tendsto).1
  let v : ℕ → H10 := fun n ↦
    (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose 0
  have hv_norm : ∀ n, ‖TauCeti.W1p0.valueL (v n)‖ = 1 := fun n ↦ by
    have hs := (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec
    rw [hs.1 0]; exact (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose.orthonormal.1 0
  have hv_eq : ∀ n (w : H10),
      ODE.sturmForm zero_lt_one (μ + ε n • ν) (v n) w =
        ODE.mdeEigenvalue zero_lt_one (μ + ε n • ν) 0 *
          ⟪TauCeti.W1p0.valueL (v n), TauCeti.W1p0.valueL w⟫_ℝ := fun n w ↦
    (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec.2.1 0 w
  obtain ⟨φ, hφ, hrep_tendsto⟩ :=
    exists_subseq_tendsto_repPairing_of_eigenpair μ ν 0 hu₀_norm hu₀_eq hε_nhds hv_norm hv_eq
  refine ⟨φ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp hrep_tendsto)
  filter_upwards [hε_ne.filter_mono hφ.tendsto_atTop] with n hn
  have hn' : ε (φ n) ≠ 0 := hn
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs]
  have hub : ODE.mdeEigenvalue zero_lt_one (μ + ε (φ n) • ν) 0 -
      ODE.mdeEigenvalue zero_lt_one μ 0 ≤ -ε (φ n) * repPairing ν u₀ u₀ := by
    linarith [mdeEigenvalue_zero_add_smul_le μ ν hu₀_norm hu₀_eq (ε (φ n))]
  have hlb : -ε (φ n) * repPairing ν (v (φ n)) (v (φ n)) ≤
      ODE.mdeEigenvalue zero_lt_one (μ + ε (φ n) • ν) 0 -
        ODE.mdeEigenvalue zero_lt_one μ 0 := by
    have h0 := ODE.mdeEigenvalue_zero_le_sturmForm zero_lt_one μ (hv_norm (φ n))
    have hst := sturmForm_add_smul_eq μ ν (ε (φ n)) (v (φ n)) (v (φ n))
    rw [hv_eq (φ n) (v (φ n)), real_inner_self_eq_norm_sq, hv_norm (φ n), one_pow, mul_one] at hst
    linarith
  let Q : ℝ := (ε (φ n))⁻¹ * (ODE.mdeEigenvalue zero_lt_one (μ + ε (φ n) • ν) 0 -
    ODE.mdeEigenvalue zero_lt_one μ 0)
  change |Q - -repPairing ν u₀ u₀| ≤ |repPairing ν (v (φ n)) (v (φ n)) - repPairing ν u₀ u₀|
  have habs_rp := abs_le.mp (le_rfl : |repPairing ν (v (φ n)) (v (φ n)) - repPairing ν u₀ u₀| ≤ _)
  rcases lt_or_gt_of_ne hn' with hneg | hpos
  · have hdiv1 : -repPairing ν u₀ u₀ ≤ Q := by
      have hmul := mul_le_mul_of_nonpos_left hub (inv_nonpos.mpr hneg.le)
      have hcancel : (ε (φ n))⁻¹ * (-ε (φ n) * repPairing ν u₀ u₀) = -repPairing ν u₀ u₀ := by
        field_simp [hn']
      dsimp [Q]; linarith
    have hdiv2 : Q ≤ -repPairing ν (v (φ n)) (v (φ n)) := by
      have hmul := mul_le_mul_of_nonpos_left hlb (inv_nonpos.mpr hneg.le)
      have hcancel : (ε (φ n))⁻¹ * (-ε (φ n) * repPairing ν (v (φ n)) (v (φ n))) =
          -repPairing ν (v (φ n)) (v (φ n)) := by field_simp [hn']
      dsimp [Q]; linarith
    generalize Q = q at hdiv1 hdiv2 ⊢
    rw [abs_le]; constructor <;> linarith [habs_rp.1, habs_rp.2]
  · have hdiv1 : -repPairing ν (v (φ n)) (v (φ n)) ≤ Q := by
      have hmul := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hpos.le)
      have hcancel : (ε (φ n))⁻¹ * (-ε (φ n) * repPairing ν (v (φ n)) (v (φ n))) =
          -repPairing ν (v (φ n)) (v (φ n)) := by field_simp [hn']
      dsimp [Q]; linarith
    have hdiv2 : Q ≤ -repPairing ν u₀ u₀ := by
      have hmul := mul_le_mul_of_nonneg_left hub (inv_nonneg.mpr hpos.le)
      have hcancel : (ε (φ n))⁻¹ * (-ε (φ n) * repPairing ν u₀ u₀) = -repPairing ν u₀ u₀ := by
        field_simp [hn']
      dsimp [Q]; linarith
    generalize Q = q at hdiv1 hdiv2 ⊢
    rw [abs_le]; constructor <;> linarith [habs_rp.1, habs_rp.2]

/-- Directional derivative of the second Dirichlet MDE eigenvalue `λ₂(μ + ε ν)` (`0`-indexed
`m = 1`) at `ε = 0` (`arXiv:2603.06019`, Section 2.2). -/
theorem hasDerivAt_mdeEigenvalue_one
    (μ ν : RadonSignedMeasure (Icc (0 : ℝ) 1))
    {u₁ : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (hu₁_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      ODE.sturmForm zero_lt_one μ u₁ v =
        ODE.mdeEigenvalue zero_lt_one μ 1 *
          ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ODE.mdeEigenvalue zero_lt_one (μ + ε • ν) 1)
      (-ODE.mdeIntegral ν
        (fun t ↦ (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
        (Icc (0 : ℝ) 1)) 0 := by
  obtain ⟨δ, C, hδ_pos, hC_nn, hub_quad⟩ :=
    exists_mdeEigenvalue_one_add_smul_le μ ν hu₁_norm hu₁_eq
  obtain ⟨basis₀, eigvec₀, hval₀, heig₀, _, _⟩ := ODE.exists_mdeEigenbasis zero_lt_one μ
  let u₀ : H10 := eigvec₀ 0
  have hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1 := by rw [hval₀ 0]; exact basis₀.orthonormal.1 0
  rw [← repPairing_self_eq_sq, hasDerivAt_iff_tendsto_slope_zero]
  refine tendsto_of_subseq_tendsto fun ε hε_tendsto ↦ ?_
  have hε_ne : ∀ᶠ n in atTop, ε n ≠ 0 := (tendsto_nhdsWithin_iff.mp hε_tendsto).2
  have hε_nhds : Tendsto ε atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hε_tendsto).1
  let v₀ : ℕ → H10 := fun n ↦
    (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose 0
  let v₁ : ℕ → H10 := fun n ↦
    (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose 1
  have hv₀_norm : ∀ n, ‖TauCeti.W1p0.valueL (v₀ n)‖ = 1 := fun n ↦ by
    have hs := (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec
    rw [hs.1 0]; exact (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose.orthonormal.1 0
  have hv₁_norm : ∀ n, ‖TauCeti.W1p0.valueL (v₁ n)‖ = 1 := fun n ↦ by
    have hs := (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec
    rw [hs.1 1]; exact (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose.orthonormal.1 1
  have hv_orth : ∀ n, ⟪TauCeti.W1p0.valueL (v₀ n), TauCeti.W1p0.valueL (v₁ n)⟫_ℝ = 0 := fun n ↦ by
    have hs := (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec
    rw [hs.1 0, hs.1 1]
    exact (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose.orthonormal.2 (by decide)
  have hv₀_eq : ∀ n (w : H10),
      ODE.sturmForm zero_lt_one (μ + ε n • ν) (v₀ n) w =
        ODE.mdeEigenvalue zero_lt_one (μ + ε n • ν) 0 *
          ⟪TauCeti.W1p0.valueL (v₀ n), TauCeti.W1p0.valueL w⟫_ℝ := fun n w ↦
    (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec.2.1 0 w
  have hv₁_eq : ∀ n (w : H10),
      ODE.sturmForm zero_lt_one (μ + ε n • ν) (v₁ n) w =
        ODE.mdeEigenvalue zero_lt_one (μ + ε n • ν) 1 *
          ⟪TauCeti.W1p0.valueL (v₁ n), TauCeti.W1p0.valueL w⟫_ℝ := fun n w ↦
    (ODE.exists_mdeEigenbasis zero_lt_one (μ + ε n • ν)).choose_spec.choose_spec.2.1 1 w
  obtain ⟨φ₁, hφ₁, hrep₀_tendsto⟩ :=
    exists_subseq_tendsto_repPairing_of_eigenpair μ ν 0 hu₀_norm (heig₀ 0) hε_nhds hv₀_norm hv₀_eq
  obtain ⟨φ₂, hφ₂, hrep₁_tendsto⟩ :=
    exists_subseq_tendsto_repPairing_of_eigenpair μ ν 1 hu₁_norm hu₁_eq
      (hε_nhds.comp hφ₁.tendsto_atTop) (fun n ↦ hv₁_norm (φ₁ n)) (fun n w ↦ hv₁_eq (φ₁ n) w)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hrep₀' : Tendsto (fun n ↦ repPairing ν (v₀ (φ n)) (v₀ (φ n))) atTop
      (𝓝 (repPairing ν u₀ u₀)) := hrep₀_tendsto.comp hφ₂.tendsto_atTop
  have habs_tendsto : Tendsto (fun n ↦ |ε (φ n)|) atTop (𝓝 0) := by
    have h1 := (hε_nhds.comp hφ.tendsto_atTop).norm
    rw [norm_zero] at h1
    simpa only [Function.comp_apply, Real.norm_eq_abs] using h1
  have hε_small : ∀ᶠ n in atTop, |ε (φ n)| ≤ δ := habs_tendsto.eventually (Iic_mem_nhds hδ_pos)
  refine ⟨φ, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj : Tendsto (fun n ↦ |repPairing ν (v₀ (φ n)) (v₀ (φ n)) - repPairing ν u₀ u₀| +
      |repPairing ν (v₁ (φ n)) (v₁ (φ n)) - repPairing ν u₁ u₁| + C * |ε (φ n)|) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hrep₀'
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hrep₁_tendsto
    have h3 := (tendsto_const_nhds (x := C)).mul habs_tendsto
    simpa [Real.norm_eq_abs] using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [hε_ne.filter_mono hφ.tendsto_atTop, hε_small] with n hn hsmall
  have hn' : ε (φ n) ≠ 0 := hn
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, sub_neg_eq_add, Real.norm_eq_abs]
  have hub1 : ODE.mdeEigenvalue zero_lt_one (μ + ε (φ n) • ν) 1 -
      ODE.mdeEigenvalue zero_lt_one μ 1 ≤
      -ε (φ n) * repPairing ν u₁ u₁ + C * (ε (φ n)) ^ 2 := by
    linarith [hub_quad (ε (φ n)) hsmall]
  have hlb1 : -ε (φ n) * (repPairing ν (v₀ (φ n)) (v₀ (φ n)) - repPairing ν u₀ u₀ +
      repPairing ν (v₁ (φ n)) (v₁ (φ n))) ≤
      ODE.mdeEigenvalue zero_lt_one (μ + ε (φ n) • ν) 1 -
        ODE.mdeEigenvalue zero_lt_one μ 1 := by
    have hky := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one μ
      (hv₀_norm (φ n)) (hv₁_norm (φ n)) (hv_orth (φ n))
    have hst0 := sturmForm_add_smul_eq μ ν (ε (φ n)) (v₀ (φ n)) (v₀ (φ n))
    have hst1 := sturmForm_add_smul_eq μ ν (ε (φ n)) (v₁ (φ n)) (v₁ (φ n))
    rw [hv₀_eq (φ n) (v₀ (φ n)), real_inner_self_eq_norm_sq, hv₀_norm (φ n), one_pow,
      mul_one] at hst0
    rw [hv₁_eq (φ n) (v₁ (φ n)), real_inner_self_eq_norm_sq, hv₁_norm (φ n), one_pow,
      mul_one] at hst1
    have h0 := mdeEigenvalue_zero_add_smul_le μ ν hu₀_norm (heig₀ 0) (ε (φ n))
    linarith
  let d₀ : ℝ := repPairing ν (v₀ (φ n)) (v₀ (φ n)) - repPairing ν u₀ u₀
  let d₁ : ℝ := repPairing ν (v₁ (φ n)) (v₁ (φ n)) - repPairing ν u₁ u₁
  let Q : ℝ := (ε (φ n))⁻¹ * (ODE.mdeEigenvalue zero_lt_one (μ + ε (φ n) • ν) 1 -
    ODE.mdeEigenvalue zero_lt_one μ 1) + repPairing ν u₁ u₁
  change |Q| ≤ |d₀| + |d₁| + C * |ε (φ n)|
  have hd₀_abs := abs_le.mp (le_rfl : |d₀| ≤ |d₀|)
  have hd₁_abs := abs_le.mp (le_rfl : |d₁| ≤ |d₁|)
  have hCε_nn : 0 ≤ C * |ε (φ n)| := mul_nonneg hC_nn (abs_nonneg _)
  rcases lt_or_gt_of_ne hn' with hneg | hpos
  · have hmul_ub := mul_le_mul_of_nonpos_left hub1 (inv_nonpos.mpr hneg.le)
    have hmul_lb := mul_le_mul_of_nonpos_left hlb1 (inv_nonpos.mpr hneg.le)
    have hc1 : (ε (φ n))⁻¹ * (-ε (φ n) * repPairing ν u₁ u₁ + C * (ε (φ n)) ^ 2) =
        -repPairing ν u₁ u₁ + C * ε (φ n) := by field_simp [hn']
    have hc2 : (ε (φ n))⁻¹ * (-ε (φ n) * (repPairing ν (v₀ (φ n)) (v₀ (φ n)) -
        repPairing ν u₀ u₀ + repPairing ν (v₁ (φ n)) (v₁ (φ n)))) =
        -d₀ - d₁ - repPairing ν u₁ u₁ := by dsimp [d₀, d₁]; field_simp [hn']; ring
    have hQ1 : C * ε (φ n) ≤ Q := by dsimp [Q]; linarith
    have hQ2 : Q ≤ -d₀ - d₁ := by dsimp [Q]; linarith
    have habs_neg : |ε (φ n)| = -ε (φ n) := abs_of_neg hneg
    generalize Q = q at hQ1 hQ2 ⊢
    rw [habs_neg] at hCε_nn ⊢
    rw [abs_le]; constructor <;> linarith [hCε_nn, hd₀_abs.1, hd₀_abs.2, hd₁_abs.1, hd₁_abs.2]
  · have hmul_ub := mul_le_mul_of_nonneg_left hub1 (inv_nonneg.mpr hpos.le)
    have hmul_lb := mul_le_mul_of_nonneg_left hlb1 (inv_nonneg.mpr hpos.le)
    have hc1 : (ε (φ n))⁻¹ * (-ε (φ n) * repPairing ν u₁ u₁ + C * (ε (φ n)) ^ 2) =
        -repPairing ν u₁ u₁ + C * ε (φ n) := by field_simp [hn']
    have hc2 : (ε (φ n))⁻¹ * (-ε (φ n) * (repPairing ν (v₀ (φ n)) (v₀ (φ n)) -
        repPairing ν u₀ u₀ + repPairing ν (v₁ (φ n)) (v₁ (φ n)))) =
        -d₀ - d₁ - repPairing ν u₁ u₁ := by dsimp [d₀, d₁]; field_simp [hn']; ring
    have hQ1 : -d₀ - d₁ ≤ Q := by dsimp [Q]; linarith
    have hQ2 : Q ≤ C * ε (φ n) := by dsimp [Q]; linarith
    have habs_pos : |ε (φ n)| = ε (φ n) := abs_of_pos hpos
    generalize Q = q at hQ1 hQ2 ⊢
    rw [habs_pos] at hCε_nn ⊢
    rw [abs_le]; constructor <;> linarith [hCε_nn, hd₀_abs.1, hd₀_abs.2, hd₁_abs.1, hd₁_abs.2]

/-! ### Directional Derivative of `∫_0^1 |q + ε h|^p dt` (`1 < p < ∞`) -/

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 2) * x) x := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : ∀ᶠ y in 𝓝 x, |y| ^ p = (-y) ^ p :=
      (eventually_lt_nhds hx).mono fun y hy ↦ by rw [abs_of_neg hy]
    have hx_neg : 0 < -x := neg_pos.mpr hx
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl hx_neg.ne')).scomp x
      (hasDerivAt_neg x)).congr_of_eventuallyEq hneg
    refine hd.congr_deriv ?_
    rw [abs_of_neg hx, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hx_neg.ne']
    ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hp1.le).tendsto (0 : ℝ)
      rw [Real.zero_rpow hp1.ne'] at hc
      have habs0 : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact hc.comp habs0
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rw [Real.rpow_sub_one (abs_ne_zero.mpr ht), abs_zero, Real.zero_rpow hp_pos.ne', sub_zero,
      Real.abs_rpow_of_nonneg (abs_nonneg t), abs_abs, div_eq_inv_mul]
  · have hpos : ∀ᶠ y in 𝓝 x, |y| ^ p = y ^ p :=
      (eventually_gt_nhds hx).mono fun y hy ↦ by rw [abs_of_pos hy]
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hpos
    refine hd.congr_deriv ?_
    rw [abs_of_pos hx, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hx.ne']
    ring

private lemma abs_deriv_abs_rpow_le {p : ℝ} (hp : 1 < p) {a b ε : ℝ} (hε : |ε| ≤ 1) :
    ‖p * |a + ε * b| ^ (p - 2) * (a + ε * b) * b‖ ≤ p * (|a| + |b|) ^ (p - 1) * |b| := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_nn : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hp_pos,
    Real.abs_rpow_of_nonneg (abs_nonneg _), abs_abs]
  by_cases h0 : a + ε * b = 0
  · rw [h0, abs_zero, mul_zero, zero_mul]; positivity
  · have habs_pos : 0 < |a + ε * b| := abs_pos.mpr h0
    have hpow : |a + ε * b| ^ (p - 2) * |a + ε * b| = |a + ε * b| ^ (p - 1) := by
      rw [← Real.rpow_add_one habs_pos.ne', show p - 2 + 1 = p - 1 by ring]
    have htri : |a + ε * b| ≤ |a| + |b| := by
      calc |a + ε * b| ≤ |a| + |ε * b| := abs_add_le _ _
        _ = |a| + |ε| * |b| := by rw [abs_mul]
        _ ≤ |a| + 1 * |b| := by gcongr
        _ = |a| + |b| := by ring
    calc p * |a + ε * b| ^ (p - 2) * |a + ε * b| * |b|
        = p * (|a + ε * b| ^ (p - 2) * |a + ε * b|) * |b| := by ring
      _ = p * |a + ε * b| ^ (p - 1) * |b| := by rw [hpow]
      _ ≤ p * (|a| + |b|) ^ (p - 1) * |b| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) htri hp1_nn) hp_pos.le)
            (abs_nonneg _)

private lemma young_rpow_sum_bound {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖p * (a + b) ^ (p - 1) * b‖ ≤
      (p * 2 ^ p / (p / (p - 1))) * a ^ p +
        (p * (2 ^ p / (p / (p - 1)) + 1 / p)) * b ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let q_exp : ℝ := p / (p - 1)
  have hconj : q_exp.HolderConjugate p :=
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm
  have hq_exp_pos : 0 < q_exp := div_pos hp_pos (sub_pos.mpr hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hyoung : (a + b) ^ (p - 1) * b ≤
      ((a + b) ^ (p - 1)) ^ q_exp / q_exp + b ^ p / p :=
    Real.young_inequality_of_nonneg (by positivity) hb hconj
  have hpow_cancel : ((a + b) ^ (p - 1)) ^ q_exp = (a + b) ^ p := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1; dsimp [q_exp]; field_simp [sub_ne_zero.mpr hp.ne']
  have hsum_rpow : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
    have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
      _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total a b with hab | hba
          · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
          · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
  rw [hpow_cancel] at hyoung
  have hmul_p := mul_le_mul_of_nonneg_left hyoung hp_pos.le
  have hdiv_le : (a + b) ^ p / q_exp ≤ 2 ^ p * (a ^ p + b ^ p) / q_exp :=
    div_le_div_of_nonneg_right hsum_rpow hq_exp_pos.le
  calc p * (a + b) ^ (p - 1) * b
      = p * ((a + b) ^ (p - 1) * b) := by ring
    _ ≤ p * ((a + b) ^ p / q_exp + b ^ p / p) := hmul_p
    _ ≤ p * (2 ^ p * (a ^ p + b ^ p) / q_exp + b ^ p / p) := by gcongr
    _ = (p * 2 ^ p / q_exp) * a ^ p + (p * (2 ^ p / q_exp + 1 / p)) * b ^ p := by
        field_simp [hq_exp_pos.ne', hp_pos.ne']; ring

private lemma integrable_lp_deriv_bound {p : ℝ} (hp : 1 < p)
    (q h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
    Integrable (fun t : ℝ ↦ p * (|(q : ℝ → ℝ) t| + |(h : ℝ → ℝ) t|) ^ (p - 1) * |(h : ℝ → ℝ) t|)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_int : Integrable (fun t : ℝ ↦ |(q : ℝ → ℝ) t| ^ p) (volume.restrict (Icc (0 : ℝ) 1)) := by
    have h1 := (Lp.memLp q).integrable_norm_rpow hp_ne_zero hp_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using h1
  have hh_int : Integrable (fun t : ℝ ↦ |(h : ℝ → ℝ) t| ^ p) (volume.restrict (Icc (0 : ℝ) 1)) := by
    have h1 := (Lp.memLp h).integrable_norm_rpow hp_ne_zero hp_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using h1
  let C₁ : ℝ := p * 2 ^ p / (p / (p - 1))
  let C₂ : ℝ := p * (2 ^ p / (p / (p - 1)) + 1 / p)
  have hdom_int : Integrable (fun t : ℝ ↦ C₁ * |(q : ℝ → ℝ) t| ^ p + C₂ * |(h : ℝ → ℝ) t| ^ p)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hq_int.const_mul C₁).add (hh_int.const_mul C₂)
  have hq_m : Measurable (fun t : ℝ ↦ |(q : ℝ → ℝ) t|) :=
    continuous_abs.measurable.comp (Lp.stronglyMeasurable q).measurable
  have hh_m : Measurable (fun t : ℝ ↦ |(h : ℝ → ℝ) t|) :=
    continuous_abs.measurable.comp (Lp.stronglyMeasurable h).measurable
  have hm_bd : Measurable
      (fun t : ℝ ↦ p * (|(q : ℝ → ℝ) t| + |(h : ℝ → ℝ) t|) ^ (p - 1) * |(h : ℝ → ℝ) t|) :=
    (((hq_m.add hh_m).pow_const (p - 1)).const_mul p).mul hh_m
  exact hdom_int.mono' hm_bd.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ young_rpow_sum_bound hp (abs_nonneg _) (abs_nonneg _))

private theorem hasDerivAt_integral_rpow_lp_aux {p : ℝ} (hp : 1 < p)
    (q h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
    Integrable
      (fun t : ℝ ↦ p * |(q : ℝ → ℝ) t| ^ (p - 2) * (q : ℝ → ℝ) t * (h : ℝ → ℝ) t)
      (volume.restrict (Icc (0 : ℝ) 1)) ∧
    HasDerivAt
      (fun ε : ℝ ↦
        ∫ t in Icc (0 : ℝ) 1,
          |((q + ε • h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
            ℝ → ℝ) t| ^ p)
      (p * ∫ t in Icc (0 : ℝ) 1,
        |(q : ℝ → ℝ) t| ^ (p - 2) * (q : ℝ → ℝ) t * (h : ℝ → ℝ) t) 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let μIcc := volume.restrict (Icc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun ε t ↦ |(q : ℝ → ℝ) t + ε * (h : ℝ → ℝ) t| ^ p
  let F' : ℝ → ℝ → ℝ := fun ε t ↦
    p * |(q : ℝ → ℝ) t + ε * (h : ℝ → ℝ) t| ^ (p - 2) *
      ((q : ℝ → ℝ) t + ε * (h : ℝ → ℝ) t) * (h : ℝ → ℝ) t
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) μIcc := fun ε ↦ by
    have hm : Measurable (F ε) :=
      (continuous_abs.measurable.comp ((Lp.stronglyMeasurable q).measurable.add
        ((Lp.stronglyMeasurable h).measurable.const_mul ε))).pow_const p
    exact hm.aestronglyMeasurable
  have hF_int0 : Integrable (F 0) μIcc := by
    have hq_int : Integrable (fun t : ℝ ↦ |(q : ℝ → ℝ) t| ^ p) μIcc := by
      have h1 := (Lp.memLp q).integrable_norm_rpow hp_ne_zero hp_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using h1
    simpa only [F, zero_mul, add_zero] using hq_int
  have h_diff : ∀ᵐ t ∂μIcc, ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · t) (F' ε t) ε := by
    refine Eventually.of_forall fun t ε _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ (q : ℝ → ℝ) t + s * (h : ℝ → ℝ) t)
        ((h : ℝ → ℝ) t) ε := by
      simpa using ((hasDerivAt_id ε).mul_const ((h : ℝ → ℝ) t)).const_add ((q : ℝ → ℝ) t)
    refine ((hasDerivAt_abs_rpow hp
      ((q : ℝ → ℝ) t + ε * (h : ℝ → ℝ) t)).scomp ε hlin).congr_deriv ?_
    dsimp [F']; ring
  have hF'_meas0 : AEStronglyMeasurable (F' 0) μIcc := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ ((hF_meas ((n : ℝ) + 1)⁻¹).sub (hF_meas 0)).const_mul ((n : ℝ) + 1)) ?_
    refine Eventually.of_forall fun t ↦ ?_
    have hd0 : HasDerivAt (F · t) (F' 0 t) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (q : ℝ → ℝ) t + s * (h : ℝ → ℝ) t)
          ((h : ℝ → ℝ) t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          ((h : ℝ → ℝ) t)).const_add ((q : ℝ → ℝ) t)
      refine ((hasDerivAt_abs_rpow hp
        ((q : ℝ → ℝ) t + 0 * (h : ℝ → ℝ) t)).scomp 0 hlin).congr_deriv ?_
      dsimp [F']; ring
    have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).comp ht_inv
    refine hlim.congr fun n ↦ ?_
    simp [inv_inv, smul_eq_mul]
  have h_bound : ∀ᵐ t ∂μIcc, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖F' ε t‖ ≤ p * (|(q : ℝ → ℝ) t| + |(h : ℝ → ℝ) t|) ^ (p - 1) * |(h : ℝ → ℝ) t| := by
    refine Eventually.of_forall fun t ε hε ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact abs_deriv_abs_rpow_le hp hε.le
  obtain ⟨hint0, hderiv0⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall hF_meas) hF_int0 hF'_meas0 h_bound
    (integrable_lp_deriv_bound hp q h) h_diff
  have hint0' : Integrable
      (fun t : ℝ ↦ p * |(q : ℝ → ℝ) t| ^ (p - 2) * (q : ℝ → ℝ) t * (h : ℝ → ℝ) t) μIcc := by
    simpa [F'] using hint0
  refine ⟨hint0', ?_⟩
  have hcongr_fn : (fun ε : ℝ ↦ ∫ t in Icc (0 : ℝ) 1,
      |((q + ε • h : Lp ℝ (ENNReal.ofReal p) μIcc) : ℝ → ℝ) t| ^ p) =
      (fun ε : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, F ε t) := by
    ext ε
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add q (ε • h), Lp.coeFn_smul ε h] with t ht1 ht2
    dsimp only [F]
    rw [ht1, Pi.add_apply, ht2, Pi.smul_apply, smul_eq_mul]
  rw [hcongr_fn]
  have hrhs : (∫ t in Icc (0 : ℝ) 1, F' 0 t) =
      p * ∫ t in Icc (0 : ℝ) 1, |(q : ℝ → ℝ) t| ^ (p - 2) * (q : ℝ → ℝ) t * (h : ℝ → ℝ) t := by
    have hF'0 : (fun t : ℝ ↦ F' 0 t) =
        fun t : ℝ ↦ p * (|(q : ℝ → ℝ) t| ^ (p - 2) * (q : ℝ → ℝ) t * (h : ℝ → ℝ) t) := by
      ext t; simp only [F', zero_mul, add_zero]; ring
    rw [hF'0, integral_const_mul]
  rwa [← hrhs]

/-- Gateaux directional derivative of `ε ↦ ∫_0^1 |(q + ε h)(t)|^p dt` at `ε = 0` for
`1 < p < ∞` (`arXiv:2603.06019`, Section 2.2). -/
theorem hasDerivAt_integral_rpow_lp {p : ℝ} (hp : 1 < p)
    (q h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
    HasDerivAt
      (fun ε : ℝ ↦
        ∫ t in Icc (0 : ℝ) 1,
          |((q + ε • h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
            ℝ → ℝ) t| ^ p)
      (p * ∫ t in Icc (0 : ℝ) 1,
        |(q : ℝ → ℝ) t| ^ (p - 2) * (q : ℝ → ℝ) t * (h : ℝ → ℝ) t) 0 :=
  (hasDerivAt_integral_rpow_lp_aux hp q h).2

/-! ### Euler–Lagrange Stationarity on `S_p[r]` (`1 < p < ∞`, `r > 0`) -/

private lemma norm_rpow_eq_integral_rpow {p : ℝ} (hp : 1 < p)
    (q : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
    ‖q‖ ^ p = ∫ t in Icc (0 : ℝ) 1, |(q : ℝ → ℝ) t| ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let μIcc := volume.restrict (Icc (0 : ℝ) 1)
  have hint : Integrable (fun t : ℝ ↦ |(q : ℝ → ℝ) t| ^ p) μIcc := by
    have h1 := (Lp.memLp q).integrable_norm_rpow hp_ne_zero hp_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using h1
  have hnn : 0 ≤ᵐ[μIcc] fun t : ℝ ↦ |(q : ℝ → ℝ) t| ^ p :=
    Eventually.of_forall fun t ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hint_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1, |(q : ℝ → ℝ) t| ^ p :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
    (Lp.aestronglyMeasurable q), ENNReal.toReal_ofReal hp_pos.le]
  have hlint : (∫⁻ t in Icc (0 : ℝ) 1, ‖(q : ℝ → ℝ) t‖ₑ ^ p) =
      ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, |(q : ℝ → ℝ) t| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [hlint, ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.toReal_ofReal hint_nn]

private lemma hasDerivAt_norm_add_smul {p r : ℝ} (hp : 1 < p) (hr : 0 < r)
    {q₀ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))}
    (hq₀ : ‖q₀‖ = r)
    (h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
    HasDerivAt (fun ε : ℝ ↦ ‖q₀ + ε • h‖)
      (r ^ (1 - p) * ∫ t in Icc (0 : ℝ) 1,
        |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t) 0 := by
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let N : ℝ → ℝ := fun ε ↦ ∫ t in Icc (0 : ℝ) 1, |((q₀ + ε • h : Lp ℝ (ENNReal.ofReal p)
    (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t| ^ p
  have hN0 : N 0 = r ^ p := by
    dsimp only [N]
    simp only [zero_smul, add_zero]
    rw [← norm_rpow_eq_integral_rpow hp q₀, hq₀]
  have hN_deriv : HasDerivAt N
      (p * ∫ t in Icc (0 : ℝ) 1, |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t)
      0 :=
    hasDerivAt_integral_rpow_lp hp q₀ h
  have hnorm_eq : ∀ ε : ℝ, ‖q₀ + ε • h‖ = (N ε) ^ (1 / p) := fun ε ↦ by
    dsimp only [N]
    rw [← norm_rpow_eq_integral_rpow hp (q₀ + ε • h), ← Real.rpow_mul (norm_nonneg (q₀ + ε • h)),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  simp_rw [hnorm_eq]
  have hN0_ne : N 0 ≠ 0 := by rw [hN0]; exact (Real.rpow_pos_of_pos hr p).ne'
  have houter := (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hN0_ne)).comp 0 hN_deriv
  refine houter.congr_deriv ?_
  rw [hN0, ← Real.rpow_mul hr.le]
  have hexp : (p : ℝ) * (1 / p - 1) = 1 - p := by field_simp [hp_pos.ne']
  rw [hexp]
  field_simp [hp_pos.ne']

private lemma hasDerivAt_potEigSum_add_smul {p : ℝ} (hp : 1 < p)
    (q₀ h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)))
    {u₀ u₁ : H10}
    (hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1)
    (hu₀_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one
        (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
         radonMeasureOfLp q₀) u₀ v =
        ODE.mdeEigenvalue zero_lt_one
          (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
           radonMeasureOfLp q₀) 0 *
          ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ)
    (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (hu₁_eq : ∀ v : H10,
      ODE.sturmForm zero_lt_one
        (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
         radonMeasureOfLp q₀) u₁ v =
        ODE.mdeEigenvalue zero_lt_one
          (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
           radonMeasureOfLp q₀) 1 *
          ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v⟫_ℝ) :
    HasDerivAt (fun ε : ℝ ↦ potEigSum (q₀ + ε • h))
      (-(∫ t in Icc (0 : ℝ) 1,
        ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
         (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) * (h : ℝ → ℝ) t)) 0 := by
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let μ₀ := radonMeasureOfLp q₀
  let ν := radonMeasureOfLp h
  have hmeas_lin : ∀ ε : ℝ, radonMeasureOfLp (q₀ + ε • h) = μ₀ + ε • ν := fun ε ↦ by
    ext s hs
    change (radonMeasureOfLp (q₀ + ε • h)) s = (μ₀ + ε • ν) s
    have hsub : Subtype.val '' s ⊆ Icc (0 : ℝ) 1 := Subtype.coe_image_subset _ _
    have hq_s : IntegrableOn (q₀ : ℝ → ℝ) (Subtype.val '' s) volume :=
      (integrableOn_of_lp q₀).mono_set hsub
    have hh_s : IntegrableOn (fun t : ℝ ↦ ε * (h : ℝ → ℝ) t) (Subtype.val '' s) volume :=
      ((integrableOn_of_lp h).mono_set hsub).const_mul ε
    rw [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply,
      radonMeasureOfLp_apply _ hs, radonMeasureOfLp_apply _ hs, radonMeasureOfLp_apply _ hs,
      ← integral_const_mul, ← integral_add hq_s hh_s, ← Measure.restrict_restrict_of_subset hsub]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_add q₀ (ε • h), Lp.coeFn_smul ε h] with t ht1 ht2
    rw [ht1, Pi.add_apply, ht2, Pi.smul_apply, smul_eq_mul]
  have hfn_eq : (fun ε : ℝ ↦ potEigSum (q₀ + ε • h)) =
      (fun ε : ℝ ↦ ODE.mdeEigenvalue zero_lt_one (μ₀ + ε • ν) 0 +
        ODE.mdeEigenvalue zero_lt_one (μ₀ + ε • ν) 1) := by
    ext ε; rw [potEigSum_of_one_le, mdeEigSum_def, hmeas_lin ε]
  rw [hfn_eq]
  have hd0 := hasDerivAt_mdeEigenvalue_zero μ₀ ν hu₀_norm hu₀_eq
  have hd1 := hasDerivAt_mdeEigenvalue_one μ₀ ν hu₁_norm hu₁_eq
  refine (hd0.add hd1).congr_deriv ?_
  have hg₀ : ContinuousOn
      (fun t : ℝ ↦ (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
      (Icc (0 : ℝ) 1) :=
    (((ODE.h10RepL zero_lt_one u₀).continuous.comp continuous_projIcc).pow 2).continuousOn
  have hg₁ : ContinuousOn
      (fun t : ℝ ↦ (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
      (Icc (0 : ℝ) 1) :=
    (((ODE.h10RepL zero_lt_one u₁).continuous.comp continuous_projIcc).pow 2).continuousOn
  have hi0 : ODE.mdeIntegral ν
      (fun t : ℝ ↦ (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
      (Icc (0 : ℝ) 1) =
      ∫ t in Icc (0 : ℝ) 1,
        (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 * (h : ℝ → ℝ) t := by
    dsimp only [ν]
    rw [radonMeasureOfLp_def,
      ODE.mdeIntegral_radonSignedMeasureOfIntegrable _ hg₀ measurableSet_Icc, Set.inter_self]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ mul_comm _ _
  have hi1 : ODE.mdeIntegral ν
      (fun t : ℝ ↦ (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
      (Icc (0 : ℝ) 1) =
      ∫ t in Icc (0 : ℝ) 1,
        (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2 * (h : ℝ → ℝ) t := by
    dsimp only [ν]
    rw [radonMeasureOfLp_def,
      ODE.mdeIntegral_radonSignedMeasureOfIntegrable _ hg₁ measurableSet_Icc, Set.inter_self]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ mul_comm _ _
  have hint0 : Integrable (fun t : ℝ ↦
      (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 * (h : ℝ → ℝ) t)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((integrableOn_of_lp h).mul_continuousOn hg₀ isCompact_Icc).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint1 : Integrable (fun t : ℝ ↦
      (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2 * (h : ℝ → ℝ) t)
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((integrableOn_of_lp h).mul_continuousOn hg₁ isCompact_Icc).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hi0, hi1, ← neg_add, ← integral_add hint0 hint1]
  refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring)

/-- Euler–Lagrange first-order stationarity condition for a maximizer `q₀ ∈ S_p[r]` (`1 < p < ∞`,
`r > 0`) of `λ₁(q) + λ₂(q)` (`arXiv:2603.06019`, Section 2.2, `(E)`). -/
theorem exists_lagrangeMultiplier_of_isMaxOn_lpSphere {p r : ℝ} (hp : 1 < p) (hr : 0 < r)
    {q₀ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))}
    (hq₀_sph : q₀ ∈ lpSphere (ENNReal.ofReal p) r)
    (hq₀_max : ∀ q ∈ lpSphere (ENNReal.ofReal p) r, potEigSum q ≤ potEigSum q₀)
    {u₀ u₁ : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hu₀_norm : ‖TauCeti.W1p0.valueL u₀‖ = 1)
    (hu₀_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      ODE.sturmForm zero_lt_one
        (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
         radonMeasureOfLp q₀) u₀ v =
        ODE.mdeEigenvalue zero_lt_one
          (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
           radonMeasureOfLp q₀) 0 *
          ⟪TauCeti.W1p0.valueL u₀, TauCeti.W1p0.valueL v⟫_ℝ)
    (hu₁_norm : ‖TauCeti.W1p0.valueL u₁‖ = 1)
    (hu₁_eq : ∀ v : TauCeti.W1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      ODE.sturmForm zero_lt_one
        (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
         radonMeasureOfLp q₀) u₁ v =
        ODE.mdeEigenvalue zero_lt_one
          (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
           radonMeasureOfLp q₀) 1 *
          ⟪TauCeti.W1p0.valueL u₁, TauCeti.W1p0.valueL v⟫_ℝ) :
    ∃ Λ : ℝ, ∀ h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)),
      ∫ t in Icc (0 : ℝ) 1,
        ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
         (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
         Λ * |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t) * (h : ℝ → ℝ) t = 0 := by
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hq₀_norm : ‖q₀‖ = r := mem_lpSphere_iff.mp hq₀_sph
  let L₁ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)) → ℝ := fun h ↦
    ∫ t in Icc (0 : ℝ) 1,
      ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
       (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) * (h : ℝ → ℝ) t
  let L₂ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)) → ℝ := fun h ↦
    ∫ t in Icc (0 : ℝ) 1,
      |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t
  have hg_cont : ContinuousOn
      (fun t : ℝ ↦ (ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
        (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2)
      (Icc (0 : ℝ) 1) :=
    ((((ODE.h10RepL zero_lt_one u₀).continuous.comp continuous_projIcc).pow 2).add
      (((ODE.h10RepL zero_lt_one u₁).continuous.comp continuous_projIcc).pow 2)).continuousOn
  have hL₁_int (h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
      Integrable (fun t : ℝ ↦
        ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
         (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) * (h : ℝ → ℝ) t)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((integrableOn_of_lp h).mul_continuousOn hg_cont isCompact_Icc).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hL₂_int (h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
      Integrable (fun t : ℝ ↦
        |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t)
        (volume.restrict (Icc (0 : ℝ) 1)) := by
    have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
    refine ((hasDerivAt_integral_rpow_lp_aux hp q₀ h).1.const_mul p⁻¹).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; field_simp [hp_ne]
  have hL₁_add (h₁ h₂ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
      L₁ (h₁ + h₂) = L₁ h₁ + L₁ h₂ := by
    dsimp [L₁]
    rw [← integral_add (hL₁_int h₁) (hL₁_int h₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add h₁ h₂] with t ht
    have ht' : ((h₁ + h₂ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t =
        (h₁ : ℝ → ℝ) t + (h₂ : ℝ → ℝ) t := ht
    calc ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
            (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) *
          ((h₁ + h₂ : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t
        = ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
            (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) *
          ((h₁ : ℝ → ℝ) t + (h₂ : ℝ → ℝ) t) := by rw [ht']
      _ = _ := by ring
  have hL₁_smul (c : ℝ) (h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) :
      L₁ (c • h) = c * L₁ h := by
    dsimp [L₁]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c h] with t ht
    have ht' : ((c • h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t =
        c * (h : ℝ → ℝ) t := ht
    calc ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
            (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) *
          ((c • h : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℝ) t
        = ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
            (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2) *
          (c * (h : ℝ → ℝ) t) := by rw [ht']
      _ = _ := by ring
  obtain ⟨K_lip, hK_nn, hK_lip⟩ := exists_lipschitz_potEigSum_on_closedBall (r + 1)
  let Λ : ℝ := -r ^ (-p) * L₁ q₀
  refine ⟨Λ, fun h ↦ ?_⟩
  let α : ℝ := -r ^ (-p) * L₂ h
  let w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)) := α • q₀ + h
  let s : ℝ → ℝ := fun ε ↦ r / ‖q₀ + ε • h‖
  let γ : ℝ → Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1)) :=
    fun ε ↦ s ε • (q₀ + ε • h)
  have hs0 : s 0 = 1 := by dsimp [s]; rw [zero_smul, add_zero, hq₀_norm, div_self hr.ne']
  have hγ0 : γ 0 = q₀ := by dsimp [γ]; rw [hs0, zero_smul, add_zero, one_smul]
  have hs_deriv : HasDerivAt s α 0 := by
    have hn_deriv := hasDerivAt_norm_add_smul hp hr hq₀_norm h
    have hn0 : ‖q₀ + (0 : ℝ) • h‖ = r := by rw [zero_smul, add_zero, hq₀_norm]
    have hinv := ((hasDerivAt_inv (hn0 ▸ hr.ne')).scomp 0 hn_deriv).const_mul r
    refine hinv.congr_deriv ?_
    rw [hn0]; dsimp [α, L₂]
    have hr_ne : r ≠ 0 := hr.ne'
    calc r * ((r ^ (1 - p) * ∫ t in Icc (0 : ℝ) 1,
            |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t) * -(r ^ 2)⁻¹)
        = -(r * (r ^ 2)⁻¹ * r ^ (1 - p)) * ∫ t in Icc (0 : ℝ) 1,
            |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t := by ring
      _ = -r ^ (-p) * ∫ t in Icc (0 : ℝ) 1,
            |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t * (h : ℝ → ℝ) t := by
          congr 2
          rw [show (1 - p : ℝ) = 1 + (-p) by ring, Real.rpow_add hr, Real.rpow_one]
          field_simp [hr_ne]
  have hγ_deriv : HasDerivAt γ w 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsub {ε : ℝ} (hε0 : ε ≠ 0) : ε⁻¹ • (γ (0 + ε) - γ 0) - w =
        (ε⁻¹ • (s (0 + ε) - s 0) - α) • q₀ + (s (0 + ε) - s 0) • h := by
      simp only [γ, w, hs0, zero_add, smul_add, smul_sub, smul_smul]
      have hc : ε⁻¹ * (s ε * ε) = s ε := by field_simp [hε0]
      rw [hc]
      module
    have ht1 : Tendsto (fun ε : ℝ ↦ (ε⁻¹ • (s (0 + ε) - s 0) - α) • q₀) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (s (0 + ε) - s 0) - α) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr (hasDerivAt_iff_tendsto_slope_zero.mp hs_deriv)
      have h2 := h1.smul (tendsto_const_nhds (x := q₀))
      rwa [zero_smul] at h2
    have ht2 : Tendsto (fun ε : ℝ ↦ (s (0 + ε) - s 0) • h) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ s (0 + ε) - s 0) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [zero_add] using
          tendsto_sub_nhds_zero_iff.mpr (hs_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have h2 := h1.smul (tendsto_const_nhds (x := h))
      rwa [zero_smul] at h2
    have hsum := ht1.add ht2
    rw [add_zero] at hsum
    refine tendsto_sub_nhds_zero_iff.mp (hsum.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε0
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hε0
    exact (hsub hε0).symm
  have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
  have hpot_deriv : HasDerivAt (fun ε : ℝ ↦ potEigSum (γ ε)) (-L₁ w) 0 := by
    have hlin_deriv : HasDerivAt (fun ε : ℝ ↦ potEigSum (q₀ + ε • w)) (-L₁ w) 0 :=
      hasDerivAt_potEigSum_add_smul hp q₀ w hu₀_norm hu₀_eq hu₁_norm hu₁_eq
    rw [hasDerivAt_iff_tendsto_slope_zero] at hlin_deriv hγ_deriv ⊢
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlin_deriv hγ_deriv ⊢
    have hev_ball : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ‖γ ε‖ ≤ r + 1 ∧ ‖q₀ + ε • w‖ ≤ r + 1 := by
      have hlin_cont : ContinuousAt (fun ε : ℝ ↦ q₀ + ε • w) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ‖γ ε‖ ≤ r + 1 :=
        (hγ_cont.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Iic_mem_nhds (show ‖γ 0‖ < r + 1 by rw [hγ0, hq₀_norm]; linarith))
      have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ‖q₀ + ε • w‖ ≤ r + 1 :=
        (hlin_cont.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Iic_mem_nhds (show ‖q₀ + (0 : ℝ) • w‖ < r + 1 by simp [hq₀_norm]))
      exact h1.and h2
    have hmaj : Tendsto (fun ε : ℝ ↦
        K_lip * ‖ε⁻¹ • (γ (0 + ε) - γ 0) - w‖ +
          ‖ε⁻¹ • (potEigSum (q₀ + ε • w) - potEigSum q₀) - (-L₁ w)‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K_lip)).mul hγ_deriv).add hlin_deriv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [self_mem_nhdsWithin, hev_ball] with ε hε_ne ⟨hb1, hb2⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hε_ne
    simp only [zero_add, hγ0, smul_eq_mul, sub_neg_eq_add] at hb1 ⊢
    have hdiff_eq : ε⁻¹ * (potEigSum (γ ε) - potEigSum q₀) + L₁ w =
        ε⁻¹ * (potEigSum (γ ε) - potEigSum (q₀ + ε • w)) +
          (ε⁻¹ * (potEigSum (q₀ + ε • w) - potEigSum q₀) + L₁ w) := by ring
    have hγ_sub_eq : ‖γ ε - (q₀ + ε • w)‖ = |ε| * ‖ε⁻¹ • (γ ε - q₀) - w‖ := by
      have h1 : γ ε - (q₀ + ε • w) = ε • (ε⁻¹ • (γ ε - q₀) - w) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hε_ne, one_smul]; abel
      rw [h1, norm_smul, Real.norm_eq_abs]
    have habs_ne : |ε| ≠ 0 := abs_ne_zero.mpr hε_ne
    have hstep1 : ‖ε⁻¹ * (potEigSum (γ ε) - potEigSum q₀) + L₁ w‖ ≤
        |ε⁻¹ * (potEigSum (γ ε) - potEigSum (q₀ + ε • w))| +
          ‖ε⁻¹ * (potEigSum (q₀ + ε • w) - potEigSum q₀) + L₁ w‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq]; exact abs_add_le _ _
    have hstep2 : |ε⁻¹ * (potEigSum (γ ε) - potEigSum (q₀ + ε • w))| ≤
        K_lip * ‖ε⁻¹ • (γ ε - q₀) - w‖ := by
      rw [abs_mul, abs_inv]
      calc |ε|⁻¹ * |potEigSum (γ ε) - potEigSum (q₀ + ε • w)|
          ≤ |ε|⁻¹ * (K_lip * ‖γ ε - (q₀ + ε • w)‖) := by gcongr; exact hK_lip hb1 hb2
        _ = K_lip * ‖ε⁻¹ • (γ ε - q₀) - w‖ := by rw [hγ_sub_eq]; field_simp [habs_ne]
    linarith
  have hlocal_max : IsLocalMax (fun ε : ℝ ↦ potEigSum (γ ε)) 0 := by
    have hn_cont : ContinuousAt (fun ε : ℝ ↦ ‖q₀ + ε • h‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).norm).continuousAt
    have hn0_pos : 0 < (fun ε : ℝ ↦ ‖q₀ + ε • h‖) 0 := by
      dsimp only; rw [zero_smul, add_zero, hq₀_norm]; exact hr
    have hev_pos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ‖q₀ + ε • h‖ := hn_cont.eventually (lt_mem_nhds hn0_pos)
    refine hev_pos.mono fun ε hpos ↦ ?_
    dsimp only; rw [hγ0]
    refine hq₀_max (γ ε) ?_
    rw [mem_lpSphere_iff]; dsimp [γ, s]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpos), div_mul_cancel₀ r hpos.ne']
  have hzero : -L₁ w = 0 := hlocal_max.hasDerivAt_eq_zero hpot_deriv
  have hL₁_w : L₁ w = 0 := neg_eq_zero.mp hzero
  have hlin_rel : L₁ h + Λ * L₂ h = 0 := by
    have hw_exp : L₁ w = α * L₁ q₀ + L₁ h := by dsimp [w]; rw [hL₁_add, hL₁_smul]
    dsimp [α, Λ] at hw_exp ⊢
    linarith
  have hcomb :
      ∫ t in Icc (0 : ℝ) 1,
        ((ODE.h10RepL zero_lt_one u₀ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
         (ODE.h10RepL zero_lt_one u₁ (Set.projIcc 0 1 zero_le_one t)) ^ 2 +
         Λ * |(q₀ : ℝ → ℝ) t| ^ (p - 2) * (q₀ : ℝ → ℝ) t) * (h : ℝ → ℝ) t =
      L₁ h + Λ * L₂ h := by
    dsimp only [L₁, L₂]
    rw [← integral_const_mul, ← integral_add (hL₁_int h) ((hL₂_int h).const_mul Λ)]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring
  exact hcomb.trans hlin_rel

end

end

end Papers.arxiv_2603_06019
