module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13989.CompactnessHelpers
public import Papers.arxiv_2609_13989.Defs

import all Papers.arxiv_2609_13989.Defs
import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2609_13989.ViscousDecoupling
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Carrillo–Kruzhkov `L¹(ϑ)` Translation Contraction (`arxiv-2609.13989`)

Formalizes the Carrillo–Kruzhkov `L¹(ϑ)` contraction estimate `(4.11)` in Lemma 4.1
(`lemma: L1_compact`) of Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class of
$n\times n$ hyperbolic systems and shock stability for the viscous approximation"*,
`arXiv:2609.13989`.

## Main declarations

- `Papers.arxiv_2609_13989.vartheta_translation_bound`: uniform exponential contraction
  `∫ |W^ε(x + y, t) - W^ε(x, t)| ϑ(x) ≤ exp(C_G t) ∫ |W₀^ε(x + y) - W₀^ε(x)| ϑ(x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open MeasureTheory Set Filter Topology InnerProductSpace Metric
open scoped ContDiff Gradient ENNReal Interval

section ContractionProof

private lemma exists_stdBump (d : ℕ) :
    ∃ b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)), b₀.rIn = 1 ∧ b₀.rOut = 2 :=
  ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl, rfl⟩

private lemma bump_deriv_bound {d : ℕ} (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ j : Fin d, ∀ z, |coordPartial j b₀ z| ≤ M₁ := by
  have hb₀_cd : ContDiff ℝ ∞ (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := b₀.contDiff
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) b₀.rOut) :=
    isCompact_closedBall 0 b₀.rOut
  have hj : ∀ j : Fin d, ∃ Cj ≥ 0, ∀ z, |coordPartial j b₀ z| ≤ Cj := fun j ↦ by
    obtain ⟨Cj, hCj⟩ := hK.bddAbove_image
      ((continuous_coordPartial (hb₀_cd.of_le (by simp)) j).abs.continuousOn)
    refine ⟨max Cj 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) b₀.rOut
    · exact (hCj ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := by
        rw [b₀.tsupport_eq]; exact hz
      have hzero : coordPartial j b₀ z = 0 := by
        rw [coordPartial_apply, fderiv_of_notMem_tsupport ℝ hnot]; simp
      rw [hzero, abs_zero]; exact le_max_right _ _
  choose Cj hCj0 hCj using hj
  refine ⟨∑ j : Fin d, Cj j, Finset.sum_nonneg fun j _ ↦ hCj0 j, fun j z ↦ ?_⟩
  exact (hCj j z).trans (Finset.single_le_sum (fun i _ ↦ hCj0 i) (Finset.mem_univ j))

private lemma bump_deriv2_bound {d : ℕ} (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ j : Fin d, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ M₂ := by
  have hb₀_cd : ContDiff ℝ ∞ (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := b₀.contDiff
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) b₀.rOut) :=
    isCompact_closedBall 0 b₀.rOut
  have hj : ∀ j : Fin d,
      ∃ Cj ≥ 0, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ Cj := fun j ↦ by
    have hcd2 : ContDiff ℝ 2 (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := hb₀_cd.of_le (by simp)
    have hcd1 := contDiff_coordPartial_of_two hcd2 j
    obtain ⟨Cj, hCj⟩ := hK.bddAbove_image ((continuous_coordPartial hcd1 j).abs.continuousOn)
    refine ⟨max Cj 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) b₀.rOut
    · exact (hCj ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · have hzero : coordPartial j (coordPartial j b₀) z = 0 := by
        have hz_eq : coordPartial j b₀ =ᶠ[𝓝 z] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
            (show z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) b₀.rOut)ᶜ from hz)] with u hu
          have hu' : u ∉ tsupport (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := by
            rw [b₀.tsupport_eq]; exact hu
          simp [coordPartial_apply, fderiv_of_notMem_tsupport ℝ hu']
        rw [coordPartial_apply, hz_eq.fderiv_eq]; simp
      rw [hzero, abs_zero]; exact le_max_right _ _
  choose Cj hCj0 hCj using hj
  refine ⟨∑ j : Fin d, Cj j, Finset.sum_nonneg fun j _ ↦ hCj0 j, fun j z ↦ ?_⟩
  exact (hCj j z).trans (Finset.single_le_sum (fun i _ ↦ hCj0 i) (Finset.mem_univ j))

private def contrCG (d : ℕ) (k M₀ M₁ M₂ : ℝ) : ℝ :=
  (d : ℝ) * (k + 1) * M₀ * (M₁ + 1) +
    k * M₀ * ((d : ℝ) * M₂ + 2 * (d : ℝ) * M₁ + (d : ℝ) + 2)

private lemma contrCG_nonneg (d : ℕ) {k M₀ M₁ M₂ : ℝ}
    (hk : 0 < k) (hM₀ : 0 < M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 ≤ contrCG d k M₀ M₁ M₂ := by
  dsimp only [contrCG]; positivity

private lemma phiR_compactSupport {d : ℕ}
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {R : ℝ} (hR : 0 < R) :
    (∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R),
      b₀ (R⁻¹ • z) * vartheta z = 0) ∧
    HasCompactSupport (fun z ↦ b₀ (R⁻¹ • z)) := by
  have hzero : ∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R),
      b₀ (R⁻¹ • z) = 0 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, not_le] at hz
    have hnorm : b₀.rOut ≤ ‖R⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ hR).mpr hz.le
    exact b₀.zero_of_le_dist (by simpa [dist_zero_right] using hnorm)
  refine ⟨fun z hz ↦ by rw [hzero z hz, zero_mul], ?_⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (b₀.rOut * R))
    fun z hz ↦ by_contra fun hns ↦ hz (hzero z hns)

private lemma phiR_deriv_bounds {d : ℕ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁)
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hbdM₁ : ∀ j : Fin d, ∀ z, |coordPartial j b₀ z| ≤ M₁)
    (hbdM₂ : ∀ j : Fin d, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ M₂)
    {R : ℝ} (hR : 1 ≤ R) :
    let φ_R : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ b₀ (R⁻¹ • z) * vartheta z
    (∀ j : Fin d, ∀ z, |coordPartial j φ_R z| ≤ (M₁ + 1) * vartheta z) ∧
      (∀ z, |Laplacian.laplacian φ_R z| ≤
        ((d : ℝ) * M₂ + 2 * (d : ℝ) * M₁ + (d : ℝ) + 2) * vartheta z) := by
  intro φ_R
  let χ_R : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ b₀ (R⁻¹ • z)
  have hRpos : 0 < R := by linarith
  have hb₀_cd : ContDiff ℝ ∞ (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := b₀.contDiff
  have hχ_cd : ContDiff ℝ ∞ χ_R := hb₀_cd.comp (contDiff_id.const_smul R⁻¹)
  have hχ2_cd : ContDiff ℝ 2 χ_R := hχ_cd.of_le (by simp)
  have hvt2_cd : ContDiff ℝ 2 (vartheta (d := d)) := contDiff_vartheta.of_le (by simp)
  have hcp_bd : ∀ j : Fin d, ∀ z, |coordPartial j φ_R z| ≤ (M₁ + 1) * vartheta z := fun j z ↦ by
    have hχ_cp : coordPartial j χ_R z = R⁻¹ * coordPartial j b₀ (R⁻¹ • z) :=
      coordPartial_comp_smul j R⁻¹ z ((hb₀_cd.differentiable (by simp)) _)
    have h1 : DifferentiableAt ℝ χ_R z := (hχ_cd.differentiable (by simp)) z
    have h2 : DifferentiableAt ℝ (vartheta (d := d)) z :=
      (contDiff_vartheta.differentiable (by simp)) z
    have hprod : coordPartial j φ_R z =
        χ_R z * coordPartial j vartheta z + coordPartial j χ_R z * vartheta z := by
      rw [coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_mul j h1 h2,
        ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv]
    have hmul : |χ_R z * coordPartial j vartheta z +
          R⁻¹ * coordPartial j b₀ (R⁻¹ • z) * vartheta z| ≤
        |χ_R z| * |coordPartial j vartheta z| +
          |R⁻¹| * |coordPartial j b₀ (R⁻¹ • z)| * |vartheta z| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_mul]
    have hb_abs : |χ_R z| ≤ 1 := by rw [abs_of_nonneg b₀.nonneg]; exact b₀.le_one
    have hR_abs : |R⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hRpos)]; exact inv_le_one_of_one_le₀ hR
    have hle1 : |χ_R z| * |coordPartial j vartheta z| ≤ 1 * vartheta z :=
      mul_le_mul hb_abs (abs_coordPartial_vartheta_le j z) (abs_nonneg _) zero_le_one
    have hle2 : |R⁻¹| * |coordPartial j b₀ (R⁻¹ • z)| * |vartheta z| ≤ 1 * M₁ * vartheta z :=
      mul_le_mul (mul_le_mul hR_abs (hbdM₁ j _) (abs_nonneg _) zero_le_one)
        (abs_of_pos (vartheta_pos z)).le (abs_nonneg _) (mul_nonneg zero_le_one hM₁)
    rw [hprod, hχ_cp]
    linarith
  refine ⟨hcp_bd, fun z ↦ ?_⟩
  rw [laplacian_mul hχ2_cd hvt2_cd z]
  have hχ_lap : |Laplacian.laplacian χ_R z| ≤ (d : ℝ) * M₂ := by
    rw [laplacian_eq_sum_coordPartial hχ2_cd z]
    have hcp2 : ∀ j : Fin d, coordPartial j (coordPartial j χ_R) z =
        (R⁻¹) ^ 2 * coordPartial j (coordPartial j b₀) (R⁻¹ • z) := fun j ↦ by
      have hfn : coordPartial j χ_R =
          fun u ↦ R⁻¹ * coordPartial j b₀ (R⁻¹ • u) := funext fun u ↦
        coordPartial_comp_smul j R⁻¹ u ((hb₀_cd.differentiable (by simp)) _)
      rw [hfn]
      have hb2 : ContDiff ℝ 2 (b₀ : EuclideanSpace ℝ (Fin d) → ℝ) := hb₀_cd.of_le (by simp)
      have hdb : DifferentiableAt ℝ (coordPartial j b₀) (R⁻¹ • z) :=
        ((contDiff_coordPartial_of_two hb2 j).differentiable one_ne_zero) _
      have hfd : fderiv ℝ (fun u ↦ R⁻¹ * coordPartial j b₀ (R⁻¹ • u)) z =
          R⁻¹ • (fderiv ℝ (coordPartial j b₀) (R⁻¹ • z) ∘SL
            (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) :=
        ((hdb.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R⁻¹)).const_mul R⁻¹).fderiv
      rw [coordPartial_apply, coordPartial_apply, hfd]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      ring
    calc |∑ j : Fin d, coordPartial j (coordPartial j χ_R) z|
        ≤ ∑ j : Fin d, |coordPartial j (coordPartial j χ_R) z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, M₂ := Finset.sum_le_sum fun j _ ↦ by
          rw [hcp2 j, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hR2 : (R⁻¹) ^ 2 ≤ 1 := by
            have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
            nlinarith [inv_pos.mpr hRpos]
          calc (R⁻¹) ^ 2 * |coordPartial j (coordPartial j b₀) (R⁻¹ • z)|
              ≤ 1 * M₂ := mul_le_mul hR2 (hbdM₂ j _) (abs_nonneg _) zero_le_one
            _ = M₂ := one_mul _
      _ = (d : ℝ) * M₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcross : |2 * ∑ j : Fin d, coordPartial j χ_R z * coordPartial j vartheta z| ≤
      2 * (d : ℝ) * M₁ * vartheta z := by
    rw [abs_mul, abs_of_pos two_pos]
    calc 2 * |∑ j : Fin d, coordPartial j χ_R z * coordPartial j vartheta z|
        ≤ 2 * ∑ j : Fin d, |coordPartial j χ_R z * coordPartial j vartheta z| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ ≤ 2 * ∑ _j : Fin d, (M₁ * vartheta z) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le_two
          rw [abs_mul, coordPartial_comp_smul j R⁻¹ z ((hb₀_cd.differentiable (by simp)) _),
            abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
          have hR1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
          calc R⁻¹ * |coordPartial j b₀ (R⁻¹ • z)| * |coordPartial j vartheta z|
              ≤ (1 * M₁) * vartheta z := mul_le_mul (mul_le_mul hR1 (hbdM₁ j _)
                (abs_nonneg _) zero_le_one) (abs_coordPartial_vartheta_le j z)
                (abs_nonneg _) (mul_nonneg zero_le_one hM₁)
            _ = M₁ * vartheta z := by ring
      _ = 2 * (d : ℝ) * M₁ * vartheta z := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1 : |χ_R z * Laplacian.laplacian vartheta z| ≤ 1 * (((d : ℝ) + 2) * vartheta z) := by
    rw [abs_mul, abs_of_nonneg b₀.nonneg]
    exact mul_le_mul b₀.le_one (abs_laplacian_vartheta_le z) (abs_nonneg _) zero_le_one
  have h3 : |Laplacian.laplacian χ_R z * vartheta z| ≤ (d : ℝ) * M₂ * vartheta z := by
    rw [abs_mul, abs_of_pos (vartheta_pos z)]
    exact mul_le_mul_of_nonneg_right hχ_lap (vartheta_pos z).le
  have htri : |χ_R z * Laplacian.laplacian vartheta z +
        2 * ∑ j : Fin d, coordPartial j χ_R z * coordPartial j vartheta z +
        Laplacian.laplacian χ_R z * vartheta z| ≤
      |χ_R z * Laplacian.laplacian vartheta z| +
        |2 * ∑ j : Fin d, coordPartial j χ_R z * coordPartial j vartheta z| +
        |Laplacian.laplacian χ_R z * vartheta z| := by
    linarith [abs_add_le (χ_R z * Laplacian.laplacian vartheta z +
      2 * ∑ j : Fin d, coordPartial j χ_R z * coordPartial j vartheta z)
      (Laplacian.laplacian χ_R z * vartheta z),
      abs_add_le (χ_R z * Laplacian.laplacian vartheta z)
      (2 * ∑ j : Fin d, coordPartial j χ_R z * coordPartial j vartheta z)]
  linarith

private lemma vartheta_slice_delta {d : ℕ} {k T ε m₀ M₀ M₁ M₂ : ℝ}
    (hk : 0 < k) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hε : ε ∈ Ioc 0 1)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hbdM₁ : ∀ j : Fin d, ∀ z, |coordPartial j b₀ z| ≤ M₁)
    (hbdM₂ : ∀ j : Fin d, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ M₂)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀)
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 1 ≤ R)
    {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ z, (b₀ (R⁻¹ • z) * vartheta z) *
        smoothSign δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
          B_scalar k (Vsol z s ^ (1 / k))) *
        deriv (fun u ↦ Vsol (z + y) u ^ (1 / k) - Vsol z u ^ (1 / k)) s ≤
      contrCG d k M₀ M₁ M₂ *
        ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := by
  have hRpos : 0 < R := by linarith
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀ hm₀M₀
  have hw_mem : ∀ z, Vsol z s ^ (1 / k) ∈ Icc (m₀ ^ (1 / k)) (M₀ ^ (1 / k)) := fun z ↦
    ⟨Real.rpow_le_rpow hm₀.le (hbounds z s hs).1 (by positivity),
      Real.rpow_le_rpow (hsol.2.2.2.2.1 z s hs).le (hbounds z s hs).2 (by positivity)⟩
  have hM_w : ∀ z, |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| ≤ 2 * (M₀ ^ (1 / k)) :=
    fun z ↦ (abs_sub _ _).trans <| by
      rw [abs_of_pos (Real.rpow_pos_of_pos (hsol.2.2.2.2.1 (z + y) s hs) _),
        abs_of_pos (Real.rpow_pos_of_pos (hsol.2.2.2.2.1 z s hs) _)]
      linarith [(hw_mem (z + y)).2, (hw_mem z).2]
  have hq_le : ∀ z,
      |B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))| ≤
        k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := fun z ↦
    abs_B_scalar_sub_le hk hm₀ hm₀M₀ (hw_mem (z + y)) (hw_mem z)
  have hχ_cd : ContDiff ℝ ∞ (fun z ↦ b₀ (R⁻¹ • z)) :=
    b₀.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hχ_supp : HasCompactSupport (fun z ↦ b₀ (R⁻¹ • z)) := (phiR_compactSupport b₀ hRpos).2
  have hφ_cd : ContDiff ℝ ∞ (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) := hχ_cd.mul contDiff_vartheta
  have hφ_cd2 : ContDiff ℝ 2 (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) := hφ_cd.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) := hφ_cd.of_le (by simp)
  have hφ_supp : HasCompactSupport (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) := hχ_supp.mul_right
  have hφ_nn : ∀ z, 0 ≤ b₀ (R⁻¹ • z) * vartheta z := fun z ↦
    mul_nonneg b₀.nonneg (vartheta_pos z).le
  obtain ⟨hφ_cp_bd, hφ_lap_bd⟩ := phiR_deriv_bounds hM₁ b₀ hbdM₁ hbdM₂ hR
  have hU_cd2 : ContDiff ℝ 2 (fun z ↦ Vsol (z + y) s ^ (1 / k)) :=
    (contDiff_rpow_pos (hsol.2.1 s hs) (fun z ↦ hsol.2.2.2.2.1 z s hs) (1 / k)).comp
      (contDiff_id.add contDiff_const)
  have hZ_cd2 : ContDiff ℝ 2 (fun z ↦ Vsol z s ^ (1 / k)) :=
    contDiff_rpow_pos (hsol.2.1 s hs) (fun z ↦ hsol.2.2.2.2.1 z s hs) (1 / k)
  have hU_cd1 : ContDiff ℝ 1 (fun z ↦ Vsol (z + y) s ^ (1 / k)) := hU_cd2.of_le (by norm_num)
  have hZ_cd1 : ContDiff ℝ 1 (fun z ↦ Vsol z s ^ (1 / k)) := hZ_cd2.of_le (by norm_num)
  have hB_U_cd2 : ContDiff ℝ 2 (fun z ↦ B_scalar k (Vsol (z + y) s ^ (1 / k))) := by
    have hposU : ∀ z, 0 < Vsol (z + y) s ^ (1 / k) := fun z ↦
      Real.rpow_pos_of_pos (hsol.2.2.2.2.1 _ s hs) _
    simp_rw [B_scalar_apply]
    exact contDiff_const.mul (contDiff_rpow_pos hU_cd2 hposU (k + 1))
  have hB_Z_cd2 : ContDiff ℝ 2 (fun z ↦ B_scalar k (Vsol z s ^ (1 / k))) := by
    have hposZ : ∀ z, 0 < Vsol z s ^ (1 / k) := fun z ↦
      Real.rpow_pos_of_pos (hsol.2.2.2.2.1 _ s hs) _
    simp_rw [B_scalar_apply]
    exact contDiff_const.mul (contDiff_rpow_pos hZ_cd2 hposZ (k + 1))
  have hB_U_cd1 : ContDiff ℝ 1 (fun z ↦ B_scalar k (Vsol (z + y) s ^ (1 / k))) :=
    hB_U_cd2.of_le (by norm_num)
  have hB_Z_cd1 : ContDiff ℝ 1 (fun z ↦ B_scalar k (Vsol z s ^ (1 / k))) :=
    hB_Z_cd2.of_le (by norm_num)
  have hq_cd2 : ContDiff ℝ 2 (fun z ↦
      B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) :=
    hB_U_cd2.sub hB_Z_cd2
  have hq_cd1 : ContDiff ℝ 1 (fun z ↦
      B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) :=
    hq_cd2.of_le (by norm_num)
  have hS_cd1 : ContDiff ℝ 1 (fun z ↦
      smoothSign δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) :=
    (contDiff_smoothSign hδ).comp hq_cd1
  have hA_cd1 : ContDiff ℝ 1 (fun z ↦
      smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) :=
    (contDiff_smoothAbs hδ).comp hq_cd1
  have hφS_cd1 : ContDiff ℝ 1 (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) *
      smoothSign δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) :=
    hφ_cd1.mul hS_cd1
  have hφS_supp : HasCompactSupport (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) *
      smoothSign δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) :=
    hφ_supp.mul_right
  have hW_dt : ∀ z, HasDerivAt (fun u ↦ Vsol z u ^ (1 / k))
      ((1 / k) * Vsol z s ^ (1 / k - 1) * deriv (fun u ↦ Vsol z u) s) s := fun z ↦
    (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hsol.2.2.2.2.1 z s hs).ne')).comp s
      (hsol.2.2.2.1 z s hs).hasDerivAt
  have hpde_w : ∀ z, deriv (fun u ↦ Vsol (z + y) u ^ (1 / k) - Vsol z u ^ (1 / k)) s =
      -((k + 1) / k) * ∑ j : Fin d, coordPartial j (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z +
        ε * Laplacian.laplacian (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z := fun z ↦ by
    have hU_pde := W_pde_identity hk hsol (z + y) hs
    have hZ_pde := W_pde_identity hk hsol z hs
    dsimp only at hU_pde hZ_pde
    have hw_t : deriv (fun u ↦ Vsol (z + y) u ^ (1 / k) - Vsol z u ^ (1 / k)) s =
        deriv (fun u ↦ Vsol (z + y) u ^ (1 / k)) s -
          deriv (fun u ↦ Vsol z u ^ (1 / k)) s := by
      rw [((hW_dt (z + y)).fun_sub (hW_dt z)).deriv, (hW_dt (z + y)).deriv, (hW_dt z).deriv]
    have hF_diff : ∀ j : Fin d,
        coordPartial j (fun u ↦ F_scalar k (Vsol (u + y) s ^ (1 / k))) z -
          coordPartial j (fun u ↦ F_scalar k (Vsol u s ^ (1 / k))) z =
        ((k + 1) / k) * coordPartial j (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z := fun j ↦ by
      have hFU : ContDiff ℝ 1 (fun u ↦ F_scalar k (Vsol (u + y) s ^ (1 / k))) := by
        have hposU : ∀ u, 0 < Vsol (u + y) s ^ (1 / k) := fun u ↦
          Real.rpow_pos_of_pos (hsol.2.2.2.2.1 _ s hs) _
        simp_rw [F_scalar_apply]
        exact contDiff_rpow_pos hU_cd1 hposU (k + 1)
      have hFZ : ContDiff ℝ 1 (fun u ↦ F_scalar k (Vsol u s ^ (1 / k))) := by
        have hposZ : ∀ u, 0 < Vsol u s ^ (1 / k) := fun u ↦
          Real.rpow_pos_of_pos (hsol.2.2.2.2.1 _ s hs) _
        simp_rw [F_scalar_apply]
        exact contDiff_rpow_pos hZ_cd1 hposZ (k + 1)
      have hq_eq : (fun u ↦ ((k + 1) / k) *
            (B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k)))) =
          fun u ↦ F_scalar k (Vsol (u + y) s ^ (1 / k)) -
            F_scalar k (Vsol u s ^ (1 / k)) := funext fun u ↦ by
        rw [F_scalar_eq_mul_B_scalar hk, F_scalar_eq_mul_B_scalar hk]; ring
      have hq_diff : DifferentiableAt ℝ (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z :=
        (hq_cd1.differentiable one_ne_zero) z
      rw [coordPartial_eq_partialDeriv, coordPartial_eq_partialDeriv,
        ← TauCeti.PDE.partialDeriv_sub j
          ((hFU.differentiable one_ne_zero) z) ((hFZ.differentiable one_ne_zero) z),
        ← hq_eq, TauCeti.PDE.partialDeriv_apply, coordPartial_apply,
        (hq_diff.hasFDerivAt.const_mul ((k + 1) / k)).fderiv]
      simp
    have hF_shift : ∀ j : Fin d,
        coordPartial j (fun u ↦ F_scalar k (Vsol (u + y) s ^ (1 / k))) z =
          coordPartial j (fun u ↦ F_scalar k (Vsol u s ^ (1 / k))) (z + y) := fun j ↦ by
      have hFW : ContDiff ℝ 1 (fun u ↦ F_scalar k (Vsol u s ^ (1 / k))) := by
        have hposW : ∀ u, 0 < Vsol u s ^ (1 / k) := fun u ↦
          Real.rpow_pos_of_pos (hsol.2.2.2.2.1 _ s hs) _
        simp_rw [F_scalar_apply]
        exact contDiff_rpow_pos hZ_cd1 hposW (k + 1)
      exact coordPartial_comp_add_right j ((hFW.differentiable one_ne_zero) (z + y))
    have hB_shift : Laplacian.laplacian (fun u ↦ B_scalar k (Vsol (u + y) s ^ (1 / k))) z =
        Laplacian.laplacian (fun u ↦ B_scalar k (Vsol u s ^ (1 / k))) (z + y) :=
      laplacian_comp_add_right hB_Z_cd2 z y
    have hB_lap : Laplacian.laplacian (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z =
        Laplacian.laplacian (fun u ↦ B_scalar k (Vsol (u + y) s ^ (1 / k))) z -
          Laplacian.laplacian (fun u ↦ B_scalar k (Vsol u s ^ (1 / k))) z := by
      rw [laplacian_eq_sum_coordPartial hq_cd2 z, laplacian_eq_sum_coordPartial hB_U_cd2 z,
        laplacian_eq_sum_coordPartial hB_Z_cd2 z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd1 := (contDiff_coordPartial_of_two hB_U_cd2 j).differentiable one_ne_zero z
      have hd2 := (contDiff_coordPartial_of_two hB_Z_cd2 j).differentiable one_ne_zero z
      have hsub : coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) =
          fun u ↦ coordPartial j (fun v ↦ B_scalar k (Vsol (v + y) s ^ (1 / k))) u -
            coordPartial j (fun v ↦ B_scalar k (Vsol v s ^ (1 / k))) u := funext fun u ↦ by
        rw [coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_sub j
          ((hB_U_cd1.differentiable one_ne_zero) u) ((hB_Z_cd1.differentiable one_ne_zero) u),
          ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv]
      rw [hsub, coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_sub j hd1 hd2,
        ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv]
    rw [hw_t]
    simp_rw [← hF_shift] at hU_pde
    rw [← hB_shift] at hU_pde
    have hdiff_sum : (∑ j : Fin d, coordPartial j (fun u ↦
            F_scalar k (Vsol (u + y) s ^ (1 / k))) z) -
          (∑ j : Fin d, coordPartial j (fun u ↦ F_scalar k (Vsol u s ^ (1 / k))) z) =
        ((k + 1) / k) * ∑ j : Fin d, coordPartial j (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hF_diff, ← Finset.mul_sum]
    rw [hB_lap]
    linarith [hU_pde, hZ_pde, hdiff_sum]
  have hw_cont_s : Continuous (fun z ↦ |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
    ((hU_cd1.continuous).sub hZ_cd1.continuous).abs
  have hconv_j : ∀ j : Fin d,
      ∫ z, (b₀ (R⁻¹ • z) * vartheta z) *
          smoothSign δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
          (-((k + 1) / k) * coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) ≤
        (k + 1) * M₀ * ∫ z, vartheta z *
          |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| * (M₁ + 1) := fun j ↦ by
    have hchain : (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
          (-((k + 1) / k) * coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z)) =
        fun z ↦ -((k + 1) / k) * ((b₀ (R⁻¹ • z) * vartheta z) * coordPartial j (fun u ↦
          smoothAbs δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
            B_scalar k (Vsol u s ^ (1 / k)))) z) :=
      funext fun z ↦ by
        rw [fderiv_comp_scalar (hasDerivAt_smoothAbs hδ _)
          ((hq_cd1.differentiable one_ne_zero) z) j]
        ring
    rw [hchain, integral_const_mul,
      integral_mul_coordPartial_eq_neg j hφ_cd1 hφ_supp hA_cd1]
    have hsimp : -((k + 1) / k) * -∫ z, coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
          smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) =
        ((k + 1) / k) * ∫ z, coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
          smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) :=
      by ring
    rw [hsimp]
    have hint1 : Integrable (fun z ↦ coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
        smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) :=
      ((continuous_coordPartial hφ_cd1 j).mul hA_cd1.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coordPartial hφ_supp j).mul_right
    have hint2 : Integrable (fun z ↦ (M₁ + 1) * vartheta z *
        (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)) := by
      refine (integrable_vartheta.const_mul
        ((M₁ + 1) * (k * M₀ * (2 * (M₀ ^ (1 / k)))))).mono' ?_ ?_
      · exact ((continuous_const.mul contDiff_vartheta.continuous).mul
          (continuous_const.mul hw_cont_s)).aestronglyMeasurable
      · refine ae_of_all _ fun z ↦ ?_
        have h1 : 0 ≤ (M₁ + 1) * vartheta z := mul_nonneg (by linarith) (vartheta_pos z).le
        have h2 : 0 ≤ k * M₀ := mul_nonneg hk.le hM₀_pos.le
        rw [Real.norm_of_nonneg (mul_nonneg h1 (mul_nonneg h2 (abs_nonneg _)))]
        have hmw := hM_w z
        calc (M₁ + 1) * vartheta z * (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)
            ≤ (M₁ + 1) * vartheta z * (k * M₀ * (2 * (M₀ ^ (1 / k)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmw h2) h1
          _ = (M₁ + 1) * (k * M₀ * (2 * (M₀ ^ (1 / k)))) * vartheta z := by ring
    have hle := integral_mono hint1 hint2 fun z ↦ by
      have h1 : 0 ≤ (M₁ + 1) * vartheta z := mul_nonneg (by linarith) (vartheta_pos z).le
      calc coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
            smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))
          ≤ |coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z| *
              smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
                B_scalar k (Vsol z s ^ (1 / k))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (smoothAbs_nonneg hδ _)
        _ ≤ ((M₁ + 1) * vartheta z) *
              |B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))| :=
            mul_le_mul (hφ_cp_bd j z) (smoothAbs_le_abs hδ _) (smoothAbs_nonneg hδ _) h1
        _ ≤ ((M₁ + 1) * vartheta z) * (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
            mul_le_mul_of_nonneg_left (hq_le z) h1
    have hcoeff : ((k + 1) / k) *
          ∫ z, (M₁ + 1) * vartheta z *
            (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) =
        (k + 1) * M₀ * ∫ z, vartheta z *
          |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| * (M₁ + 1) := by
      have heq : (fun z ↦ (M₁ + 1) * vartheta z *
            (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)) =
          fun z ↦ (k * M₀) * (vartheta z *
            |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| * (M₁ + 1)) :=
        funext fun z ↦ by ring
      rw [heq, integral_const_mul]
      have hc : ((k + 1) / k) * (k * M₀) = (k + 1) * M₀ := by field_simp [hk.ne']
      rw [← mul_assoc, hc]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hcoeff
  have hdiff_le :
      ε * ∫ z, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ
          (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          Laplacian.laplacian (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z ≤
        k * M₀ * ((d : ℝ) * M₂ + 2 * (d : ℝ) * M₁ + (d : ℝ) + 2) *
          ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := by
    have hlap_eq : ∫ z, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ
          (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          Laplacian.laplacian (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z =
        ∑ j : Fin d, ∫ z, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ
          (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          coordPartial j (coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k)))) z := by
      have heq : (fun z ↦ ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
            B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
            Laplacian.laplacian (fun u ↦
              B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) =
          fun z ↦ ∑ j : Fin d, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
            B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
            coordPartial j (coordPartial j (fun u ↦
              B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k)))) z :=
        funext fun z ↦ by rw [laplacian_eq_sum_coordPartial hq_cd2 z, Finset.mul_sum]
      rw [heq, integral_finsetSum (s := Finset.univ)
        (f := fun j z ↦ ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          coordPartial j (coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k)))) z)
        fun j _ ↦ ?_]
      exact (hφS_cd1.continuous.mul (continuous_coordPartial
        (contDiff_coordPartial_of_two hq_cd2 j) j)).integrable_of_hasCompactSupport
        hφS_supp.mul_right
    have hterm_j : ∀ j : Fin d,
        ∫ z, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ
            (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
            coordPartial j (coordPartial j (fun u ↦
              B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k)))) z ≤
          ∫ z, coordPartial j (coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u)) z *
            smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
              B_scalar k (Vsol z s ^ (1 / k))) := fun j ↦ by
      have hq1_cd := contDiff_coordPartial_of_two hq_cd2 j
      rw [integral_mul_coordPartial_eq_neg j hφS_cd1 hφS_supp hq1_cd]
      have hsplit : (fun z ↦ -(coordPartial j (fun u ↦ (b₀ (R⁻¹ • u) * vartheta u) *
            smoothSign δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
              B_scalar k (Vsol u s ^ (1 / k)))) z *
            coordPartial j (fun u ↦
              B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z)) =
          fun z ↦ -((b₀ (R⁻¹ • z) * vartheta z) * (δ ^ 2 / √((B_scalar k (Vsol (z + y) s ^ (1 / k))
            - B_scalar k (Vsol z s ^ (1 / k))) ^ 2 + δ ^ 2) ^ 3) *
            (coordPartial j (fun u ↦
              B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) ^ 2) +
            -(coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z * coordPartial j (fun u ↦
              smoothAbs δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
                B_scalar k (Vsol u s ^ (1 / k)))) z) :=
        funext fun z ↦ by
          rw [coordPartial_eq_partialDeriv, TauCeti.PDE.partialDeriv_mul j
            ((hφ_cd1.differentiable one_ne_zero) z) ((hS_cd1.differentiable one_ne_zero) z),
            ← coordPartial_eq_partialDeriv, ← coordPartial_eq_partialDeriv,
            fderiv_comp_scalar (hasDerivAt_smoothSign hδ _)
              ((hq_cd1.differentiable one_ne_zero) z) j,
            fderiv_comp_scalar (hasDerivAt_smoothAbs hδ _)
              ((hq_cd1.differentiable one_ne_zero) z) j]
          ring
      have hi_diss : Integrable (fun z ↦ -((b₀ (R⁻¹ • z) * vartheta z) *
          (δ ^ 2 / √((B_scalar k (Vsol (z + y) s ^ (1 / k)) -
            B_scalar k (Vsol z s ^ (1 / k))) ^ 2 + δ ^ 2) ^ 3) *
          (coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) ^ 2)) := by
        have hct : Continuous (fun z ↦ -((b₀ (R⁻¹ • z) * vartheta z) *
            (δ ^ 2 / √((B_scalar k (Vsol (z + y) s ^ (1 / k)) -
              B_scalar k (Vsol z s ^ (1 / k))) ^ 2 + δ ^ 2) ^ 3) *
            (coordPartial j (fun u ↦ B_scalar k (Vsol (u + y) s ^ (1 / k)) -
              B_scalar k (Vsol u s ^ (1 / k))) z) ^ 2)) := by
          refine (hφ_cd.continuous.mul (continuous_const.div ?_ ?_)).mul
            ((continuous_coordPartial hq_cd1 j).pow 2) |>.neg
          · exact (((hq_cd1.continuous.pow 2).add continuous_const).sqrt).pow 3
          · intro z; exact (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'
        exact hct.integrable_of_hasCompactSupport ((hφ_supp.mul_right).mul_right).neg
      have hi_rem : Integrable (fun z ↦ -(coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
          coordPartial j (fun u ↦ smoothAbs δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
            B_scalar k (Vsol u s ^ (1 / k)))) z)) :=
        ((continuous_coordPartial hφ_cd1 j).mul
          (continuous_coordPartial hA_cd1 j)).neg.integrable_of_hasCompactSupport
          ((hasCompactSupport_coordPartial hφ_supp j).mul_right).neg
      have hneg_eq : (-∫ x, coordPartial j (fun u ↦ (b₀ (R⁻¹ • u) * vartheta u) *
            smoothSign δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
              B_scalar k (Vsol u s ^ (1 / k)))) x *
            coordPartial j (fun u ↦
              B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) x) =
          ∫ z, -((b₀ (R⁻¹ • z) * vartheta z) *
              (δ ^ 2 / √((B_scalar k (Vsol (z + y) s ^ (1 / k)) -
                B_scalar k (Vsol z s ^ (1 / k))) ^ 2 + δ ^ 2) ^ 3) *
              (coordPartial j (fun u ↦
                B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) ^ 2) +
            -(coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z * coordPartial j (fun u ↦
              smoothAbs δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
                B_scalar k (Vsol u s ^ (1 / k)))) z) := by
        rw [← integral_neg]; exact congrArg (fun F ↦ ∫ z, F z) hsplit
      have h_int_rem : ∫ z, -(coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
            coordPartial j (fun u ↦ smoothAbs δ (B_scalar k (Vsol (u + y) s ^ (1 / k)) -
              B_scalar k (Vsol u s ^ (1 / k)))) z) =
          ∫ z, coordPartial j (coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u)) z *
            smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
              B_scalar k (Vsol z s ^ (1 / k))) := by
        rw [integral_neg, integral_mul_coordPartial_eq_neg j
          (contDiff_coordPartial_of_two hφ_cd2 j)
          (hasCompactSupport_coordPartial hφ_supp j) hA_cd1]
        ring
      rw [hneg_eq, integral_add hi_diss hi_rem, h_int_rem]
      have hdiss_le : ∫ z, -((b₀ (R⁻¹ • z) * vartheta z) *
          (δ ^ 2 / √((B_scalar k (Vsol (z + y) s ^ (1 / k)) -
            B_scalar k (Vsol z s ^ (1 / k))) ^ 2 + δ ^ 2) ^ 3) *
          (coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) ^ 2) ≤ 0 :=
        integral_nonpos_of_ae (ae_of_all _ fun z ↦ neg_nonpos.mpr
          (mul_nonneg (mul_nonneg (hφ_nn z) (by positivity)) (sq_nonneg _)))
      linarith
    have hsum_le : ∫ z, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          Laplacian.laplacian (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z ≤
        ∫ z, Laplacian.laplacian (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
          smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
            B_scalar k (Vsol z s ^ (1 / k))) := by
      rw [hlap_eq]
      have hfin : ∑ j : Fin d,
            ∫ z, coordPartial j (coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u)) z *
              smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
                B_scalar k (Vsol z s ^ (1 / k))) =
          ∫ z, Laplacian.laplacian (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
            smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
              B_scalar k (Vsol z s ^ (1 / k))) := by
        rw [← integral_finsetSum (s := Finset.univ) (f := fun j z ↦
          coordPartial j (coordPartial j (fun u ↦ b₀ (R⁻¹ • u) * vartheta u)) z *
            smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
              B_scalar k (Vsol z s ^ (1 / k)))) fun j _ ↦ ?_]
        · congr 1; ext z; rw [laplacian_eq_sum_coordPartial hφ_cd2 z, Finset.sum_mul]
        · exact ((continuous_coordPartial (contDiff_coordPartial_of_two hφ_cd2 j) j).mul
            hA_cd1.continuous).integrable_of_hasCompactSupport
            ((hasCompactSupport_coordPartial
              (hasCompactSupport_coordPartial hφ_supp j) j).mul_right)
      exact (Finset.sum_le_sum fun j _ ↦ hterm_j j).trans_eq hfin
    have hint_lap_A : Integrable (fun z ↦
        Laplacian.laplacian (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
          smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) :=
      (hφ_cd2.continuous_laplacian.mul hA_cd1.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_laplacian hφ_cd2 hφ_supp).mul_right)
    let K_lap : ℝ := (d : ℝ) * M₂ + 2 * (d : ℝ) * M₁ + (d : ℝ) + 2
    have hK_lap0 : 0 ≤ K_lap := by dsimp only [K_lap]; positivity
    have hint_rh : Integrable (fun z ↦ K_lap * vartheta z *
        (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)) := by
      refine (integrable_vartheta.const_mul (K_lap * (k * M₀ * (2 * (M₀ ^ (1 / k)))))).mono'
        ?_ ?_
      · exact ((continuous_const.mul contDiff_vartheta.continuous).mul
          (continuous_const.mul hw_cont_s)).aestronglyMeasurable
      · refine ae_of_all _ fun z ↦ ?_
        have h1 : 0 ≤ K_lap * vartheta z := mul_nonneg hK_lap0 (vartheta_pos z).le
        have h2 : 0 ≤ k * M₀ := mul_nonneg hk.le hM₀_pos.le
        rw [Real.norm_of_nonneg (mul_nonneg h1 (mul_nonneg h2 (abs_nonneg _)))]
        have hmw := hM_w z
        calc K_lap * vartheta z * (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)
            ≤ K_lap * vartheta z * (k * M₀ * (2 * (M₀ ^ (1 / k)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmw h2) h1
          _ = K_lap * (k * M₀ * (2 * (M₀ ^ (1 / k)))) * vartheta z := by ring
    have hlap_mono : ∫ z, Laplacian.laplacian (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
          smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) ≤
        ∫ z, K_lap * vartheta z * (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
      integral_mono hint_lap_A hint_rh fun z ↦ by
        have h1 : 0 ≤ K_lap * vartheta z := mul_nonneg hK_lap0 (vartheta_pos z).le
        calc Laplacian.laplacian (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z *
              smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
                B_scalar k (Vsol z s ^ (1 / k)))
            ≤ |Laplacian.laplacian (fun u ↦ b₀ (R⁻¹ • u) * vartheta u) z| *
                smoothAbs δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) -
                  B_scalar k (Vsol z s ^ (1 / k))) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (smoothAbs_nonneg hδ _)
          _ ≤ (K_lap * vartheta z) *
                |B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))| :=
              mul_le_mul (hφ_lap_bd z) (smoothAbs_le_abs hδ _) (smoothAbs_nonneg hδ _) h1
          _ ≤ (K_lap * vartheta z) * (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
              mul_le_mul_of_nonneg_left (hq_le z) h1
    have hrh_eq : ∫ z, K_lap * vartheta z *
          (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) =
        k * M₀ * K_lap * ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := by
      have heq : (fun z ↦ K_lap * vartheta z *
            (k * M₀ * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)) =
          fun z ↦ (k * M₀ * K_lap) *
            (vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
        funext fun z ↦ by ring
      rw [heq, integral_const_mul]
    have hcomb := (hsum_le.trans hlap_mono).trans_eq hrh_eq
    have hnonneg : 0 ≤ k * M₀ * K_lap *
        ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| :=
      mul_nonneg (mul_nonneg (mul_nonneg hk.le hM₀_pos.le) hK_lap0)
        (integral_nonneg fun z ↦ mul_nonneg (vartheta_pos z).le (abs_nonneg _))
    calc ε * ∫ z, ((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          Laplacian.laplacian (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z
        ≤ ε * (k * M₀ * K_lap *
            ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
          mul_le_mul_of_nonneg_left hcomb hε.1.le
      _ ≤ 1 * (k * M₀ * K_lap *
            ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
          mul_le_mul_of_nonneg_right hε.2 hnonneg
      _ = k * M₀ * ((d : ℝ) * M₂ + 2 * (d : ℝ) * M₁ + (d : ℝ) + 2) *
            ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := by
          dsimp only [K_lap]; ring
  have hterm_conv_int : ∀ j : Fin d, Integrable (fun z ↦
      (b₀ (R⁻¹ • z) * vartheta z) *
        smoothSign δ (B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
        (-((k + 1) / k) * coordPartial j (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z)) :=
    fun j ↦ (hφS_cd1.continuous.mul (continuous_const.mul
      (continuous_coordPartial hq_cd1 j))).integrable_of_hasCompactSupport hφS_supp.mul_right
  have hterm_diff_int : Integrable (fun z ↦
      ε * (((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
        B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
        Laplacian.laplacian (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z)) :=
    (continuous_const.mul (hφS_cd1.continuous.mul
      hq_cd2.continuous_laplacian)).integrable_of_hasCompactSupport hφS_supp.mul_right.mul_left
  have hrew : (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
        B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
        deriv (fun u ↦ Vsol (z + y) u ^ (1 / k) - Vsol z u ^ (1 / k)) s) =
      fun z ↦ (∑ j : Fin d, (b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
          (-((k + 1) / k) * coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z)) +
        ε * (((b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k)))) *
          Laplacian.laplacian (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) :=
    funext fun z ↦ by
      rw [hpde_w z, mul_add, ← mul_assoc _ (-((k + 1) / k)), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
  rw [hrew, integral_add (integrable_finsetSum _ fun j _ ↦ hterm_conv_int j) hterm_diff_int,
    integral_finsetSum (s := Finset.univ) (f := fun j z ↦
      (b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
        B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
        (-((k + 1) / k) * coordPartial j (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z))
      fun j _ ↦ hterm_conv_int j,
    integral_const_mul]
  have hconv_sum : ∑ j : Fin d, ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
        B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
        (-((k + 1) / k) * coordPartial j (fun u ↦
          B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z) ≤
      (d : ℝ) * (k + 1) * M₀ * (M₁ + 1) *
        ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := by
    have hcongr_int : (∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| *
          (M₁ + 1)) =
        ∫ z, (M₁ + 1) * (vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|) :=
      integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    calc ∑ j : Fin d, ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * smoothSign δ (
          B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) *
          (-((k + 1) / k) * coordPartial j (fun u ↦
            B_scalar k (Vsol (u + y) s ^ (1 / k)) - B_scalar k (Vsol u s ^ (1 / k))) z)
        ≤ ∑ _j : Fin d, (k + 1) * M₀ * ∫ z, vartheta z *
            |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| * (M₁ + 1) :=
          Finset.sum_le_sum fun j _ ↦ hconv_j j
      _ = (d : ℝ) * ((k + 1) * M₀ * ∫ z, (M₁ + 1) *
            (vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcongr_int]
      _ = (d : ℝ) * (k + 1) * M₀ * (M₁ + 1) *
            ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| := by
          rw [integral_const_mul]; ring
  dsimp only [contrCG]; linarith [hconv_sum, hdiff_le]

private lemma continuous_w_slice {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol) (y : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun z ↦ Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)) := by
  have hW : Continuous (fun z ↦ Vsol z s ^ (1 / k)) :=
    (contDiff_rpow_pos ((hsol.2.1 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      (fun z ↦ hsol.2.2.2.2.1 z s hs) (1 / k)).continuous
  exact (hW.comp (continuous_id.add continuous_const)).sub hW

private lemma continuous_q_slice {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol) (y : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun z ↦
      B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))) := by
  have hW_cd : ContDiff ℝ 1 (fun z ↦ Vsol z s ^ (1 / k)) :=
    contDiff_rpow_pos ((hsol.2.1 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      (fun z ↦ hsol.2.2.2.2.1 z s hs) (1 / k)
  have hposW : ∀ z, 0 < Vsol z s ^ (1 / k) := fun z ↦
    Real.rpow_pos_of_pos (hsol.2.2.2.2.1 z s hs) _
  have hB : Continuous (fun z ↦ B_scalar k (Vsol z s ^ (1 / k))) := by
    simp_rw [B_scalar_apply]
    exact (contDiff_const.mul (contDiff_rpow_pos hW_cd hposW (k + 1))).continuous
  exact (hB.comp (continuous_id.add continuous_const)).sub hB

private lemma continuous_wt_slice {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_Vt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (y : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun z ↦ deriv (fun u ↦ Vsol (z + y) u ^ (1 / k) - Vsol z u ^ (1 / k)) s) := by
  have hW_dt : ∀ z, HasDerivAt (fun u ↦ Vsol z u ^ (1 / k))
      ((1 / k) * Vsol z s ^ (1 / k - 1) * deriv (fun u ↦ Vsol z u) s) s := fun z ↦
    (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hsol.2.2.2.2.1 z s hs).ne')).comp s
      (hsol.2.2.2.1 z s hs).hasDerivAt
  have hV_s : Continuous (fun z ↦ Vsol z s) :=
    ((hsol.2.1 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous
  have hVt_s : Continuous (fun z ↦ deriv (fun u ↦ Vsol z u) s) :=
    continuousOn_univ.mp (hcont_Vt.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z _ ↦ ⟨hs, mem_univ _⟩)
  have hWt_s : Continuous (fun z ↦ deriv (fun u ↦ Vsol z u ^ (1 / k)) s) := by
    have heq : (fun z ↦ deriv (fun u ↦ Vsol z u ^ (1 / k)) s) =
        fun z ↦ (1 / k) * Vsol z s ^ (1 / k - 1) * deriv (fun u ↦ Vsol z u) s :=
      funext fun z ↦ (hW_dt z).deriv
    rw [heq]
    exact (continuous_const.mul (hV_s.rpow_const fun z ↦
      Or.inl (hsol.2.2.2.2.1 z s hs).ne')).mul hVt_s
  have heq : (fun z ↦ deriv (fun u ↦ Vsol (z + y) u ^ (1 / k) - Vsol z u ^ (1 / k)) s) =
      fun z ↦ deriv (fun u ↦ Vsol (z + y) u ^ (1 / k)) s -
        deriv (fun u ↦ Vsol z u ^ (1 / k)) s := funext fun z ↦ by
    rw [((hW_dt (z + y)).fun_sub (hW_dt z)).deriv, (hW_dt (z + y)).deriv, (hW_dt z).deriv]
  rw [heq]
  exact (hWt_s.comp (continuous_id.add continuous_const)).sub hWt_s

private lemma abs_wDiff_le {d : ℕ} {ε k T M₀ : ℝ} (hk : 0 < k)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, Vsol x t ≤ M₀)
    {y z : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : s ∈ Icc 0 T) :
    |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)| ≤ 2 * (M₀ ^ (1 / k)) :=
  (abs_sub _ _).trans <| by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hsol.2.2.2.2.1 (z + y) s hs) _),
      abs_of_pos (Real.rpow_pos_of_pos (hsol.2.2.2.2.1 z s hs) _)]
    have h1 : Vsol (z + y) s ^ (1 / k) ≤ M₀ ^ (1 / k) :=
      Real.rpow_le_rpow (hsol.2.2.2.2.1 _ s hs).le (hbounds _ s hs) (by positivity)
    have h2 : Vsol z s ^ (1 / k) ≤ M₀ ^ (1 / k) :=
      Real.rpow_le_rpow (hsol.2.2.2.2.1 _ s hs).le (hbounds _ s hs) (by positivity)
    linarith

private lemma continuousOn_vartheta_w {d : ℕ} {ε k T M₀ : ℝ} (hk : 0 < k)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, Vsol x t ≤ M₀)
    (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s ↦ ∫ z, vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)
      (Icc 0 T) := by
  refine continuousOn_of_dominated
    (F := fun s z ↦ vartheta z * |Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)|)
    (bound := fun z ↦ (2 * (M₀ ^ (1 / k))) * vartheta z) ?_ ?_ (integrable_vartheta.const_mul _) ?_
  · intro s hs
    exact (contDiff_vartheta.continuous.mul (continuous_w_slice hsol y hs).abs).aestronglyMeasurable
  · intro s hs
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (vartheta_pos z).le (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (abs_wDiff_le hk hsol hbounds hs)
      (vartheta_pos z).le).trans_eq (mul_comm _ _)
  · refine ae_of_all _ fun z ↦ ?_
    have hz_W : ContinuousOn (fun s ↦ Vsol z s ^ (1 / k)) (Icc 0 T) :=
      (hsol.2.2.1 z).rpow_const fun s hs ↦ Or.inl (hsol.2.2.2.2.1 z s hs).ne'
    have hzy_W : ContinuousOn (fun s ↦ Vsol (z + y) s ^ (1 / k)) (Icc 0 T) :=
      (hsol.2.2.1 (z + y)).rpow_const fun s hs ↦ Or.inl (hsol.2.2.2.2.1 (z + y) s hs).ne'
    exact continuousOn_const.mul (hzy_W.sub hz_W).abs

private lemma continuousOn_w_prod {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ)) (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Vsol (p.2 + y) p.1 ^ (1 / k) - Vsol p.2 p.1 ^ (1 / k)) (Icc 0 T ×ˢ univ) := by
  have hW : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1 ^ (1 / k))
      (Icc 0 T ×ˢ univ) :=
    hcont_V.rpow_const fun p hp ↦ Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne'
  have hW_shift : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol (p.2 + y) p.1 ^ (1 / k)) (Icc 0 T ×ˢ univ) :=
    hW.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  exact hW_shift.sub hW

private lemma continuousOn_q_prod {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ)) (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      B_scalar k (Vsol (p.2 + y) p.1 ^ (1 / k)) - B_scalar k (Vsol p.2 p.1 ^ (1 / k)))
      (Icc 0 T ×ˢ univ) := by
  have hW : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1 ^ (1 / k))
      (Icc 0 T ×ˢ univ) :=
    hcont_V.rpow_const fun p hp ↦ Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne'
  have hB : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      B_scalar k (Vsol p.2 p.1 ^ (1 / k))) (Icc 0 T ×ˢ univ) := by
    simp_rw [B_scalar_apply]
    exact continuousOn_const.mul (hW.rpow_const fun p hp ↦
      Or.inl (Real.rpow_pos_of_pos (hsol.2.2.2.2.1 p.2 p.1 hp.1) _).ne')
  have hB_shift : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      B_scalar k (Vsol (p.2 + y) p.1 ^ (1 / k))) (Icc 0 T ×ˢ univ) :=
    hB.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  exact hB_shift.sub hB

private lemma continuousOn_wt_prod {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hcont_Vt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun u ↦ Vsol (p.2 + y) u ^ (1 / k) - Vsol p.2 u ^ (1 / k)) p.1)
      (Icc 0 T ×ˢ univ) := by
  have hW_dt : ∀ z, ∀ s ∈ Icc 0 T,
      HasDerivAt (fun u ↦ Vsol z u ^ (1 / k))
        ((1 / k) * Vsol z s ^ (1 / k - 1) * deriv (fun u ↦ Vsol z u) s) s := fun z s hs ↦
    (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hsol.2.2.2.2.1 z s hs).ne')).comp s
      (hsol.2.2.2.1 z s hs).hasDerivAt
  have hWt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun u ↦ Vsol p.2 u ^ (1 / k)) p.1) (Icc 0 T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ fun p hp ↦ (hW_dt p.2 p.1 hp.1).deriv
    have hVp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1 ^ (1 / k - 1))
        (Icc 0 T ×ˢ univ) :=
      hcont_V.rpow_const fun p hp ↦ Or.inl (hsol.2.2.2.2.1 p.2 p.1 hp.1).ne'
    exact (continuousOn_const.mul hVp).mul hcont_Vt
  have hshift : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun u ↦ Vsol (p.2 + y) u ^ (1 / k)) p.1) (Icc 0 T ×ˢ univ) :=
    hWt.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  refine ContinuousOn.congr (hshift.sub hWt) fun p hp ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [((hW_dt (p.2 + y) p.1 hp.1).fun_sub (hW_dt p.2 p.1 hp.1)).deriv,
    (hW_dt (p.2 + y) p.1 hp.1).deriv, (hW_dt p.2 p.1 hp.1).deriv]

private def ckWDiff {d : ℕ} (k : ℝ) (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  Vsol (z + y) s ^ (1 / k) - Vsol z s ^ (1 / k)

private def ckQDiff {d : ℕ} (k : ℝ) (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  B_scalar k (Vsol (z + y) s ^ (1 / k)) - B_scalar k (Vsol z s ^ (1 / k))

private def ckEnergy {d : ℕ} (k : ℝ) (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∫ z, vartheta z * |ckWDiff k Vsol y z s|

private def ckSliceIntegrand {d : ℕ}
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (k R δ : ℝ) (Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (b₀ (R⁻¹ • z) * vartheta z) *
    smoothSign δ (ckQDiff k Vsol y z s) *
    deriv (ckWDiff k Vsol y z) s

private lemma vartheta_slice_delta_ck {d : ℕ} {k T ε m₀ M₀ M₁ M₂ : ℝ}
    (hk : 0 < k) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hε : ε ∈ Ioc 0 1)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hbdM₁ : ∀ j : Fin d, ∀ z, |coordPartial j b₀ z| ≤ M₁)
    (hbdM₂ : ∀ j : Fin d, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ M₂)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀)
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 1 ≤ R)
    {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ z, ckSliceIntegrand b₀ k R δ Vsol y s z ≤ contrCG d k M₀ M₁ M₂ * ckEnergy k Vsol y s := by
  dsimp only [ckSliceIntegrand, ckQDiff, ckWDiff, ckEnergy]
  exact vartheta_slice_delta hk hm₀ hm₀M₀ hε hM₁ hM₂ b₀ hbdM₁ hbdM₂ hsol hbounds y hR hδ hs

private lemma continuous_ckWDiff_slice {d : ℕ} {ε k T : ℝ}
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol) (y : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    Continuous (fun z ↦ ckWDiff k Vsol y z s) := by
  dsimp only [ckWDiff]
  exact continuous_w_slice hsol y hs

private lemma abs_ckWDiff_le {d : ℕ} {ε k T M₀ : ℝ} (hk : 0 < k)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, Vsol x t ≤ M₀)
    {y z : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : s ∈ Icc 0 T) :
    |ckWDiff k Vsol y z s| ≤ 2 * (M₀ ^ (1 / k)) := by
  dsimp only [ckWDiff]
  exact abs_wDiff_le hk hsol hbounds hs

private lemma vartheta_cutoff_mollified {d : ℕ} {k T ε m₀ M₀ M₁ M₂ : ℝ}
    (hk : 0 < k) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hε : ε ∈ Ioc 0 1)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hbdM₁ : ∀ j : Fin d, ∀ z, |coordPartial j b₀ z| ≤ M₁)
    (hbdM₂ : ∀ j : Fin d, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ M₂)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hcont_Vt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀)
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : t ∈ Icc 0 T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * ∫ s in (0 : ℝ)..t,
        smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s ≤
      contrCG d k M₀ M₁ M₂ * ∫ s in (0 : ℝ)..t, ckEnergy k Vsol y s := by
  have hRpos : 0 < R := by linarith
  have hφ_cont : Continuous (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) :=
    (b₀.continuous.comp (continuous_id.const_smul R⁻¹)).mul contDiff_vartheta.continuous
  have hφ_zero := (phiR_compactSupport b₀ hRpos).1
  have hq_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ckQDiff k Vsol y p.2 p.1)
      (Icc 0 T ×ˢ univ) := continuousOn_q_prod hsol hcont_V y
  have hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (ckWDiff k Vsol y p.2) p.1) (Icc 0 T ×ˢ univ) :=
    continuousOn_wt_prod hsol hcont_V hcont_Vt y
  have h_ϑw_cont : ContinuousOn (ckEnergy k Vsol y) (Icc 0 T) :=
    continuousOn_vartheta_w hk hsol (fun x s hs ↦ (hbounds x s hs).2) y
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := ckSliceIntegrand b₀ k R δ Vsol y
  have hg_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2)
      (Icc 0 t ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        b₀ (R⁻¹ • p.2) * vartheta p.2) (Icc 0 t ×ˢ univ) :=
      (hφ_cont.comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        smoothSign δ (ckQDiff k Vsol y p.2 p.1)) (Icc 0 t ×ˢ univ) :=
      (contDiff_smoothSign hδ).continuous.comp_continuousOn
        (hq_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl))
    have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (ckWDiff k Vsol y p.2) p.1) (Icc 0 t ×ˢ univ) :=
      hwt_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)
    exact (h1.mul h2).mul h3
  have hg_supp : ∀ s ∈ Icc 0 t,
      ∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R), g s z = 0 := by
    intro s _ z hz
    dsimp only [g, ckSliceIntegrand]
    rw [hφ_zero z hz, zero_mul, zero_mul]
  have hS : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R)) :=
    isCompact_closedBall 0 (b₀.rOut * R)
  have h_lhs_cont : ContinuousOn (fun s ↦ ∫ z, g s z) (Icc 0 t) :=
    continuousOn_integral_of_compactSupport_Icc (g := g) hS hg_cont hg_supp
  have h_rhs_cont : ContinuousOn (fun s ↦ contrCG d k M₀ M₁ M₂ * ckEnergy k Vsol y s) (Icc 0 t) :=
    continuousOn_const.mul (h_ϑw_cont.mono (Icc_subset_Icc_right ht.2))
  have hint_mono : ∫ s in (0 : ℝ)..t, ∫ z, g s z ≤
      ∫ s in (0 : ℝ)..t, contrCG d k M₀ M₁ M₂ * ckEnergy k Vsol y s :=
    intervalIntegral.integral_mono_on ht.1
      (h_lhs_cont.intervalIntegrable_of_Icc ht.1) (h_rhs_cont.intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ vartheta_slice_delta_ck hk hm₀ hm₀M₀ hε hM₁ hM₂ b₀ hbdM₁ hbdM₂ hsol hbounds y
        hR hδ ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegral.integral_const_mul,
    integral_intervalIntegral_swap_Icc (g := g) ht.1 hS hg_cont hg_supp] at hint_mono
  have hpull : (fun z ↦ ∫ s in (0 : ℝ)..t, g s z) = fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) *
      ∫ s in (0 : ℝ)..t, smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s :=
    funext fun z ↦ by
      have hfn : (fun s ↦ g s z) = fun s ↦ (b₀ (R⁻¹ • z) * vartheta z) *
          (smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s) :=
        funext fun s ↦ by dsimp only [g, ckSliceIntegrand]; ring
      rw [hfn]
      exact intervalIntegral.integral_const_mul (b₀ (R⁻¹ • z) * vartheta z)
        (fun s ↦ smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)
  rw [hpull] at hint_mono
  exact hint_mono

private lemma vartheta_cutoff_Fn_integrable {d : ℕ} {k T ε : ℝ}
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_Vt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (y : EuclideanSpace ℝ (Fin d))
    (hq_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ckQDiff k Vsol y p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (ckWDiff k Vsol y p.2) p.1) (Icc 0 T ×ˢ univ))
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 T)
    {δ : ℝ} (hδ : 0 < δ) (B_wt : ℝ)
    (hwt_bd : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R),
      ∀ s ∈ Icc 0 t, |deriv (ckWDiff k Vsol y z) s| ≤ B_wt) :
    Integrable (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * ∫ s in (0 : ℝ)..t,
      smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s) volume := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (b₀.rOut * R)
  have hS : IsCompact S := isCompact_closedBall 0 (b₀.rOut * R)
  have hφ_cont : Continuous (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) :=
    (b₀.continuous.comp (continuous_id.const_smul R⁻¹)).mul contDiff_vartheta.continuous
  have hφ_zero := (phiR_compactSupport b₀ hR).1
  have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 t)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have h_int_cont : ContinuousOn (fun z ↦ ∫ s in (0 : ℝ)..t,
      smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s) S := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    refine continuousOn_of_dominated (μ := volume.restrict (Ioc 0 t))
      (F := fun z s ↦ smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)
      (bound := fun _ ↦ B_wt) ?_ ?_ (integrable_const B_wt) ?_
    · intro z _
      have hq_z : ContinuousOn (fun s : ℝ ↦ ckQDiff k Vsol y z s) (Icc 0 t) :=
        (hq_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)).comp
          (f := fun s : ℝ ↦ (s, z))
          (continuous_id.prodMk (continuous_const (y := z))).continuousOn
          fun s hs ↦ ⟨hs, mem_univ _⟩
      have h1 : ContinuousOn (fun s ↦ smoothSign δ (ckQDiff k Vsol y z s)) (Icc 0 t) :=
        (contDiff_smoothSign hδ).continuous.comp_continuousOn hq_z
      have h2 : ContinuousOn (fun s ↦ deriv (ckWDiff k Vsol y z) s) (Icc 0 t) :=
        (hwt_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)).comp
          (f := fun s : ℝ ↦ (s, z))
          (continuous_id.prodMk (continuous_const (y := z))).continuousOn
          fun s hs ↦ ⟨hs, mem_univ _⟩
      exact ((h1.mul h2).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := abs_smoothSign_le_one hδ (ckQDiff k Vsol y z s)
      have h2 := hwt_bd z hz s ⟨hs.1.le, hs.2⟩
      calc |smoothSign δ (ckQDiff k Vsol y z s)| * |deriv (ckWDiff k Vsol y z) s|
          ≤ 1 * B_wt := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = B_wt := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hqs : Continuous (fun z ↦ ckQDiff k Vsol y z s) := continuous_q_slice hsol y hsT
      have hwts : Continuous (fun z ↦ deriv (ckWDiff k Vsol y z) s) :=
        continuous_wt_slice hsol hcont_Vt y hsT
      exact (((contDiff_smoothSign hδ).continuous.comp hqs).mul hwts).continuousOn
  have hF_S : ContinuousOn (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * ∫ s in (0 : ℝ)..t,
      smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s) S :=
    hφ_cont.continuousOn.mul h_int_cont
  have hF_eq : S.indicator (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * ∫ s in (0 : ℝ)..t,
        smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s) =
      fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * ∫ s in (0 : ℝ)..t,
        smoothSign δ (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s := funext fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hφ_zero z hz, zero_mul]
  rw [← hF_eq]
  exact (hF_S.integrableOn_compact hS).integrable_indicator hS.measurableSet

private lemma vartheta_cutoff_pointwise_lim {d : ℕ} {k T ε : ℝ} (hk : 0 < k)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (y : EuclideanSpace ℝ (Fin d))
    (hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ckWDiff k Vsol y p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hq_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ckQDiff k Vsol y p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (ckWDiff k Vsol y p.2) p.1) (Icc 0 T ×ˢ univ))
    (hW_dt : ∀ z, ∀ s ∈ Icc 0 T, HasDerivAt (fun u ↦ Vsol z u ^ (1 / k))
      ((1 / k) * Vsol z s ^ (1 / k - 1) * deriv (fun u ↦ Vsol z u) s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t,
        smoothSign (1 / ((n : ℝ) + 1)) (ckQDiff k Vsol y z s) *
          deriv (ckWDiff k Vsol y z) s) atTop
      (𝓝 (|ckWDiff k Vsol y z t| - |ckWDiff k Vsol y z 0|)) := by
  have hδn : ∀ n : ℕ, 0 < (1 / ((n : ℝ) + 1)) := fun n ↦ by positivity
  have hq_z : ContinuousOn (fun s : ℝ ↦ ckQDiff k Vsol y z s) (Icc 0 t) :=
    (hq_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)).comp
      (f := fun s : ℝ ↦ (s, z))
      (continuous_id.prodMk (continuous_const (y := z))).continuousOn
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have hdt_c : ContinuousOn (fun s : ℝ ↦ deriv (ckWDiff k Vsol y z) s) (Icc 0 t) :=
    (hwt_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)).comp
      (f := fun s : ℝ ↦ (s, z))
      (continuous_id.prodMk (continuous_const (y := z))).continuousOn
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have h_lim_int : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t,
        smoothSign (1 / ((n : ℝ) + 1)) (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t,
        Real.sign (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)) := by
    have hm : ∀ n : ℕ, AEStronglyMeasurable
        (fun s ↦ smoothSign (1 / ((n : ℝ) + 1)) (ckQDiff k Vsol y z s) *
          deriv (ckWDiff k Vsol y z) s)
        (volume.restrict (Ι 0 t)) := fun n ↦ by
      rw [uIoc_of_le ht.1]
      have hqc : ContinuousOn (fun s ↦ smoothSign (1 / ((n : ℝ) + 1)) (ckQDiff k Vsol y z s))
          (Icc 0 t) :=
        (contDiff_smoothSign (hδn n)).continuous.comp_continuousOn hq_z
      exact ((hqc.mul hdt_c).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ ‖deriv (ckWDiff k Vsol y z) s‖)
      (Eventually.of_forall hm) (Eventually.of_forall fun n ↦ ?_)
      (hdt_c.norm.intervalIntegrable_of_Icc ht.1) ?_
    · refine ae_of_all _ fun s _ ↦ ?_
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_smoothSign_le_one (hδn n) (ckQDiff k Vsol y z s))
    · refine ae_of_all _ fun s _ ↦
        (tendsto_smoothSign (ckQDiff k Vsol y z s)).mul tendsto_const_nhds
  have h_sign_eq : ∫ s in (0 : ℝ)..t,
        Real.sign (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s =
      |ckWDiff k Vsol y z t| - |ckWDiff k Vsol y z 0| := by
    have hcon : EqOn
        (fun s ↦ Real.sign (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)
        (fun s ↦ Real.sign (ckWDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)
        (Icc 0 t) := fun s hs ↦ by
      have hss : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hUpos : 0 < Vsol (z + y) s ^ (1 / k) :=
        Real.rpow_pos_of_pos (hsol.2.2.2.2.1 (z + y) s hss) _
      have hZpos : 0 < Vsol z s ^ (1 / k) :=
        Real.rpow_pos_of_pos (hsol.2.2.2.2.1 z s hss) _
      dsimp only [ckQDiff, ckWDiff]
      rw [real_sign_eq_of_strictMono (strictMonoOn_B_scalar hk) hUpos hZpos]
    rw [intervalIntegral.integral_congr (uIcc_of_le ht.1 ▸ hcon)]
    have hwc : ContinuousOn (fun s : ℝ ↦ ckWDiff k Vsol y z s) (Icc 0 t) :=
      (hw_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)).comp
        (f := fun s : ℝ ↦ (s, z))
        (continuous_id.prodMk (continuous_const (y := z))).continuousOn
        fun s hs ↦ ⟨hs, mem_univ _⟩
    have hwd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (ckWDiff k Vsol y z) s := fun s hs ↦
      ((hW_dt (z + y) s ⟨hs.1, hs.2.trans ht.2⟩).fun_sub
        (hW_dt z s ⟨hs.1, hs.2.trans ht.2⟩)).differentiableAt
    exact intervalIntegral_sign_mul_deriv_eq ht.1 hwc hwd hdt_c
  exact h_sign_eq ▸ h_lim_int

private lemma vartheta_cutoff_ineq {d : ℕ} {k T ε m₀ M₀ M₁ M₂ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hε : ε ∈ Ioc 0 1)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hbdM₁ : ∀ j : Fin d, ∀ z, |coordPartial j b₀ z| ≤ M₁)
    (hbdM₂ : ∀ j : Fin d, ∀ z, |coordPartial j (coordPartial j b₀) z| ≤ M₂)
    {V₀ : EuclideanSpace ℝ (Fin d) → ℝ} {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsScalarVelocitySol ε k T V₀ Vsol)
    (hcont_V : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
      (Icc 0 T ×ˢ univ))
    (hcont_Vt : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ))
    (hbounds : ∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀)
    (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z t| ≤
      ckEnergy k Vsol y 0 + contrCG d k M₀ M₁ M₂ * ∫ s in (0 : ℝ)..t, ckEnergy k Vsol y s := by
  have hRpos : 0 < R := by linarith
  have hw_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ckWDiff k Vsol y p.2 p.1)
      (Icc 0 T ×ˢ univ) := continuousOn_w_prod hsol hcont_V y
  have hq_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ckQDiff k Vsol y p.2 p.1)
      (Icc 0 T ×ˢ univ) := continuousOn_q_prod hsol hcont_V y
  have hwt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (ckWDiff k Vsol y p.2) p.1) (Icc 0 T ×ˢ univ) :=
    continuousOn_wt_prod hsol hcont_V hcont_Vt y
  have hW_dt : ∀ z, ∀ s ∈ Icc 0 T, HasDerivAt (fun u ↦ Vsol z u ^ (1 / k))
      ((1 / k) * Vsol z s ^ (1 / k - 1) * deriv (fun u ↦ Vsol z u) s) s := fun z s hs ↦
    (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl (hsol.2.2.2.2.1 z s hs).ne')).comp s
      (hsol.2.2.2.1 z s hs).hasDerivAt
  have hφ_cont : Continuous (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) :=
    (b₀.continuous.comp (continuous_id.const_smul R⁻¹)).mul contDiff_vartheta.continuous
  have hφ_nn : ∀ z, 0 ≤ b₀ (R⁻¹ • z) * vartheta z := fun z ↦
    mul_nonneg b₀.nonneg (vartheta_pos z).le
  have hφ_le : ∀ z, b₀ (R⁻¹ • z) * vartheta z ≤ vartheta z := fun z ↦
    mul_le_of_le_one_left (vartheta_pos z).le b₀.le_one
  have hφ_zero := (phiR_compactSupport b₀ hRpos).1
  have hφ_supp : HasCompactSupport (fun z ↦ b₀ (R⁻¹ • z) * vartheta z) :=
    (phiR_compactSupport b₀ hRpos).2.mul_right
  have hS : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R)) :=
    isCompact_closedBall 0 (b₀.rOut * R)
  obtain ⟨M_wt, hM_wt⟩ := (isCompact_Icc.prod hS).bddAbove_image
    ((hwt_cont.mono (prod_mono le_rfl (subset_univ _))).norm)
  let B_wt : ℝ := max M_wt 0
  have hB_wt_nn : 0 ≤ B_wt := le_max_right _ _
  have hwt_bd : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R), ∀ s ∈ Icc 0 t,
      |deriv (ckWDiff k Vsol y z) s| ≤ B_wt := fun z hz s hs ↦ by
    have hle : ‖deriv (ckWDiff k Vsol y z) s‖ ≤ M_wt :=
      hM_wt ⟨(s, z), ⟨⟨hs.1, hs.2.trans ht.2⟩, hz⟩, rfl⟩
    have hle' : |deriv (ckWDiff k Vsol y z) s| ≤ M_wt := by simpa [Real.norm_eq_abs] using hle
    exact hle'.trans (le_max_left M_wt 0)
  let δn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδn : ∀ n : ℕ, 0 < δn n := fun n ↦ by positivity
  let F_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦
    (b₀ (R⁻¹ • z) * vartheta z) *
      ∫ s in (0 : ℝ)..t, smoothSign (δn n) (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F_n n) volume := fun n ↦
    (vartheta_cutoff_Fn_integrable b₀ hsol hcont_Vt y hq_cont hwt_cont hRpos ht (hδn n) B_wt
      hwt_bd).aestronglyMeasurable
  have hF_bd_int : Integrable (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * (B_wt * t)) :=
    (hφ_cont.mul continuous_const).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hF_bd : ∀ n : ℕ, ∀ᵐ z ∂volume,
      ‖F_n n z‖ ≤ (b₀ (R⁻¹ • z) * vartheta z) * (B_wt * t) := fun n ↦
    ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (b₀.rOut * R)
      · dsimp only [F_n]
        rw [norm_mul, Real.norm_of_nonneg (hφ_nn z)]
        refine mul_le_mul_of_nonneg_left ?_ (hφ_nn z)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (f := fun s ↦ smoothSign (δn n) (ckQDiff k Vsol y z s) * deriv (ckWDiff k Vsol y z) s)
          (C := B_wt) fun s hs ↦ by
            rw [uIoc_of_le ht.1] at hs
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            have h1 := abs_smoothSign_le_one (hδn n) (ckQDiff k Vsol y z s)
            have h2 := hwt_bd z hz s ⟨hs.1.le, hs.2⟩
            calc |smoothSign (δn n) (ckQDiff k Vsol y z s)| * |deriv (ckWDiff k Vsol y z) s|
                ≤ 1 * B_wt := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = B_wt := one_mul _
        simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, sub_zero] using hnorm
      · dsimp only [F_n]; rw [hφ_zero z hz, zero_mul, norm_zero, zero_mul]
  have hF_lim : ∀ᵐ z ∂volume, Tendsto (fun n ↦ F_n n z) atTop
      (𝓝 ((b₀ (R⁻¹ • z) * vartheta z) * (|ckWDiff k Vsol y z t| - |ckWDiff k Vsol y z 0|))) :=
    ae_of_all _ fun z ↦
      tendsto_const_nhds.mul
        (vartheta_cutoff_pointwise_lim hk hsol y hw_cont hq_cont hwt_cont hW_dt ht z)
  have h_int_lim := tendsto_integral_of_dominated_convergence
    (bound := fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * (B_wt * t))
    hF_meas hF_bd_int hF_bd hF_lim
  have h_le_diff : ∫ z, (b₀ (R⁻¹ • z) * vartheta z) *
        (|ckWDiff k Vsol y z t| - |ckWDiff k Vsol y z 0|) ≤
      contrCG d k M₀ M₁ M₂ * ∫ s in (0 : ℝ)..t, ckEnergy k Vsol y s :=
    le_of_tendsto h_int_lim (Eventually.of_forall fun n ↦
      vartheta_cutoff_mollified hk hm₀ hm₀M₀ hε hM₁ hM₂ b₀ hbdM₁ hbdM₂ hsol hcont_V hcont_Vt
        hbounds y hR ht (hδn n))
  have hφ_int_t : Integrable (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z t|) :=
    (hφ_cont.mul (continuous_ckWDiff_slice hsol y ht).abs).integrable_of_hasCompactSupport
      hφ_supp.mul_right
  have hφ_int_0 : Integrable (fun z ↦ (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z 0|) :=
    (hφ_cont.mul
      (continuous_ckWDiff_slice hsol y ⟨le_rfl, hT.le⟩).abs).integrable_of_hasCompactSupport
      hφ_supp.mul_right
  have hϑ_int_0 : Integrable (fun z ↦ vartheta z * |ckWDiff k Vsol y z 0|) := by
    refine (integrable_vartheta.const_mul (2 * (M₀ ^ (1 / k)))).mono' ?_ ?_
    · exact (contDiff_vartheta.continuous.mul
        (continuous_ckWDiff_slice hsol y ⟨le_rfl, hT.le⟩).abs).aestronglyMeasurable
    · refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (vartheta_pos z).le (abs_nonneg _))]
      have hmw := abs_ckWDiff_le hk hsol (fun x u hu ↦ (hbounds x u hu).2) (y := y) (z := z)
        ⟨le_rfl, hT.le⟩
      exact (mul_le_mul_of_nonneg_left hmw (vartheta_pos z).le).trans_eq (mul_comm _ _)
  have h_sub : ∫ z, (b₀ (R⁻¹ • z) * vartheta z) *
        (|ckWDiff k Vsol y z t| - |ckWDiff k Vsol y z 0|) =
      (∫ z, (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z t|) -
        ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z 0| := by
    rw [← integral_sub hφ_int_t hφ_int_0]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have h0_le : ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z 0| ≤
      ckEnergy k Vsol y 0 :=
    integral_mono hφ_int_0 hϑ_int_0 fun z ↦ mul_le_mul_of_nonneg_right (hφ_le z) (abs_nonneg _)
  calc ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z t|
      = (∫ z, (b₀ (R⁻¹ • z) * vartheta z) *
          (|ckWDiff k Vsol y z t| - |ckWDiff k Vsol y z 0|)) +
          ∫ z, (b₀ (R⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z 0| := by linarith [h_sub]
    _ ≤ (contrCG d k M₀ M₁ M₂ * ∫ s in (0 : ℝ)..t, ckEnergy k Vsol y s) + ckEnergy k Vsol y 0 :=
        add_le_add h_le_diff h0_le
    _ = ckEnergy k Vsol y 0 + contrCG d k M₀ M₁ M₂ * ∫ s in (0 : ℝ)..t, ckEnergy k Vsol y s :=
        add_comm _ _

end ContractionProof

/-- **Carrillo–Kruzhkov `L¹(ϑ)` spatial translation contraction `(4.11)`**: uniformly for
`ε ∈ (0, 1]`, `t ∈ [0, T]`, and `y ∈ ℝ^d`,
`∫ |W^ε(x + y, t) - W^ε(x, t)| ϑ(x) dx ≤ e^{C_G t} ∫ |W₀^ε(x + y) - W₀^ε(x)| ϑ(x) dx`. -/
theorem vartheta_translation_bound {d : ℕ} {k T m₀ M₀ : ℝ}
    (hk : 0 < k) (hT : 0 < T) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧
      ∀ {ε : ℝ}, ε ∈ Ioc 0 1 → ∀ {V₀ : EuclideanSpace ℝ (Fin d) → ℝ}
        {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ},
        IsScalarVelocitySol ε k T V₀ Vsol →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Vsol p.2 p.1)
          (Icc 0 T ×ˢ univ) →
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          deriv (fun s ↦ Vsol p.2 s) p.1) (Icc 0 T ×ˢ univ) →
        (∀ x, ∀ t ∈ Icc 0 T, m₀ ≤ Vsol x t ∧ Vsol x t ≤ M₀) →
        ∀ (y : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Icc 0 T,
          ∫ x, |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x ≤
            Real.exp (C_G * t) *
              ∫ x, |V₀ (x + y) ^ (1 / k) - V₀ x ^ (1 / k)| * vartheta x := by
  obtain ⟨b₀, hb₀_in, -⟩ := exists_stdBump d
  obtain ⟨M₁, hM₁, hbdM₁⟩ := bump_deriv_bound b₀
  obtain ⟨M₂, hM₂, hbdM₂⟩ := bump_deriv2_bound b₀
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀ hm₀M₀
  have hCG_nn : 0 ≤ contrCG d k M₀ M₁ M₂ := contrCG_nonneg d hk hM₀_pos hM₁ hM₂
  refine ⟨contrCG d k M₀ M₁ M₂, hCG_nn, ?_⟩
  intro ε hε V₀ Vsol hsol hcont_V hcont_Vt hbounds y
  have hM_w : ∀ z, ∀ s ∈ Icc 0 T,
      |ckWDiff k Vsol y z s| ≤ 2 * (M₀ ^ (1 / k)) := fun z s hs ↦
    abs_wDiff_le hk hsol (fun x u hu ↦ (hbounds x u hu).2) hs
  have h_ϑw_cont : ContinuousOn (ckEnergy k Vsol y) (Icc 0 T) :=
    continuousOn_vartheta_w hk hsol (fun x s hs ↦ (hbounds x s hs).2) y
  have hϑ_ineq : ∀ t ∈ Icc 0 T,
      ckEnergy k Vsol y t ≤
        ckEnergy k Vsol y 0 + contrCG d k M₀ M₁ M₂ * ∫ s in (0 : ℝ)..t, ckEnergy k Vsol y s := by
    intro t ht
    let Rn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let ψn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun n z ↦ (b₀ ((Rn n)⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z t|
    have hRn : ∀ n : ℕ, 1 ≤ Rn n := fun n ↦ by simp [Rn]
    have hw_t_cont : Continuous (fun z ↦ |ckWDiff k Vsol y z t|) :=
      (continuous_w_slice hsol y ht).abs
    have hψ_meas : ∀ n : ℕ, AEStronglyMeasurable (ψn n) volume := fun n ↦ by
      have hb_cont : Continuous (fun z ↦ b₀ ((Rn n)⁻¹ • z)) :=
        b₀.continuous.comp (continuous_id.const_smul (Rn n)⁻¹)
      exact ((hb_cont.mul contDiff_vartheta.continuous).mul hw_t_cont).aestronglyMeasurable
    have hψ_bd : ∀ n : ℕ, ∀ᵐ z ∂volume, ‖ψn n z‖ ≤ (2 * (M₀ ^ (1 / k))) * vartheta z := fun n ↦
      ae_of_all _ fun z ↦ by
        have hnn : 0 ≤ ψn n z := mul_nonneg (mul_nonneg b₀.nonneg (vartheta_pos z).le)
          (abs_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        calc (b₀ ((Rn n)⁻¹ • z) * vartheta z) * |ckWDiff k Vsol y z t|
            ≤ (1 * vartheta z) * (2 * (M₀ ^ (1 / k))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right b₀.le_one (vartheta_pos z).le)
                (hM_w z t ht) (abs_nonneg _) (mul_nonneg zero_le_one (vartheta_pos z).le)
          _ = (2 * (M₀ ^ (1 / k))) * vartheta z := by ring
    have hψ_lim : ∀ᵐ z ∂volume,
        Tendsto (fun n ↦ ψn n z) atTop (𝓝 (vartheta z * |ckWDiff k Vsol y z t|)) :=
      ae_of_all _ fun z ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
        have hev : ∀ᶠ n in atTop, ψn n z = vartheta z * |ckWDiff k Vsol y z t| := by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hRn_pos : 0 < Rn n := by positivity
          have hle : ‖(Rn n)⁻¹ • z‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRn_pos.le), ← div_eq_inv_mul,
              div_le_one hRn_pos]
            have hn' : ‖z‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
            dsimp only [Rn]; linarith
          have hb1 : b₀ ((Rn n)⁻¹ • z) = 1 :=
            b₀.one_of_mem_closedBall (by simpa [hb₀_in, mem_closedBall_zero_iff] using hle)
          dsimp only [ψn]; rw [hb1, one_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have h_lim := tendsto_integral_of_dominated_convergence
      (bound := fun z ↦ (2 * (M₀ ^ (1 / k))) * vartheta z)
      hψ_meas (integrable_vartheta.const_mul _) hψ_bd hψ_lim
    exact le_of_tendsto h_lim (Eventually.of_forall fun n ↦
      vartheta_cutoff_ineq hk hT hm₀ hm₀M₀ hε hM₁ hM₂ b₀ hbdM₁ hbdM₂ hsol hcont_V hcont_Vt
        hbounds y (hRn n) ht)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [mul_zero, Real.exp_zero, one_mul]
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only; rw [hsol.1 (x + y), hsol.1 x]
  · have hm : AEStronglyMeasurable (ckEnergy k Vsol y) (volume.restrict (Ioc 0 T)) :=
      (h_ϑw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hnn : ∀ s ∈ Ioc 0 T, 0 ≤ ckEnergy k Vsol y s := fun s _ ↦
      integral_nonneg fun z ↦ mul_nonneg (vartheta_pos z).le (abs_nonneg _)
    have hbdd : ∀ s ∈ Ioc 0 T,
        ckEnergy k Vsol y s ≤ (2 * (M₀ ^ (1 / k))) * ∫ z, vartheta z := fun s hs ↦ by
      dsimp only [ckEnergy]
      rw [← integral_const_mul]
      refine integral_mono ?_ (integrable_vartheta.const_mul _) fun z ↦ ?_
      · refine (integrable_vartheta.const_mul (2 * (M₀ ^ (1 / k)))).mono'
            ?_ (ae_of_all _ fun z ↦ ?_)
        · exact (contDiff_vartheta.continuous.mul
            (continuous_w_slice hsol y (Ioc_subset_Icc_self hs)).abs).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (vartheta_pos z).le (abs_nonneg _))]
          exact (mul_le_mul_of_nonneg_left (hM_w z s (Ioc_subset_Icc_self hs))
            (vartheta_pos z).le).trans_eq (mul_comm _ _)
      · exact (mul_le_mul_of_nonneg_left (hM_w z s (Ioc_subset_Icc_self hs))
          (vartheta_pos z).le).trans_eq (mul_comm _ _)
    have hineq : ∀ s ∈ Ioc 0 T, ckEnergy k Vsol y s ≤
        ckEnergy k Vsol y 0 + contrCG d k M₀ M₁ M₂ * ∫ r in Ioo 0 s, ckEnergy k Vsol y r := by
      intro s hs
      have h1 := hϑ_ineq s (Ioc_subset_Icc_self hs)
      rwa [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo] at h1
    have hgr := ProbabilityTheory.gronwall_linear_Ioc
      (T := T)
      (C₀ := ckEnergy k Vsol y 0)
      (K := contrCG d k M₀ M₁ M₂)
      (M := (2 * (M₀ ^ (1 / k))) * ∫ z, vartheta z)
      (h := ckEnergy k Vsol y)
      (integral_nonneg fun z ↦ mul_nonneg (vartheta_pos z).le (abs_nonneg _))
      hCG_nn hm hnn hbdd hineq t ⟨ht0, ht.2⟩
    have hlhs : ∫ x, |Vsol (x + y) t ^ (1 / k) - Vsol x t ^ (1 / k)| * vartheta x =
        ckEnergy k Vsol y t :=
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hrhs : ∫ x, |V₀ (x + y) ^ (1 / k) - V₀ x ^ (1 / k)| * vartheta x =
        ckEnergy k Vsol y 0 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [ckWDiff]; rw [hsol.1 (x + y), hsol.1 x, mul_comm])
    rw [hlhs, hrhs]
    exact hgr.trans_eq (mul_comm _ _)

end Papers.arxiv_2609_13989
