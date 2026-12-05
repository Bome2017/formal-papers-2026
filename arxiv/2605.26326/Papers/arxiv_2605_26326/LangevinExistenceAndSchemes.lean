module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehad Alzabut, "Dynamic-memory fractional
   calculus via generator-based memory construction: operational theory, semigroup structure,
   and applications", arXiv:2605.26326v1, https://arxiv.org/abs/2605.26326v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2605_26326.LangevinSystem

import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2605_26326.CalculusAndLimits
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Nonlinear Dynamic-Memory Fractional Langevin System: Existence, Schemes, and Recovery

Formalizes Sections 4.2–4.4 of Alzabut (`arXiv:2605.26326`) under standard Lean axioms:
Banach contraction and Schauder fixed-point existence and uniqueness theorems for the nonlinear
dynamic-memory fractional Langevin system ($\mathcal{DMFLS}$), sharpness counterexamples for the
smallness and $2L$ contraction hypotheses, a concrete 2D tempered-kernel instantiation, the
Adams–Bashforth–Moulton predictor–corrector discretization, and classical, tempered, and
Mittag–Leffler/Prabhakar kernel recoveries.

## Main declarations

- `langevinCMap`, `continuous_langevinCMap`, `isCompact_closure_image_langevinCMap`: bundled
  operator $\mathbb{T}$ on $C([0, \mathcal{T}], \mathbb{R}^d)$, continuity, and Arzelà–Ascoli
  relative compactness.
- `contractingWith_langevinCMap`, `existsUnique_langevinCMap_fixedPt`,
  `langevin_sol_unique_of_contraction`: Banach contraction existence and uniqueness under the
  corrected $2L$ Lipschitz factor.
- `exists_mildLangevinSol_schauder`, `exists_mildLangevinSol_lipschitz`: existence of mild
  solutions via Schauder's fixed-point theorem under linear-growth and Lipschitz conditions.
- `not_exists_mildLangevinSol_without_smallness`,
  `not_exists_classicalLangevinSol_without_smallness`, `exists_two_mildLangevinSol_of_one_mul_L`,
  `existsUnique_mildLangevinSol_tempered_example`: sharpness counterexamples and concrete 2D
  tempered-kernel instantiation.
- `langevinGridStep`, `langevinGridPoint`, `langevinDiscreteRhs`, `langevinPredictorStep`,
  `langevinCorrectorStep`, `langevinCorrectorStep_eq_predictorStep`: predictor–corrector scheme.
- `langevinOp_rlKernel_eq`, `isClassicalLangevinSol_rlKernel_iff`, `langevinOp_temperedKernel_eq`,
  `mlKernel`, `twoParamMittagLeffler_kernel_eq`, `prabhakarKernel`, `isDMK_prabhakarKernel`,
  `not_isDMK_mlKernel`: special-case kernel recoveries and Laplace-domain analysis.

## Source correspondence (`dynamic_memory_fractional_derivative.tex`)

- Section 4.2 (lines 2769–2918): `langevinCMap`, `existsUnique_langevinCMap_fixedPt`,
  `langevin_sol_unique_of_contraction`, `exists_mildLangevinSol_schauder`,
  `exists_mildLangevinSol_lipschitz`.
- Section 4.3 (lines 2952–3038): `langevinGridStep`, `langevinGridPoint`, `langevinDiscreteRhs`,
  `langevinPredictorStep`, `langevinCorrectorStep`.
- Section 4.4 (lines 3072–3177): `langevinOp_rlKernel_eq`, `langevinOp_temperedKernel_eq`,
  `mlKernel`, `twoParamMittagLeffler_kernel_eq`, `prabhakarKernel`, `isDMK_prabhakarKernel`,
  `not_isDMK_mlKernel`.

## Formalization notes

See `README.md#formalization-notes` for the contraction factor $2L$
(`exists_two_mildLangevinSol_of_one_mul_L`), the self-mapping norm bound required in Schauder
existence (`not_exists_mildLangevinSol_without_smallness`), and the Prabhakar vs. two-parameter
Mittag–Leffler Laplace generator identity (`not_isDMK_mlKernel`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2605_26326

noncomputable section

section LocalHelpers

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : ↥(Icc (0 : ℝ) T) :=
  ⟨max 0 (min T t), ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩

private lemma clampIcc_of_mem {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) :
    (clampIcc hT t : ℝ) = t := by simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private def extendIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) (t : ℝ) : E := x (clampIcc hT t)

private lemma continuous_extendIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) : Continuous (extendIcc hT x) :=
  x.continuous.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)

private lemma extendIcc_of_mem {E : Type*} [TopologicalSpace E] {T t : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) (ht : t ∈ Icc (0 : ℝ) T) : extendIcc hT x t = x ⟨t, ht⟩ := by
  dsimp [extendIcc]; congr 1; exact Subtype.ext (clampIcc_of_mem hT ht)

private lemma norm_extendIcc_le {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) (t : ℝ) : ‖extendIcc hT x t‖ ≤ ‖x‖ := by
  have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact x.norm_coe_le_norm (clampIcc hT t)

private lemma integral_comp_sub_left_Ioo_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) {t : ℝ} (ht0 : 0 ≤ t) :
    (∫ s in Ioo 0 t, f (t - s)) = ∫ z in Ioo 0 t, f z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0, ← intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_comp_sub_left f t, sub_self, sub_zero]

private lemma dmfi_sub_of_continuousOn_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {x y : ℝ → E} {T t : ℝ} (hψ : IntegrableOn ψ (Ioo 0 T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    dmfi ψ (x - y) t = dmfi ψ x t - dmfi ψ y t := by
  rw [show x - y = x + (-y) from sub_eq_add_neg x y,
    dmfi_add_of_continuousOn hψ hx hy.neg ht, dmfi_neg, sub_eq_add_neg]

end LocalHelpers

/-! ### 1. Fixed-Point Existence, Uniqueness, and Sharpness Counterexamples -/

section FixedPointTheory

private lemma norm_dmfiCMap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    {u : C(↥(Icc (0 : ℝ) T), E)} (hM0 : 0 ≤ M) (hM : ∀ t : ↥(Icc (0 : ℝ) T), ‖u t‖ ≤ M) :
    ‖dmfiCMap hT hψ u‖ ≤ (∫ s in Ioo 0 T, ‖ψ s‖) * M := by
  have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (ContinuousMap.norm_le _ (mul_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) hM0)).mpr fun t ↦ ?_
  rw [dmfiCMap_apply]
  exact norm_dmfi_le hψ hM0 (fun s _ ↦ by split_ifs; exacts [hM _, norm_zero.le.trans hM0]) t.2

private lemma norm_dmfiCMap_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (u v : C(↥(Icc (0 : ℝ) T), E)) :
    ‖dmfiCMap hT hψ u - dmfiCMap hT hψ v‖ ≤ (∫ s in Ioo 0 T, ‖ψ s‖) * ‖u - v‖ := by
  have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (ContinuousMap.norm_le _ (mul_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) (norm_nonneg _))).mpr fun t ↦ ?_
  rw [ContinuousMap.coe_sub, Pi.sub_apply, dmfiCMap_apply, dmfiCMap_apply]
  have hu : dmfi ψ (fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then u ⟨s, hs⟩ else 0) t.1 =
      dmfi ψ (extendIcc hT u) t.1 :=
    dmfi_congr ψ fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      split_ifs; exact (extendIcc_of_mem hT u hs').symm
  have hv : dmfi ψ (fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then v ⟨s, hs⟩ else 0) t.1 =
      dmfi ψ (extendIcc hT v) t.1 :=
    dmfi_congr ψ fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      split_ifs; exact (extendIcc_of_mem hT v hs').symm
  rw [hu, hv, ← dmfi_sub_of_continuousOn_local hψ (continuous_extendIcc hT u).continuousOn
    (continuous_extendIcc hT v).continuousOn t.2]
  exact norm_dmfi_le hψ (norm_nonneg _)
    (fun s _ ↦ by simpa [extendIcc, Pi.sub_apply] using norm_extendIcc_le hT (u - v) s) t.2

section FixedPointBundle

variable {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
  (hΨβ : IntegrableOn (Ψ P.β) (Ioo 0 P.T))
  (hΨαβ : IntegrableOn (Ψ (P.α + P.β)) (Ioo 0 P.T))
  (hlam : ContinuousOn P.lam (Icc 0 P.T))
  (hσ : ContinuousOn P.σ (Icc 0 P.T)) (hσ_maps : MapsTo P.σ (Icc 0 P.T) (Icc 0 P.T))
  (hF : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    P.F q.1 q.2.1 q.2.2) (Icc 0 P.T ×ˢ univ))
  (h_ic : P.x₁ = 0 ∨ ContinuousOn (Ψ P.β) (Icc 0 P.T))

private def σCMap : C(↥(Icc (0 : ℝ) P.T), ↥(Icc (0 : ℝ) P.T)) :=
  ⟨fun t ↦ ⟨P.σ t.1, hσ_maps t.2⟩,
    (hσ.comp_continuous continuous_subtype_val fun t ↦ t.2).subtype_mk _⟩

private def lamCMap (x : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) :
    C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ P.lam t.1 • x t,
    (hlam.comp_continuous continuous_subtype_val fun t ↦ t.2).smul x.continuous⟩

private def rhsCMap (x : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) :
    C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ P.A.toEuclideanLin (x t) + P.B.toEuclideanLin (x (σCMap P hσ hσ_maps t)) +
      P.F t.1 (x t) (x (σCMap P hσ hσ_maps t)),
    ((P.A.toEuclideanLin.toContinuousLinearMap.continuous.comp x.continuous).add
      (P.B.toEuclideanLin.toContinuousLinearMap.continuous.comp
        (x.continuous.comp (σCMap P hσ hσ_maps).continuous))).add
      (hF.comp_continuous (continuous_subtype_val.prodMk
        (x.continuous.prodMk (x.continuous.comp (σCMap P hσ hσ_maps).continuous)))
        fun t ↦ ⟨t.2, mem_univ _⟩)⟩

private def icCMap : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ Ψ P.β t.1 • P.x₁, by
    rcases h_ic with hx1 | hc
    · simp only [hx1, smul_zero]; exact continuous_const
    · exact (hc.comp_continuous continuous_subtype_val fun t ↦ t.2).smul continuous_const⟩

private lemma norm_lamCMap_sub_le {C_lam : ℝ} (hC_lam : 0 ≤ C_lam)
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (x y : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) :
    ‖lamCMap P hlam x - lamCMap P hlam y‖ ≤ C_lam * ‖x - y‖ := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine (ContinuousMap.norm_le _ (mul_nonneg hC_lam (norm_nonneg _))).mpr fun t ↦ ?_
  have h1 : (lamCMap P hlam x - lamCMap P hlam y) t = P.lam t.1 • (x - y) t := by
    simp [lamCMap, smul_sub]
  rw [h1, norm_smul]
  exact mul_le_mul (hlam_bd t.1 t.2) ((x - y).norm_coe_le_norm t) (norm_nonneg _) hC_lam

private lemma norm_rhsCMap_le {R C_F M : ℝ} (hR : 0 ≤ R) (hC_F : 0 ≤ C_F) (hM : 0 ≤ M)
    (hF_bd : ∀ t ∈ Icc 0 P.T, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖P.F t u v‖ ≤ C_F + M * (‖u‖ + ‖v‖))
    {x : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))} (hx : ‖x‖ ≤ R) :
    ‖rhsCMap P hσ hσ_maps hF x‖ ≤
      C_F + (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
        ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * M) * R := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let A_op := P.A.toEuclideanLin.toContinuousLinearMap
  let B_op := P.B.toEuclideanLin.toContinuousLinearMap
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  have hxs : ‖x s‖ ≤ R := (x.norm_coe_le_norm s).trans hx
  have hxσ : ‖x (σCMap P hσ hσ_maps s)‖ ≤ R := (x.norm_coe_le_norm _).trans hx
  have hA := (A_op.le_opNorm (x s)).trans (mul_le_mul_of_nonneg_left hxs (norm_nonneg _))
  have hB := (B_op.le_opNorm (x (σCMap P hσ hσ_maps s))).trans
    (mul_le_mul_of_nonneg_left hxσ (norm_nonneg _))
  have hF' : ‖P.F s.1 (x s) (x (σCMap P hσ hσ_maps s))‖ ≤ C_F + 2 * M * R :=
    (hF_bd s.1 s.2 _ _ hxs hxσ).trans (by nlinarith)
  calc ‖A_op (x s) + B_op (x (σCMap P hσ hσ_maps s)) +
          P.F s.1 (x s) (x (σCMap P hσ hσ_maps s))‖
      ≤ ‖A_op (x s)‖ + ‖B_op (x (σCMap P hσ hσ_maps s))‖ +
          ‖P.F s.1 (x s) (x (σCMap P hσ hσ_maps s))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C_F + (‖A_op‖ + ‖B_op‖ + 2 * M) * R := by linarith

section FixedPointIncluded

include hΨβ hΨαβ hlam hσ hσ_maps hF h_ic

/-- Bundled continuous mild-solution operator $\mathbb{T}$ on
$C([0, \mathcal{T}], \mathbb{R}^d)$. -/
def langevinCMap (x : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) :
    C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) :=
  ContinuousMap.const _ P.x₀ - dmfiCMap P.hT.le hΨβ (lamCMap P hlam x) +
    dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF x) + icCMap P Ψ h_ic

local notation "T_op" => langevinCMap P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic

/-- Evaluation lemma relating `langevinCMap` to `langevinOp` on the clamped extension. -/
@[simp, grind =] theorem langevinCMap_apply
    (x : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) (t : ↥(Icc (0 : ℝ) P.T)) :
    T_op x t = langevinOp P Ψ (fun s ↦ x ⟨max 0 (min P.T s),
      ⟨le_max_left _ _, max_le P.hT.le (min_le_left _ _)⟩⟩) t.1 := by
  have hclamp : ∀ {s : ℝ} (hs : s ∈ Icc 0 P.T),
      (⟨max 0 (min P.T s), ⟨le_max_left _ _, max_le P.hT.le (min_le_left _ _)⟩⟩ :
        ↥(Icc (0 : ℝ) P.T)) = ⟨s, hs⟩ := fun hs ↦
    Subtype.ext (by simp [min_eq_right hs.2, max_eq_right hs.1])
  have h1 : dmfi (Ψ P.β) (fun s ↦ if hs : s ∈ Icc (0 : ℝ) P.T then
      lamCMap P hlam x ⟨s, hs⟩ else 0) t.1 = dmfi (Ψ P.β) (fun s ↦ P.lam s •
        x ⟨max 0 (min P.T s), ⟨le_max_left _ _, max_le P.hT.le (min_le_left _ _)⟩⟩) t.1 :=
    dmfi_congr (Ψ P.β) fun s hs ↦ by
      have hs' : s ∈ Icc 0 P.T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      split_ifs; simp only [lamCMap, ContinuousMap.coe_mk, hclamp hs']
  have h2 : dmfi (Ψ (P.α + P.β)) (fun s ↦ if hs : s ∈ Icc (0 : ℝ) P.T then
      rhsCMap P hσ hσ_maps hF x ⟨s, hs⟩ else 0) t.1 = dmfi (Ψ (P.α + P.β)) (langevinRhs P
        fun s ↦ x ⟨max 0 (min P.T s), ⟨le_max_left _ _, max_le P.hT.le (min_le_left _ _)⟩⟩)
        t.1 :=
    dmfi_congr (Ψ (P.α + P.β)) fun s hs ↦ by
      have hs' : s ∈ Icc 0 P.T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      split_ifs; simp only [rhsCMap, σCMap, ContinuousMap.coe_mk, langevinRhs_apply,
        hclamp hs', hclamp (hσ_maps hs')]
  simp only [langevinCMap, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, dmfiCMap_apply, h1, h2, langevinOp_apply, icCMap,
    ContinuousMap.coe_mk]

/-- Any mild solution on $[0, \mathcal{T}]$ restricts to a fixed point of `langevinCMap`. -/
theorem isFixedPt_langevinCMap_domRestrict_of_isMildLangevinSol
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsMildLangevinSol P Ψ x) :
    Function.IsFixedPt T_op ⟨fun t ↦ x t.1, (isMildLangevinSol_iff.mp hx).1.domRestrict⟩ := by
  let y : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun t ↦ x t.1, (isMildLangevinSol_iff.mp hx).1.domRestrict⟩
  refine ContinuousMap.ext fun t ↦ ?_
  rw [langevinCMap_apply]
  have heq : ∀ s ∈ Icc 0 P.T, extendIcc P.hT.le y s = x s :=
    fun s hs ↦ extendIcc_of_mem P.hT.le y hs
  have h1 : dmfi (Ψ P.β) (fun s ↦ P.lam s • extendIcc P.hT.le y s) t.1 =
      dmfi (Ψ P.β) (fun s ↦ P.lam s • x s) t.1 :=
    dmfi_congr (Ψ P.β) fun s hs ↦ by rw [heq s ⟨hs.1.le, hs.2.le.trans t.2.2⟩]
  have h2 : dmfi (Ψ (P.α + P.β)) (langevinRhs P (extendIcc P.hT.le y)) t.1 =
      dmfi (Ψ (P.α + P.β)) (langevinRhs P x) t.1 :=
    dmfi_congr (Ψ (P.α + P.β)) fun s hs ↦ by
      have hs' : s ∈ Icc 0 P.T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      simp only [langevinRhs_apply, heq s hs', heq (P.σ s) (hσ_maps hs')]
  change langevinOp P Ψ (extendIcc P.hT.le y) t.1 = x t.1
  rw [langevinOp_apply, h1, h2, ← langevinOp_apply, ← (isMildLangevinSol_iff.mp hx).2 t.1 t.2]

/-- Fixed points of `langevinCMap` correspond to mild solutions via clamped extension. -/
theorem isFixedPt_langevinCMap_iff_isMildLangevinSol
    (y : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) :
    Function.IsFixedPt T_op y ↔
      IsMildLangevinSol P Ψ (fun s ↦ y ⟨max 0 (min P.T s),
        ⟨le_max_left _ _, max_le P.hT.le (min_le_left _ _)⟩⟩) := by
  constructor
  · intro hy
    refine isMildLangevinSol_iff.mpr ⟨(continuous_extendIcc P.hT.le y).continuousOn, fun t ht ↦ ?_⟩
    have h1 := congrArg (fun z : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) ↦ z ⟨t, ht⟩) hy
    rw [langevinCMap_apply] at h1
    change extendIcc P.hT.le y t = _; rw [extendIcc_of_mem P.hT.le y ht]; exact h1.symm
  · intro hx
    have hfix := isFixedPt_langevinCMap_domRestrict_of_isMildLangevinSol
      P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic hx
    have hy_eq : (⟨fun t ↦ extendIcc P.hT.le y t.1,
        (isMildLangevinSol_iff.mp hx).1.domRestrict⟩ :
        C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))) = y :=
      ContinuousMap.ext fun t ↦ extendIcc_of_mem P.hT.le y t.2
    change Function.IsFixedPt T_op
      ⟨fun t ↦ extendIcc P.hT.le y t.1, (isMildLangevinSol_iff.mp hx).1.domRestrict⟩ at hfix
    rwa [hy_eq] at hfix

private lemma norm_langevinCMap_sub_le_parts {C_lam δ_F : ℝ} (hC_lam : 0 ≤ C_lam)
    (hδ_F : 0 ≤ δ_F) (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    {x y : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))}
    (hF_bd : ∀ t : ↥(Icc (0 : ℝ) P.T),
      ‖P.F t.1 (x t) (x (σCMap P hσ hσ_maps t)) -
        P.F t.1 (y t) (y (σCMap P hσ hσ_maps t))‖ ≤ δ_F) :
    ‖T_op x - T_op y‖ ≤
      ((∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
        (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
          (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
            ‖P.B.toEuclideanLin.toContinuousLinearMap‖)) * ‖x - y‖ +
        (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) * δ_F := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let A_op := P.A.toEuclideanLin.toContinuousLinearMap
  let B_op := P.B.toEuclideanLin.toContinuousLinearMap
  let Iβ : ℝ := ∫ s in Ioo 0 P.T, ‖Ψ P.β s‖
  let Iαβ : ℝ := ∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖
  have hdiff : T_op x - T_op y =
      (dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF x) -
          dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF y)) -
        (dmfiCMap P.hT.le hΨβ (lamCMap P hlam x) -
          dmfiCMap P.hT.le hΨβ (lamCMap P hlam y)) :=
    ContinuousMap.ext fun t ↦ by simp [langevinCMap]; abel
  have h_lam_bd := norm_lamCMap_sub_le P hlam hC_lam hlam_bd x y
  have h_rhs_bd : ‖rhsCMap P hσ hσ_maps hF x - rhsCMap P hσ hσ_maps hF y‖ ≤
      (‖A_op‖ + ‖B_op‖) * ‖x - y‖ + δ_F := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have h1 : (rhsCMap P hσ hσ_maps hF x - rhsCMap P hσ hσ_maps hF y) t =
        A_op ((x - y) t) + B_op ((x - y) (σCMap P hσ hσ_maps t)) +
          (P.F t.1 (x t) (x (σCMap P hσ hσ_maps t)) -
            P.F t.1 (y t) (y (σCMap P hσ hσ_maps t))) := by
      rw [ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_sub, Pi.sub_apply]
      change (A_op (x t) + B_op (x (σCMap P hσ hσ_maps t)) + _) -
        (A_op (y t) + B_op (y (σCMap P hσ hσ_maps t)) + _) =
        A_op (x t - y t) + B_op (x (σCMap P hσ hσ_maps t) - y (σCMap P hσ hσ_maps t)) + _
      rw [map_sub A_op, map_sub B_op]; abel
    have hAx := (A_op.le_opNorm ((x - y) t)).trans
      (mul_le_mul_of_nonneg_left ((x - y).norm_coe_le_norm t) (norm_nonneg _))
    have hBx := (B_op.le_opNorm ((x - y) (σCMap P hσ hσ_maps t))).trans
      (mul_le_mul_of_nonneg_left ((x - y).norm_coe_le_norm _) (norm_nonneg _))
    rw [h1]
    calc ‖A_op ((x - y) t) + B_op ((x - y) (σCMap P hσ hσ_maps t)) + _‖
        ≤ ‖A_op ((x - y) t)‖ + ‖B_op ((x - y) (σCMap P hσ hσ_maps t))‖ +
            ‖P.F t.1 (x t) (x (σCMap P hσ hσ_maps t)) -
              P.F t.1 (y t) (y (σCMap P hσ hσ_maps t))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖A_op‖ + ‖B_op‖) * ‖x - y‖ + δ_F := by linarith [hF_bd t]
  have hIαβ_nn : 0 ≤ Iαβ := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _
  calc ‖T_op x - T_op y‖
      ≤ ‖dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF x) -
            dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF y)‖ +
          ‖dmfiCMap P.hT.le hΨβ (lamCMap P hlam x) -
            dmfiCMap P.hT.le hΨβ (lamCMap P hlam y)‖ := by rw [hdiff]; exact norm_sub_le _ _
    _ ≤ Iαβ * ‖rhsCMap P hσ hσ_maps hF x - rhsCMap P hσ hσ_maps hF y‖ +
          Iβ * ‖lamCMap P hlam x - lamCMap P hlam y‖ :=
        add_le_add (norm_dmfiCMap_sub_le P.hT.le hΨαβ _ _) (norm_dmfiCMap_sub_le P.hT.le hΨβ _ _)
    _ ≤ Iαβ * ((‖A_op‖ + ‖B_op‖) * ‖x - y‖ + δ_F) + Iβ * (C_lam * ‖x - y‖) := by gcongr
    _ = (Iβ * C_lam + Iαβ * (‖A_op‖ + ‖B_op‖)) * ‖x - y‖ + Iαβ * δ_F := by ring

/-- Continuity of the bundled mild-solution operator $\mathbb{T}$ on
$C([0, \mathcal{T}], \mathbb{R}^d)$. -/
theorem continuous_langevinCMap : Continuous T_op := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [Metric.continuous_iff]; intro x₀ ε hε
  obtain ⟨C_lam0, hC_lam0⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam
  let C_lam : ℝ := max C_lam0 0
  let Iβ : ℝ := ∫ s in Ioo 0 P.T, ‖Ψ P.β s‖
  let Iαβ : ℝ := ∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖
  have hIβ_nn : 0 ≤ Iβ := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _
  have hIαβ_nn : 0 ≤ Iαβ := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _
  let A_op := P.A.toEuclideanLin.toContinuousLinearMap
  let B_op := P.B.toEuclideanLin.toContinuousLinearMap
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod ((isCompact_closedBall 0 (‖x₀‖ + 1)).prod
      (isCompact_closedBall 0 (‖x₀‖ + 1)))).uniformContinuousOn_of_continuous
      (hF.mono fun q hq ↦ ⟨hq.1, mem_univ _⟩) : UniformContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ P.F q.1 q.2.1 q.2.2)
        (Icc 0 P.T ×ˢ (closedBall 0 (‖x₀‖ + 1) ×ˢ closedBall 0 (‖x₀‖ + 1))))
    (ε / (4 * (Iαβ + 1))) (by positivity)
  let M_lin : ℝ := Iβ * C_lam + Iαβ * (‖A_op‖ + ‖B_op‖) + 1
  have hM_lin_pos : 0 < M_lin := by positivity
  refine ⟨min 1 (min δ₁ (ε / (4 * M_lin))), lt_min zero_lt_one (lt_min hδ₁_pos (by positivity)),
    fun x hx_dist ↦ ?_⟩
  rw [dist_eq_norm] at hx_dist ⊢
  have hx1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have hxδ₁ : ‖x - x₀‖ < δ₁ := lt_of_lt_of_le hx_dist ((min_le_right _ _).trans (min_le_left _ _))
  have hx_lin : ‖x - x₀‖ < ε / (4 * M_lin) :=
    lt_of_lt_of_le hx_dist ((min_le_right _ _).trans (min_le_right _ _))
  have hx_mem : ∀ u, x u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖x₀‖ + 1) := fun u ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖x u‖ = ‖x₀ u + (x - x₀) u‖ := by simp
      _ ≤ ‖x₀‖ + ‖x - x₀‖ :=
        (norm_add_le _ _).trans (add_le_add (x₀.norm_coe_le_norm u) ((x - x₀).norm_coe_le_norm u))
      _ ≤ ‖x₀‖ + 1 := by linarith
  have hx0_mem : ∀ u, x₀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖x₀‖ + 1) := fun u ↦
    mem_closedBall_zero_iff.mpr ((x₀.norm_coe_le_norm u).trans (by linarith))
  have hbd := norm_langevinCMap_sub_le_parts P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic
    (δ_F := ε / (4 * (Iαβ + 1))) (le_max_right _ _) (by positivity)
    (fun t ht ↦ (hC_lam0 t ht).trans (le_max_left _ _)) (x := x) (y := x₀) fun t ↦ by
      have hdist_q : dist (t.1, x t, x (σCMap P hσ hσ_maps t))
          (t.1, x₀ t, x₀ (σCMap P hσ hσ_maps t)) < δ₁ := by
        rw [Prod.dist_eq, dist_self, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
        exact max_lt hδ₁_pos (max_lt (((x - x₀).norm_coe_le_norm t).trans_lt hxδ₁)
          (((x - x₀).norm_coe_le_norm _).trans_lt hxδ₁))
      exact (dist_eq_norm _ _).symm.trans_le (hδ₁ (t.1, x t, x (σCMap P hσ hσ_maps t))
        ⟨t.2, hx_mem t, hx_mem _⟩ (t.1, x₀ t, x₀ (σCMap P hσ hσ_maps t))
        ⟨t.2, hx0_mem t, hx0_mem _⟩ hdist_q).le
  have h1 : (Iβ * C_lam + Iαβ * (‖A_op‖ + ‖B_op‖)) * ‖x - x₀‖ ≤ M_lin * ‖x - x₀‖ :=
    mul_le_mul_of_nonneg_right (by dsimp [M_lin]; linarith) (norm_nonneg _)
  have h2 : M_lin * ‖x - x₀‖ < ε / 4 :=
    (mul_lt_mul_of_pos_left hx_lin hM_lin_pos).trans_eq (by field_simp [hM_lin_pos.ne'])
  have h3 : Iαβ * (ε / (4 * (Iαβ + 1))) ≤ ε / 4 := by
    have hne : Iαβ + 1 ≠ 0 := by positivity
    calc Iαβ * (ε / (4 * (Iαβ + 1))) ≤ (Iαβ + 1) * (ε / (4 * (Iαβ + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp [hne]
  linarith

/-- Compactness of `closure (langevinCMap '' S)` for any bounded subset $S$. -/
theorem isCompact_closure_image_langevinCMap
    {S : Set C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    IsCompact (closure (T_op '' S)) := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hS_bd : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0)
  obtain ⟨C_lam0, hC_lam0⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam
  obtain ⟨C_F0, hC_F0⟩ := (isCompact_Icc.prod ((isCompact_closedBall 0 R).prod
    (isCompact_closedBall 0 R))).exists_bound_of_continuousOn
      (hF.mono fun q hq ↦ ⟨hq.1, mem_univ _⟩)
  have hS_lam : Bornology.IsBounded (lamCMap P hlam '' S) :=
    (isBounded_iff_subset_closedBall 0).mpr ⟨max C_lam0 0 * R, by
      rintro _ ⟨x, hxS, rfl⟩
      refine mem_closedBall_zero_iff.mpr
        ((ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) hR_nn)).mpr fun t ↦ ?_)
      change ‖P.lam t.1 • x t‖ ≤ _; rw [norm_smul]
      exact mul_le_mul ((hC_lam0 t.1 t.2).trans (le_max_left _ _))
        ((x.norm_coe_le_norm t).trans (hS_bd x hxS)) (norm_nonneg _) (le_max_right _ _)⟩
  have hS_rhs : Bornology.IsBounded (rhsCMap P hσ hσ_maps hF '' S) :=
    (isBounded_iff_subset_closedBall 0).mpr
      ⟨max C_F0 0 + (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
        ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * 0) * R, by
      rintro _ ⟨x, hxS, rfl⟩
      exact mem_closedBall_zero_iff.mpr
        (norm_rhsCMap_le P hσ hσ_maps hF hR_nn (le_max_right _ _) le_rfl
          (fun t ht u v hu hv ↦ by
            simpa only [zero_mul, add_zero] using (hC_F0 (t, u, v)
              ⟨ht, mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hv⟩).trans
              (le_max_left C_F0 0)) (hS_bd x hxS))⟩
  let φ : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) ×
      C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) →
      C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ ContinuousMap.const _ P.x₀ - p.1 + p.2 + icCMap P Ψ h_ic
  have hK_img : IsCompact (φ '' (closure (dmfiCMap P.hT.le hΨβ '' (lamCMap P hlam '' S)) ×ˢ
      closure (dmfiCMap P.hT.le hΨαβ '' (rhsCMap P hσ hσ_maps hF '' S)))) :=
    ((isCompact_closure_image_dmfi P.hT.le hΨβ hS_lam).prod
      (isCompact_closure_image_dmfi P.hT.le hΨαβ hS_rhs)).image
      (((continuous_const.sub continuous_fst).add continuous_snd).add continuous_const)
  refine hK_img.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_img.isClosed)
  rintro _ ⟨x, hxS, rfl⟩
  exact ⟨(dmfiCMap P.hT.le hΨβ (lamCMap P hlam x),
      dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF x)),
    ⟨subset_closure ⟨lamCMap P hlam x, ⟨x, hxS, rfl⟩, rfl⟩,
      subset_closure ⟨rhsCMap P hσ hσ_maps hF x, ⟨x, hxS, rfl⟩, rfl⟩⟩, rfl⟩

/-- Banach contraction property for `langevinCMap` under Lipschitz condition (H2) with factor
$2L$ and sub-unit total operator norm bound. -/
theorem contractingWith_langevinCMap {C_lam L : ℝ}
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (hF_lip : ∀ t ∈ Icc 0 P.T, ∀ u₁ u₂ v₁ v₂,
      ‖P.F t u₁ v₁ - P.F t u₂ v₂‖ ≤ L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hC_lam : 0 ≤ C_lam) (hL : 0 ≤ L)
    (h_contr : (∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * L) < 1) :
    ContractingWith
      ⟨(∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
        (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
          (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
            ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * L),
        add_nonneg
          (mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) hC_lam)
          (mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
            (by positivity))⟩ T_op := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨NNReal.coe_lt_one.mp h_contr, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hbd := norm_langevinCMap_sub_le_parts P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic
    (δ_F := 2 * L * ‖x - y‖) hC_lam (by positivity) hlam_bd (x := x) (y := y) fun t ↦
      (hF_lip t.1 t.2 _ _ _ _).trans ((mul_le_mul_of_nonneg_left
        (add_le_add ((x - y).norm_coe_le_norm t) ((x - y).norm_coe_le_norm _)) hL).trans_eq
        (by ring))
  refine hbd.trans_eq ?_
  change ((∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖)) * ‖x - y‖ +
    (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) * (2 * L * ‖x - y‖) =
    ((∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * L)) * ‖x - y‖
  ring

/-- Unique fixed point of `langevinCMap` via Banach's contraction mapping theorem. -/
theorem existsUnique_langevinCMap_fixedPt {C_lam L : ℝ}
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (hF_lip : ∀ t ∈ Icc 0 P.T, ∀ u₁ u₂ v₁ v₂,
      ‖P.F t u₁ v₁ - P.F t u₂ v₂‖ ≤ L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hC_lam : 0 ≤ C_lam) (hL : 0 ≤ L)
    (h_contr : (∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * L) < 1) :
    ∃! y, Function.IsFixedPt T_op y := by
  have hT := contractingWith_langevinCMap P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic
    hlam_bd hF_lip hC_lam hL h_contr
  obtain ⟨y, hy_fix, -⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
  exact ⟨y, hy_fix, fun z hz ↦ hT.fixedPoint_unique' hz hy_fix⟩

/-- **Uniqueness and existence of mild solutions** under Banach contraction (Section 4.2):
corrected factor $2L$ for the two-variable Lipschitz forcing $\mathcal{F}(t, u, v)$ together
with boundary regularity `h_ic`. -/
theorem langevin_sol_unique_of_contraction {C_lam L : ℝ}
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (hF_lip : ∀ t ∈ Icc 0 P.T, ∀ u₁ u₂ v₁ v₂,
      ‖P.F t u₁ v₁ - P.F t u₂ v₂‖ ≤ L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hC_lam : 0 ≤ C_lam) (hL : 0 ≤ L)
    (h_contr : (∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * L) < 1) :
    (∃ x, IsMildLangevinSol P Ψ x) ∧
      ∀ x₁ x₂, IsMildLangevinSol P Ψ x₁ → IsMildLangevinSol P Ψ x₂ →
        EqOn x₁ x₂ (Icc 0 P.T) := by
  obtain ⟨y, hy_fix, hy_uniq⟩ := existsUnique_langevinCMap_fixedPt
    P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic hlam_bd hF_lip hC_lam hL h_contr
  refine ⟨⟨_, (isFixedPt_langevinCMap_iff_isMildLangevinSol
    P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic y).mp hy_fix⟩, fun x₁ x₂ hx₁ hx₂ t ht ↦ ?_⟩
  have h1 := hy_uniq ⟨fun s ↦ x₁ s.1, (isMildLangevinSol_iff.mp hx₁).1.domRestrict⟩
    (isFixedPt_langevinCMap_domRestrict_of_isMildLangevinSol
      P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic hx₁)
  have h2 := hy_uniq ⟨fun s ↦ x₂ s.1, (isMildLangevinSol_iff.mp hx₂).1.domRestrict⟩
    (isFixedPt_langevinCMap_domRestrict_of_isMildLangevinSol
      P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic hx₂)
  exact congrArg (fun z : C(↥(Icc (0 : ℝ) P.T), EuclideanSpace ℝ (Fin d)) ↦ z ⟨t, ht⟩)
    (h1.trans h2.symm)

private theorem exists_mildLangevinSol_schauder_affine {C_lam C_F M : ℝ}
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (hF_bd : ∀ t ∈ Icc 0 P.T, ∀ u v, ‖P.F t u v‖ ≤ C_F + M * (‖u‖ + ‖v‖))
    (hC_lam : 0 ≤ C_lam) (hC_F : 0 ≤ C_F) (hM : 0 ≤ M)
    (h_small : (∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * M) < 1) :
    ∃ x, IsMildLangevinSol P Ψ x := by
  have : CompactSpace ↥(Icc (0 : ℝ) P.T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Iβ : ℝ := ∫ s in Ioo 0 P.T, ‖Ψ P.β s‖
  let Iαβ : ℝ := ∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖
  let q : ℝ := Iβ * C_lam + Iαβ * (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
    ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * M)
  obtain ⟨C_ic0, hC_ic0⟩ := isCompact_Icc.exists_bound_of_continuousOn (by
    rcases h_ic with hx1 | hc
    · simp only [hx1, smul_zero]; exact continuousOn_const
    · exact hc.smul continuousOn_const : ContinuousOn (fun t ↦ Ψ P.β t • P.x₁) (Icc 0 P.T))
  let C₀ : ℝ := ‖P.x₀‖ + max C_ic0 0 + Iαβ * C_F
  let R : ℝ := C₀ / (1 - q)
  have hR_nn : 0 ≤ R := div_nonneg (by positivity) (sub_pos.mpr h_small).le
  have h_self : MapsTo T_op (closedBall 0 R) (closedBall 0 R) := by
    intro x hx; rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 : ‖dmfiCMap P.hT.le hΨβ (lamCMap P hlam x)‖ ≤ Iβ * (C_lam * R) :=
      norm_dmfiCMap_le P.hT.le hΨβ (mul_nonneg hC_lam hR_nn) fun s ↦ by
        change ‖P.lam s.1 • x s‖ ≤ C_lam * R; rw [norm_smul]
        exact mul_le_mul (hlam_bd s.1 s.2) ((x.norm_coe_le_norm s).trans hx) (norm_nonneg _) hC_lam
    have h2 : ‖dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF x)‖ ≤
        Iαβ * (C_F + (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * M) * R) :=
      (norm_dmfiCMap_le P.hT.le hΨαβ (by positivity) fun s ↦
        (ContinuousMap.norm_coe_le_norm _ s)).trans
        (mul_le_mul_of_nonneg_left (norm_rhsCMap_le P hσ hσ_maps hF hR_nn hC_F hM
          (fun t ht u v _ _ ↦ hF_bd t ht u v) hx)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _))
    have hic_bd : ‖icCMap P Ψ h_ic‖ ≤ max C_ic0 0 :=
      (ContinuousMap.norm_le _ (le_max_right _ _)).mpr fun t ↦
        (hC_ic0 t.1 t.2).trans (le_max_left _ _)
    have hconst : ‖ContinuousMap.const (↥(Icc (0 : ℝ) P.T)) P.x₀‖ ≤ ‖P.x₀‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ ↦ le_rfl
    have hR_eq : C₀ + q * R = R := by
      have h1q : 1 - q ≠ 0 := (sub_pos.mpr h_small).ne'; dsimp [R]; field_simp [h1q]; ring
    calc ‖T_op x‖
        ≤ ‖ContinuousMap.const (↥(Icc (0 : ℝ) P.T)) P.x₀‖ +
            ‖dmfiCMap P.hT.le hΨβ (lamCMap P hlam x)‖ +
            ‖dmfiCMap P.hT.le hΨαβ (rhsCMap P hσ hσ_maps hF x)‖ + ‖icCMap P Ψ h_ic‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
      _ ≤ C₀ + q * R := by dsimp [C₀, q]; linarith
      _ = R := hR_eq
  obtain ⟨y, -, hy_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall 0 R) (nonempty_closedBall.mpr hR_nn)
    (continuous_langevinCMap P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic).continuousOn h_self
    (isCompact_closure_image_langevinCMap P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic
      isBounded_closedBall)
  exact ⟨_, (isFixedPt_langevinCMap_iff_isMildLangevinSol
    P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic y).mp hy_fix⟩

/-- **Existence of Mild Solutions via Schauder's Fixed-Point Theorem** (Section 4.2,
hypotheses (G1)–(G4) together with boundary regularity `h_ic` and the self-mapping norm bound). -/
theorem exists_mildLangevinSol_schauder {C_lam M : ℝ}
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (hF_bd : ∀ t ∈ Icc 0 P.T, ∀ u v, ‖P.F t u v‖ ≤ M * (1 + ‖u‖ + ‖v‖))
    (hC_lam : 0 ≤ C_lam) (hM : 0 ≤ M)
    (h_small : (∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * M) < 1) :
    ∃ x, IsMildLangevinSol P Ψ x :=
  exists_mildLangevinSol_schauder_affine P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic
    hlam_bd (fun t ht u v ↦ by simpa [mul_add, add_assoc] using hF_bd t ht u v)
    hC_lam hM hM h_small

/-- **Existence under Lipschitz-Type Conditions** via Schauder's Fixed-Point Theorem
(Section 4.2, hypotheses (H1)–(H4) together with boundary regularity `h_ic` and the self-mapping
norm bound). -/
theorem exists_mildLangevinSol_lipschitz {C_lam L : ℝ}
    (hlam_bd : ∀ t ∈ Icc 0 P.T, |P.lam t| ≤ C_lam)
    (hF_lip : ∀ t ∈ Icc 0 P.T, ∀ u₁ u₂ v₁ v₂,
      ‖P.F t u₁ v₁ - P.F t u₂ v₂‖ ≤ L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖))
    (hC_lam : 0 ≤ C_lam) (hL : 0 ≤ L)
    (h_small : (∫ s in Ioo 0 P.T, ‖Ψ P.β s‖) * C_lam +
      (∫ s in Ioo 0 P.T, ‖Ψ (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * L) < 1) :
    ∃ x, IsMildLangevinSol P Ψ x := by
  obtain ⟨C_F0, hC_F0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      fun t ht ↦ ⟨ht, mem_univ _⟩)
  refine exists_mildLangevinSol_schauder_affine P Ψ hΨβ hΨαβ hlam hσ hσ_maps hF h_ic
    (C_F := max C_F0 0) (M := L) hlam_bd (fun t ht u v ↦ ?_) hC_lam (le_max_right _ _) hL h_small
  calc ‖P.F t u v‖ = ‖P.F t 0 0 + (P.F t u v - P.F t 0 0)‖ := by abel_nf
    _ ≤ ‖P.F t 0 0‖ + ‖P.F t u v - P.F t 0 0‖ := norm_add_le _ _
    _ ≤ max C_F0 0 + L * (‖u‖ + ‖v‖) := by
        simpa using add_le_add ((hC_F0 t ht).trans (le_max_left _ _)) (hF_lip t ht u 0 v 0)

end FixedPointIncluded

end FixedPointBundle

private def counterexampleSmallnessP : LangevinParams 1 :=
  { T := 1, hT := zero_lt_one, α := 1 / 2, hα := by constructor <;> norm_num,
    β := 1 / 2, hβ := by constructor <;> norm_num, lam := fun _ ↦ 0,
    A := 0, B := 1, σ := fun _ ↦ 1, F := fun _ _ _ ↦ 0,
    x₀ := WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), x₁ := 0 }

private lemma no_mild_counterexampleSmallnessP :
    ¬ ∃ x, IsMildLangevinSol counterexampleSmallnessP rlKernel x := by
  rintro ⟨x, hx⟩
  have h1 := (isMildLangevinSol_iff.mp hx).2 1 ⟨zero_le_one, le_rfl⟩
  have hdmfi_lam : dmfi (rlKernel (1 / 2))
      (fun s ↦ counterexampleSmallnessP.lam s • x s) 1 = 0 := by
    simp [counterexampleSmallnessP, dmfi_def]
  have hdmfi_rhs : dmfi (rlKernel 1) (langevinRhs counterexampleSmallnessP x) 1 = x 1 := by
    rw [dmfi_congr (rlKernel 1) (x₂ := fun _ ↦ x 1) fun s _ ↦ by
        simp [langevinRhs_apply, counterexampleSmallnessP],
      dmfi_rlKernel_eq_riemannLiouvilleIntegral,
      riemannLiouvilleIntegral_const zero_lt_one zero_le_one (x 1)]
    simp [Real.Gamma_add_one one_ne_zero]
  rw [langevinOp_apply, show counterexampleSmallnessP.α + counterexampleSmallnessP.β = 1 by
      norm_num [counterexampleSmallnessP], show counterexampleSmallnessP.β = 1 / 2 from rfl,
    hdmfi_lam, hdmfi_rhs] at h1
  simp only [counterexampleSmallnessP, sub_zero, smul_zero, add_zero] at h1
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) :=
    add_left_cancel (a := x 1) (by simpa [add_comm] using h1)
  have he0 : (0 : ℝ) = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  norm_num at he0

/-- **Counterexample to unqualified Schauder existence (mild solutions)**: for $\Phi(p) = p$,
$\alpha = \beta = 1/2$, $T = 1$, $\sigma(t) = 1$, $B = I$, $x_0 = 1$, $x_1 = 0$, $\lambda = 0$,
$A = 0$, $F = 0$, all hypotheses (H1)–(H4) and (G1)–(G4) hold yet no mild solution exists. -/
theorem not_exists_mildLangevinSol_without_smallness :
    ∃ P : LangevinParams 1,
      P.x₁ = 0 ∧ P.lam 0 • P.x₀ = 0 ∧ ContinuousOn P.lam (Icc 0 P.T) ∧
      ContinuousOn P.σ (Icc 0 P.T) ∧ MapsTo P.σ (Icc 0 P.T) (Icc 0 P.T) ∧
      (∀ t u v, P.F t u v = 0) ∧
      ¬ ∃ x, IsMildLangevinSol P rlKernel x :=
  ⟨counterexampleSmallnessP, rfl, by simp [counterexampleSmallnessP], continuousOn_const,
    continuousOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ rfl,
    no_mild_counterexampleSmallnessP⟩

/-- **Counterexample to unqualified Schauder existence (classical solutions)**: the same system
admits no classical solution either. -/
theorem not_exists_classicalLangevinSol_without_smallness :
    ∃ P : LangevinParams 1,
      P.x₁ = 0 ∧ P.lam 0 • P.x₀ = 0 ∧ ContinuousOn P.lam (Icc 0 P.T) ∧
      ContinuousOn P.σ (Icc 0 P.T) ∧ MapsTo P.σ (Icc 0 P.T) (Icc 0 P.T) ∧
      (∀ t u v, P.F t u v = 0) ∧
      ¬ ∃ x, IsClassicalLangevinSol P rlKernel x := by
  refine ⟨counterexampleSmallnessP, rfl, by simp [counterexampleSmallnessP], continuousOn_const,
    continuousOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ rfl, fun ⟨x, hx⟩ ↦ ?_⟩
  apply no_mild_counterexampleSmallnessP
  have hint := fun (a : ℝ) (ha : 0 < a) ↦ isAdmissibleDMG_rlKernel.integrableOn ha one_pos
  have hsemi1 : ∀ z ∈ Ioo 0 counterexampleSmallnessP.T,
      halfLineConv (rlKernel (1 / 2)) (rlKernel (1 - 1 / 2)) z = 1 := fun z hz ↦ by
    simpa [rlKernel_def] using isAdmissibleDMG_rlKernel.semigroup
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 - 1 / 2 by norm_num) hz.1
  have hRhs : langevinRhs counterexampleSmallnessP x =
      fun _ ↦ counterexampleSmallnessP.B.toEuclideanLin (x 1) := by
    ext s; simp [langevinRhs_apply, counterexampleSmallnessP]
  exact ⟨x, langevin_sol_to_integral_when_ic_zero hx (by simp [counterexampleSmallnessP])
    (hint _ (by norm_num [counterexampleSmallnessP]))
    (hint _ (by norm_num [counterexampleSmallnessP]))
    (hint _ (by norm_num [counterexampleSmallnessP]))
    (hint _ (by norm_num [counterexampleSmallnessP])) hsemi1 hsemi1
    (fun z hz ↦ isAdmissibleDMG_rlKernel.semigroup (by norm_num [counterexampleSmallnessP])
      (by norm_num [counterexampleSmallnessP]) hz.1)
    continuousOn_const (hRhs ▸ continuousOn_const)⟩

/-- **Counterexample to the printed contraction factor $L$**: with $\mathcal{F}(t, u, v) =
(\ln 2)(u + v)$ on $[0, 1]$ and $\sigma(t) = 1$, the paper's bound $1 \cdot \ln 2 < 1$ holds yet
both $0$ and $t \mapsto (e^{(\ln 2)t} - 1) e$ are distinct mild solutions. -/
theorem exists_two_mildLangevinSol_of_one_mul_L :
    ∃ (P : LangevinParams 1) (L : ℝ) (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 1)),
      0 < L ∧
      (∀ t u₁ u₂ v₁ v₂, ‖P.F t u₁ v₁ - P.F t u₂ v₂‖ ≤ L * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) ∧
      (∫ s in Ioo 0 P.T, ‖rlKernel (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + L) +
        (∫ s in Ioo 0 P.T, ‖rlKernel P.β s‖) * 0 < 1 ∧
      IsMildLangevinSol P rlKernel x₁ ∧ IsMildLangevinSol P rlKernel x₂ ∧ x₁ 1 ≠ x₂ 1 := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let L : ℝ := Real.log 2
  let P : LangevinParams 1 :=
    { T := 1, hT := zero_lt_one, α := 1 / 2, hα := by constructor <;> norm_num,
      β := 1 / 2, hβ := by constructor <;> norm_num, lam := fun _ ↦ 0,
      A := 0, B := 0, σ := fun _ ↦ 1, F := fun _ u v ↦ L • (u + v), x₀ := 0, x₁ := 0 }
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := 0
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (Real.exp (L * t) - 1) • e
  have hL_pos : 0 < L := Real.log_pos one_lt_two
  have hL_lt : L < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log zero_lt_two (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hx₂1 : x₂ 1 = e := by
    rw [show x₂ 1 = (Real.exp (L * 1) - 1) • e from rfl, mul_one, Real.exp_log zero_lt_two]
    norm_num
  refine ⟨P, L, x₁, x₂, hL_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u₁ u₂ v₁ v₂
    have hdiff : P.F t u₁ v₁ - P.F t u₂ v₂ = L • ((u₁ - u₂) + (v₁ - v₂)) := by
      simp only [P, smul_add]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hL_pos.le
  · have hA0 : ‖(0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 0 := by simp
    have hI : ∫ s in Ioo 0 P.T, ‖rlKernel (P.α + P.β) s‖ = 1 := by
      rw [show P.α + P.β = 1 by norm_num [P], show P.T = 1 from rfl]; simp [rlKernel_def]
    change (∫ s in Ioo 0 P.T, ‖rlKernel (P.α + P.β) s‖) *
        (‖(0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
          ‖(0 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ + L) + _ < 1
    rw [hA0, hI]; linarith
  · exact isMildLangevinSol_iff.mpr ⟨continuousOn_const, fun t _ ↦ by
      simp [x₁, langevinOp_apply, langevinRhs_def, dmfi_def, P]⟩
  · refine isMildLangevinSol_iff.mpr ⟨Continuous.continuousOn (by fun_prop), fun t ht ↦ ?_⟩
    have hRhs : ∀ s, langevinRhs P x₂ s = (L * Real.exp (L * s)) • e := fun s ↦ by
      rw [langevinRhs_apply, show P.σ s = 1 from rfl, hx₂1]
      simp only [P, map_zero, LinearMap.zero_apply, zero_add, x₂]
      module
    have hlam0 : dmfi (rlKernel P.β) (fun s ↦ P.lam s • x₂ s) t = 0 := by simp [P, dmfi_def]
    have hdmfi_rhs : dmfi (rlKernel (P.α + P.β)) (langevinRhs P x₂) t = x₂ t := by
      rw [show P.α + P.β = 1 by norm_num [P], dmfi_congr (rlKernel 1) fun s _ ↦ hRhs s, dmfi_def]
      have h_eq : ∫ s in Ioo 0 t, rlKernel 1 (t - s) • ((L * Real.exp (L * s)) • e) =
          (∫ s in (0 : ℝ)..t, L * Real.exp (L * s)) • e := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
          ← intervalIntegral.integral_smul_const]
        exact intervalIntegral.integral_congr fun s _ ↦ by simp [rlKernel_def]
      have h_ftc : ∫ s in (0 : ℝ)..t, L * Real.exp (L * s) = Real.exp (L * t) - 1 := by
        have hcont_exp : Continuous fun s : ℝ ↦ L * Real.exp (L * s) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp)
          hcont_exp.continuousOn.intervalIntegrable).trans (by simp [mul_comm])
      rw [h_eq, h_ftc]
    rw [langevinOp_apply, hlam0, hdmfi_rhs]; simp [P]
  · intro heq
    have h1 : (1 : ℝ) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (by simpa [x₁, hx₂1] using heq.symm)
    norm_num at h1

end FixedPointTheory

/-! ### 2. Predictor–Corrector Scheme and Special-Case Kernel Recoveries -/

section PredictorCorrector

/-- Uniform time step $h = \mathcal{T} / N$ for $N$ subintervals on $[0, \mathcal{T}]$. -/
def langevinGridStep {d : ℕ} (P : LangevinParams d) (N : ℕ) : ℝ := P.T / N

/-- Unfolding lemma for `langevinGridStep`. -/
lemma langevinGridStep_def {d : ℕ} (P : LangevinParams d) (N : ℕ) :
    langevinGridStep P N = P.T / N := by simp only [langevinGridStep]

/-- Grid point $t_n = n h$ on $[0, \mathcal{T}]$. -/
def langevinGridPoint {d : ℕ} (P : LangevinParams d) (N n : ℕ) : ℝ :=
  (n : ℝ) * langevinGridStep P N

/-- Unfolding lemma for `langevinGridPoint`. -/
lemma langevinGridPoint_def {d : ℕ} (P : LangevinParams d) (N n : ℕ) :
    langevinGridPoint P N n = (n : ℝ) * langevinGridStep P N := by simp only [langevinGridPoint]

/-- Initial grid point $t_0 = 0$. -/
@[simp, grind =] theorem langevinGridPoint_zero {d : ℕ} (P : LangevinParams d) (N : ℕ) :
    langevinGridPoint P N 0 = 0 := by simp [langevinGridPoint]

/-- Terminal grid point $t_N = \mathcal{T}$ for $N \ne 0$. -/
@[simp] theorem langevinGridPoint_self {d : ℕ} (P : LangevinParams d) {N : ℕ} (hN : N ≠ 0) :
    langevinGridPoint P N N = P.T := by
  simp only [langevinGridPoint, langevinGridStep]
  exact mul_div_cancel₀ P.T (Nat.cast_ne_zero.mpr hN)

/-- Every grid point $t_n$ with $n \le N$ lies in $[0, \mathcal{T}]$. -/
theorem langevinGridPoint_mem_Icc {d : ℕ} (P : LangevinParams d) {N n : ℕ} (hN : 0 < N)
    (hn : n ≤ N) : langevinGridPoint P N n ∈ Icc 0 P.T := by
  rw [langevinGridPoint_def, langevinGridStep_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg P.hT.le hN_pos.le), ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hN_pos, mul_comm (n : ℝ) P.T]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) P.hT.le

/-- Discrete forcing term $G(t, u, u_\sigma) = \mathcal{A}u + \mathcal{B}u_\sigma +
\mathcal{F}(t, u, u_\sigma)$. -/
def langevinDiscreteRhs {d : ℕ} (P : LangevinParams d) (t : ℝ)
    (u uσ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  P.A.toEuclideanLin u + P.B.toEuclideanLin uσ + P.F t u uσ

/-- Unfolding lemma for `langevinDiscreteRhs`. -/
lemma langevinDiscreteRhs_def {d : ℕ} (P : LangevinParams d) (t : ℝ)
    (u uσ : EuclideanSpace ℝ (Fin d)) :
    langevinDiscreteRhs P t u uσ = P.A.toEuclideanLin u + P.B.toEuclideanLin uσ + P.F t u uσ := by
  simp only [langevinDiscreteRhs]

/-- Adams–Bashforth predictor step $x_{n+1}^P$ (Section 4.3). -/
def langevinPredictorStep {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ) (N n : ℕ)
    (x xσ : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  P.x₀ - langevinGridStep P N • ∑ j ∈ Finset.range (n + 1),
      Ψ P.β (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
        (P.lam (langevinGridPoint P N j) • x j) +
    langevinGridStep P N • ∑ j ∈ Finset.range (n + 1),
      Ψ (P.α + P.β) (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
        langevinDiscreteRhs P (langevinGridPoint P N j) (x j) (xσ j) +
    Ψ P.β (langevinGridPoint P N (n + 1)) • P.x₁

/-- Unfolding lemma for `langevinPredictorStep`. -/
lemma langevinPredictorStep_def {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ) (N n : ℕ)
    (x xσ : ℕ → EuclideanSpace ℝ (Fin d)) :
    langevinPredictorStep P Ψ N n x xσ =
      P.x₀ - langevinGridStep P N • ∑ j ∈ Finset.range (n + 1),
          Ψ P.β (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
            (P.lam (langevinGridPoint P N j) • x j) +
        langevinGridStep P N • ∑ j ∈ Finset.range (n + 1),
          Ψ (P.α + P.β) (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
            langevinDiscreteRhs P (langevinGridPoint P N j) (x j) (xσ j) +
        Ψ P.β (langevinGridPoint P N (n + 1)) • P.x₁ := by
  simp only [langevinPredictorStep]

/-- Adams–Moulton corrector step $x_{n+1}$ with weight coefficients $a_{j, n+1}^{(\beta)}$ and
$a_{j, n+1}^{(\alpha+\beta)}$ (Section 4.3). -/
def langevinCorrectorStep {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (aβ aαβ : ℕ → ℕ → ℝ) (N n : ℕ) (x xσ : ℕ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  P.x₀ - (langevinGridStep P N / 2) • ∑ j ∈ Finset.range (n + 2),
      aβ j (n + 1) • (Ψ P.β (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
        (P.lam (langevinGridPoint P N j) • x j)) +
    (langevinGridStep P N / 2) • ∑ j ∈ Finset.range (n + 2),
      aαβ j (n + 1) • (Ψ (P.α + P.β)
        (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
        langevinDiscreteRhs P (langevinGridPoint P N j) (x j) (xσ j)) +
    Ψ P.β (langevinGridPoint P N (n + 1)) • P.x₁

/-- Unfolding lemma for `langevinCorrectorStep`. -/
lemma langevinCorrectorStep_def {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (aβ aαβ : ℕ → ℕ → ℝ) (N n : ℕ) (x xσ : ℕ → EuclideanSpace ℝ (Fin d)) :
    langevinCorrectorStep P Ψ aβ aαβ N n x xσ =
      P.x₀ - (langevinGridStep P N / 2) • ∑ j ∈ Finset.range (n + 2),
          aβ j (n + 1) • (Ψ P.β (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
            (P.lam (langevinGridPoint P N j) • x j)) +
        (langevinGridStep P N / 2) • ∑ j ∈ Finset.range (n + 2),
          aαβ j (n + 1) • (Ψ (P.α + P.β)
            (langevinGridPoint P N (n + 1) - langevinGridPoint P N j) •
            langevinDiscreteRhs P (langevinGridPoint P N j) (x j) (xσ j)) +
        Ψ P.β (langevinGridPoint P N (n + 1)) • P.x₁ := by
  simp only [langevinCorrectorStep]

private lemma half_smul_sum_ite_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (n : ℕ) (f : ℕ → E) :
    (h / 2) • ∑ j ∈ Finset.range (n + 2), (if j < n + 1 then (2 : ℝ) else 0) • f j =
      h • ∑ j ∈ Finset.range (n + 1), f j := by
  have hsum : ∑ j ∈ Finset.range (n + 2), (if j < n + 1 then (2 : ℝ) else 0) • f j =
      (2 : ℝ) • ∑ j ∈ Finset.range (n + 1), f j := by
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl _),
      zero_smul, add_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
  rw [hsum, smul_smul, div_mul_cancel₀ _ two_ne_zero]

/-- For explicit forward-Euler corrector weights ($a_{j, n+1} = 2$ for $j \le n$ and $0$ for
$j = n + 1$), the Adams–Moulton corrector reduces to `langevinPredictorStep`. -/
theorem langevinCorrectorStep_eq_predictorStep {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (N n : ℕ) (x xσ : ℕ → EuclideanSpace ℝ (Fin d)) :
    langevinCorrectorStep P Ψ (fun j k ↦ if j < k then 2 else 0)
      (fun j k ↦ if j < k then 2 else 0) N n x xσ =
      langevinPredictorStep P Ψ N n x xσ := by
  simp only [langevinCorrectorStep_def, langevinPredictorStep_def, half_smul_sum_ite_two]

end PredictorCorrector

section RecoveryExamples

/-- **Example 1 (Classical fractional Langevin model)**: for $\Phi(p) = p$ (`rlKernel`),
`langevinOp` reduces to Riemann–Liouville fractional integrals. -/
theorem langevinOp_rlKernel_eq {d : ℕ} (P : LangevinParams d)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    langevinOp P rlKernel x t =
      P.x₀ - riemannLiouvilleIntegral P.β 0 (fun s ↦ P.lam s • x s) t +
        riemannLiouvilleIntegral (P.α + P.β) 0 (langevinRhs P x) t + rlKernel P.β t • P.x₁ := by
  simp only [langevinOp_apply, dmfi_rlKernel_eq_riemannLiouvilleIntegral]

/-- Classical solutions for `rlKernel` coincide with the classical nested Caputo fractional
Langevin system (`MeasureTheory.caputoDeriv`). -/
theorem isClassicalLangevinSol_rlKernel_iff {d : ℕ} (P : LangevinParams d)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClassicalLangevinSol P rlKernel x ↔
      ContDiffOn ℝ 1 x (Icc 0 P.T) ∧
        ContDiffOn ℝ 1 (fun t ↦ caputoDeriv P.β 0 x t + P.lam t • x t) (Icc 0 P.T) ∧
        (∀ t ∈ Icc 0 P.T,
          caputoDeriv P.α 0 (fun s ↦ caputoDeriv P.β 0 x s + P.lam s • x s) t =
            langevinRhs P x t) ∧
        x 0 = P.x₀ ∧ caputoDeriv P.β 0 x 0 = P.x₁ := by
  simp only [isClassicalLangevinSol_iff, caputoDmfd_rlKernel_eq_caputoDeriv]

/-- **Example 2 (Exponentially tempered Langevin model)**: for $\Phi(p) = p + \mu$
(`temperedKernel μ`), `langevinOp` reduces to the tempered power-law integrals. -/
theorem langevinOp_temperedKernel_eq {d : ℕ} (P : LangevinParams d) (μ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    langevinOp P (temperedKernel μ) x t =
      P.x₀ - (∫ s in Ioo 0 t,
          (Real.exp (-μ * (t - s)) * (t - s) ^ (P.β - 1) / Real.Gamma P.β) •
            (P.lam s • x s)) +
        (∫ s in Ioo 0 t,
          (Real.exp (-μ * (t - s)) * (t - s) ^ (P.α + P.β - 1) / Real.Gamma (P.α + P.β)) •
            langevinRhs P x s) +
        (Real.exp (-μ * t) * t ^ (P.β - 1) / Real.Gamma P.β) • P.x₁ := by
  simp only [langevinOp_apply, dmfi_def, temperedKernel_def, rlKernel_def]
  simp_rw [mul_div_assoc]

/-- Concrete non-degenerate 2D instantiation of `LangevinParams 2` with `temperedKernel 1`,
proving existence and uniqueness of the mild solution on $[0, 1/4]$. -/
theorem existsUnique_mildLangevinSol_tempered_example :
    ∃ P : LangevinParams 2, P.A ≠ 0 ∧ P.B ≠ 0 ∧ P.x₀ ≠ 0 ∧
      (∃ x, IsMildLangevinSol P (temperedKernel 1) x) ∧
      ∀ x₁ x₂, IsMildLangevinSol P (temperedKernel 1) x₁ →
        IsMildLangevinSol P (temperedKernel 1) x₂ → EqOn x₁ x₂ (Icc 0 P.T) := by
  let P : LangevinParams 2 :=
    { T := 1 / 4, hT := by norm_num, α := 1 / 2, hα := by constructor <;> norm_num,
      β := 1 / 2, hβ := by constructor <;> norm_num, lam := fun _ ↦ 1 / 4,
      A := (1 / 4 : ℝ) • 1, B := (1 / 4 : ℝ) • 1, σ := fun t ↦ t / 2,
      F := fun _ u v ↦ (1 / 8 : ℝ) • (u + v), x₀ := WithLp.toLp 2 ![1, 2], x₁ := 0 }
  have hadm := isAdmissibleDMG_temperedKernel zero_lt_one
  have hΨβ := hadm.integrableOn P.hβ.1 P.hT
  have hΨαβ := hadm.integrableOn (add_pos P.hα.1 P.hβ.1) P.hT
  have hA_op : ‖P.A.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 4 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      rw [show P.A.toEuclideanLin.toContinuousLinearMap v = (1 / 4 : ℝ) • v by ext i; simp [P],
        norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hB_op : ‖P.B.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 / 4 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      rw [show P.B.toEuclideanLin.toContinuousLinearMap v = (1 / 4 : ℝ) • v by ext i; simp [P],
        norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hIβ : ∫ s in Ioo 0 P.T, ‖temperedKernel 1 P.β s‖ ≤ 1 := by
    have hle : ∫ s in Ioo 0 P.T, ‖temperedKernel 1 P.β s‖ ≤
        ∫ s in Ioo 0 (1 / 4), rlKernel (1 / 2) s := by
      refine setIntegral_mono_on hΨβ.norm (isAdmissibleDMG_rlKernel.integrableOn (by norm_num)
        (by norm_num)) measurableSet_Ioo fun s hs ↦ ?_
      have hpos : 0 ≤ temperedKernel 1 (1 / 2) s := mul_nonneg (Real.exp_pos _).le
        (div_nonneg (Real.rpow_nonneg hs.1.le _) (Real.Gamma_pos_of_pos (by norm_num)).le)
      rw [Real.norm_eq_abs, abs_of_nonneg hpos, temperedKernel_def]
      exact mul_le_of_le_one_left (div_nonneg (Real.rpow_nonneg hs.1.le _)
        (Real.Gamma_pos_of_pos (by norm_num)).le) (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
    have hval : ∫ s in Ioo 0 (1 / 4), rlKernel (1 / 2) s = 1 / Real.sqrt Real.pi := by
      have hc := riemannLiouvilleIntegral_const (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 4 by norm_num) (1 : ℝ)
      rw [← dmfi_rlKernel_eq_riemannLiouvilleIntegral, dmfi_def] at hc
      simp only [smul_eq_mul, mul_one, sub_zero] at hc
      rw [integral_comp_sub_left_Ioo_local (rlKernel (1 / 2)) (by norm_num)] at hc
      have hr : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have hG : Real.Gamma ((1 / 2 : ℝ) + 1) = 1 / 2 * Real.sqrt Real.pi := by
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      rw [hc, hr, hG]; field_simp
    exact (hle.trans hval.le).trans (div_le_one_of_le₀
      (Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])).le (Real.sqrt_nonneg _))
  have hIαβ : ∫ s in Ioo 0 P.T, ‖temperedKernel 1 (P.α + P.β) s‖ ≤ 1 / 4 := by
    rw [show P.α + P.β = 1 by norm_num [P], show P.T = 1 / 4 from rfl]
    have hle : ∫ s in Ioo (0 : ℝ) (1 / 4), ‖temperedKernel 1 1 s‖ ≤
        ∫ _ in Ioo (0 : ℝ) (1 / 4), (1 : ℝ) := by
      refine setIntegral_mono_on (hadm.integrableOn one_pos (by norm_num)).norm
        (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
        fun s hs ↦ ?_
      rw [Real.norm_eq_abs, temperedKernel_def, rlKernel_def]
      simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [hs.1])
    refine hle.trans (by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num)]; norm_num)
  have h_contr : (∫ s in Ioo 0 P.T, ‖temperedKernel 1 P.β s‖) * (1 / 4) +
      (∫ s in Ioo 0 P.T, ‖temperedKernel 1 (P.α + P.β) s‖) *
        (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
          ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * (1 / 8)) < 1 := by
    calc (∫ s in Ioo 0 P.T, ‖temperedKernel 1 P.β s‖) * (1 / 4) +
          (∫ s in Ioo 0 P.T, ‖temperedKernel 1 (P.α + P.β) s‖) *
            (‖P.A.toEuclideanLin.toContinuousLinearMap‖ +
              ‖P.B.toEuclideanLin.toContinuousLinearMap‖ + 2 * (1 / 8))
        ≤ 1 * (1 / 4) + (1 / 4) * (1 / 4 + 1 / 4 + 2 * (1 / 8)) := by gcongr
      _ < 1 := by norm_num
  have hsol := langevin_sol_unique_of_contraction P (temperedKernel 1) hΨβ hΨαβ
    continuousOn_const (Continuous.continuousOn (by dsimp [P]; fun_prop))
    (fun t ht ↦ ⟨div_nonneg ht.1 (by norm_num), by dsimp [P] at ht ⊢; linarith [ht.2]⟩)
    (Continuous.continuousOn (by dsimp [P]; fun_prop)) (Or.inl rfl)
    (fun _ _ ↦ by norm_num [P])
    (fun _ _ u₁ u₂ v₁ v₂ ↦ by
      rw [show P.F _ u₁ v₁ - P.F _ u₂ v₂ = (1 / 8 : ℝ) • ((u₁ - u₂) + (v₁ - v₂)) by
          simp only [P, smul_add]; module, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
    (by norm_num) (by norm_num) h_contr
  refine ⟨P, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, hsol⟩
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [P] at this
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [P] at this
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [P] at this

/-- Two-parameter Mittag–Leffler memory kernel from Section 4.4 Example 3:
$\Psi_\alpha(t) = t^{\alpha - 1} E_{\mu, \alpha}(-\theta t^\mu)$. -/
def mlKernel (μ θ α t : ℝ) : ℝ := t ^ (α - 1) * Real.mittagLeffler μ α (-θ * t ^ μ)

/-- Unfolding lemma for `mlKernel`. -/
lemma mlKernel_def (μ θ α : ℝ) :
    mlKernel μ θ α = fun t ↦ t ^ (α - 1) * Real.mittagLeffler μ α (-θ * t ^ μ) := by
  ext t; simp only [mlKernel]

/-- Evaluation lemma for `mlKernel`. -/
@[simp, grind =] theorem mlKernel_apply (μ θ α t : ℝ) :
    mlKernel μ θ α t = t ^ (α - 1) * Real.mittagLeffler μ α (-θ * t ^ μ) := by
  simp only [mlKernel]

/-- Prabhakar memory kernel generating `(p + θ p ^ (1 - μ)) ^ (-α)` in the Laplace domain:
$\Psi_\alpha^{\mathrm{Pr}}(t) = t^{\alpha - 1} E_{\mu, \alpha}^\alpha(-\theta t^\mu)$. -/
def prabhakarKernel (μ θ α t : ℝ) : ℝ := t ^ (α - 1) * Real.prabhakar μ α α (-θ * t ^ μ)

/-- Unfolding lemma for `prabhakarKernel`. -/
lemma prabhakarKernel_def (μ θ α : ℝ) :
    prabhakarKernel μ θ α = fun t ↦ t ^ (α - 1) * Real.prabhakar μ α α (-θ * t ^ μ) := by
  ext t; simp only [prabhakarKernel]

/-- Evaluation lemma for `prabhakarKernel`. -/
@[simp, grind =] theorem prabhakarKernel_apply (μ θ α t : ℝ) :
    prabhakarKernel μ θ α t = t ^ (α - 1) * Real.prabhakar μ α α (-θ * t ^ μ) := by
  simp only [prabhakarKernel]

/-- **Example 3 integral formula**: `dmfi` with `mlKernel μ θ α`. -/
theorem twoParamMittagLeffler_kernel_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ θ α : ℝ) (x : ℝ → E) (t : ℝ) :
    dmfi (mlKernel μ θ α) x t =
      ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) * Real.mittagLeffler μ α (-θ * (t - s) ^ μ)) • x s := by
  simp only [dmfi_def, mlKernel_apply]

/-- Local integrability of `mlKernel μ θ α` on `(0, a)` for `μ, α, a > 0`. -/
theorem integrableOn_mlKernel {μ α a : ℝ} (θ : ℝ) (hμ : 0 < μ) (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (mlKernel μ θ α) (Ioo 0 a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.mittagLeffler μ α (-θ * t ^ μ)) (Icc 0 a) :=
    (Real.contDiff_mittagLeffler hμ α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr hμ.le))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hrl : IntegrableOn (rlKernel α) (Ioo 0 a) := isAdmissibleDMG_rlKernel.integrableOn hα ha
  have hcont_ml : ContinuousOn (mlKernel μ θ α) (Ioo 0 a) := by
    rw [mlKernel_def]
    exact (ContinuousOn.rpow_const continuousOn_id fun (t : ℝ) (ht : t ∈ Ioo 0 a) ↦
      Or.inl ht.1.ne').mul (hcont.mono Ioo_subset_Icc_self)
  refine ((hrl.const_mul (Real.Gamma α)).norm.const_mul (max C 0)).mono'
    (hcont_ml.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [mlKernel_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  calc t ^ (α - 1) * |Real.mittagLeffler μ α (-θ * t ^ μ)|
      ≤ t ^ (α - 1) * max C 0 := mul_le_mul_of_nonneg_left
        ((hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) (Real.rpow_nonneg ht.1.le _)
    _ = max C 0 * ‖Real.Gamma α * rlKernel α t‖ := by
        rw [rlKernel_def, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hα).ne',
          Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]

/-- Laplace transform of `mlKernel μ θ α`: $p^{\mu - \alpha} / (p^\mu + \theta)$ for
$\theta < p^\mu$. -/
theorem realLaplaceTransform_mlKernel {μ θ α p : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    (hθ : 0 ≤ θ) (hp : 0 < p) (hdom : θ < p ^ μ) :
    LaplaceTransform.realLaplaceTransform (mlKernel μ θ α) p = p ^ (μ - α) / (p ^ μ + θ) := by
  have hw : |(-θ)| < p ^ μ := by rwa [abs_neg, abs_of_nonneg hθ]
  rw [mlKernel_def, LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler hμ hα hp hw,
    sub_neg_eq_add]

/-- The Prabhakar kernel `prabhakarKernel μ θ` is a genuine dynamic-memory kernel for the
Laplace generator $\Phi(p) = p + \theta p^{1 - \mu}$ with abscissa $p_0 = \theta^{1 / \mu}$. -/
theorem isDMK_prabhakarKernel {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    IsDMK (fun p ↦ p + θ * p ^ (1 - μ)) (prabhakarKernel μ θ) (θ ^ (1 / μ)) := by
  refine ⟨Real.rpow_nonneg hθ.le _, fun α hα p hp ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_le_of_lt (Real.rpow_nonneg hθ.le _) hp
  have hw : |(-θ)| < p ^ μ := by
    rw [abs_neg, abs_of_pos hθ]
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hθ.le _) hp hμ
    rwa [← Real.rpow_mul hθ.le, one_div_mul_cancel hμ.ne', Real.rpow_one] at h1
  refine ⟨?_, ?_⟩
  · rw [prabhakarKernel_def]
    exact Real.integrableOn_exp_neg_mul_rpow_mul_prabhakar hμ hα hα hp_pos hw
  · dsimp only
    have hL := LaplaceTransform.realLaplaceTransform_rpow_mul_prabhakar
      hμ hα hα hp_pos hw (w := -θ)
    simp only [sub_neg_eq_add] at hL
    have hfac : p + θ * p ^ (1 - μ) = p ^ (1 - μ) * (p ^ μ + θ) := by
      rw [mul_add, ← Real.rpow_add hp_pos, show (1 - μ) + μ = 1 by ring, Real.rpow_one, mul_comm θ]
    have hpμ_pos : 0 < p ^ μ + θ := add_pos (Real.rpow_pos_of_pos hp_pos _) hθ
    rw [prabhakarKernel_def, hL, hfac,
      Real.mul_rpow (Real.rpow_nonneg hp_pos.le _) hpμ_pos.le,
      ← Real.rpow_mul hp_pos.le, show (1 - μ) * (-α) = μ * α - α by ring,
      Real.rpow_neg hpμ_pos.le, div_eq_mul_inv]

/-- **Example 3 discrepancy**: for $\mu, \theta > 0$, the two-parameter Mittag–Leffler kernel
`mlKernel μ θ` cannot be a dynamic-memory kernel for any generator $\Phi$ and abscissa $p_0$. -/
theorem not_isDMK_mlKernel {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    ¬ ∃ Φ p₀, IsDMK Φ (mlKernel μ θ) p₀ := by
  rintro ⟨Φ, p₀, hDMK⟩
  let p : ℝ := max p₀ (θ ^ (1 / μ)) + 1
  have hp0 : p₀ < p := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hpθ : θ ^ (1 / μ) < p := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hp_pos : 0 < p := lt_of_le_of_lt (Real.rpow_nonneg hθ.le _) hpθ
  have hdom : θ < p ^ μ := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hθ.le _) hpθ hμ
    rwa [← Real.rpow_mul hθ.le, one_div_mul_cancel hμ.ne', Real.rpow_one] at h1
  have hL1 := (hDMK.laplace_eq one_pos hp0).symm.trans
    (realLaplaceTransform_mlKernel hμ one_pos hθ.le hp_pos hdom)
  have hL2 := (hDMK.laplace_eq two_pos hp0).symm.trans
    (realLaplaceTransform_mlKernel hμ two_pos hθ.le hp_pos hdom)
  have hpμ_pos : 0 < p ^ μ + θ := add_pos (Real.rpow_pos_of_pos hp_pos _) hθ
  have hpow1 : (p ^ (μ - 1) / (p ^ μ + θ)) ^ 2 = p ^ (μ - 2) / (p ^ μ + θ) := by
    rw [← hL1, ← hL2, Real.rpow_neg_one, inv_pow,
      show (-(2 : ℝ)) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
    exact (zpow_neg (Φ p) 2).symm
  rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hpμ_pos.ne') hpμ_pos.ne'] at hpow1
  have hmul : (p ^ (μ - 1)) ^ 2 = p ^ (μ - 2) * (p ^ μ + θ) :=
    mul_right_cancel₀ hpμ_pos.ne' (by linear_combination hpow1)
  have h2μ : (p ^ (μ - 1)) ^ 2 = p ^ (μ - 2) * p ^ μ := by
    rw [← Real.rpow_natCast (p ^ (μ - 1)) 2, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1; ring
  have htheta : p ^ (μ - 2) * θ = 0 := by linarith
  have hpos2 : 0 < p ^ (μ - 2) * θ := mul_pos (Real.rpow_pos_of_pos hp_pos _) hθ
  linarith

end RecoveryExamples

end
end Papers.arxiv_2605_26326
