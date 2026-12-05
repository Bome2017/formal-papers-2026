module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2608_24081.DeterminantLift

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Planar Strong Two-Term Determinant-Power Inequality

This module formalizes Section 3.2 (`lem:laplace` and the affirmative planar part of
`thm:determinant-ineq-2`) of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`):

1. **Laplace-type integral representation (`rpow_eq_const_mul_integral_one_sub_cos`)**: for every
   $0 < p < 2$, there exists $c_p > 0$ such that
   $|x|^p = c_p \int_0^\infty (1 - \cos(tx)) / t^{p+1}\,dt$ for all $x \in \mathbb{R}$.
2. **Affirmative planar strong inequality (`determinantRatio_strong_finTwo`,
   `strongDeterminantQuestion_finTwo`)**: for every $0 < p < 2$, finite sequence $\mathcal{U}$ in
   $\mathbb{R}^2$, unit vector $v \in \mathbb{S}^1$, and split index $N'$,
   $R_{\mathcal{U},v}^{(p)}[1,N'] + R_{\mathcal{U},v}^{(p)}[N'+1,N] \le
   R_{\mathcal{U},v}^{(p)}[1,N]$.

## Main declarations

- `Papers.arxiv_2608_24081.rpow_eq_const_mul_integral_one_sub_cos`
- `Papers.arxiv_2608_24081.determinantRatio_strong_finTwo`
- `Papers.arxiv_2608_24081.strongDeterminantQuestion_finTwo`

## Source correspondence

- Lemma `lem:laplace` (L1276–1290): `rpow_eq_const_mul_integral_one_sub_cos`.
- Theorem `thm:determinant-ineq-2`, affirmative planar part (L266–269, L1291–1370):
  `determinantRatio_strong_finTwo`, `strongDeterminantQuestion_finTwo`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_24081

section LaplaceRepresentation

private def laplaceIntegrand (p x t : ℝ) : ℝ :=
  (1 - Real.cos (t * x)) / t ^ (p + 1)

private lemma laplaceIntegrand_nonneg {p : ℝ} (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ laplaceIntegrand p x t :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg ht.le _)

private lemma continuousOn_laplaceIntegrand (p x : ℝ) :
    ContinuousOn (laplaceIntegrand p x) (Ioi 0) :=
  ContinuousOn.div
    (continuous_const.sub
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne')
    fun _ ht ↦ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'

private lemma integrableOn_laplaceIntegrand_one_Ioc {p : ℝ} (hp₂ : p < 2) :
    IntegrableOn (laplaceIntegrand p 1) (Ioc 0 1) := by
  refine IntegrableOn.congr_set_ae (t := Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
  refine ⟨((continuousOn_laplaceIntegrand p 1).mono Ioo_subset_Ioi_self).aestronglyMeasurable
    measurableSet_Ioo, HasFiniteIntegral.mono' (g := fun t : ℝ ↦ (1 / 2) * t ^ (1 - p))
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul
        (1 / 2)).hasFiniteIntegral (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)⟩
  rw [Real.norm_of_nonneg (laplaceIntegrand_nonneg 1 ht.1)]
  have hcos : 1 - Real.cos (t * 1) ≤ t ^ 2 / 2 := by
    rw [mul_one]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hpow : t ^ 2 / t ^ (p + 1) = t ^ (1 - p) := by
    rw [← Real.rpow_two t, ← Real.rpow_sub ht.1]; ring_nf
  calc (1 - Real.cos (t * 1)) / t ^ (p + 1)
      ≤ (t ^ 2 / 2) / t ^ (p + 1) := div_le_div_of_nonneg_right hcos (Real.rpow_nonneg ht.1.le _)
    _ = (1 / 2) * t ^ (1 - p) := by rw [← hpow]; ring

private lemma integrableOn_laplaceIntegrand_one_Ioi {p : ℝ} (hp₀ : 0 < p) :
    IntegrableOn (laplaceIntegrand p 1) (Ioi 1) := by
  refine ⟨((continuousOn_laplaceIntegrand p 1).mono
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi,
    HasFiniteIntegral.mono' (g := fun t : ℝ ↦ 2 * t ^ (-(p + 1)))
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2).hasFiniteIntegral
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)⟩
  have ht₀ : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (laplaceIntegrand_nonneg 1 ht₀)]
  have hcos : 1 - Real.cos (t * 1) ≤ 2 := by linarith [Real.neg_one_le_cos (t * 1)]
  calc (1 - Real.cos (t * 1)) / t ^ (p + 1)
      ≤ 2 / t ^ (p + 1) := div_le_div_of_nonneg_right hcos (Real.rpow_nonneg ht₀.le _)
    _ = 2 * t ^ (-(p + 1)) := by rw [div_eq_mul_inv, ← Real.rpow_neg ht₀.le]

private lemma integrableOn_laplaceIntegrand_one {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    IntegrableOn (laplaceIntegrand p 1) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (integrableOn_laplaceIntegrand_one_Ioc hp₂).union
    (integrableOn_laplaceIntegrand_one_Ioi hp₀)

private lemma laplaceIntegrand_scale {p x t : ℝ} (hx : x ≠ 0) (ht : 0 < t) :
    laplaceIntegrand p x t = |x| ^ (p + 1) * laplaceIntegrand p 1 (|x| * t) := by
  have ha : 0 < |x| := abs_pos.mpr hx
  have hcos : Real.cos (t * x) = Real.cos (|x| * t * 1) := by
    rw [mul_one]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg, ← Real.cos_neg (t * x)]; congr 1; ring
    · rw [abs_of_pos hpos, mul_comm]
  simp only [laplaceIntegrand, hcos]; rw [Real.mul_rpow ha.le ht.le]
  have hpow : |x| ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [hpow]

private lemma integrableOn_laplaceIntegrand {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) (x : ℝ) :
    IntegrableOn (laplaceIntegrand p x) (Ioi 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact integrableOn_zero.congr_fun (fun t _ ↦ by simp [laplaceIntegrand]) measurableSet_Ioi
  · have ha : 0 < |x| := abs_pos.mpr hx
    have hcomp : IntegrableOn (fun t ↦ laplaceIntegrand p 1 (|x| * t)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff (laplaceIntegrand p 1) 0 ha, mul_zero]
      exact integrableOn_laplaceIntegrand_one hp₀ hp₂
    exact IntegrableOn.congr_fun (hcomp.const_mul (|x| ^ (p + 1)))
      (fun t ht ↦ (laplaceIntegrand_scale hx ht).symm) measurableSet_Ioi

private lemma integral_laplaceIntegrand_one_pos {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    0 < ∫ t in Ioi 0, laplaceIntegrand p 1 t := by
  have hint := integrableOn_laplaceIntegrand_one hp₀ hp₂
  have hsub_oi : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)
  have hpos_sub : 0 < ∫ t in Ioo (1 : ℝ) 2, laplaceIntegrand p 1 t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        laplaceIntegrand_nonneg 1 (zero_lt_one.trans ht.1))
      (hint.mono_set hsub_oi)]
    have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support (laplaceIntegrand p 1) ∩ Ioo 1 2 := fun t ht ↦ by
      refine ⟨?_, ht⟩
      have ht₀ : 0 < t := zero_lt_one.trans ht.1
      have hcos : Real.cos (t * 1) < 1 := by
        rw [mul_one, ← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨ht₀.le, ht.2.le.trans Real.two_le_pi⟩ ht₀
      exact ne_of_gt (div_pos (sub_pos.mpr hcos) (Real.rpow_pos_of_pos ht₀ _))
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
  exact hpos_sub.trans_le (setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ laplaceIntegrand_nonneg 1 ht)
    (.of_forall hsub_oi))

/-- Integral representation $|x|^p = c_p \int_0^\infty \frac{1 - \cos(tx)}{t^{p+1}}\,dt$ for
$0 < p < 2$ (`lem:laplace`). -/
theorem rpow_eq_const_mul_integral_one_sub_cos {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      |x| ^ p = c * ∫ t in Ioi (0 : ℝ), (1 - Real.cos (t * x)) / t ^ (p + 1) := by
  let I₀ : ℝ := ∫ t in Ioi (0 : ℝ), laplaceIntegrand p 1 t
  have hI₀ : 0 < I₀ := integral_laplaceIntegrand_one_pos hp₀ hp₂
  refine ⟨I₀⁻¹, inv_pos.mpr hI₀, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hp₀.ne']
  · have ha : 0 < |x| := abs_pos.mpr hx
    have heq : (∫ t in Ioi (0 : ℝ), laplaceIntegrand p x t) = |x| ^ p * I₀ := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ laplaceIntegrand_scale hx ht,
        integral_const_mul, integral_comp_mul_left_Ioi (laplaceIntegrand p 1) 0 ha,
        mul_zero, smul_eq_mul, Real.rpow_add_one ha.ne', mul_assoc,
        ← mul_assoc |x|, mul_inv_cancel₀ ha.ne', one_mul]
    change |x| ^ p = I₀⁻¹ * ∫ t in Ioi (0 : ℝ), laplaceIntegrand p x t
    rw [heq, mul_left_comm, inv_mul_cancel₀ hI₀.ne', mul_one]

end LaplaceRepresentation

section PlanarStrongInequality

private def rotToE0 (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![v 0 * x 0 + v 1 * x 1, -(v 1) * x 0 + v 0 * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private lemma finTwo_unit_sq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq v
  rw [hv, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at hsq
  exact hsq.symm

private lemma rotToE0_norm {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖rotToE0 v x‖ = ‖x‖ := by
  have hsq : ‖rotToE0 v x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotToE0, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    calc (v 0 * x 0 + v 1 * x 1) ^ 2 + (-(v 1) * x 0 + v 0 * x 1) ^ 2
        = (v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [finTwo_unit_sq hv, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def orthMapToE0 {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (⟨rotToE0 v, rotToE0_norm hv⟩ :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearIsometryEquiv rfl

private lemma orthMapToE0_apply_self {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    orthMapToE0 hv v = EuclideanSpace.single 0 1 := by
  have hv2 := finTwo_unit_sq hv
  ext i; fin_cases i
  · simp only [orthMapToE0, rotToE0, EuclideanSpace.single]
    change v 0 * v 0 + v 1 * v 1 = 1; linarith
  · simp only [orthMapToE0, rotToE0, EuclideanSpace.single]
    change -(v 1) * v 0 + v 0 * v 1 = 0; ring

private lemma determinantNum_finTwo_eq_sum_pairs {N : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) (p : ℝ) (I : Finset (Fin N)) :
    determinantNum U p I =
      ∑ ij ∈ I.offDiag.filter (fun ij ↦ ij.1 < ij.2),
        |U ij.1 0 * U ij.2 1 - U ij.2 0 * U ij.1 1| ^ p := by
  rw [determinantNum_def]
  refine (Finset.sum_nbij (fun ij : Fin N × Fin N ↦ ({ij.1, ij.2} : Finset (Fin N)))
    (fun ij hij ↦ by
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hij
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hij.1.1 (Finset.singleton_subset_iff.mpr hij.1.2.1),
         Finset.card_pair hij.2.ne⟩))
    (fun ij₁ hij₁ ij₂ hij₂ heq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hij₁ hij₂
      obtain ⟨ha, hb⟩ := pairFin_inj hij₁.2 hij₂.2 heq; exact Prod.ext ha hb)
    (fun M hM ↦ by
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hM; let emb := M.orderEmbOfFin hM.2
      have hlt : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
      refine ⟨(emb 0, emb 1), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨hM.1 (M.orderEmbOfFin_mem hM.2 0), hM.1 (M.orderEmbOfFin_mem hM.2 1), hlt.ne⟩, hlt⟩),
        Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
          (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 1)))
          (by rw [hM.2, Finset.card_pair hlt.ne])⟩)
    (fun ij hij ↦ by
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hij
      have hcard : ({ij.1, ij.2} : Finset (Fin N)).card = 2 := Finset.card_pair hij.2.ne
      rw [dite_eq_left_of_eq_true (eq_true hcard)]
      have hw : (fun k : Fin 2 ↦ U (({ij.1, ij.2} : Finset (Fin N)).orderEmbOfFin hcard k)) =
          ![U ij.1, U ij.2] := by ext k; rw [orderEmbOfFin_pair hij.2 hcard]; fin_cases k <;> rfl
      rw [hw, fullAbsDet_def, Matrix.det_fin_two]; simp [mul_comm])).symm

private lemma two_mul_determinantNum_finTwo {N : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) {p : ℝ} (hp₀ : 0 < p) (I : Finset (Fin N)) :
    2 * determinantNum U p I = ∑ i ∈ I, ∑ j ∈ I, |U i 0 * U j 1 - U j 0 * U i 1| ^ p := by
  let f : Fin N → Fin N → ℝ := fun i j ↦ |U i 0 * U j 1 - U j 0 * U i 1| ^ p
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun ij ↦ ij.1 = ij.2),
    Finset.sum_eq_zero (fun ij hij ↦ by
      dsimp only [f]; rw [(Finset.mem_filter.mp hij).2]; simp [Real.zero_rpow hp₀.ne']), zero_add,
    show (I ×ˢ I).filter (fun ij ↦ ¬ij.1 = ij.2) = I.offDiag by
      ext ij; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, and_assoc],
    ← Finset.sum_filter_add_sum_filter_not I.offDiag (fun ij ↦ ij.1 < ij.2),
    determinantNum_finTwo_eq_sum_pairs]
  have hswap : (∑ ij ∈ I.offDiag.filter (fun ij ↦ ¬ij.1 < ij.2), f ij.1 ij.2) =
      ∑ ij ∈ I.offDiag.filter (fun ij ↦ ij.1 < ij.2), f ij.1 ij.2 :=
    Finset.sum_nbij Prod.swap
      (fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_offDiag, not_lt] at hij
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨hij.1.2.1, hij.1.1, hij.1.2.2.symm⟩, lt_of_le_of_ne hij.2 hij.1.2.2.symm⟩))
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ij hij ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hij
        exact ⟨(ij.2, ij.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hij.1.2.1, hij.1.1, hij.1.2.2.symm⟩, not_lt.mpr hij.2.le⟩), rfl⟩)
      (fun _ _ ↦ by simp [f, abs_sub_comm])
  rw [hswap, two_mul]

private lemma determinantDen_e0_finTwo {N : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) (p : ℝ) (I : Finset (Fin N)) :
    determinantDen U (EuclideanSpace.single 0 1) p I = ∑ i ∈ I, |U i 1| ^ p := by
  rw [determinantDen_def]; simp only [show 2 - 1 = 1 from rfl]
  refine (Finset.sum_nbij (fun i : Fin N ↦ ({i} : Finset (Fin N)))
    (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi), Finset.card_singleton i⟩))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun M hM ↦ by
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.card_eq_one] at hM
      rcases hM with ⟨hsub, ⟨i, rfl⟩⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.singleton_subset_iff.mp hsub), rfl⟩)
    (fun i _ ↦ by
      rw [dite_eq_left_of_eq_true (eq_true (Finset.card_singleton i))]
      have hw : (fun k : Fin 1 ↦
          U (({i} : Finset (Fin N)).orderEmbOfFin (Finset.card_singleton i) k)) = ![U i] := by
        ext k; fin_cases k; simp
      rw [hw, projAbsDet_eq_fullAbsDet_snoc (by omega)
        (by simp : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1), fullAbsDet_def,
        Matrix.det_fin_two]
      simp [EuclideanSpace.single, abs_neg])).symm

private lemma determinantRatioOn_e0_finTwo_split {N : ℕ}
    (U : Fin N → EuclideanSpace ℝ (Fin 2)) {p : ℝ} (hp₀ : 0 < p) (I : Finset (Fin N)) :
    let I₀ := I.filter (fun i ↦ U i 1 = 0); let I₁ := I.filter (fun i ↦ U i 1 ≠ 0)
    let D : ℝ := ∑ i ∈ I₁, |U i 1| ^ p
    (D = 0 → determinantRatioOn U (EuclideanSpace.single 0 1) p I = 0) ∧
    (0 < D → determinantRatioOn U (EuclideanSpace.single 0 1) p I = (∑ i ∈ I₀, |U i 0| ^ p) +
        (1 / 2) * (∑ i ∈ I₁, ∑ j ∈ I₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / D) := by
  intro I₀ I₁ D
  have hden_eq : determinantDen U (EuclideanSpace.single 0 1) p I = D := by
    rw [determinantDen_e0_finTwo, ← Finset.sum_filter_add_sum_filter_not I (fun i ↦ U i 1 = 0),
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, abs_zero, Real.zero_rpow hp₀.ne']), zero_add]
  refine ⟨fun hD0 ↦ by rw [determinantRatioOn_def, hden_eq, hD0, div_zero], fun hDpos ↦ ?_⟩
  have hunion : I = I₀ ∪ I₁ := by
    ext i; simp only [I₀, I₁, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
    (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi0).2
  have h2num : 2 * determinantNum U p I = 2 * (∑ i ∈ I₀, |U i 0| ^ p) * D +
      ∑ i ∈ I₁, ∑ j ∈ I₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p := by
    rw [two_mul_determinantNum_finTwo U hp₀, hunion, Finset.sum_union hdisj]
    simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
    have h00 : (∑ i ∈ I₀, ∑ j ∈ I₀, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, mul_zero, mul_zero,
          sub_self, abs_zero, Real.zero_rpow hp₀.ne']
    have h01 : (∑ i ∈ I₀, ∑ j ∈ I₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) =
        (∑ i ∈ I₀, |U i 0| ^ p) * D := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, mul_zero, sub_zero, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have h10 : (∑ i ∈ I₁, ∑ j ∈ I₀, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) =
        (∑ i ∈ I₀, |U i 0| ^ p) * D := by
      rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(Finset.mem_filter.mp hj).2, mul_zero, zero_sub, abs_neg, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [h00, h01, h10]; ring
  rw [determinantRatioOn_def, hden_eq, show determinantNum U p I = (∑ i ∈ I₀, |U i 0| ^ p) * D +
    (1 / 2) * (∑ i ∈ I₁, ∑ j ∈ I₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) by linarith]
  field_simp [hDpos.ne']

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, IntegrableOn (F i) (Ioi 0)) :
    IntegrableOn (fun u ↦ ∑ i ∈ s, F i u) (Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr_fun
        (fun u _ ↦ by rw [Pi.add_apply, Finset.sum_insert ha]) measurableSet_Ioi

private lemma sum_setIntegral_Ioi {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, IntegrableOn (F i) (Ioi 0)) :
    (∑ i ∈ s, ∫ u in Ioi (0 : ℝ), F i u) = ∫ u in Ioi (0 : ℝ), ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi),
      ← integral_add (hF a (Finset.mem_insert_self a s))
        (integrableOn_finset_sum_Ioi s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [Finset.sum_insert ha]

private lemma signed_kernel_integral_nonpos {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {N : ℕ} (σ s : Fin N → ℝ) (hσ : ∑ i : Fin N, σ i = 0) :
    ∑ i : Fin N, ∑ j : Fin N, σ i * σ j * |s i - s j| ^ p ≤ 0 := by
  obtain ⟨c, hc, hrep⟩ := rpow_eq_const_mul_integral_one_sub_cos hp₀ hp₂
  have hfactor : (∑ i : Fin N, ∑ j : Fin N, σ i * σ j * |s i - s j| ^ p) =
      c * ∑ ij : Fin N × Fin N,
        ∫ u in Ioi (0 : ℝ), (σ ij.1 * σ ij.2) * laplaceIntegrand p (s ij.1 - s ij.2) u := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrep (s i - s j)]; dsimp only [laplaceIntegrand]; rw [integral_const_mul]; ring
  rw [hfactor]; refine mul_nonpos_of_nonneg_of_nonpos hc.le ?_
  rw [sum_setIntegral_Ioi Finset.univ
    (fun ij : Fin N × Fin N ↦ fun u ↦ (σ ij.1 * σ ij.2) * laplaceIntegrand p (s ij.1 - s ij.2) u)
    fun ij _ ↦
      (integrableOn_laplaceIntegrand hp₀ hp₂ (s ij.1 - s ij.2)).const_mul (σ ij.1 * σ ij.2)]
  refine setIntegral_nonpos measurableSet_Ioi fun u hu ↦ ?_
  have hu₀ : 0 < u := mem_Ioi.mp hu
  have hsum_u : (∑ ij : Fin N × Fin N, (σ ij.1 * σ ij.2) * laplaceIntegrand p (s ij.1 - s ij.2) u) =
      -((u ^ (p + 1))⁻¹ * ((∑ i : Fin N, σ i * Real.cos (u * s i)) ^ 2 +
        (∑ i : Fin N, σ i * Real.sin (u * s i)) ^ 2)) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i j : Fin N, (σ i * σ j) * laplaceIntegrand p (s i - s j) u =
        (u ^ (p + 1))⁻¹ * (σ i * σ j - (σ i * Real.cos (u * s i)) * (σ j * Real.cos (u * s j)) -
          (σ i * Real.sin (u * s i)) * (σ j * Real.sin (u * s j))) := fun i j ↦ by
      simp only [laplaceIntegrand, div_eq_mul_inv, mul_sub, Real.cos_sub]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h0 : (∑ i : Fin N, ∑ j : Fin N, σ i * σ j) = 0 := by
      simp_rw [← Finset.mul_sum, hσ, mul_zero, Finset.sum_const_zero]
    have hc2 : (∑ i : Fin N, ∑ j : Fin N,
        (σ i * Real.cos (u * s i)) * (σ j * Real.cos (u * s j))) =
        (∑ i : Fin N, σ i * Real.cos (u * s i)) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hs2 : (∑ i : Fin N, ∑ j : Fin N,
        (σ i * Real.sin (u * s i)) * (σ j * Real.sin (u * s j))) =
        (∑ i : Fin N, σ i * Real.sin (u * s i)) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [h0, hc2, hs2]; ring
  rw [hsum_u]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hu₀.le _)) (by positivity))

private lemma determinantRatio_strong_e0_finTwo {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {N N' : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin 2)) :
    determinantRatio U (EuclideanSpace.single 0 1) p 1 N' +
      determinantRatio U (EuclideanSpace.single 0 1) p (N' + 1) N ≤
      determinantRatio U (EuclideanSpace.single 0 1) p 1 N := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  rcases eq_or_ne N' 0 with rfl | hN'0
  · rw [determinantRatio_of_gt (by omega) U e₀ p (by omega : 0 < 1), zero_add]
  rcases le_or_gt N N' with hNN' | hN'N
  · rw [determinantRatio_of_gt (by omega) U e₀ p (by omega : N < N' + 1), add_zero,
      determinantRatio_def, determinantRatio_def,
      show indexSlice N 1 N' = indexSlice N 1 N by ext i; simp only [mem_indexSlice_iff]; omega]
  let A := indexSlice N 1 N'; let B := indexSlice N (N' + 1) N; let C := indexSlice N 1 N
  have hAB_union : C = A ∪ B := by
    ext i; simp only [C, A, B, mem_indexSlice_iff, Finset.mem_union]; omega
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    simp only [A, B, mem_indexSlice_iff] at hiA hiB; omega
  let A₀ := A.filter (fun i ↦ U i 1 = 0); let A₁ := A.filter (fun i ↦ U i 1 ≠ 0)
  let B₀ := B.filter (fun i ↦ U i 1 = 0); let B₁ := B.filter (fun i ↦ U i 1 ≠ 0)
  let C₀ := C.filter (fun i ↦ U i 1 = 0); let C₁ := C.filter (fun i ↦ U i 1 ≠ 0)
  let DA : ℝ := ∑ i ∈ A₁, |U i 1| ^ p; let DB : ℝ := ∑ i ∈ B₁, |U i 1| ^ p
  let DC : ℝ := ∑ i ∈ C₁, |U i 1| ^ p
  have hC₀ : C₀ = A₀ ∪ B₀ := by simp only [C₀, A₀, B₀, hAB_union, Finset.filter_union]
  have hC₀_disj : Disjoint A₀ B₀ :=
    hAB_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hC₁ : C₁ = A₁ ∪ B₁ := by simp only [C₁, A₁, B₁, hAB_union, Finset.filter_union]
  have hC₁_disj : Disjoint A₁ B₁ :=
    hAB_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hDC_eq : DC = DA + DB := by simp only [DC, DA, DB, hC₁, Finset.sum_union hC₁_disj]
  have hDA_nn : 0 ≤ DA := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hDB_nn : 0 ≤ DB := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [determinantRatio_def, determinantRatio_def, determinantRatio_def]
  change determinantRatioOn U e₀ p A + determinantRatioOn U e₀ p B ≤ determinantRatioOn U e₀ p C
  have hzero_side : ∀ {X Y : Finset (Fin N)}, C = X ∪ Y → Disjoint X Y →
      (∑ i ∈ X.filter (fun i ↦ U i 1 ≠ 0), |U i 1| ^ p) = 0 →
      determinantRatioOn U e₀ p X + determinantRatioOn U e₀ p Y ≤ determinantRatioOn U e₀ p C := by
    intro X Y hXY hdisj hX0
    rw [(determinantRatioOn_e0_finTwo_split U hp₀ X).1 hX0, zero_add]
    have hX₁ : X.filter (fun i ↦ U i 1 ≠ 0) = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      have ht := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).mp hX0 i hi
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (Finset.mem_filter.mp hi).2) p).ne' ht
    have hC₁Y : C₁ = Y.filter (fun i ↦ U i 1 ≠ 0) := by
      simp only [C₁, hXY, Finset.filter_union, hX₁, Finset.empty_union]
    let DY : ℝ := ∑ i ∈ Y.filter (fun i ↦ U i 1 ≠ 0), |U i 1| ^ p
    rcases eq_or_lt_of_le (Finset.sum_nonneg (s := Y.filter (fun i ↦ U i 1 ≠ 0))
        (f := fun i ↦ |U i 1| ^ p) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) with hDY0 | hDYpos
    · rw [(determinantRatioOn_e0_finTwo_split U hp₀ Y).1 hDY0.symm, ← determinantRatio_def]
      exact determinantRatio_nonneg U e₀ p 1 N
    · have hDC_Y : DC = DY := by simp [DC, DY, hC₁Y]
      have hDCpos' : 0 < ∑ i ∈ C.filter (fun i ↦ U i 1 ≠ 0), |U i 1| ^ p := by
        change 0 < DC; rw [hDC_Y]; exact hDYpos
      rw [(determinantRatioOn_e0_finTwo_split U hp₀ Y).2 hDYpos,
        (determinantRatioOn_e0_finTwo_split U hp₀ C).2 hDCpos']
      change (∑ i ∈ Y.filter (fun i ↦ U i 1 = 0), |U i 0| ^ p) +
          (1 / 2) * (∑ i ∈ Y.filter (fun i ↦ U i 1 ≠ 0), ∑ j ∈ Y.filter (fun i ↦ U i 1 ≠ 0),
            |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DY ≤
        (∑ i ∈ C₀, |U i 0| ^ p) +
          (1 / 2) * (∑ i ∈ C₁, ∑ j ∈ C₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DC
      rw [show C₀ = X.filter (fun i ↦ U i 1 = 0) ∪ Y.filter (fun i ↦ U i 1 = 0) by
          simp only [C₀, hXY, Finset.filter_union],
        Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hC₁Y, hDC_Y]
      linarith [Finset.sum_nonneg (s := X.filter (fun i ↦ U i 1 = 0)) (f := fun i ↦ |U i 0| ^ p)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p]
  rcases eq_or_lt_of_le hDA_nn with hDA0 | hDApos
  · exact hzero_side hAB_union hAB_disj hDA0.symm
  rcases eq_or_lt_of_le hDB_nn with hDB0 | hDBpos
  · rw [add_comm]
    exact hzero_side (hAB_union.trans (Finset.union_comm A B)) hAB_disj.symm hDB0.symm
  have hDCpos : 0 < DC := by linarith
  rw [(determinantRatioOn_e0_finTwo_split U hp₀ A).2 hDApos,
    (determinantRatioOn_e0_finTwo_split U hp₀ B).2 hDBpos,
    (determinantRatioOn_e0_finTwo_split U hp₀ C).2 hDCpos]
  change ((∑ i ∈ A₀, |U i 0| ^ p) +
      (1 / 2) * (∑ i ∈ A₁, ∑ j ∈ A₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DA) +
    ((∑ i ∈ B₀, |U i 0| ^ p) +
      (1 / 2) * (∑ i ∈ B₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DB) ≤
    (∑ i ∈ C₀, |U i 0| ^ p) +
      (1 / 2) * (∑ i ∈ C₁, ∑ j ∈ C₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DC
  rw [hC₀, Finset.sum_union hC₀_disj]
  suffices hmain : (∑ i ∈ A₁, ∑ j ∈ A₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DA +
      (∑ i ∈ B₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DB ≤
      (∑ i ∈ C₁, ∑ j ∈ C₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / DC by
    have hhalf := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [mul_add, mul_div_assoc] at hhalf ⊢; linarith
  let s : Fin N → ℝ := fun i ↦ if U i 1 = 0 then 0 else U i 0 / U i 1
  let a : Fin N → ℝ := fun i ↦ if i ∈ A₁ then |U i 1| ^ p / DA else 0
  let b : Fin N → ℝ := fun i ↦ if i ∈ B₁ then |U i 1| ^ p / DB else 0
  let σ : Fin N → ℝ := fun i ↦ a i - b i
  have hσ : ∑ i : Fin N, σ i = 0 := by
    have hsumA : (∑ i : Fin N, a i) = 1 := by
      simp only [a, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      exact div_self hDApos.ne'
    have hsumB : (∑ i : Fin N, b i) = 1 := by
      simp only [b, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      exact div_self hDBpos.ne'
    simp only [σ, Finset.sum_sub_distrib, hsumA, hsumB, sub_self]
  have hker := signed_kernel_integral_nonpos hp₀ hp₂ σ s hσ
  have hterm_eq : ∀ i j : Fin N, U i 1 ≠ 0 → U j 1 ≠ 0 →
      |U i 1| ^ p * |U j 1| ^ p * |s i - s j| ^ p = |U i 0 * U j 1 - U j 0 * U i 1| ^ p :=
    fun i j hyi hyj ↦ by
      simp only [s, hyi, hyj, ↓reduceIte, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ← Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
      congr 1; rw [← abs_mul, ← abs_mul]; congr 1; field_simp [hyi, hyj]
  have hBA : (∑ i ∈ B₁, ∑ j ∈ A₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) =
      (∑ i ∈ A₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [abs_sub_comm]
  have hblock : ∀ (X Y : Finset (Fin N)) (DX DY : ℝ),
      (∀ i ∈ X, U i 1 ≠ 0) → (∀ j ∈ Y, U j 1 ≠ 0) →
      (∑ i : Fin N, ∑ j : Fin N, (if i ∈ X then |U i 1| ^ p / DX else 0) *
        (if j ∈ Y then |U j 1| ^ p / DY else 0) * |s i - s j| ^ p) =
        (∑ i ∈ X, ∑ j ∈ Y, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DX * DY) := by
    intro X Y DX DY hX hY
    have hinner : ∀ i : Fin N, (∑ j : Fin N, (if i ∈ X then |U i 1| ^ p / DX else 0) *
          (if j ∈ Y then |U j 1| ^ p / DY else 0) * |s i - s j| ^ p) =
        if i ∈ X then (∑ j ∈ Y, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DX * DY) else 0 := by
      intro i; by_cases hi : i ∈ X
      · simp only [hi, ↓reduceIte]
        have htermY : ∀ j : Fin N,
            (|U i 1| ^ p / DX) * (if j ∈ Y then |U j 1| ^ p / DY else 0) * |s i - s j| ^ p =
              if j ∈ Y then |U i 0 * U j 1 - U j 0 * U i 1| ^ p / (DX * DY) else 0 := fun j ↦ by
          by_cases hj : j ∈ Y
          · simp only [hj, ↓reduceIte, ← hterm_eq i j (hX i hi) (hY j hj)]; ring
          · simp [hj]
        simp_rw [htermY, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
      · simp [hi]
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
  have hker_expand : (∑ i : Fin N, ∑ j : Fin N, σ i * σ j * |s i - s j| ^ p) =
      (∑ i ∈ A₁, ∑ j ∈ A₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DA ^ 2) -
      2 * (∑ i ∈ A₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DA * DB) +
      (∑ i ∈ B₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DB ^ 2) := by
    have h4 : ∀ i j : Fin N, σ i * σ j * |s i - s j| ^ p =
        a i * a j * |s i - s j| ^ p - a i * b j * |s i - s j| ^ p -
        b i * a j * |s i - s j| ^ p + b i * b j * |s i - s j| ^ p :=
      fun _ _ ↦ by dsimp only [σ]; ring
    simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA1 : ∀ i ∈ A₁, U i 1 ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hB1 : ∀ i ∈ B₁, U i 1 ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [hblock A₁ A₁ DA DA hA1 hA1, hblock A₁ B₁ DA DB hA1 hB1,
      hblock B₁ A₁ DB DA hB1 hA1, hblock B₁ B₁ DB DB hB1 hB1, hBA]; ring
  have hker' : (∑ i ∈ A₁, ∑ j ∈ A₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DA ^ 2) +
      (∑ i ∈ B₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DB ^ 2) ≤
      2 * (∑ i ∈ A₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) / (DA * DB) := by
    linarith [hker, hker_expand]
  have hC₁_expand : (∑ i ∈ C₁, ∑ j ∈ C₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) =
      (∑ i ∈ A₁, ∑ j ∈ A₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) +
      2 * (∑ i ∈ A₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) +
      (∑ i ∈ B₁, ∑ j ∈ B₁, |U i 0 * U j 1 - U j 0 * U i 1| ^ p) := by
    rw [hC₁, Finset.sum_union hC₁_disj]
    simp_rw [Finset.sum_union hC₁_disj, Finset.sum_add_distrib]; rw [hBA]; ring
  have hcross := mul_le_mul_of_nonneg_left hker' (by positivity : 0 ≤ DA ^ 2 * DB ^ 2)
  field_simp [hDApos.ne', hDBpos.ne'] at hcross
  rw [hC₁_expand, div_add_div _ _ hDApos.ne' hDBpos.ne',
    div_le_div_iff₀ (mul_pos hDApos hDBpos) hDCpos, hDC_eq]
  nlinarith

/-- Affirmative planar strong two-term determinant-power inequality (`thm:determinant-ineq-2` for
$n = 2$): for $0 < p < 2$, any finite family $\mathcal{U}$ in $\mathbb{R}^2$, any unit vector
$v \in \mathbb{S}^1$, and any split index $N'$,
$R_{\mathcal{U},v}^{(p)}[1,N'] + R_{\mathcal{U},v}^{(p)}[N'+1,N] \le
R_{\mathcal{U},v}^{(p)}[1,N]$. -/
theorem determinantRatio_strong_finTwo {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2)
    {N N' : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    determinantRatio U v p 1 N' + determinantRatio U v p (N' + 1) N ≤
      determinantRatio U v p 1 N := by
  let Q := orthMapToE0 hv
  rw [← determinantRatio_map_orth Q U hv p 1 N', ← determinantRatio_map_orth Q U hv p (N' + 1) N,
    ← determinantRatio_map_orth Q U hv p 1 N, orthMapToE0_apply_self hv]
  exact determinantRatio_strong_e0_finTwo hp₀ hp₂ (fun j ↦ Q (U j))

/-- Question C (`ques:p-determinant`) has an affirmative answer in dimension `n = 2` for every
`0 < p < 2`. -/
theorem strongDeterminantQuestion_finTwo {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    StrongDeterminantQuestion p 2 := by
  rw [strongDeterminantQuestion_iff]
  exact fun _ _ _ U _ hv ↦ determinantRatio_strong_finTwo hp₀ hp₂ U hv

end PlanarStrongInequality

end Papers.arxiv_2608_24081
