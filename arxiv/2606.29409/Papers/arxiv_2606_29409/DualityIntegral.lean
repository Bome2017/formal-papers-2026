module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.ThetaSpace
public import Papers.arxiv_2606_29409.DualityAlgebra
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# $\mathbb{RP}^2 \times \mathbb{S}^1$ Beta Integral and Superconformal Index Equality

Proves the main basic hypergeometric beta integral `\eqref{mainintegral}` and the equality of
$\mathbb{RP}^2 \times \mathbb{S}^1$ superconformal indices $\mathcal{I}_A = \mathcal{I}_B$
(`\eqref{eq:IA}` and `\eqref{eq:IB}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29409.mainIntegral`: evaluation of `\eqref{mainintegral}` under
  $0 < \lVert q \rVert < 1$, balancing $\prod_{i=0}^2 a_i b_i = q$, and `SeparatesPoles q a b C`.
* `Papers.arxiv_2606_29409.theoryAIndex_eq_theoryBIndex`: equality of the dual superconformal
  indices `theoryAIndex q a b C = theoryBIndex q a b` under the same hypotheses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.29409v1`):

* `\eqref{mainintegral}` (L86–113) and Appendix A derivation (L360–382): `mainIntegral`.
* `\eqref{eq:IA} = \eqref{eq:IB}` (L156–199, L382): `theoryAIndex_eq_theoryBIndex`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Filter Metric Set TauCeti TauCeti.Contour
open scoped Real Topology

private lemma mainIntegral_of_ha01 {q : ℂ} {a b : Fin 3 → ℂ} {C : Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : SeparatesPoles q a b C)
    (ha01 : ∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k) :
    mainLHS q a b C = mainRHS q a b := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ i, b i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, mul_zero])
  have hgen := genGasperIntegral hq0 hq1 hbal ha01 hsep
    (dualityThetaFn_analyticOnNhd hq1 a b)
    (dualityThetaFn_isQuasiPeriodic hq0 hq1 ha0 hb0 hbal)
  have hcongr : contourIntegral C (genGasperIntegrand q a b (dualityThetaFn q a b)) =
      contourIntegral C (mainIntegrand q a b) := by
    refine contourIntegral_congr fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
    exact genGasperIntegrand_dualityThetaFn hq1 a b hz0
      (fun i ↦ hsep.qPochhammerInf_mul_ne_zero hq1 i hz)
      (fun i ↦ hsep.qPochhammerInf_div_ne_zero hq1 i hz)
  rw [hcongr] at hgen
  have hmul := congrArg
    (fun w ↦ (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) * w) hgen
  have hrhs := duality_rhs_simplify hq0 hq1 ha0 hb0 hbal (qTheta_ne_zero hq1 ha01)
    (fun i j ↦ separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep i j)
  rw [← mainLHS_def, hrhs] at hmul
  exact hmul

private noncomputable def perturbA0 (a : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  ![u, a 1, a 2]

private noncomputable def perturbB0 (q : ℂ) (a b : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  ![q / (u * a 1 * a 2 * b 1 * b 2), b 1, b 2]

private lemma perturbA0_self (a : Fin 3 → ℂ) : perturbA0 a (a 0) = a := by
  ext i
  fin_cases i <;> rfl

private lemma perturbB0_self {q : ℂ} {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q) :
    perturbB0 q a b (a 0) = b := by
  ext j
  fin_cases j
  · change q / (a 0 * a 1 * a 2 * b 1 * b 2) = b 0
    rw [← hbal, Fin.prod_univ_three]
    field_simp [ha0 0, ha0 1, ha0 2, hb0 1, hb0 2]
  · rfl
  · rfl

private lemma continuousAt_perturbA0 (a : Fin 3 → ℂ) (u₀ : ℂ) :
    ContinuousAt (perturbA0 a) u₀ :=
  continuousAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact continuousAt_id
    · exact continuousAt_const
    · exact continuousAt_const

private lemma continuousAt_perturbB0 {q : ℂ} {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0)
    (hb0 : ∀ i, b i ≠ 0) :
    ContinuousAt (perturbB0 q a b) (a 0) :=
  continuousAt_pi.mpr fun j ↦ by
    fin_cases j
    · refine continuousAt_const.div
        ((((continuousAt_id.mul_const (a 1)).mul_const (a 2)).mul_const (b 1)).mul_const (b 2)) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ha0 0) (ha0 1)) (ha0 2))
        (hb0 1)) (hb0 2)
    · exact continuousAt_const
    · exact continuousAt_const

private lemma continuousAt_contourIntegral_main_perturb {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    {C : Cycle} (hsep : SeparatesPoles q a b C) :
    ContinuousAt (fun u ↦ contourIntegral C (mainIntegrand q (perturbA0 a u) (perturbB0 q a b u)))
      (a 0) := by
  rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
  · have hconst :
        (fun u ↦ contourIntegral C (mainIntegrand q (perturbA0 a u) (perturbB0 q a b u))) =
          fun _ ↦ 0 := by
      ext u
      rw [contourIntegral_def, Cycle.integral_eq_sum_support]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      exfalso
      have hmem : γ γ.a ∈ Cycle.trace C :=
        Cycle.mem_trace_iff.mpr ⟨γ, hγ, ⟨γ.a, left_mem_uIcc, rfl⟩⟩
      rw [hemp] at hmem
      exact hmem
    rw [hconst]
    exact continuousAt_const
  · have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
    let δ₀ : ℝ := ‖a 0‖ / 2
    have hδ₀ : 0 < δ₀ := half_pos (norm_pos_iff.mpr (ha0 0))
    let K₀ : Set (ℂ × ℂ) := closedBall (a 0) δ₀ ×ˢ Cycle.trace C
    have hK₀ : IsCompact K₀ := (isCompact_closedBall (a 0) δ₀).prod (Cycle.isCompact_trace C)
    have htrace_ne0 : ∀ z ∈ Cycle.trace C, z ≠ 0 := fun z hz h0 ↦ hsep.zero_not_mem (h0 ▸ hz)
    have hu_ne0 : ∀ u ∈ closedBall (a 0) δ₀, u ≠ 0 := fun u hu ↦ by
      rw [mem_closedBall, dist_eq_norm] at hu
      have hle := norm_sub_norm_le (a 0) u
      rw [norm_sub_rev] at hle
      have hpos : δ₀ ≤ ‖u‖ := by dsimp [δ₀] at hu ⊢; linarith
      exact norm_pos_iff.mp (hδ₀.trans_le hpos)
    have ha'_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℂ × ℂ ↦ perturbA0 a p.1 i) K₀ :=
        fun i ↦ by
      fin_cases i
      · exact continuousOn_fst
      · exact continuousOn_const
      · exact continuousOn_const
    have hprod_ne0 : ∀ p ∈ K₀, p.1 * a 1 * a 2 * b 1 * b 2 ≠ 0 := fun p hp ↦
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hu_ne0 p.1 hp.1) (ha0 1)) (ha0 2))
        (hb0 1)) (hb0 2)
    have hb'_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℂ × ℂ ↦ perturbB0 q a b p.1 i) K₀ :=
        fun i ↦ by
      fin_cases i
      · exact continuousOn_const.div
          ((((continuousOn_fst.mul continuousOn_const).mul continuousOn_const).mul
            continuousOn_const).mul continuousOn_const) hprod_ne0
      · exact continuousOn_const
      · exact continuousOn_const
    let D : ℂ × ℂ → ℂ := fun p ↦ ∏ m ∈ Finset.range 2, ∏ i : Fin 3,
      qPochhammerInf (p.2 * q ^ m * perturbA0 a p.1 i) (q ^ 2) *
        qPochhammerInf (p.2⁻¹ * q ^ m * perturbB0 q a b p.1 i) (q ^ 2)
    have hD_cont : ContinuousOn D K₀ := by
      have hPoch : ∀ {h : ℂ × ℂ → ℂ}, ContinuousOn h K₀ →
          ContinuousOn (fun p ↦ qPochhammerInf (h p) (q ^ 2)) K₀ := fun hh ↦
        (continuous_qPochhammerInf_left hq2).continuousOn.comp hh (fun _ _ ↦ mem_univ _)
      have hzinv : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) K₀ :=
        continuousOn_snd.inv₀ fun p hp ↦ htrace_ne0 p.2 hp.2
      refine continuousOn_finsetProd (Finset.range 2) fun m _ ↦
        continuousOn_finsetProd Finset.univ fun i _ ↦ ?_
      exact (hPoch ((continuousOn_snd.mul continuousOn_const).mul (ha'_cont i))).mul
        (hPoch ((hzinv.mul continuousOn_const).mul (hb'_cont i)))
    have hD0_cont : ContinuousOn (fun z : ℂ ↦ ‖D (a 0, z)‖) (Cycle.trace C) :=
      (hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
        ⟨mem_closedBall_self hδ₀.le, hz⟩).norm
    obtain ⟨z_min, hz_min, hmin⟩ := (Cycle.isCompact_trace C).exists_isMinOn hne hD0_cont
    let c₀ : ℝ := ‖D (a 0, z_min)‖
    have hD_ne0 : ∀ z ∈ Cycle.trace C, D (a 0, z) ≠ 0 := fun z hz ↦ by
      dsimp [D]
      rw [perturbA0_self, perturbB0_self ha0 hb0 hbal]
      refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      exact mul_ne_zero (hsep.qPochhammerInf_sq_mul_ne_zero hq1 i m hz)
        (hsep.qPochhammerInf_sq_inv_mul_ne_zero hq1 i m hz)
    have hc₀ : 0 < c₀ := norm_pos_iff.mpr (hD_ne0 z_min hz_min)
    have hD_uc := hK₀.uniformContinuousOn_of_continuous hD_cont
    rw [Metric.uniformContinuousOn_iff] at hD_uc
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hD_uc (c₀ / 2) (half_pos hc₀)
    let δ : ℝ := min δ₀ (δ₁ / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
    have hD_ne : ∀ p ∈ closedBall (a 0) δ ×ˢ Cycle.trace C, D p ≠ 0 :=
        fun ⟨u, z⟩ ⟨hu, hz⟩ ↦ by
      have hu₀ : u ∈ closedBall (a 0) δ₀ := closedBall_subset_closedBall (min_le_left _ _) hu
      have hdist : dist (u, z) (a 0, z) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have hlt : dist u (a 0) ≤ δ := mem_closedBall.mp hu
        linarith [min_le_right δ₀ (δ₁ / 2)]
      have hclose := hδ₁_spec (u, z) ⟨hu₀, hz⟩ (a 0, z) ⟨mem_closedBall_self hδ₀.le, hz⟩ hdist
      rw [dist_eq_norm, norm_sub_rev] at hclose
      have hge : c₀ ≤ ‖D (a 0, z)‖ := hmin hz
      have htri := norm_sub_norm_le (D (a 0, z)) (D (u, z))
      exact norm_pos_iff.mp ((half_pos hc₀).trans (by linarith))
    let K : Set (ℂ × ℂ) := closedBall (a 0) δ ×ˢ Cycle.trace C
    have hK : IsCompact K := (isCompact_closedBall (a 0) δ).prod (Cycle.isCompact_trace C)
    have hK_sub : K ⊆ K₀ :=
      Set.prod_mono (closedBall_subset_closedBall (min_le_left _ _)) Subset.rfl
    let G : ℂ → ℂ → ℂ := fun u z ↦
      (2 * Real.pi * Complex.I * z)⁻¹ * mainIntegrand q (perturbA0 a u) (perturbB0 q a b u) z
    have hG_cont : ContinuousOn (Function.uncurry G) K := by
      have hPoch : ∀ {h : ℂ × ℂ → ℂ}, ContinuousOn h K →
          ContinuousOn (fun p ↦ qPochhammerInf (h p) (q ^ 2)) K := fun hh ↦
        (continuous_qPochhammerInf_left hq2).continuousOn.comp hh (fun _ _ ↦ mem_univ _)
      have htwo : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hK_z : ∀ p ∈ K, p.2 ≠ 0 := fun p hp ↦ htrace_ne0 p.2 hp.2
      have hpre : ContinuousOn (fun p : ℂ × ℂ ↦ (2 * Real.pi * Complex.I * p.2)⁻¹) K :=
        (continuousOn_const.mul continuousOn_snd).inv₀ fun p hp ↦ mul_ne_zero htwo (hK_z p hp)
      have hzinv : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) K := continuousOn_snd.inv₀ hK_z
      have hK_a' : ∀ i : Fin 3, ∀ p ∈ K, perturbA0 a p.1 i ≠ 0 := fun i p hp ↦ by
        fin_cases i
        · exact hu_ne0 p.1 (hK_sub hp).1
        · exact ha0 1
        · exact ha0 2
      have hK_b' : ∀ i : Fin 3, ∀ p ∈ K, perturbB0 q a b p.1 i ≠ 0 := fun i p hp ↦ by
        fin_cases i
        · exact div_ne_zero hq0 (hprod_ne0 p (hK_sub hp))
        · exact hb0 1
        · exact hb0 2
      have ha'inv : ∀ i : Fin 3, ContinuousOn (fun p : ℂ × ℂ ↦ (perturbA0 a p.1 i)⁻¹) K :=
        fun i ↦ ((ha'_cont i).mono hK_sub).inv₀ (hK_a' i)
      have hb'inv : ∀ i : Fin 3, ContinuousOn (fun p : ℂ × ℂ ↦ (perturbB0 q a b p.1 i)⁻¹) K :=
        fun i ↦ ((hb'_cont i).mono hK_sub).inv₀ (hK_b' i)
      have hden_ne : ∀ m ∈ Finset.range 2, ∀ i : Fin 3, ∀ p ∈ K,
          qPochhammerInf (p.2 * q ^ m * perturbA0 a p.1 i) (q ^ 2) *
            qPochhammerInf (p.2⁻¹ * q ^ m * perturbB0 q a b p.1 i) (q ^ 2) ≠ 0 :=
          fun m hm i p hp ↦
        Finset.prod_ne_zero_iff.mp
          (Finset.prod_ne_zero_iff.mp (hD_ne p hp) m hm) i (Finset.mem_univ i)
      have hfun : Function.uncurry G = fun p : ℂ × ℂ ↦
          (2 * Real.pi * Complex.I * p.2)⁻¹ *
            ∑ m ∈ Finset.range 2, q ^ m * ∏ i : Fin 3,
              (qPochhammerInf (p.2⁻¹ * q ^ (m + 1) * (perturbA0 a p.1 i)⁻¹) (q ^ 2) *
                  qPochhammerInf (p.2 * q ^ (m + 1) * (perturbB0 q a b p.1 i)⁻¹) (q ^ 2)) /
                (qPochhammerInf (p.2 * q ^ m * perturbA0 a p.1 i) (q ^ 2) *
                  qPochhammerInf (p.2⁻¹ * q ^ m * perturbB0 q a b p.1 i) (q ^ 2)) := by
        ext ⟨u, z⟩
        dsimp [G]
        rw [mainIntegrand_def]
      rw [hfun]
      refine hpre.mul (continuousOn_finsetSum (Finset.range 2) fun m hm ↦
        continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun i _ ↦ ?_))
      have hnum_mi : ContinuousOn (fun p : ℂ × ℂ ↦
          qPochhammerInf (p.2⁻¹ * q ^ (m + 1) * (perturbA0 a p.1 i)⁻¹) (q ^ 2) *
            qPochhammerInf (p.2 * q ^ (m + 1) * (perturbB0 q a b p.1 i)⁻¹) (q ^ 2)) K :=
        (hPoch ((hzinv.mul continuousOn_const).mul (ha'inv i))).mul
          (hPoch ((continuousOn_snd.mul continuousOn_const).mul (hb'inv i)))
      have hden_mi : ContinuousOn (fun p : ℂ × ℂ ↦
          qPochhammerInf (p.2 * q ^ m * perturbA0 a p.1 i) (q ^ 2) *
            qPochhammerInf (p.2⁻¹ * q ^ m * perturbB0 q a b p.1 i) (q ^ 2)) K :=
        (hPoch ((continuousOn_snd.mul continuousOn_const).mul
          ((ha'_cont i).mono hK_sub))).mul
          (hPoch ((hzinv.mul continuousOn_const).mul ((hb'_cont i).mono hK_sub)))
      exact hnum_mi.div hden_mi (hden_ne m hm i)
    have hG_uc := hK.uniformContinuousOn_of_continuous hG_cont
    rw [Metric.uniformContinuousOn_iff] at hG_uc
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L_C : ℝ := ∑ γ ∈ FreeAbelianGroup.support C,
      |(FreeAbelianGroup.coeff γ C : ℝ)| *
        ∫ t in Set.uIoc γ.a γ.b, ‖deriv (Function.extend Subtype.val γ.toFun 0) t‖
    have hL_nn : 0 ≤ L_C := Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
    have hL_pos : 0 < L_C + 1 := by linarith
    obtain ⟨η₁, hη₁, hη₁_spec⟩ := hG_uc (ε / (L_C + 1)) (div_pos hε hL_pos)
    refine ⟨min δ η₁, lt_min hδ hη₁, fun {u} hu ↦ ?_⟩
    have hu_cb : u ∈ closedBall (a 0) δ := mem_closedBall.mpr (hu.le.trans (min_le_left _ _))
    have hbound : ∀ z ∈ Cycle.trace C, ‖G u z - G (a 0) z‖ ≤ ε / (L_C + 1) := by
      intro z hz
      have hdist : dist (u, z) (a 0, z) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hu.trans_le (min_le_right _ _)
      have hclose := hη₁_spec (u, z) ⟨hu_cb, hz⟩ (a 0, z) ⟨mem_closedBall_self hδ.le, hz⟩ hdist
      rw [dist_eq_norm] at hclose
      exact hclose.le
    rw [dist_eq_norm, contourIntegral_def, contourIntegral_def]
    change ‖Cycle.integral (G u) C - Cycle.integral (G (a 0)) C‖ < ε
    have hf_cont : ContinuousOn (G u) (Cycle.trace C) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hu_cb, hz⟩
    have hg_cont : ContinuousOn (G (a 0)) (Cycle.trace C) :=
      hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦
        ⟨mem_closedBall_self hδ.le, hz⟩
    rw [← Cycle.integral_sub hf_cont hg_cont]
    refine (Cycle.norm_integral_le_of_norm_le_const hbound).trans_lt ?_
    calc L_C * (ε / (L_C + 1)) < (L_C + 1) * (ε / (L_C + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L_C) (div_pos hε hL_pos)
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma continuousAt_mainRHS_perturb {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a b : Fin 3 → ℂ} (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    {C : Cycle} (hsep : SeparatesPoles q a b C) :
    ContinuousAt (fun u ↦ mainRHS q (perturbA0 a u) (perturbB0 q a b u)) (a 0) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 two_ne_zero
  have ha'_cont : ∀ i : Fin 3, ContinuousAt (fun u ↦ perturbA0 a u i) (a 0) :=
    continuousAt_pi.mp (continuousAt_perturbA0 a (a 0))
  have hb'_cont : ∀ j : Fin 3, ContinuousAt (fun u ↦ perturbB0 q a b u j) (a 0) :=
    continuousAt_pi.mp (continuousAt_perturbB0 ha0 hb0)
  have ha'inv : ∀ i : Fin 3, ContinuousAt (fun u ↦ (perturbA0 a u i)⁻¹) (a 0) := fun i ↦
    (ha'_cont i).inv₀ (by rw [perturbA0_self]; exact ha0 i)
  have hb'inv : ∀ j : Fin 3, ContinuousAt (fun u ↦ (perturbB0 q a b u j)⁻¹) (a 0) := fun j ↦
    (hb'_cont j).inv₀ (by rw [perturbB0_self ha0 hb0 hbal]; exact hb0 j)
  have hPoch : ∀ {h : ℂ → ℂ}, ContinuousAt h (a 0) →
      ContinuousAt (fun u ↦ qPochhammerInf (h u) (q ^ 2)) (a 0) := fun hh ↦
    (continuous_qPochhammerInf_left hq2).continuousAt.comp hh
  have hden_ne : ∀ i j : Fin 3,
      qPochhammerInf (perturbA0 a (a 0) i * perturbB0 q a b (a 0) j) (q ^ 2) ≠ 0 := by
    intro i j
    rw [perturbA0_self, perturbB0_self ha0 hb0 hbal]
    have hne := separatesPoles_qPochhammerInf_ne_zero hq0 hq1 hsep i j
    rw [QCalculus.qPochhammerInf_eq_mul_even_odd _ hq1] at hne
    exact left_ne_zero_of_mul hne
  have hfun : (fun u ↦ mainRHS q (perturbA0 a u) (perturbB0 q a b u)) = fun u ↦
      ∏ i : Fin 3, ∏ j : Fin 3,
        qPochhammerInf (q * (perturbA0 a u i)⁻¹ * (perturbB0 q a b u j)⁻¹) (q ^ 2) /
          qPochhammerInf (perturbA0 a u i * perturbB0 q a b u j) (q ^ 2) :=
    funext fun u ↦ mainRHS_def q (perturbA0 a u) (perturbB0 q a b u)
  rw [hfun]
  refine tendsto_finsetProd Finset.univ fun i _ ↦ tendsto_finsetProd Finset.univ fun j _ ↦ ?_
  exact ((hPoch (((ha'inv i).const_mul q).mul (hb'inv j))).div
    (hPoch ((ha'_cont i).mul (hb'_cont j))) (hden_ne i j)).tendsto

/-- Main $\mathbb{RP}^2 \times \mathbb{S}^1$ basic hypergeometric beta integral identity
`\eqref{mainintegral}` under $0 < \lVert q \rVert < 1$, the balancing condition
$\prod_{i=0}^2 a_i b_i = q$, and pole separation `SeparatesPoles q a b C`. -/
theorem mainIntegral {q : ℂ} {a b : Fin 3 → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : SeparatesPoles q a b C) :
    mainLHS q a b C = mainRHS q a b := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ i, b i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, mul_zero])
  have hcont_LHS : ContinuousAt
      (fun u ↦ mainLHS q (perturbA0 a u) (perturbB0 q a b u) C) (a 0) := by
    have hfun : (fun u ↦ mainLHS q (perturbA0 a u) (perturbB0 q a b u) C) = fun u ↦
        (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) *
          contourIntegral C (mainIntegrand q (perturbA0 a u) (perturbB0 q a b u)) :=
      funext fun u ↦ mainLHS_def q (perturbA0 a u) (perturbB0 q a b u) C
    rw [hfun]
    exact (continuousAt_contourIntegral_main_perturb hq0 hq1 ha0 hb0 hbal hsep).const_mul _
  have hcont_RHS : ContinuousAt
      (fun u ↦ mainRHS q (perturbA0 a u) (perturbB0 q a b u)) (a 0) :=
    continuousAt_mainRHS_perturb hq0 hq1 ha0 hb0 hbal hsep
  have hsep_ev : ∀ᶠ u in 𝓝 (a 0), SeparatesPoles q (perturbA0 a u) (perturbB0 q a b u) C :=
    separatesPoles_eventually hq0 hq1 hsep ha0 (continuousAt_perturbA0 a (a 0))
      (continuousAt_perturbB0 ha0 hb0) (perturbA0_self a) (perturbB0_self ha0 hb0 hbal)
  have hne0_ev : ∀ᶠ u in 𝓝 (a 0), u ≠ 0 := isOpen_compl_singleton.eventually_mem (ha0 0)
  have hS : (Set.range (fun k : ℤ ↦ a 1 * q ^ k)).Countable := Set.countable_range _
  have hfreq : ∃ᶠ u in 𝓝 (a 0),
      mainLHS q (perturbA0 a u) (perturbB0 q a b u) C =
        mainRHS q (perturbA0 a u) (perturbB0 q a b u) := by
    rw [Filter.frequently_iff]
    intro T hT
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hT (hsep_ev.and hne0_ev))
    obtain ⟨u, hu_compl, hu_ball⟩ :=
      (hS.dense_compl ℂ).exists_mem_open isOpen_ball ⟨a 0, mem_ball_self hδ⟩
    obtain ⟨hu_T, hu_sep, hu_ne0⟩ := hδ_sub hu_ball
    refine ⟨u, hu_T, ?_⟩
    have hbal_u : ∏ i : Fin 3, perturbA0 a u i * perturbB0 q a b u i = q := by
      rw [Fin.prod_univ_three]
      dsimp [perturbA0, perturbB0]
      field_simp [hu_ne0, ha0 1, ha0 2, hb0 1, hb0 2]
    have ha01_u : ∀ k : ℤ, perturbA0 a u 0 * (perturbA0 a u 1)⁻¹ ≠ q ^ k := fun k hk ↦
      hu_compl ⟨k, by
        change u * (a 1)⁻¹ = q ^ k at hk
        calc a 1 * q ^ k = a 1 * (u * (a 1)⁻¹) := by rw [hk]
          _ = u := by field_simp [ha0 1]⟩
    exact mainIntegral_of_ha01 hq0 hq1 hbal_u hu_sep ha01_u
  have hres := tendsto_nhds_unique_of_frequently_eq hcont_LHS.tendsto hcont_RHS.tendsto hfreq
  rwa [perturbA0_self, perturbB0_self ha0 hb0 hbal] at hres

/-- Equality of the $\mathbb{RP}^2 \times \mathbb{S}^1$ superconformal indices
$\mathcal{I}_A = \mathcal{I}_B$ (`\eqref{eq:IA}` and `\eqref{eq:IB}`) under
$0 < \lVert q \rVert < 1$, balancing $\prod_{i=0}^2 a_i b_i = q$, and `SeparatesPoles q a b C`. -/
theorem theoryAIndex_eq_theoryBIndex {q : ℂ} {a b : Fin 3 → ℂ} {C : TauCeti.Contour.Cycle}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (hsep : SeparatesPoles q a b C) :
    theoryAIndex q a b C = theoryBIndex q a b := by
  have hcongr : (contourIntegral C fun z ↦ ∑ m ∈ Finset.range 2,
      q ^ (-(1 : ℂ) / 2 + (m : ℂ)) * ∏ i : Fin 3,
        (qPochhammerInf (z⁻¹ * q ^ (m + 1) * (a i)⁻¹) (q ^ 2) *
            qPochhammerInf (z * q ^ (m + 1) * (b i)⁻¹) (q ^ 2)) /
          (qPochhammerInf (z * q ^ m * a i) (q ^ 2) *
            qPochhammerInf (z⁻¹ * q ^ m * b i) (q ^ 2))) =
      q ^ (-(1 : ℂ) / 2) * contourIntegral C (mainIntegrand q a b) := by
    rw [← contourIntegral_const_mul]
    refine contourIntegral_congr fun z _ ↦ ?_
    rw [mainIntegrand_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast, mul_assoc]
  have hpow : q ^ ((1 : ℂ) / 8) * q ^ (-(1 : ℂ) / 2) = q ^ (-(3 : ℂ) / 8) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1
    norm_num
  rw [theoryAIndex_def, theoryBIndex_def, hcongr]
  calc (qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) * q ^ ((1 : ℂ) / 8) *
        (q ^ (-(1 : ℂ) / 2) * contourIntegral C (mainIntegrand q a b))
      = (q ^ ((1 : ℂ) / 8) * q ^ (-(1 : ℂ) / 2)) *
          ((qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2)) *
            contourIntegral C (mainIntegrand q a b)) := by ring
    _ = q ^ (-(3 : ℂ) / 8) * mainLHS q a b C := by rw [hpow, ← mainLHS_def]
    _ = q ^ (-(3 : ℂ) / 8) * mainRHS q a b := by rw [mainIntegral hq0 hq1 hbal hsep]

end Papers.arxiv_2606_29409
