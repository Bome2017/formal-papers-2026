module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.PontryaginActiveWitnessSetup
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Active-Control Positive-Infection Endemic Witness for Volterra Pontryagin Optimality

Constructs `Papers.«arxiv-2602.13208».pontryagin_nonvacuity_witness_active`, a strictly
positive-infection, active-saturated-control ($u^* \equiv (9/10, 9/10, 9/10)$, $J > 0$) joint
non-vacuity witness for `pontryagin_optimality_system_abVolterra` (`\label{Theorem8}`) quantifying
local optimality over all `MeasureTheory.AEStronglyMeasurable` admissible controls in
`admissibleControls 1`, building on the linearization and remainder setup in
`PontryaginActiveWitnessSetup.lean`.

## Main declarations

- `Papers.«arxiv-2602.13208».pontryagin_nonvacuity_witness_active`:
  genuine nontrivial joint witness for `pontryagin_optimality_system_abVolterra` with
  $e_h(x^*) > 0$, $i_h(x^*) > 0$, $e_r(x^*) > 0$, $i_r(x^*) > 0$, $u^* \equiv 9/10$, strictly
  positive cost $0 < J(x^*, u^*)$, strictly nonzero Volterra co-state $\lambda(0) \ne 0$,
  $\lambda(1) \ne 0$, and full measurable local optimality over `admissibleControls 1`.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 6
  (`\label{Theorem8}`, `\label{bbie3}`, lines 1525–1702).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

private lemma activeWitness_kappa_le :
    ((1 - (1 / 2 : ℝ)) / 10000 + (1 : ℝ) ^ (1 / 2 : ℝ) / (10000 * Real.Gamma (1 / 2))) ≤
      (17 / 14 : ℝ) / 10000 := by
  have hΓ_ge : (7 / 5 : ℝ) ≤ Real.Gamma (1 / 2) := by
    have hsqrt2_lt : (7 / 5 : ℝ) ≤ Real.sqrt Real.pi := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith [Real.two_le_pi]
    linarith [Real.Gamma_one_half_eq]
  have hΓ_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [Real.one_rpow]
  have hdiv : 1 / (10000 * Real.Gamma (1 / 2)) ≤ 1 / ((10000 : ℝ) * (7 / 5)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hΓ_ge (by norm_num))
  linarith

private lemma activeWitness_totalHuman_x0 :
    totalHuman (mkCompartments 1 1 1 1 2 1 1 1) = 6 := by
  simp only [totalHuman_mkCompartments]; ring

private lemma activeWitness_totalRodent_x0 :
    totalRodent (mkCompartments 1 1 1 1 2 1 1 1) = 3 := by
  simp only [totalRodent_mkCompartments]; ring

private lemma activeWitness_small :
    ((1 - (1 / 2 : ℝ)) / 10000) * ‖fderiv ℝ
      (controlledDrift activeWitnessRates (1 / 2) (fun _ ↦ 9 / 10))
      (mkCompartments 1 1 1 1 2 1 1 1)‖ < 1 :=
  (mul_le_mul_of_nonneg_left activeWitness_M_norm_le (by norm_num)).trans_lt (by norm_num)

private lemma activeWitness_lam_data :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
      ContinuousOn lam (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, lam t = MeasureTheory.abIntegralRight (1 / 2) 10000 1
        (fun s ↦ costateRHS activeWitnessRates (1 / 2)
          (mkCompartments 1 1 1 1 2 1 1 1) (fun _ ↦ 9 / 10) (lam s)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (fun _ : Fin 3 ↦ (9 / 10 : ℝ)) =
        optimalControlProjection ![1 / 120000000, 1 / 1000000, 1 / 1000000]
          (mkCompartments 1 1 1 1 2 1 1 1) (lam t)) ∧
      lam 0 ≠ 0 ∧ lam 1 ≠ 0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖lam s‖ ≤ 1 / 2000) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3,
        hamiltonianControlGrad ![1 / 120000000, 1 / 1000000, 1 / 1000000]
          (mkCompartments 1 1 1 1 2 1 1 1) (fun _ ↦ 9 / 10) (lam t) k ≤
          -(1 / 200000000 : ℝ)) ∧
      ContinuousOn (fun s ↦ costateRHS activeWitnessRates (1 / 2)
        (mkCompartments 1 1 1 1 2 1 1 1) (fun _ ↦ 9 / 10) (lam s)) (Set.Icc 0 1) := by
  let p := activeWitnessRates
  let α : ℝ := 1 / 2
  let B : ℝ := 10000
  let w : Fin 3 → ℝ := ![1 / 120000000, 1 / 1000000, 1 / 1000000]
  let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
  let xStar : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ x₀
  let uStar : ℝ → Fin 3 → ℝ := fun _ _ ↦ 9 / 10
  let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
  let M := fderiv ℝ (controlledDrift p α u₀) x₀
  let c₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 0 1 1 0 0 0 0 0
  have hw0 : w 0 = 1 / 120000000 := by norm_num [w]
  have hw1 : w 1 = 1 / 1000000 := by norm_num [w]
  have hw2 : w 2 = 1 / 1000000 := by norm_num [w]
  have hNh0 : totalHuman x₀ = 6 := activeWitness_totalHuman_x0
  have hNr0 : totalRodent x₀ = 3 := activeWitness_totalRodent_x0
  have hM_norm : ‖M‖ ≤ 30 := activeWitness_M_norm_le
  have hsmall : ∀ t ∈ Set.Icc 0 1,
      ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1 := fun _ _ ↦
    activeWitness_small
  have hκ_le : (1 - α) / B + (1 : ℝ) ^ α / (B * Real.Gamma α) ≤ (17 / 14 : ℝ) / B :=
    activeWitness_kappa_le
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by norm_num [α])
  have hκ_of : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (1 - α) / B + u ^ α / (B * Real.Gamma α) ≤ (17 / 14 : ℝ) / B := fun u hu0 hu1 ↦
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hu0 hu1 (by norm_num [α])) (by positivity))).trans hκ_le
  obtain ⟨lam, hlam_cont, hlam_eq, _⟩ := existsUnique_abIntegralRight_costate
    (by norm_num [α]) (by norm_num [α]) (by norm_num [B]) zero_le_one
    (continuousOn_const : ContinuousOn xStar (Set.Icc 0 1))
    (continuousOn_const : ContinuousOn uStar (Set.Icc 0 1))
    (fun _ _ ↦ by dsimp [xStar]; rw [hNh0]; norm_num)
    (fun _ _ ↦ by dsimp [xStar]; rw [hNr0]; norm_num) hsmall
  have hterm := volterra_costate_terminal_ne_zero p (by norm_num [α]) (by norm_num [B]) xStar uStar
    (hlam_eq 1 (right_mem_Icc.mpr zero_le_one))
  have hc0_norm : ‖c₀‖ ≤ 3 / 2 := by
    have hsq : ‖c₀‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
      simp only [Real.norm_eq_abs, sq_abs, ← sh_apply, ← eh_apply, ← ih_apply, ← qh_apply,
        ← rh_apply, ← sr_apply, ← er_apply, ← ir_apply, c₀, sh_mkCompartments, eh_mkCompartments,
        ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sr_mkCompartments,
        er_mkCompartments, ir_mkCompartments]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hcost_adj : ∀ v : EuclideanSpace ℝ (Fin 8),
      costateRHS p α x₀ u₀ v = c₀ + ContinuousLinearMap.adjoint M v := fun v ↦ by
    apply ext_inner_right (𝕜 := ℝ); intro dx
    rw [inner_add_left, inner_costateRHS_eq p α u₀ v dx (by rw [hNh0]; norm_num)
      (by rw [hNr0]; norm_num), ContinuousLinearMap.adjoint_inner_left]
    congr 1; rw [inner_euclidean8_eq]; simp [c₀]; ring
  have hcost_cont : ContinuousOn (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s))
      (Set.Icc (0 : ℝ) 1) := by
    have heq : ContinuousOn (fun s ↦ c₀ + ContinuousLinearMap.adjoint M (lam s))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add
        ((ContinuousLinearMap.adjoint M).continuous.comp_continuousOn hlam_cont)
    exact heq.congr fun s _ ↦ hcost_adj (lam s)
  have hlam_norm_tight : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖lam s‖ ≤ 1 / 5400 := by
    obtain ⟨t_m, ht_m, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_norm.comp_continuousOn hlam_cont)
    let Lmax : ℝ := ‖lam t_m‖
    have hLmax_nn : 0 ≤ Lmax := norm_nonneg _
    have hM_rhs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖costateRHS p α (xStar s) (uStar s) (lam s)‖ ≤ 3 / 2 + 30 * Lmax := fun s hs ↦ by
      dsimp only [xStar, uStar]; rw [hcost_adj]
      refine (norm_add_le _ _).trans (add_le_add hc0_norm ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hM_norm (isMaxOn_iff.mp ht_max s hs) (norm_nonneg _) (by norm_num)
    have htm_bd := MeasureTheory.norm_abIntegralRight_le (α := α) (B := B) (by norm_num [α])
      (by norm_num [α]) (by norm_num [B]) ht_m.2
      (f := fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) (M := 3 / 2 + 30 * Lmax)
      fun s hs ↦ hM_rhs s ⟨ht_m.1.trans hs.1, hs.2⟩
    rw [← hlam_eq t_m ht_m] at htm_bd
    have hκ_tm := hκ_of (1 - t_m) (by linarith [ht_m.2]) (by linarith [ht_m.1])
    have hL_lin : Lmax ≤ ((17 / 14 : ℝ) / B) * (3 / 2 + 30 * Lmax) :=
      htm_bd.trans (mul_le_mul_of_nonneg_right hκ_tm (by positivity))
    have hLmax_le : Lmax ≤ 1 / 5400 := by
      have hBval : (17 / 14 : ℝ) / B = 17 / 140000 := by norm_num [B]
      rw [hBval] at hL_lin; linarith
    intro s hs; exact (isMaxOn_iff.mp ht_max s hs).trans hLmax_le
  have hlam_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖lam s‖ ≤ 1 / 2000 := fun s hs ↦
    (hlam_norm_tight s hs).trans (by norm_num)
  let φ1 : ℝ → ℝ := fun t ↦ MeasureTheory.abIntegralRight α B 1 (fun _ ↦ (1 : ℝ)) t
  let φ2 : ℝ → ℝ := fun t ↦ MeasureTheory.abIntegralRight α B 1 φ1 t
  have hφ1_cont : ContinuousOn φ1 (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.ContinuousOn.abIntegralRight (by norm_num [α]) zero_le_one continuousOn_const
  have hφ1_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 20000 : ℝ) ≤ φ1 t := fun t ht ↦ by
    simpa only [show ((1 - α) / B) * 1 = 1 / 20000 by norm_num [α, B]] using
      abIntegralRight_scalar_ge_sq (α := α) (B := B) (by norm_num [α]) (by norm_num [α])
        (by norm_num [B]) ht.2 zero_le_one fun _ _ ↦ le_rfl
  have hφ2_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 400000000 : ℝ) ≤ φ2 t := fun t ht ↦ by
    simpa only [show ((1 - α) / B) * (1 / 20000 : ℝ) = 1 / 400000000 by norm_num [α, B]] using
      abIntegralRight_scalar_ge_sq (α := α) (B := B) (by norm_num [α]) (by norm_num [α])
        (by norm_num [B]) ht.2 (by norm_num) fun s hs ↦ hφ1_ge s ⟨ht.1.trans hs.1, hs.2⟩
  have hphi1_smul : ∀ (v : EuclideanSpace ℝ (Fin 8)) (t : ℝ),
      MeasureTheory.abIntegralRight α B 1 (fun _ ↦ v) t = φ1 t • v := fun v t ↦ by
    dsimp only [φ1]
    rw [MeasureTheory.abIntegralRight_def, MeasureTheory.abIntegralRight_def,
      MeasureTheory.riemannLiouvilleIntegralRight_def,
      MeasureTheory.riemannLiouvilleIntegralRight_def]
    have hint_r : IntegrableOn (fun s ↦ ((s - t) ^ (α - 1) / Real.Gamma α) • (1 : ℝ))
        (Set.Ioo t 1) := by
      rcases le_or_gt 1 t with h1t | ht1
      · simp [Set.Ioo_eq_empty_of_le h1t]
      · have hcomp := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (α := α)
          (a := t) (x := 1) (f := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num [α]) continuousOn_const
        have hcomp2 := (MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub α t 1
          (fun _ : ℝ ↦ (1 : ℝ)) t).mpr (by simpa only [add_sub_cancel_left] using hcomp)
        exact MeasureTheory.riemannLiouvilleIntegrableRight_iff.mp hcomp2
    have hsm := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).integral_comp_comm hint_r
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one] at hsm ⊢
    rw [add_smul, mul_smul, ← hsm]
  have hab_split : ∀ (f g : ℝ → EuclideanSpace ℝ (Fin 8)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 → ContinuousOn f (Set.Icc 0 1) → ContinuousOn g (Set.Icc 0 1) →
      MeasureTheory.abIntegralRight α B 1 (fun s ↦ f s + g s) t =
        MeasureTheory.abIntegralRight α B 1 f t + MeasureTheory.abIntegralRight α B 1 g t :=
    fun f g t ht hf hg ↦ by
    have hfr : MeasureTheory.RiemannLiouvilleIntegrableRight α 1 f t := by
      rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 1 f t, zero_add]
      exact (hf.comp ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id) fun s hs ↦
        show 1 - s ∈ Set.Icc (0 : ℝ) 1 from
          ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩).riemannLiouvilleIntegrable
        (by norm_num [α])
    have hgr : MeasureTheory.RiemannLiouvilleIntegrableRight α 1 g t := by
      rw [MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 1 g t, zero_add]
      exact (hg.comp ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id) fun s hs ↦
        show 1 - s ∈ Set.Icc (0 : ℝ) 1 from
          ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩).riemannLiouvilleIntegrable
        (by norm_num [α])
    exact MeasureTheory.abIntegralRight_add hfr hgr
  let r1 : ℝ → EuclideanSpace ℝ (Fin 8) :=
    fun t ↦ MeasureTheory.abIntegralRight α B 1 (fun s ↦ ContinuousLinearMap.adjoint M (lam s)) t
  have hr1_cont : ContinuousOn r1 (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.ContinuousOn.abIntegralRight (by norm_num [α]) zero_le_one
      ((ContinuousLinearMap.adjoint M).continuous.comp_continuousOn hlam_cont)
  have hlam_eq_r1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam t = φ1 t • c₀ + r1 t := fun t ht ↦ by
    have h0 := hlam_eq t ht
    have heq : (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) =
        fun s ↦ c₀ + ContinuousLinearMap.adjoint M (lam s) :=
      funext fun s ↦ hcost_adj (lam s)
    rw [heq, hab_split (fun _ ↦ c₀) (fun s ↦ ContinuousLinearMap.adjoint M (lam s)) t ht
      continuousOn_const ((ContinuousLinearMap.adjoint M).continuous.comp_continuousOn hlam_cont),
      hphi1_smul] at h0
    exact h0
  have hr1_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r1 t‖ ≤ 7 / 10000000 := fun t ht ↦ by
    have hbd := MeasureTheory.norm_abIntegralRight_le (α := α) (B := B) (by norm_num [α])
      (by norm_num [α]) (by norm_num [B]) ht.2
      (f := fun s ↦ ContinuousLinearMap.adjoint M (lam s)) (M := 30 * (1 / 5400)) fun s hs ↦ by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hM_norm (hlam_norm_tight s ⟨ht.1.trans hs.1, hs.2⟩) (norm_nonneg _)
        (by norm_num)
    have hκ_t := hκ_of (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    calc ‖r1 t‖ ≤ ((1 - α) / B + (1 - t) ^ α / (B * Real.Gamma α)) * (30 * (1 / 5400)) := hbd
      _ ≤ ((17 / 14 : ℝ) / B) * (30 * (1 / 5400)) :=
          mul_le_mul_of_nonneg_right hκ_t (by norm_num)
      _ ≤ 7 / 10000000 := by norm_num [B]
  let c₁ : EuclideanSpace ℝ (Fin 8) := ContinuousLinearMap.adjoint M c₀
  let r2 : ℝ → EuclideanSpace ℝ (Fin 8) :=
    fun t ↦ MeasureTheory.abIntegralRight α B 1 (fun s ↦ ContinuousLinearMap.adjoint M (r1 s)) t
  have hr1_eq_r2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, r1 t = φ2 t • c₁ + r2 t := fun t ht ↦ by
    have hc_adj : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContinuousLinearMap.adjoint M (lam s) =
        φ1 s • c₁ + ContinuousLinearMap.adjoint M (r1 s) := fun s hs ↦ by
      rw [hlam_eq_r1 s hs, map_add, map_smul]
    have hcongr : r1 t = MeasureTheory.abIntegralRight α B 1
        (fun s ↦ φ1 s • c₁ + ContinuousLinearMap.adjoint M (r1 s)) t :=
      MeasureTheory.abIntegralRight_congr (hc_adj t ht) fun s hs ↦
        hc_adj s ⟨ht.1.trans hs.1.le, hs.2.le⟩
    rw [hcongr, hab_split (fun s ↦ φ1 s • c₁) (fun s ↦ ContinuousLinearMap.adjoint M (r1 s)) t
      ht (hφ1_cont.smul continuousOn_const)
      ((ContinuousLinearMap.adjoint M).continuous.comp_continuousOn hr1_cont)]
    congr 1; dsimp only [φ2]
    rw [MeasureTheory.abIntegralRight_def, MeasureTheory.abIntegralRight_def,
      MeasureTheory.riemannLiouvilleIntegralRight_def,
      MeasureTheory.riemannLiouvilleIntegralRight_def]
    have hint_φ1 : IntegrableOn (fun s ↦ ((s - t) ^ (α - 1) / Real.Gamma α) • φ1 s)
        (Set.Ioo t 1) := by
      rcases le_or_gt 1 t with h1t | ht1
      · simp [Set.Ioo_eq_empty_of_le h1t]
      · have hcomp := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (α := α)
          (a := 0) (x := 1 - t) (f := fun s ↦ φ1 (1 - s)) (by norm_num [α])
          (hφ1_cont.comp ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id) fun s hs ↦
            show 1 - s ∈ Set.Icc (0 : ℝ) 1 from
              ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩)
        have hcomp2 := (MeasureTheory.riemannLiouvilleIntegrableRight_iff_left_comp_sub α 0 1
          φ1 t).mpr (by simpa only [zero_add] using hcomp)
        exact MeasureTheory.riemannLiouvilleIntegrableRight_iff.mp hcomp2
    have hsm := ((ContinuousLinearMap.id ℝ ℝ).smulRight c₁).integral_comp_comm hint_φ1
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hsm
    rw [add_smul, smul_assoc, smul_assoc, ← hsm]
    congr 2; congr 1; funext s; exact (smul_assoc _ _ _).symm
  have hr2_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r2 t‖ ≤ 3 / 1000000000 := fun t ht ↦ by
    have hbd := MeasureTheory.norm_abIntegralRight_le (α := α) (B := B) (by norm_num [α])
      (by norm_num [α]) (by norm_num [B]) ht.2
      (f := fun s ↦ ContinuousLinearMap.adjoint M (r1 s)) (M := 30 * (7 / 10000000))
      fun s hs ↦ by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hM_norm (hr1_norm s ⟨ht.1.trans hs.1, hs.2⟩) (norm_nonneg _) (by norm_num)
    have hκ_t := hκ_of (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    calc ‖r2 t‖ ≤ ((1 - α) / B + (1 - t) ^ α / (B * Real.Gamma α)) * (30 * (7 / 10000000)) := hbd
      _ ≤ ((17 / 14 : ℝ) / B) * (30 * (7 / 10000000)) :=
          mul_le_mul_of_nonneg_right hκ_t (by norm_num)
      _ ≤ 3 / 1000000000 := by norm_num [B]
  have hc1_diff : sh c₁ - rh c₁ = 121 / 10 := by
    have hsh_c1 : sh c₁ =
        inner ℝ (ContinuousLinearMap.adjoint M c₀) (mkCompartments 1 0 0 0 0 0 0 0) := by
      rw [inner_euclidean8_eq]; simp [c₁]
    have hrh_c1 : rh c₁ =
        inner ℝ (ContinuousLinearMap.adjoint M c₀) (mkCompartments 0 0 0 0 1 0 0 0) := by
      rw [inner_euclidean8_eq]; simp [c₁]
    rw [hsh_c1, hrh_c1, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    have hcoord0 := activeWitness_M_coords (mkCompartments 1 0 0 0 0 0 0 0)
    have hcoord4 := activeWitness_M_coords (mkCompartments 0 0 0 0 1 0 0 0)
    have he1 : eh (M (mkCompartments 1 0 0 0 0 0 0 0)) = 121 / 12 := by
      rw [eh_apply, hcoord0 1, inner_euclidean8_eq]
      simp only [activeJacRow_one, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
        qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
        ir_mkCompartments]; ring
    have hi1 : ih (M (mkCompartments 1 0 0 0 0 0 0 0)) = 0 := by
      rw [ih_apply, hcoord0 2, inner_euclidean8_eq]
      simp only [activeJacRow_two, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
        qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
        ir_mkCompartments]; ring
    have he4 : eh (M (mkCompartments 0 0 0 0 1 0 0 0)) = -121 / 60 := by
      rw [eh_apply, hcoord4 1, inner_euclidean8_eq]
      simp only [activeJacRow_one, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
        qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
        ir_mkCompartments]; ring
    have hi4 : ih (M (mkCompartments 0 0 0 0 1 0 0 0)) = 0 := by
      rw [ih_apply, hcoord4 2, inner_euclidean8_eq]
      simp only [activeJacRow_two, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments,
        qh_mkCompartments, rh_mkCompartments, sr_mkCompartments, er_mkCompartments,
        ir_mkCompartments]; ring
    rw [inner_euclidean8_eq, inner_euclidean8_eq]
    simp only [c₀, sh_mkCompartments, eh_mkCompartments, ih_mkCompartments, qh_mkCompartments,
      rh_mkCompartments, sr_mkCompartments, er_mkCompartments, ir_mkCompartments, he1, hi1, he4,
      hi4]; ring
  have hsh_rh_lam : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 60000000 : ℝ) ≤ sh (lam t) - rh (lam t) :=
    fun t ht ↦ by
    have hsplit : lam t = φ1 t • c₀ + (φ2 t • c₁ + r2 t) := by
      rw [hlam_eq_r1 t ht, hr1_eq_r2 t ht]
    have hdiff : sh (lam t) - rh (lam t) =
        φ2 t * (sh c₁ - rh c₁) + (sh (r2 t) - rh (r2 t)) := by
      rw [hsplit]
      simp only [sh_add, rh_add, sh_smul, rh_smul, c₀, sh_mkCompartments, rh_mkCompartments,
        mul_zero]; ring
    have hr2_0 : |sh (r2 t)| ≤ 3 / 1000000000 := by
      simpa only [Real.norm_eq_abs,
        sh_apply] using (PiLp.norm_apply_le (r2 t) 0).trans (hr2_norm t ht)
    have hr2_4 : |rh (r2 t)| ≤ 3 / 1000000000 := by
      simpa only [Real.norm_eq_abs,
        rh_apply] using (PiLp.norm_apply_le (r2 t) 4).trans (hr2_norm t ht)
    have hφ2 := hφ2_ge t ht
    rw [hdiff, hc1_diff]
    linarith [(abs_le.mp hr2_0).1, (abs_le.mp hr2_4).2]
  have hr1_2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ih (r1 t)| ≤ 7 / 10000000 := fun t ht ↦ by
    simpa only [Real.norm_eq_abs,
      ih_apply] using (PiLp.norm_apply_le (r1 t) 2).trans (hr1_norm t ht)
  have hih_rh_lam : ∀ t ∈ Set.Icc (0 : ℝ) 1, (9 / 200000 : ℝ) ≤ ih (lam t) - rh (lam t) :=
    fun t ht ↦ by
    have hdiff : ih (lam t) - rh (lam t) = φ1 t + (ih (r1 t) - rh (r1 t)) := by
      rw [hlam_eq_r1 t ht]
      simp only [ih_add, rh_add, ih_smul, rh_smul, c₀, ih_mkCompartments, rh_mkCompartments,
        mul_one, mul_zero]; ring
    have hr1_4 : |rh (r1 t)| ≤ 7 / 10000000 := by
      simpa only [Real.norm_eq_abs,
        rh_apply] using (PiLp.norm_apply_le (r1 t) 4).trans (hr1_norm t ht)
    have hφ1 := hφ1_ge t ht; rw [hdiff]
    linarith [(abs_le.mp (hr1_2 t ht)).1, (abs_le.mp hr1_4).2]
  have hih_qh_lam : ∀ t ∈ Set.Icc (0 : ℝ) 1, (9 / 200000 : ℝ) ≤ ih (lam t) - qh (lam t) :=
    fun t ht ↦ by
    have hdiff : ih (lam t) - qh (lam t) = φ1 t + (ih (r1 t) - qh (r1 t)) := by
      rw [hlam_eq_r1 t ht]
      simp only [ih_add, qh_add, ih_smul, qh_smul, c₀, ih_mkCompartments, qh_mkCompartments,
        mul_one, mul_zero]; ring
    have hr1_3 : |qh (r1 t)| ≤ 7 / 10000000 := by
      simpa only [Real.norm_eq_abs,
        qh_apply] using (PiLp.norm_apply_le (r1 t) 3).trans (hr1_norm t ht)
    have hφ1 := hφ1_ge t ht; rw [hdiff]
    linarith [(abs_le.mp (hr1_2 t ht)).1, (abs_le.mp hr1_3).2]
  have hproj_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      uStar t = optimalControlProjection w (xStar t) (lam t) := fun t ht ↦ by
    ext k; fin_cases k
    · have hge : (9 / 10 : ℝ) ≤ ((sh (lam t) - rh (lam t)) * sh (xStar t)) / w 0 := by
        simp only [xStar, x₀, sh_mkCompartments, hw0]; linarith [hsh_rh_lam t ht]
      simp only [Fin.zero_eta, uStar, optimalControlProjection_zero, min_eq_right hge,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    · have hge : (9 / 10 : ℝ) ≤ ((ih (lam t) - rh (lam t)) * ih (xStar t)) / w 1 := by
        simp only [xStar, x₀, ih_mkCompartments, hw1]; linarith [hih_rh_lam t ht]
      simp only [Fin.mk_one, uStar, optimalControlProjection_one, min_eq_right hge,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    · have hge : (9 / 10 : ℝ) ≤ ((ih (lam t) - qh (lam t)) * ih (xStar t)) / w 2 := by
        simp only [xStar, x₀, ih_mkCompartments, hw2]; linarith [hih_qh_lam t ht]
      simp only [Fin.reduceFinMk, uStar, optimalControlProjection_two, min_eq_right hge,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  have hlam0_ne : lam 0 ≠ 0 := fun h0 ↦ by
    have := hih_rh_lam 0 (left_mem_Icc.mpr zero_le_one)
    rw [h0, ih_zero, rh_zero, sub_self] at this; linarith
  have hgrad_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3,
      hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k ≤ -(1 / 200000000 : ℝ) :=
    fun t ht k ↦ by
    fin_cases k
    · simp only [Fin.zero_eta, hamiltonianControlGrad_zero, xStar, x₀, uStar, sh_mkCompartments,
        hw0]; linarith [hsh_rh_lam t ht]
    · simp only [Fin.mk_one, hamiltonianControlGrad_one, xStar, x₀, uStar, ih_mkCompartments,
        hw1]; linarith [hih_rh_lam t ht]
    · simp only [Fin.reduceFinMk, hamiltonianControlGrad_two, xStar, x₀, uStar, ih_mkCompartments,
        hw2]; linarith [hih_qh_lam t ht]
  exact ⟨lam, hlam_cont, hlam_eq, hproj_eq, hlam0_ne, hterm.2, hlam_norm, hgrad_le, hcost_cont⟩

private lemma activeWitness_du_sum_integrable {du : ℝ → Fin 3 → ℝ}
    (hdu_meas : AEStronglyMeasurable du (volume.restrict (Set.Icc 0 1)))
    (hdu_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, |du t k| ≤ 1) :
    IntervalIntegrable (fun s ↦ ∑ k : Fin 3, |du s k|) volume 0 1 := by
  have hsum_meas : AEStronglyMeasurable (fun s ↦ ∑ k : Fin 3, |du s k|)
      (volume.restrict (Set.Icc 0 1)) :=
    Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
      (continuous_abs.comp (continuous_apply k)).comp_aestronglyMeasurable hdu_meas
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine (integrableOn_const (C := 3) measure_Icc_lt_top.ne).mono' hsum_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Fin.sum_univ_three]
  linarith [hdu_bd s hs 0, hdu_bd s hs 1, hdu_bd s hs 2]

private lemma activeWitness_dx_int_bound {dx : ℝ → EuclideanSpace ℝ (Fin 8)}
    {du : ℝ → Fin 3 → ℝ} {g_u rem_u : ℝ → EuclideanSpace ℝ (Fin 8)} {Mg : ℝ}
    (hdx_cont : ContinuousOn dx (Set.Icc 0 1))
    (hdu_meas : AEStronglyMeasurable du (volume.restrict (Set.Icc 0 1)))
    (hdu_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, |du t k| ≤ 1)
    (hg_meas : AEStronglyMeasurable g_u (volume.restrict (Set.Icc 0 1)))
    (hMg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g_u s‖ ≤ Mg)
    (hg_decomp : ∀ s : ℝ,
      g_u s = fderiv ℝ (controlledDrift activeWitnessRates (1 / 2) (fun _ ↦ 9 / 10))
          (mkCompartments 1 1 1 1 2 1 1 1) (dx s) +
        driftControlBilin (du s) (mkCompartments 1 1 1 1 2 1 1 1) + rem_u s)
    (hdx_ab : ∀ t ∈ Set.Icc (0 : ℝ) 1, dx t = MeasureTheory.abIntegral (1 / 2) 10000 0 g_u t)
    (hrem_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖rem_u s‖ ≤ 500 * (1 / 1000000000 : ℝ) * ‖dx s‖ +
        2 * (1 / 1000000000 : ℝ) * ∑ k : Fin 3, |du s k|) :
    (∫ t in (0 : ℝ)..1, ‖dx t‖) ≤ (1 / 100 : ℝ) * ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| := by
  let α : ℝ := 1 / 2
  let B : ℝ := 10000
  let ρ : ℝ := 1 / 1000000000
  let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
  let M := fderiv ℝ (controlledDrift activeWitnessRates α (fun _ ↦ 9 / 10)) x₀
  let g_norm : ℝ → ℝ := fun s ↦ ‖g_u s‖
  have hM_norm : ‖M‖ ≤ 30 := activeWitness_M_norm_le
  have hκ_le : (1 - α) / B + (1 : ℝ) ^ α / (B * Real.Gamma α) ≤ (17 / 14 : ℝ) / B :=
    activeWitness_kappa_le
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by norm_num [α])
  have hκ_of : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (1 - α) / B + u ^ α / (B * Real.Gamma α) ≤ (17 / 14 : ℝ) / B := fun u hu0 hu1 ↦
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hu0 hu1 (by norm_num [α])) (by positivity))).trans hκ_le
  have hg_norm_meas : AEStronglyMeasurable g_norm (volume.restrict (Set.Icc 0 1)) := hg_meas.norm
  let φ1 : ℝ → ℝ := fun t ↦ MeasureTheory.abIntegralRight α B 1 (fun _ ↦ (1 : ℝ)) t
  have hφ1_cont : ContinuousOn φ1 (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.ContinuousOn.abIntegralRight (by norm_num [α]) zero_le_one continuousOn_const
  have hφ1_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 20000 : ℝ) ≤ φ1 t := fun t ht ↦ by
    simpa only [show ((1 - α) / B) * 1 = 1 / 20000 by norm_num [α, B]] using
      abIntegralRight_scalar_ge_sq (α := α) (B := B) (by norm_num [α]) (by norm_num [α])
        (by norm_num [B]) ht.2 zero_le_one fun _ _ ↦ le_rfl
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖dx t‖ ≤ MeasureTheory.abIntegral α B 0 g_norm t := fun t ht ↦ by
    rw [hdx_ab t ht]
    exact abIntegral_norm_le_abIntegral_norm (by norm_num [α]) (by norm_num [α]) (by norm_num [B])
  have hgn_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g_norm s ≤ 30 * ‖dx s‖ + 8 * ∑ k : Fin 3, |du s k| +
        (500 * ρ * ‖dx s‖ + 2 * ρ * ∑ k : Fin 3, |du s k|) := fun s hs ↦ by
    dsimp only [g_norm]
    rw [hg_decomp s]
    have h1 : ‖M (dx s)‖ ≤ 30 * ‖dx s‖ :=
      (M.le_opNorm (dx s)).trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _))
    have h2 : ‖driftControlBilin (du s) x₀‖ ≤ 8 * ∑ k : Fin 3, |du s k| := by
      have hx0 : 2 * ‖x₀‖ ≤ 8 := by dsimp only [x₀]; linarith [activeWitness_norm_x0_le]
      exact (norm_driftControlBilin_le_act (du s) x₀).trans
        (mul_le_mul_of_nonneg_right hx0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have h3 := hrem_bd s hs
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hsum_int : IntervalIntegrable (fun s ↦ ∑ k : Fin 3, |du s k|) volume 0 1 :=
    activeWitness_du_sum_integrable hdu_meas hdu_bd
  have hdx_int : IntervalIntegrable (fun s ↦ ‖dx s‖) volume 0 1 :=
    (continuous_norm.comp_continuousOn hdx_cont).intervalIntegrable_of_Icc zero_le_one
  have hab_gn_int : IntervalIntegrable (fun t ↦ MeasureTheory.abIntegral α B 0 g_norm t)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hm1 : AEStronglyMeasurable (fun t ↦ ((1 - α) / B) • g_norm t)
        (volume.restrict (Set.Icc 0 1)) :=
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (1 - α) / B) _).smul
        hg_norm_meas
    have hIoo_Icc : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Icc 0 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    have hrl_meas : AEStronglyMeasurable (MeasureTheory.riemannLiouvilleIntegral α 0 g_norm)
        (volume.restrict (Set.Icc 0 1)) := by
      let S : Set (ℝ × ℝ) := {q | q.2 < q.1}
      have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
      let K : ℝ × ℝ → ℝ := fun q ↦ ((q.1 - q.2) ^ (α - 1) / Real.Gamma α) * g_norm q.2
      have hg_oo : AEStronglyMeasurable g_norm (volume.restrict (Set.Ioo 0 1)) :=
        hIoo_Icc.symm ▸ hg_norm_meas
      have hK_meas : AEStronglyMeasurable (S.indicator K)
          ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
        have hr : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ (α - 1) / Real.Gamma α :=
          ((measurable_fst.sub measurable_snd).pow_const (α - 1)).div_const _
        exact (hr.aestronglyMeasurable.mul hg_oo.comp_snd).indicator hS
      have h_oo : AEStronglyMeasurable (MeasureTheory.riemannLiouvilleIntegral α 0 g_norm)
          (volume.restrict (Set.Ioo 0 1)) := by
        refine hK_meas.integral_prod_right'.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [MeasureTheory.riemannLiouvilleIntegral_def]
        have hind : (∫ u in Ioo 0 1, (S.indicator K) (t, u)) = ∫ u in Ioo 0 t, K (t, u) := by
          rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
            ← integral_indicator (s := Ioo 0 t) measurableSet_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            by_cases h : u < t <;> simp [S, h, hu.1]
        exact hind.trans (setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ (smul_eq_mul _ _).symm)
      rwa [← hIoo_Icc]
    have hab_meas : AEStronglyMeasurable (MeasureTheory.abIntegral α B 0 g_norm)
        (volume.restrict (Set.Icc 0 1)) := by
      have heq : MeasureTheory.abIntegral α B 0 g_norm =
          fun t ↦ ((1 - α) / B) • g_norm t +
            (α / B) • MeasureTheory.riemannLiouvilleIntegral α 0 g_norm t :=
        funext (MeasureTheory.abIntegral_def α B 0 g_norm)
      rw [heq]; exact hm1.add (hrl_meas.const_smul (α / B))
    refine (integrableOn_const (C := ((17 / 14 : ℝ) / B) * Mg)
      measure_Icc_lt_top.ne).mono' hab_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hbd := MeasureTheory.norm_abIntegral_le (α := α) (B := B) (by norm_num [α])
      (by norm_num [α]) (by norm_num [B]) ht.1 (f := g_norm) (M := Mg) fun s hs ↦ by
      simp only [g_norm, norm_norm]; exact hMg s ⟨hs.1, hs.2.trans ht.2⟩
    have hκ_t := hκ_of (t - 0) (by linarith [ht.1]) (by linarith [ht.2])
    have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 (left_mem_Icc.mpr zero_le_one))
    exact hbd.trans (mul_le_mul_of_nonneg_right hκ_t hMg_nn)
  have hibp1 := integral_inner_abIntegral_eq_ae (H := ℝ) (α := α) (B := B) (a := 0) (b := 1)
    (Mg := Mg) (by norm_num [α]) zero_le_one (p := fun _ ↦ (1 : ℝ)) continuousOn_const
    hg_norm_meas fun s hs ↦ by simp only [g_norm, norm_norm]; exact hMg s hs
  have hphi1_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ1 t ≤ (17 / 14 : ℝ) / B := fun t ht ↦ by
    have hbd := MeasureTheory.norm_abIntegralRight_le (α := α) (B := B) (by norm_num [α])
      (by norm_num [α]) (by norm_num [B]) ht.2 (f := fun _ ↦ (1 : ℝ)) (M := 1)
      fun _ _ ↦ by norm_num
    have hκ_t := hκ_of (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    exact (le_abs_self _).trans (hbd.trans (by simpa only [mul_one] using hκ_t))
  have hgn_int : IntervalIntegrable g_norm volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine (integrableOn_const (C := Mg) measure_Icc_lt_top.ne).mono' hg_norm_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [g_norm, norm_norm]; exact hMg s hs
  have hdx_int_le : (∫ t in (0 : ℝ)..1, ‖dx t‖) ≤
      ((17 / 14 : ℝ) / B) * ∫ s in (0 : ℝ)..1, g_norm s := by
    have hmono1 : (∫ t in (0 : ℝ)..1, ‖dx t‖) ≤
        ∫ t in (0 : ℝ)..1, MeasureTheory.abIntegral α B 0 g_norm t :=
      intervalIntegral.integral_mono_on zero_le_one hdx_int hab_gn_int hpt
    have hswap : (∫ t in (0 : ℝ)..1, MeasureTheory.abIntegral α B 0 g_norm t) =
        ∫ s in (0 : ℝ)..1, φ1 s * g_norm s := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_one, mul_comm (g_norm _)] using hibp1
    have hphi1_gn_int : IntervalIntegrable (fun s ↦ φ1 s * g_norm s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      refine (integrableOn_const (C := ((17 / 14 : ℝ) / B) * Mg)
        measure_Icc_lt_top.ne).mono'
        ((hφ1_cont.aestronglyMeasurable measurableSet_Icc).mul hg_norm_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_trans (by norm_num) (hφ1_ge s hs)),
        abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hphi1_le s hs) (hMg s hs) (norm_nonneg _) (by positivity)
    have hmono2 : (∫ s in (0 : ℝ)..1, φ1 s * g_norm s) ≤
        ∫ s in (0 : ℝ)..1, ((17 / 14 : ℝ) / B) * g_norm s :=
      intervalIntegral.integral_mono_on zero_le_one hphi1_gn_int (hgn_int.const_mul _)
        fun s hs ↦ mul_le_mul_of_nonneg_right (hphi1_le s hs) (norm_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono2
    linarith
  have hgn_int_le : (∫ s in (0 : ℝ)..1, g_norm s) ≤
      (30 + 500 * ρ) * (∫ s in (0 : ℝ)..1, ‖dx s‖) +
        (8 + 2 * ρ) * ∫ s in (0 : ℝ)..1, ∑ k : Fin 3, |du s k| := by
    have hrhs_int : IntervalIntegrable
        (fun s ↦ (30 + 500 * ρ) * ‖dx s‖ + (8 + 2 * ρ) * ∑ k : Fin 3, |du s k|) volume 0 1 :=
      (hdx_int.const_mul _).add (hsum_int.const_mul _)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hgn_int hrhs_int fun s hs ↦ by
      have h := hgn_pt s hs; linarith
    rw [intervalIntegral.integral_add (hdx_int.const_mul _) (hsum_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hcoef1 : ((17 / 14 : ℝ) / B) * (30 + 500 * ρ) ≤ 1 / 200 := by norm_num [B, ρ]
  have hcoef2 : ((17 / 14 : ℝ) / B) * (8 + 2 * ρ) ≤ 1 / 500 := by norm_num [B, ρ]
  have hdx_nn : 0 ≤ ∫ s in (0 : ℝ)..1, ‖dx s‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ norm_nonneg _
  have hsum_nn : 0 ≤ ∫ s in (0 : ℝ)..1, ∑ k : Fin 3, |du s k| :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcomb : (∫ t in (0 : ℝ)..1, ‖dx t‖) ≤
      (1 / 200 : ℝ) * (∫ t in (0 : ℝ)..1, ‖dx t‖) +
        (1 / 500 : ℝ) * ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| := by
    have h1 := hdx_int_le.trans (mul_le_mul_of_nonneg_left hgn_int_le (by positivity))
    have h2 : ((17 / 14 : ℝ) / B) * (30 + 500 * ρ) * (∫ s in (0 : ℝ)..1, ‖dx s‖) ≤
        (1 / 200 : ℝ) * ∫ t in (0 : ℝ)..1, ‖dx t‖ := mul_le_mul_of_nonneg_right hcoef1 hdx_nn
    have h3 : ((17 / 14 : ℝ) / B) * (8 + 2 * ρ) * (∫ s in (0 : ℝ)..1, ∑ k : Fin 3, |du s k|) ≤
        (1 / 500 : ℝ) * ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| :=
      mul_le_mul_of_nonneg_right hcoef2 hsum_nn
    linarith
  linarith

private lemma activeWitness_opt_of_near {lam : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hlam_cont : ContinuousOn lam (Set.Icc 0 1))
    (hlam_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam t = MeasureTheory.abIntegralRight (1 / 2) 10000 1
      (fun s ↦ costateRHS activeWitnessRates (1 / 2) (mkCompartments 1 1 1 1 2 1 1 1)
        (fun _ ↦ 9 / 10) (lam s)) t)
    (hlam_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖lam s‖ ≤ 1 / 2000)
    (hgrad_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3,
      hamiltonianControlGrad ![1 / 120000000, 1 / 1000000, 1 / 1000000]
        (mkCompartments 1 1 1 1 2 1 1 1) (fun _ ↦ 9 / 10) (lam t) k ≤ -(1 / 200000000 : ℝ))
    (hcost_cont : ContinuousOn (fun s ↦ costateRHS activeWitnessRates (1 / 2)
      (mkCompartments 1 1 1 1 2 1 1 1) (fun _ ↦ 9 / 10) (lam s)) (Set.Icc 0 1)) :
    ∀ u ∈ admissibleControls 1,
      MeasureTheory.AEStronglyMeasurable u (volume.restrict (Set.Icc 0 1)) →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution activeWitnessRates (1 / 2) 10000 1 u
        (mkCompartments 1 1 1 1 2 1 1 1) x →
      (∀ t ∈ Set.Icc 0 1,
        ‖x t - mkCompartments 1 1 1 1 2 1 1 1‖ ≤ (1 / 1000000000 : ℝ)) →
      objectiveFunctional 1 ![1 / 120000000, 1 / 1000000, 1 / 1000000]
        (fun _ ↦ mkCompartments 1 1 1 1 2 1 1 1) (fun _ _ ↦ 9 / 10) ≤
        objectiveFunctional 1 ![1 / 120000000, 1 / 1000000, 1 / 1000000] x u := by
  intro u hu hu_meas x hx_sol_u hball
  let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
  let w : Fin 3 → ℝ := ![1 / 120000000, 1 / 1000000, 1 / 1000000]
  let p := activeWitnessRates; let α : ℝ := 1 / 2; let B : ℝ := 10000
  let xStar : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ x₀
  let uStar : ℝ → Fin 3 → ℝ := fun _ _ ↦ 9 / 10
  let ρ : ℝ := 1 / 1000000000
  let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
  let M := fderiv ℝ (controlledDrift p α u₀) x₀
  have hM_norm : ‖M‖ ≤ 30 := activeWitness_M_norm_le
  have hNh0 : totalHuman x₀ = 6 := activeWitness_totalHuman_x0
  have hNr0 : totalRodent x₀ = 3 := activeWitness_totalRodent_x0
  have hw0_val : w 0 = 1 / 120000000 := by norm_num [w]
  have hw1_val : w 1 = 1 / 1000000 := by norm_num [w]
  have hw2_val : w 2 = 1 / 1000000 := by norm_num [w]
  have hw_pos : ∀ k : Fin 3, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hu_cont : ContinuousOn uStar (Set.Icc 0 1) := continuousOn_const
  have hx_cont : ContinuousOn xStar (Set.Icc 0 1) := continuousOn_const
  let dx : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ x t - x₀
  let du : ℝ → Fin 3 → ℝ := fun t k ↦ u t k - uStar t k
  have hx_cont_u : ContinuousOn x (Set.Icc 0 1) :=
    (isControlledABVolterraSolution_iff.mp hx_sol_u).1
  have hdx_cont : ContinuousOn dx (Set.Icc 0 1) := hx_cont_u.sub continuousOn_const
  have hdu_meas : AEStronglyMeasurable du (volume.restrict (Set.Icc 0 1)) :=
    hu_meas.sub (hu_cont.aestronglyMeasurable measurableSet_Icc)
  have hdu_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, |du t k| ≤ 1 := fun t ht k ↦ by
    have hk := mem_admissibleControls_iff.mp hu t ht k
    dsimp [du, uStar]; rw [abs_le]; constructor <;> linarith [hk.1, hk.2]
  let g_u : ℝ → EuclideanSpace ℝ (Fin 8) := fun s ↦ controlledDrift p α (u s) (x s)
  have hdx_ab : ∀ t ∈ Set.Icc (0 : ℝ) 1, dx t = MeasureTheory.abIntegral α B 0 g_u t :=
    fun t ht ↦ by
    have hsol := (isControlledABVolterraSolution_iff.mp hx_sol_u).2 t ht
    dsimp only [dx]; rw [hsol, add_sub_cancel_left]
  let rem_u : ℝ → EuclideanSpace ℝ (Fin 8) := fun s ↦
    controlledDrift p α u₀ (x s) - M (dx s) + driftControlBilin (du s) (dx s)
  have hg_decomp : ∀ s : ℝ,
      g_u s = M (dx s) + driftControlBilin (du s) x₀ + rem_u s := fun s ↦ by
    have hc := controlledDrift_eq_zero_add_bilin p α (u s) (x s)
    have hc0 := controlledDrift_eq_zero_add_bilin p α u₀ (x s)
    have hsub : u s - u₀ = du s := rfl
    have hbilin1 : driftControlBilin (u s) (x s) - driftControlBilin u₀ (x s) =
        driftControlBilin (du s) (x s) := by
      rw [← sub_apply, ← map_sub]; rfl
    have hbilin2 : driftControlBilin (du s) (x s) =
        driftControlBilin (du s) x₀ + driftControlBilin (du s) (dx s) := by
      have hx_split : x s = x₀ + dx s := (add_sub_cancel x₀ (x s)).symm
      rw [hx_split, map_add]
    dsimp [g_u, rem_u]
    rw [hc, hc0]
    abel_nf
    have h1 : controlledDrift p α 0 (x s) + driftControlBilin (u s) (x s) =
        (controlledDrift p α 0 (x s) + driftControlBilin u₀ (x s)) +
          driftControlBilin (du s) (x s) := by
      rw [← hbilin1]; abel
    rw [h1, hbilin2]; abel
  have hdx_meas : AEStronglyMeasurable dx (volume.restrict (Set.Icc 0 1)) :=
    hdx_cont.aestronglyMeasurable measurableSet_Icc
  have hMdx_meas : AEStronglyMeasurable (fun s ↦ M (dx s)) (volume.restrict (Set.Icc 0 1)) :=
    (M.continuous.comp_continuousOn hdx_cont).aestronglyMeasurable measurableSet_Icc
  have hdrift_u0_cont : ContinuousOn (fun s ↦ controlledDrift p α u₀ (x s)) (Set.Icc 0 1) := by
    have hNh_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, totalHuman (x s) ≠ 0 := fun s hs ↦ by
      have h0 : |sh (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          sh_apply] using (PiLp.norm_apply_le (dx s) 0).trans (hball s hs)
      have h1 : |eh (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          eh_apply] using (PiLp.norm_apply_le (dx s) 1).trans (hball s hs)
      have h2 : |ih (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          ih_apply] using (PiLp.norm_apply_le (dx s) 2).trans (hball s hs)
      have h3 : |qh (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          qh_apply] using (PiLp.norm_apply_le (dx s) 3).trans (hball s hs)
      have h4 : |rh (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          rh_apply] using (PiLp.norm_apply_le (dx s) 4).trans (hball s hs)
      have hdx_eq : totalHuman (x s) =
          6 + (sh (dx s) + eh (dx s) + ih (dx s) + qh (dx s) + rh (dx s)) := by
        have hx_eq : x s = x₀ + dx s := (add_sub_cancel x₀ (x s)).symm
        rw [hx_eq, totalHuman_add, totalHuman_mkCompartments, totalHuman_apply]; ring
      dsimp only [ρ] at h0 h1 h2 h3 h4
      have hge : 11 / 2 ≤ totalHuman (x s) := by
        rw [hdx_eq]
        linarith [(abs_le.mp h0).1, (abs_le.mp h1).1, (abs_le.mp h2).1,
          (abs_le.mp h3).1, (abs_le.mp h4).1]
      linarith
    have hNr_x : ∀ s ∈ Set.Icc (0 : ℝ) 1, totalRodent (x s) ≠ 0 := fun s hs ↦ by
      have h5 : |sr (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          sr_apply] using (PiLp.norm_apply_le (dx s) 5).trans (hball s hs)
      have h6 : |er (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          er_apply] using (PiLp.norm_apply_le (dx s) 6).trans (hball s hs)
      have h7 : |ir (dx s)| ≤ ρ := by
        simpa only [Real.norm_eq_abs,
          ir_apply] using (PiLp.norm_apply_le (dx s) 7).trans (hball s hs)
      have hdx_eq : totalRodent (x s) = 3 + (sr (dx s) + er (dx s) + ir (dx s)) := by
        have hx_eq : x s = x₀ + dx s := (add_sub_cancel x₀ (x s)).symm
        rw [hx_eq, totalRodent_add, totalRodent_mkCompartments, totalRodent_apply]; ring
      dsimp only [ρ] at h5 h6 h7
      have hge : 5 / 2 ≤ totalRodent (x s) := by
        rw [hdx_eq]
        linarith [(abs_le.mp h5).1, (abs_le.mp h6).1, (abs_le.mp h7).1]
      linarith
    exact continuousOn_controlledDrift_comp_Icc hx_cont_u continuousOn_const hNh_x hNr_x
  have hdrift_u0_meas : AEStronglyMeasurable (fun s ↦ controlledDrift p α u₀ (x s))
      (volume.restrict (Set.Icc 0 1)) :=
    hdrift_u0_cont.aestronglyMeasurable measurableSet_Icc
  have hbilin_cont : Continuous (fun q : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin 8) ↦
      driftControlBilin q.1 q.2) :=
    driftControlBilin.isBoundedBilinearMap.continuous
  have hbilin_x0_meas : AEStronglyMeasurable (fun s ↦ driftControlBilin (du s) x₀)
      (volume.restrict (Set.Icc 0 1)) :=
    hbilin_cont.comp_aestronglyMeasurable (hdu_meas.prodMk aestronglyMeasurable_const)
  have hbilin_dx_meas : AEStronglyMeasurable (fun s ↦ driftControlBilin (du s) (dx s))
      (volume.restrict (Set.Icc 0 1)) :=
    hbilin_cont.comp_aestronglyMeasurable (hdu_meas.prodMk hdx_meas)
  have hg_meas : AEStronglyMeasurable g_u (volume.restrict (Set.Icc 0 1)) := by
    have heq : g_u = fun s ↦ M (dx s) + driftControlBilin (du s) x₀ + rem_u s :=
      funext hg_decomp
    rw [heq]
    exact (hMdx_meas.add hbilin_x0_meas).add ((hdrift_u0_meas.sub hMdx_meas).add hbilin_dx_meas)
  have hg_bd : ∃ Mg : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g_u s‖ ≤ Mg := by
    refine ⟨30 * ρ + 2 * 4 * 3 + (500 * ρ * ρ + 2 * ρ * 3), fun s hs ↦ ?_⟩
    rw [hg_decomp s]
    have h1 : ‖M (dx s)‖ ≤ 30 * ρ :=
      (M.le_opNorm (dx s)).trans (mul_le_mul hM_norm (hball s hs) (norm_nonneg _) (by norm_num))
    have hdu_sum : ∑ k : Fin 3, |du s k| ≤ 3 := by
      rw [Fin.sum_univ_three]
      linarith [hdu_bd s hs 0, hdu_bd s hs 1, hdu_bd s hs 2]
    have h2 : ‖driftControlBilin (du s) x₀‖ ≤ 2 * 4 * 3 := by
      have hx0 : 2 * ‖x₀‖ ≤ 2 * 4 :=
        mul_le_mul_of_nonneg_left (by dsimp only [x₀]; exact activeWitness_norm_x0_le) zero_le_two
      exact (norm_driftControlBilin_le_act (du s) x₀).trans
        (mul_le_mul hx0 hdu_sum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num))
    have h3 : ‖rem_u s‖ ≤ 500 * ρ * ρ + 2 * ρ * 3 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (activeWitness_rem_norm_le (by norm_num [ρ]) (by norm_num [ρ]) (hball s hs)).trans
          (mul_le_mul_of_nonneg_left (hball s hs) (by positivity))
      · refine (norm_driftControlBilin_le_act (du s) (dx s)).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hball s hs) zero_le_two)
          hdu_sum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num [ρ])
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  rcases hg_bd with ⟨Mg, hMg⟩
  have hrem_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖rem_u s‖ ≤ 500 * ρ * ‖dx s‖ + 2 * ρ * ∑ k : Fin 3, |du s k| := fun s hs ↦ by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact activeWitness_rem_norm_le (by norm_num [ρ]) (by norm_num [ρ]) (hball s hs)
    · refine (norm_driftControlBilin_le_act (du s) (dx s)).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hball s hs) zero_le_two)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hdx_int_bound : (∫ t in (0 : ℝ)..1, ‖dx t‖) ≤
      (1 / 100 : ℝ) * ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| :=
    activeWitness_dx_int_bound hdx_cont hdu_meas hdu_bd hg_meas hMg hg_decomp hdx_ab hrem_bd
  have hibp_lam := integral_inner_abIntegral_eq_ae (H := EuclideanSpace ℝ (Fin 8))
    (α := α) (B := B) (a := 0) (b := 1) (Mg := Mg) (by norm_num [α]) zero_le_one
    (p := fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) hcost_cont hg_meas hMg
  have hlam_inner_dx : (∫ t in (0 : ℝ)..1,
      inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t)) (dx t)) =
      ∫ t in (0 : ℝ)..1, inner ℝ (lam t) (g_u t) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ by
      rw [hdx_ab t (by simpa only [uIcc_of_le zero_le_one] using ht)]), hibp_lam]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [← hlam_eq t (by simpa only [uIcc_of_le zero_le_one] using ht)]
  have hlhs_expand : ∀ t : ℝ,
      inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t)) (dx t) =
        (ih (dx t) + eh (dx t)) + inner ℝ (lam t) (M (dx t)) := fun t ↦ by
    dsimp only [xStar, uStar]
    exact inner_costateRHS_eq p α u₀ (lam t) (dx t) (by rw [hNh0]; norm_num)
      (by rw [hNr0]; norm_num)
  have hhr_expand : ∀ t : ℝ,
      inner ℝ (lam t) (g_u t) = inner ℝ (lam t) (M (dx t)) +
        (∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k -
          ∑ k : Fin 3, w k * uStar t k * du t k) + inner ℝ (lam t) (rem_u t) := fun t ↦ by
    rw [hg_decomp t, inner_add_right, inner_add_right]
    have hbil := inner_driftControlBilin_add_quad p α w (xStar t) (uStar t) (du t) (lam t)
    have hbil' : inner ℝ (lam t) (driftControlBilin (du t) (xStar t)) =
        ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k -
          ∑ k : Fin 3, w k * uStar t k * du t k :=
      eq_sub_of_add_eq hbil
    change inner ℝ (lam t) (M (dx t)) + inner ℝ (lam t) (driftControlBilin (du t) (xStar t)) +
        inner ℝ (lam t) (rem_u t) = _
    rw [hbil']
  have hint_grad : IntervalIntegrable (fun t ↦
      ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hgrad_cont : ∀ k : Fin 3, ContinuousOn
        (fun t ↦ hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k) (Set.Icc 0 1) :=
      fun k ↦ by
      fin_cases k
      · refine ContinuousOn.congr (f := fun s ↦ w 0 * (9 / 10 : ℝ) -
            (shCLM (lam s) - rhCLM (lam s)) * shCLM (xStar s)) ?_ fun s _ ↦ by
          simp only [Fin.zero_eta, hamiltonianControlGrad_zero, uStar, shCLM_apply, rhCLM_apply]
        exact continuousOn_const.sub (((shCLM.continuous.comp_continuousOn hlam_cont).sub
          (rhCLM.continuous.comp_continuousOn hlam_cont)).mul
          (shCLM.continuous.comp_continuousOn hx_cont))
      · refine ContinuousOn.congr (f := fun s ↦ w 1 * (9 / 10 : ℝ) -
            (ihCLM (lam s) - rhCLM (lam s)) * ihCLM (xStar s)) ?_ fun s _ ↦ by
          simp only [Fin.mk_one, hamiltonianControlGrad_one, uStar, ihCLM_apply, rhCLM_apply]
        exact continuousOn_const.sub (((ihCLM.continuous.comp_continuousOn hlam_cont).sub
          (rhCLM.continuous.comp_continuousOn hlam_cont)).mul
          (ihCLM.continuous.comp_continuousOn hx_cont))
      · refine ContinuousOn.congr (f := fun s ↦ w 2 * (9 / 10 : ℝ) -
            (ihCLM (lam s) - qhCLM (lam s)) * ihCLM (xStar s)) ?_ fun s _ ↦ by
          simp only [Fin.reduceFinMk, hamiltonianControlGrad_two, uStar, ihCLM_apply, qhCLM_apply]
        exact continuousOn_const.sub (((ihCLM.continuous.comp_continuousOn hlam_cont).sub
          (qhCLM.continuous.comp_continuousOn hlam_cont)).mul
          (ihCLM.continuous.comp_continuousOn hx_cont))
    have hterm_meas : AEStronglyMeasurable (fun t ↦
        ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k)
        (volume.restrict (Set.Icc 0 1)) :=
      Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
        ((hgrad_cont k).aestronglyMeasurable measurableSet_Icc).mul
          ((continuous_apply k).comp_aestronglyMeasurable hdu_meas)
    refine (integrableOn_const (C := 3 * (3 / 2 + 1)) measure_Icc_lt_top.ne).mono'
      hterm_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    have hg_bd : ∀ k : Fin 3, |hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k| ≤
        3 / 2 + 1 := fun k ↦ by
      have hln : ‖lam t‖ ≤ 1 / 2000 := hlam_norm t ht
      have hs0 : |sh (lam t)| ≤ 1 / 2000 := by
        simpa only [Real.norm_eq_abs, sh_apply] using (PiLp.norm_apply_le (lam t) 0).trans hln
      have hi2 : |ih (lam t)| ≤ 1 / 2000 := by
        simpa only [Real.norm_eq_abs, ih_apply] using (PiLp.norm_apply_le (lam t) 2).trans hln
      have hq3 : |qh (lam t)| ≤ 1 / 2000 := by
        simpa only [Real.norm_eq_abs, qh_apply] using (PiLp.norm_apply_le (lam t) 3).trans hln
      have hr4 : |rh (lam t)| ≤ 1 / 2000 := by
        simpa only [Real.norm_eq_abs, rh_apply] using (PiLp.norm_apply_le (lam t) 4).trans hln
      have htri : ∀ a b c : ℝ, |a| ≤ 1 / 1000 → |b| ≤ 1 / 2000 → |c| ≤ 1 / 2000 →
          |a - (b - c) * 1| ≤ 3 / 2 + 1 := fun a b c ha hb hc ↦ by
        have hbc : |b - c| ≤ |b| + |c| := abs_sub b c
        have hsub : |a - (b - c) * 1| ≤ |a| + |b - c| := by
          simpa only [mul_one] using abs_sub a (b - c)
        linarith
      fin_cases k
      · simp only [Fin.zero_eta, hamiltonianControlGrad_zero, xStar, x₀, uStar,
          sh_mkCompartments, hw0_val]
        exact htri _ _ _ (by norm_num) hs0 hr4
      · simp only [Fin.mk_one, hamiltonianControlGrad_one, xStar, x₀, uStar, ih_mkCompartments,
          hw1_val]
        exact htri _ _ _ (by norm_num) hi2 hr4
      · simp only [Fin.reduceFinMk, hamiltonianControlGrad_two, xStar, x₀, uStar,
          ih_mkCompartments, hw2_val]
        exact htri _ _ _ (by norm_num) hi2 hq3
    have hm : ∀ k : Fin 3,
        |hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k| ≤ 3 / 2 + 1 := fun k ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hg_bd k) (hdu_bd t ht k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [hm 0, hm 1, hm 2]
  have hint_wu :
      IntervalIntegrable (fun t ↦ ∑ k : Fin 3, w k * uStar t k * du t k) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun t ↦ ∑ k : Fin 3, w k * uStar t k * du t k)
        (volume.restrict (Set.Icc 0 1)) := by
      have hsum : (fun t ↦ ∑ k : Fin 3, w k * uStar t k * du t k) =
          ∑ k : Fin 3, fun t ↦ (w k * (9 / 10 : ℝ)) * du t k := by
        ext t; simp only [Finset.sum_apply, uStar]
      rw [hsum]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
        ((continuous_apply k).comp_aestronglyMeasurable hdu_meas).const_mul (w k * (9 / 10))
    refine (integrableOn_const (C := 3) measure_Icc_lt_top.ne).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k : Fin 3, |w k * uStar t k * du t k| ≤ 1 := fun k ↦ by
      have hwk : |w k * uStar t k| ≤ 1 := by fin_cases k <;> norm_num [w, uStar]
      rw [abs_mul]
      exact (mul_le_mul hwk (hdu_bd t ht k) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Fin.sum_univ_three]
    linarith [hterm 0, hterm 1, hterm 2]
  have hint_Mdx : IntervalIntegrable (fun t ↦ inner ℝ (lam t) (M (dx t))) volume 0 1 :=
    (continuous_inner.comp_continuousOn (hlam_cont.prodMk
      (M.continuous.comp_continuousOn hdx_cont))).intervalIntegrable_of_Icc zero_le_one
  have hint_rem : IntervalIntegrable (fun t ↦ inner ℝ (lam t) (rem_u t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hrem_meas : AEStronglyMeasurable rem_u (volume.restrict (Set.Icc 0 1)) :=
      (hdrift_u0_meas.sub hMdx_meas).add hbilin_dx_meas
    have hm : AEStronglyMeasurable (fun t ↦ inner ℝ (lam t) (rem_u t))
        (volume.restrict (Set.Icc 0 1)) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hlam_cont.aestronglyMeasurable measurableSet_Icc).prodMk hrem_meas)
    refine (integrableOn_const (C := (1 / 2000) * (500 * ρ * ρ + 2 * ρ * 3))
      measure_Icc_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm (lam t) (rem_u t)).trans ?_
    have hr := hrem_bd t ht
    have hdu_sum : ∑ k : Fin 3, |du t k| ≤ 3 := by
      rw [Fin.sum_univ_three]; linarith [hdu_bd t ht 0, hdu_bd t ht 1, hdu_bd t ht 2]
    have h1 : 500 * ρ * ‖dx t‖ ≤ 500 * ρ * ρ :=
      mul_le_mul_of_nonneg_left (hball t ht) (by positivity)
    have h2 : 2 * ρ * ∑ k : Fin 3, |du t k| ≤ 2 * ρ * 3 :=
      mul_le_mul_of_nonneg_left hdu_sum (by positivity)
    exact mul_le_mul (hlam_norm t ht) (by linarith) (norm_nonneg _) (by norm_num)
  have hdx_he_cont : ContinuousOn (fun t ↦ ih (dx t) + eh (dx t)) (Set.Icc 0 1) :=
    ((ihCLM.continuous.comp_continuousOn hdx_cont).add
      (ehCLM.continuous.comp_continuousOn hdx_cont)).congr fun t _ ↦ by
      simp only [Pi.add_apply, Function.comp_apply, ihCLM_apply, ehCLM_apply]
  have hint_dx_he : IntervalIntegrable (fun t ↦ ih (dx t) + eh (dx t)) volume 0 1 :=
    hdx_he_cont.intervalIntegrable_of_Icc zero_le_one
  have hlhs_int_eq : (∫ t in (0 : ℝ)..1,
      inner ℝ (costateRHS p α (xStar t) (uStar t) (lam t)) (dx t)) =
      (∫ t in (0 : ℝ)..1, ih (dx t) + eh (dx t)) +
        (∫ t in (0 : ℝ)..1, inner ℝ (lam t) (M (dx t))) := by
    rw [← intervalIntegral.integral_add hint_dx_he hint_Mdx]
    exact intervalIntegral.integral_congr fun t _ ↦ hlhs_expand t
  have hrhs_int_eq : (∫ t in (0 : ℝ)..1, inner ℝ (lam t) (g_u t)) =
      (∫ t in (0 : ℝ)..1, inner ℝ (lam t) (M (dx t))) +
        ((∫ t in (0 : ℝ)..1,
          ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k) -
        (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, w k * uStar t k * du t k)) +
        (∫ t in (0 : ℝ)..1, inner ℝ (lam t) (rem_u t)) := by
    rw [← intervalIntegral.integral_sub hint_grad hint_wu,
      ← intervalIntegral.integral_add hint_Mdx (hint_grad.sub hint_wu),
      ← intervalIntegral.integral_add (hint_Mdx.add (hint_grad.sub hint_wu)) hint_rem]
    exact intervalIntegral.integral_congr fun t _ ↦ hhr_expand t
  have hfirst_order : (∫ t in (0 : ℝ)..1,
      (ih (dx t) + eh (dx t)) + ∑ k : Fin 3, w k * uStar t k * du t k) =
      (∫ t in (0 : ℝ)..1,
        ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k) +
        (∫ t in (0 : ℝ)..1, inner ℝ (lam t) (rem_u t)) := by
    rw [intervalIntegral.integral_add hint_dx_he hint_wu]
    linarith [hlam_inner_dx, hlhs_int_eq, hrhs_int_eq]
  have hdu_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, du t k ≤ 0 := fun t ht k ↦ by
    dsimp [du, uStar]; linarith [(mem_admissibleControls_iff.mp hu t ht k).2]
  have hdu_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, du t k = -|du t k| := fun t ht k ↦ by
    rw [abs_of_nonpos (hdu_nonpos t ht k), neg_neg]
  have hsum_int : IntervalIntegrable (fun s ↦ ∑ k : Fin 3, |du s k|) volume 0 1 :=
    activeWitness_du_sum_integrable hdu_meas hdu_bd
  have hgrad_lb : (1 / 200000000 : ℝ) * (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k|) ≤
      ∫ t in (0 : ℝ)..1,
        ∑ k : Fin 3, hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (hsum_int.const_mul _) hint_grad
      fun t ht ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hg := hgrad_le t ht k
    have ha := hdu_abs t ht k
    have hge : hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k * du t k =
        (-hamiltonianControlGrad w (xStar t) (uStar t) (lam t) k) * |du t k| := by
      conv_lhs => rw [ha]
      ring
    rw [hge]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hrem_err_le : |∫ t in (0 : ℝ)..1, inner ℝ (lam t) (rem_u t)| ≤
      (1 / 2000000000 : ℝ) * (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k|) := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |inner ℝ (lam t) (rem_u t)| ≤
          (1 / 2000 : ℝ) * (500 * ρ * ‖dx t‖ + 2 * ρ * ∑ k : Fin 3, |du t k|) :=
      fun t ht ↦ (abs_real_inner_le_norm (lam t) (rem_u t)).trans
        (mul_le_mul (hlam_norm t ht) (hrem_bd t ht) (norm_nonneg _) (by norm_num))
    have hdx_int : IntervalIntegrable (fun s ↦ ‖dx s‖) volume 0 1 :=
      (continuous_norm.comp_continuousOn hdx_cont).intervalIntegrable_of_Icc zero_le_one
    have habs_le : |∫ t in (0 : ℝ)..1, inner ℝ (lam t) (rem_u t)| ≤
        ∫ t in (0 : ℝ)..1,
          (1 / 2000 : ℝ) * (500 * ρ * ‖dx t‖ + 2 * ρ * ∑ k : Fin 3, |du t k|) := by
      have hab1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ))
        (b := 1) (f := fun t ↦ inner ℝ (lam t) (rem_u t)) zero_le_one
      rw [Real.norm_eq_abs] at hab1
      have hab2 := intervalIntegral.integral_mono_on zero_le_one hint_rem.norm
        (((hdx_int.const_mul _).add (hsum_int.const_mul _)).const_mul _) fun t ht ↦ by
        simpa only [Real.norm_eq_abs] using hpt t ht
      exact hab1.trans hab2
    have heval : (∫ t in (0 : ℝ)..1,
        (1 / 2000 : ℝ) * (500 * ρ * ‖dx t‖ + 2 * ρ * ∑ k : Fin 3, |du t k|)) =
        (1 / 2000 : ℝ) * (500 * ρ * (∫ t in (0 : ℝ)..1, ‖dx t‖) +
          2 * ρ * (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k|)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hdx_int.const_mul _) (hsum_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [heval] at habs_le
    have hsum_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hmul : 500 * ρ * (∫ t in (0 : ℝ)..1, ‖dx t‖) ≤
        500 * ρ * ((1 / 100 : ℝ) * ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k|) := by gcongr
    have h1 : (1 / 2000 : ℝ) * (500 * ρ * (∫ t in (0 : ℝ)..1, ‖dx t‖) +
          2 * ρ * (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k|)) ≤
        ((1 / 2000 : ℝ) * (500 * ρ * (1 / 100 : ℝ) + 2 * ρ)) *
          ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| := by linarith
    exact habs_le.trans (h1.trans (mul_le_mul_of_nonneg_right (by norm_num [ρ]) hsum_nn))
  have hrem_ge : -((1 / 2000000000 : ℝ) * (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k|)) ≤
      ∫ t in (0 : ℝ)..1, inner ℝ (lam t) (rem_u t) := by linarith [(abs_le.mp hrem_err_le).1]
  have hfo_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
      (ih (dx t) + eh (dx t)) + ∑ k : Fin 3, w k * uStar t k * du t k := by
    have hsum_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, |du t k| :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [hfirst_order, hgrad_lb, hrem_ge]
  have hJ_quad_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ∑ k : Fin 3, w k / 2 * (du t k) ^ 2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
    rw [Fin.sum_univ_three]
    have hw0 := (hw_pos 0).le; have hw1 := (hw_pos 1).le; have hw2 := (hw_pos 2).le
    exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hw0 zero_le_two) (sq_nonneg _))
      (mul_nonneg (div_nonneg hw1 zero_le_two) (sq_nonneg _)))
      (mul_nonneg (div_nonneg hw2 zero_le_two) (sq_nonneg _))
  have hint_lag_u : IntervalIntegrable (fun t ↦ controlLagrangian w (x t) (u t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hm : AEStronglyMeasurable (fun t ↦ controlLagrangian w (x t) (u t))
        (volume.restrict (Set.Icc 0 1)) := by
      have hL_pt : (fun t ↦ controlLagrangian w (x t) (u t)) = fun t ↦
          ihCLM (x t) + ehCLM (x t) + w 0 / 2 * (u t 0) ^ 2 + w 1 / 2 * (u t 1) ^ 2 +
            w 2 / 2 * (u t 2) ^ 2 := funext fun t ↦ by
        simp only [controlLagrangian_apply, ihCLM_apply, ehCLM_apply]
      rw [hL_pt]
      have hx1 := (ihCLM.continuous.comp_continuousOn hx_cont_u).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
      have hx2 := (ehCLM.continuous.comp_continuousOn hx_cont_u).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
      have hu0 := (((continuous_apply 0).comp_aestronglyMeasurable hu_meas).pow 2).const_mul
        (w 0 / 2)
      have hu1 := (((continuous_apply 1).comp_aestronglyMeasurable hu_meas).pow 2).const_mul
        (w 1 / 2)
      have hu2 := (((continuous_apply 2).comp_aestronglyMeasurable hu_meas).pow 2).const_mul
        (w 2 / 2)
      exact (((hx1.add hx2).add hu0).add hu1).add hu2
    refine (integrableOn_const (C := 10) measure_Icc_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, controlLagrangian_apply]
    have hxt : x t = x₀ + dx t := (add_sub_cancel x₀ (x t)).symm
    have hih_bd : |ih (x t)| ≤ 2 := by
      have h2 : |ih (dx t)| ≤ ρ := by
        simpa only [Real.norm_eq_abs, ih_apply] using
          (PiLp.norm_apply_le (dx t) 2).trans (hball t ht)
      have hx2 : ih (x t) = 1 + ih (dx t) := by
        rw [hxt, ih_add]; dsimp only [x₀]; rw [ih_mkCompartments]
      rw [hx2, abs_le]; dsimp only [ρ] at h2
      constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
    have heh_bd : |eh (x t)| ≤ 2 := by
      have h1 : |eh (dx t)| ≤ ρ := by
        simpa only [Real.norm_eq_abs, eh_apply] using
          (PiLp.norm_apply_le (dx t) 1).trans (hball t ht)
      have hx1 : eh (x t) = 1 + eh (dx t) := by
        rw [hxt, eh_add]; dsimp only [x₀]; rw [eh_mkCompartments]
      rw [hx1, abs_le]; dsimp only [ρ] at h1
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    have hws_nn : ∀ k : Fin 3, 0 ≤ w k / 2 * (u t k) ^ 2 := fun k ↦
      mul_nonneg (div_nonneg (hw_pos k).le zero_le_two) (sq_nonneg _)
    have hws_le : ∀ k : Fin 3, w k / 2 * (u t k) ^ 2 ≤ 1 := fun k ↦ by
      have hk := mem_admissibleControls_iff.mp hu t ht k
      have hsq : (u t k) ^ 2 ≤ 1 := by nlinarith [hk.1, hk.2]
      have hwk : w k / 2 ≤ 1 := by fin_cases k <;> norm_num [w]
      nlinarith [hws_nn k]
    have htri : |ih (x t) + eh (x t) + w 0 / 2 * (u t 0) ^ 2 + w 1 / 2 * (u t 1) ^ 2 +
        w 2 / 2 * (u t 2) ^ 2| ≤ |ih (x t)| + |eh (x t)| + w 0 / 2 * (u t 0) ^ 2 +
        w 1 / 2 * (u t 1) ^ 2 + w 2 / 2 * (u t 2) ^ 2 := by
      calc |ih (x t) + eh (x t) + w 0 / 2 * (u t 0) ^ 2 + w 1 / 2 * (u t 1) ^ 2 +
            w 2 / 2 * (u t 2) ^ 2|
          ≤ |ih (x t) + eh (x t) + w 0 / 2 * (u t 0) ^ 2 + w 1 / 2 * (u t 1) ^ 2| +
            |w 2 / 2 * (u t 2) ^ 2| := abs_add_le _ _
        _ ≤ |ih (x t) + eh (x t) + w 0 / 2 * (u t 0) ^ 2| + |w 1 / 2 * (u t 1) ^ 2| +
            w 2 / 2 * (u t 2) ^ 2 := by
            rw [abs_of_nonneg (hws_nn 2)]; gcongr; exact abs_add_le _ _
        _ ≤ |ih (x t) + eh (x t)| + |w 0 / 2 * (u t 0) ^ 2| + w 1 / 2 * (u t 1) ^ 2 +
            w 2 / 2 * (u t 2) ^ 2 := by
            rw [abs_of_nonneg (hws_nn 1)]; gcongr; exact abs_add_le _ _
        _ ≤ |ih (x t)| + |eh (x t)| + w 0 / 2 * (u t 0) ^ 2 + w 1 / 2 * (u t 1) ^ 2 +
            w 2 / 2 * (u t 2) ^ 2 := by
            rw [abs_of_nonneg (hws_nn 0)]; gcongr; exact abs_add_le _ _
    linarith [hih_bd, heh_bd, hws_le 0, hws_le 1, hws_le 2]
  have hint_lag_star : IntervalIntegrable (fun t ↦ controlLagrangian w (xStar t) (uStar t))
      volume 0 1 := (continuousOn_const :
        ContinuousOn (fun _ : ℝ ↦ controlLagrangian w x₀ (fun _ ↦ 9 / 10))
          (Set.Icc 0 1)).intervalIntegrable_of_Icc zero_le_one
  have hint_quad : IntervalIntegrable (fun t ↦ ∑ k : Fin 3, w k / 2 * (du t k) ^ 2)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable (fun t ↦ ∑ k : Fin 3, w k / 2 * (du t k) ^ 2)
        (volume.restrict (Set.Icc 0 1)) :=
      Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦
        (((continuous_apply k).comp_aestronglyMeasurable hdu_meas).pow 2).const_mul (w k / 2)
    refine (integrableOn_const (C := 3) measure_Icc_lt_top.ne).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (div_nonneg (hw_pos k).le zero_le_two) (sq_nonneg _)), Fin.sum_univ_three]
    have hsq : ∀ k : Fin 3, (du t k) ^ 2 ≤ 1 := fun k ↦ by
      nlinarith [abs_le.mp (hdu_bd t ht k)]
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    simp only [hw0_val, hw1_val, hw2_val]; nlinarith
  have hJ_split : objectiveFunctional 1 w x u - objectiveFunctional 1 w xStar uStar =
      (∫ t in (0 : ℝ)..1, (ih (dx t) + eh (dx t)) + ∑ k : Fin 3, w k * uStar t k * du t k) +
        (∫ t in (0 : ℝ)..1, ∑ k : Fin 3, w k / 2 * (du t k) ^ 2) := by
    rw [objectiveFunctional_apply, objectiveFunctional_apply,
      ← intervalIntegral.integral_sub hint_lag_u hint_lag_star,
      ← intervalIntegral.integral_add (hint_dx_he.add hint_wu) hint_quad]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hih_dx : ih (x t) - ih (xStar t) = ih (dx t) := by dsimp [xStar, dx]; rw [ih_sub]
    have heh_dx : eh (x t) - eh (xStar t) = eh (dx t) := by dsimp [xStar, dx]; rw [eh_sub]
    simp only [controlLagrangian_apply, Fin.sum_univ_three, ← hih_dx, ← heh_dx]
    change _ = _ + (w 0 / 2 * (u t 0 - uStar t 0) ^ 2 + w 1 / 2 * (u t 1 - uStar t 1) ^ 2 +
      w 2 / 2 * (u t 2 - uStar t 2) ^ 2)
    ring
  linarith [hJ_split, hfo_nonneg, hJ_quad_nonneg]

/-- **Positive-infection active-control joint non-vacuity witness for Theorem 8** on
`activeWitnessRates` ($\alpha = 1/2$, $B = 10000$, $t_f = 1$, $w = (1/120000000, 1/1000000,
1/1000000)$) at the strictly positive interior endemic equilibrium $x_0 = (1, 1, 1, 1, 2, 1, 1, 1)$
and active saturated controls $u^* \equiv (9/10, 9/10, 9/10)$, verifying **every** hypothesis of
`pontryagin_optimality_system_abVolterra` simultaneously (including local optimality over all
`AEStronglyMeasurable` admissible controls in `admissibleControls 1` within $\rho = 10^{-9}$)
together with strictly positive infections ($e_h, i_h, e_r, i_r > 0$), strictly active controls
($u^*_k = 9/10 > 0$), strictly positive cost $0 < J(x^*, u^*)$, and strictly nonzero backward
Volterra co-state $\lambda(0) \ne 0$, $\lambda(1) \ne 0$. -/
theorem pontryagin_nonvacuity_witness_active :
    let p := activeWitnessRates
    let α : ℝ := 1 / 2
    let B : ℝ := 10000
    let w : Fin 3 → ℝ := ![1 / 120000000, 1 / 1000000, 1 / 1000000]
    let x₀ : EuclideanSpace ℝ (Fin 8) := mkCompartments 1 1 1 1 2 1 1 1
    let xStar : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ x₀
    let uStar : ℝ → Fin 3 → ℝ := fun _ _ ↦ 9 / 10
    p.IsPositive ∧ (∀ k : Fin 3, 0 < w k) ∧
      uStar ∈ admissibleControls 1 ∧ ContinuousOn uStar (Set.Icc 0 1) ∧
      ContinuousOn xStar (Set.Icc 0 1) ∧
      IsControlledABVolterraSolution p α B 1 uStar x₀ xStar ∧
      (∀ t ∈ Set.Icc 0 1, 0 < totalHuman (xStar t) ∧ 0 < totalRodent (xStar t)) ∧
      (∀ t ∈ Set.Icc 0 1, 0 < eh (xStar t) ∧ 0 < ih (xStar t) ∧
        0 < er (xStar t) ∧ 0 < ir (xStar t)) ∧
      (∀ t ∈ Set.Icc 0 1, ∀ k : Fin 3, uStar t k = 9 / 10) ∧
      0 < objectiveFunctional 1 w xStar uStar ∧
      (∀ t ∈ Set.Icc 0 1,
        ((1 - α) / B) * ‖fderiv ℝ (controlledDrift p α (uStar t)) (xStar t)‖ < 1) ∧
      (∀ u ∈ admissibleControls 1,
        MeasureTheory.AEStronglyMeasurable u (volume.restrict (Set.Icc 0 1)) →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution p α B 1 u x₀ x →
        (∀ t ∈ Set.Icc 0 1, ‖x t - xStar t‖ ≤ (1 / 1000000000 : ℝ)) →
        objectiveFunctional 1 w xStar uStar ≤ objectiveFunctional 1 w x u) ∧
      ∃ lam : ℝ → EuclideanSpace ℝ (Fin 8),
        ContinuousOn lam (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, lam t = MeasureTheory.abIntegralRight α B 1
          (fun s ↦ costateRHS p α (xStar s) (uStar s) (lam s)) t) ∧
        (∀ t ∈ Set.Icc 0 1, uStar t = optimalControlProjection w (xStar t) (lam t)) ∧
        lam 0 ≠ 0 ∧ lam 1 ≠ 0 := by
  intro p α B w x₀ xStar uStar
  let u₀ : Fin 3 → ℝ := fun _ ↦ 9 / 10
  have hw0 : w 0 = 1 / 120000000 := by norm_num [w]
  have hw1 : w 1 = 1 / 1000000 := by norm_num [w]
  have hw2 : w 2 = 1 / 1000000 := by norm_num [w]
  have hw_pos : ∀ k : Fin 3, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hu_adm : uStar ∈ admissibleControls 1 :=
    mem_admissibleControls_iff.mpr fun _ _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hx_sol : IsControlledABVolterraSolution p α B 1 uStar x₀ xStar := by
    rw [isControlledABVolterraSolution_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    change x₀ = x₀ + MeasureTheory.abIntegral α B 0 (fun _ ↦ controlledDrift p α u₀ x₀) t
    rw [activeWitness_drift_at_x0,
      show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 8))) = 0 from rfl,
      MeasureTheory.abIntegral_zero, add_zero]
  have hinf_pos : ∀ t ∈ Set.Icc 0 1, 0 < eh (xStar t) ∧ 0 < ih (xStar t) ∧
      0 < er (xStar t) ∧ 0 < ir (xStar t) := fun _ _ ↦ by
    dsimp [xStar, x₀]
    simp only [eh_mkCompartments, ih_mkCompartments, er_mkCompartments, ir_mkCompartments]
    norm_num
  have hJ_pos : 0 < objectiveFunctional 1 w xStar uStar := by
    rw [objectiveFunctional_apply]
    have hval : ∀ t, controlLagrangian w (xStar t) (uStar t) =
        2 + (1 / 120000000 / 2 + 1 / 1000000 / 2 + 1 / 1000000 / 2) * (9 / 10) ^ 2 := fun _ ↦ by
      simp only [controlLagrangian_apply, xStar, x₀, uStar, eh_mkCompartments, ih_mkCompartments,
        hw0, hw1, hw2]; ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hval t, intervalIntegral.integral_const,
      sub_zero, one_smul]
    norm_num
  obtain ⟨lam, hlam_cont, hlam_eq, hproj_eq, hlam0_ne, hlam1_ne, hlam_norm, hgrad_le, hcost_cont⟩ :=
    activeWitness_lam_data
  have hopt := activeWitness_opt_of_near hlam_cont hlam_eq hlam_norm hgrad_le hcost_cont
  refine ⟨activeWitnessRates_isPositive, hw_pos, hu_adm, continuousOn_const, continuousOn_const,
    hx_sol, fun _ _ ↦ ⟨by dsimp [xStar]; rw [activeWitness_totalHuman_x0]; norm_num,
      by dsimp [xStar]; rw [activeWitness_totalRodent_x0]; norm_num⟩,
    hinf_pos, fun _ _ _ ↦ rfl, hJ_pos, fun _ _ ↦ activeWitness_small,
    hopt, lam, hlam_cont, hlam_eq, hproj_eq, hlam0_ne, hlam1_ne⟩

end Papers.arxiv_2602_13208
