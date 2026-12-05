module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.L2DualInterpolantHelpers

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
import Papers.arxiv_2611_13588.AposterioriHelpers
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conforming Lagrange Interpolant for Dual Solutions in $H^1(\Omega) \cap H^2(\mathcal{T}_h)$

Constructs a conforming degree-`p` interpolant `z_h` vanishing on `\Gamma_D` for a dual
solution `z ∈ H^1_D(\Omega) ∩ H^2(\mathcal{T}_h)` (`d ∈ {2, 3}`, `1 ≤ p`), and proves the
cellwise/global dG-energy + gradient-trace approximation bound `dual_lagrange_interpolant_approx`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section DualInterpolant

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private lemma memLp_diff_closedInterior {T : MeshSimplex[d]} {f g : Euc[d] → ℝ}
    (hf : ContinuousOn f T.closedInterior) (hg : ContinuousOn g T.closedInterior) :
    MemLp (fun x ↦ f x - g x) 2 (volume.restrict T.closedInterior) :=
  (hf.sub hg).memLp_restrict_of_subset_isCompact (isCompact_closedInterior T)
    (isClosed_closedInterior T).measurableSet subset_rfl 2

omit [NeZero d] in
private lemma sqrt_setIntegral_sub_le {T : MeshSimplex[d]} {f g h : Euc[d] → ℝ}
    (hf : ContinuousOn f T.closedInterior) (hg : ContinuousOn g T.closedInterior)
    (hh : ContinuousOn h T.closedInterior) :
    Real.sqrt (∫ x in T.closedInterior, (f x - h x) ^ 2) ≤
      Real.sqrt (∫ x in T.closedInterior, (f x - g x) ^ 2) +
        Real.sqrt (∫ x in T.closedInterior, (g x - h x) ^ 2) := by
  have hm1 := memLp_diff_closedInterior hf hg
  have hm2 := memLp_diff_closedInterior hg hh
  have hm12 := memLp_diff_closedInterior hf hh
  have hnorm_eq : ∀ {φ : Euc[d] → ℝ} (hφ : MemLp φ 2 (volume.restrict T.closedInterior)),
      ‖hφ.toLp φ‖ = Real.sqrt (∫ x in T.closedInterior, (φ x) ^ 2) := fun {φ} hφ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    congr 1; refine integral_congr_ae (hφ.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  have hadd : hm1.toLp (fun x ↦ f x - g x) + hm2.toLp (fun x ↦ g x - h x) =
      hm12.toLp (fun x ↦ f x - h x) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hm1.toLp (fun x ↦ f x - g x)) (hm2.toLp (fun x ↦ g x - h x)),
      hm1.coeFn_toLp, hm2.coeFn_toLp, hm12.coeFn_toLp] with x ha h1 h2 h12
    rw [ha, Pi.add_apply, h1, h2, h12]; ring
  have htri := norm_add_le (hm1.toLp (fun x ↦ f x - g x)) (hm2.toLp (fun x ↦ g x - h x))
  rw [hadd, hnorm_eq hm12, hnorm_eq hm1, hnorm_eq hm2] at htri
  exact htri

private lemma dual_cell_sobolev_approx {p : ℕ} (hp : 1 ≤ p) (σ : ℝ)
    {C_linf : ℝ} (hClinf : 0 < C_linf) :
    ∃ C_approx > (0 : ℝ),
      ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
        ∀ (zT : TauCeti.Wkp volume (simplexOpens T) 2 2)
          (w q₁ : Euc[d] → ℝ),
          q₁ ∈ Module.polyFunSubmodule Euc[d] 1 →
          ContinuousOn w T.closedInterior →
          (TauCeti.Wkp.value 2 zT : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] w →
          supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ≤
            C_linf * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T) 2 2 le_rfl zT →
          ∀ (q₂ : Euc[d] → ℝ) (hq₂_mem : q₂ ∈ Module.polyFunSubmodule Euc[d] p),
            (∀ α : MvPolynomial.PrincipalLattice d p,
              q₂ (T.principalNode α) = w (T.principalNode α)) →
            ∀ (k : Fin 3),
              sobolevSeminorm (simplexOpens T) k.1 2 (by omega)
                  (zT - polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩) ≤
                C_approx * cellDiam T ^ (2 - k.1) *
                  sobolevSeminorm (simplexOpens T) 2 2 le_rfl zT := by
  obtain ⟨C_bh, hCbh, hbh⟩ := exists_sobolev_approx_simplex (d := d) 1 σ
  obtain ⟨C_nod, hCnod, hnod⟩ := exists_poly_l2_h1_le_sum_principalNode_sq d p σ
  choose C_inv hCinv_pos hCinv_le using fun k : Fin 3 ↦
    exists_simplicial_poly_iteratedFDeriv_l2_inverse (d := d) p k.1 σ
  let C_inv_max : ℝ := max (C_inv 0) (max (C_inv 1) (C_inv 2))
  have hCinv_max_pos : 0 < C_inv_max := lt_of_lt_of_le (hCinv_pos 0) (le_max_left _ _)
  let C_vol : ℝ := Real.sqrt (volume.real (Metric.closedBall (0 : Euc[d]) 1))
  have hCvol_pos : 0 < C_vol := Real.sqrt_pos.mpr <| ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Euc[d]) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  let N_p : ℝ := ((Fintype.card (MvPolynomial.PrincipalLattice d p) : ℕ) : ℝ)
  have hNp_pos : 0 < N_p := Nat.cast_pos.mpr Fintype.card_pos
  let C_l2_diff : ℝ := Real.sqrt (C_nod * N_p) * C_linf + C_vol * C_linf + C_bh
  have hCl2d_pos : 0 < C_l2_diff := by positivity
  let C_approx : ℝ := C_bh + C_inv_max * C_l2_diff
  refine ⟨C_approx, by positivity,
    fun T hσ zT w q₁ hq₁_mem hw_cont hw_ae hw_est q₂ hq₂_mem hq₂_node k ↦ ?_⟩
  let S := sobolevSeminorm (simplexOpens T) 2 2 le_rfl zT
  have hS_nn : 0 ≤ S := sobolevSeminorm_nonneg _ _ _ _ _
  have hdiam_pos : 0 < cellDiam T := diam_closedInterior_pos T
  obtain ⟨q_bh, hqbh_mem1, qbhWkp, hqbh_ae, hqbh_est⟩ := hbh T hσ zT
  have hq₁_mem_p : q₁ ∈ Module.polyFunSubmodule Euc[d] p :=
    Module.polyFunSubmodule_mono hp hq₁_mem
  have hqbh_mem_p : q_bh ∈ Module.polyFunSubmodule Euc[d] p :=
    Module.polyFunSubmodule_mono hp hqbh_mem1
  have hq₁_cont : Continuous q₁ :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁_mem).1.continuous
  have hq₂_cont : Continuous q₂ :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₂_mem).1.continuous
  have hqbh_cont : Continuous q_bh :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hqbh_mem1).1.continuous
  have hwq₁_cont : ContinuousOn (fun x ↦ w x - q₁ x) T.closedInterior :=
    hw_cont.sub hq₁_cont.continuousOn
  have hbdd_wq₁ : BddAbove ((fun x ↦ |w x - q₁ x|) '' T.closedInterior) :=
    ((isCompact_closedInterior T).image_of_continuousOn hwq₁_cont.abs).bddAbove
  have hsup_nn : 0 ≤ supNormOn T.closedInterior (fun x ↦ w x - q₁ x) :=
    supNormOn_nonneg _
  have hnod_sq : ∑ α : MvPolynomial.PrincipalLattice d p,
        (q₂ (T.principalNode α) - q₁ (T.principalNode α)) ^ 2 ≤
      N_p * supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ^ 2 := by
    calc ∑ α : MvPolynomial.PrincipalLattice d p,
          (q₂ (T.principalNode α) - q₁ (T.principalNode α)) ^ 2
        ≤ ∑ _α : MvPolynomial.PrincipalLattice d p,
            supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ^ 2 := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [hq₂_node α]
          have h := abs_apply_le_supNormOn hbdd_wq₁ (T.principalNode_mem_closedInterior α)
          exact sq_le_sq' (by linarith [abs_le.mp h]) (abs_le.mp h).2
      _ = N_p * supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ^ 2 := by
          simp [N_p, Finset.sum_const, nsmul_eq_mul]
  have hpow_comb : cellDiam T ^ d * (cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2 =
      cellDiam T ^ 4 := by
    rw [← Real.rpow_natCast (cellDiam T) d, ← Real.rpow_natCast (cellDiam T) 4,
      ← Real.rpow_natCast (cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2)) 2,
      ← Real.rpow_mul hdiam_pos.le, ← Real.rpow_add hdiam_pos]
    congr 1; push_cast; ring
  have hq2_q1_l2 : Real.sqrt (∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2) ≤
      Real.sqrt (C_nod * N_p) * C_linf * cellDiam T ^ 2 * S := by
    have h1 := (hnod hσ (fun x ↦ q₂ x - q₁ x) (Submodule.sub_mem _ hq₂_mem hq₁_mem_p)).1
    have h2 : ∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2 ≤
        C_nod * N_p * C_linf ^ 2 * cellDiam T ^ 4 * S ^ 2 := by
      calc ∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2
          ≤ C_nod * cellDiam T ^ d * ∑ α : MvPolynomial.PrincipalLattice d p,
              (q₂ (T.principalNode α) - q₁ (T.principalNode α)) ^ 2 := h1
        _ ≤ C_nod * cellDiam T ^ d *
              (N_p * supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ^ 2) :=
            mul_le_mul_of_nonneg_left hnod_sq (by positivity)
        _ ≤ C_nod * cellDiam T ^ d *
              (N_p * (C_linf * cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2) * S) ^ 2) := by
            gcongr; exact hw_est
        _ = C_nod * N_p * C_linf ^ 2 *
              (cellDiam T ^ d * (cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2)) ^ 2) * S ^ 2 := by ring
        _ = C_nod * N_p * C_linf ^ 2 * cellDiam T ^ 4 * S ^ 2 := by rw [hpow_comb]
    calc Real.sqrt (∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2)
        ≤ Real.sqrt (C_nod * N_p * C_linf ^ 2 * cellDiam T ^ 4 * S ^ 2) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (C_nod * N_p) * C_linf * cellDiam T ^ 2 * S := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_sq hClinf.le,
            show cellDiam T ^ 4 = (cellDiam T ^ 2) ^ 2 by ring,
            Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hS_nn]
  have hw_q1_l2 : Real.sqrt (∫ x in T.closedInterior, (q₁ x - w x) ^ 2) ≤
      C_vol * C_linf * cellDiam T ^ 2 * S := by
    set S_sup := supNormOn T.closedInterior (fun x ↦ w x - q₁ x)
    have hint_le : ∫ x in T.closedInterior, (q₁ x - w x) ^ 2 ≤
        volume.real T.closedInterior * S_sup ^ 2 := by
      calc ∫ x in T.closedInterior, (q₁ x - w x) ^ 2
          ≤ ∫ _x in T.closedInterior, S_sup ^ 2 :=
            setIntegral_mono_on
              (((hq₁_cont.continuousOn.sub hw_cont).pow 2).integrableOn_compact
                (isCompact_closedInterior T))
              (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
              (isClosed_closedInterior T).measurableSet fun x hx ↦ by
                have h : |q₁ x - w x| ≤ S_sup :=
                  (abs_sub_comm (q₁ x) (w x)) ▸ abs_apply_le_supNormOn hbdd_wq₁ hx
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = volume.real T.closedInterior * S_sup ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
    have hvol_sqrt : Real.sqrt (volume.real T.closedInterior) ≤
        C_vol * cellDiam T ^ ((d : ℝ) / 2) := by
      have hvle := volume_real_closedInterior_le T
      have hsq : Real.sqrt (cellDiam T ^ d * volume.real (Metric.closedBall (0 : Euc[d]) 1)) =
          C_vol * cellDiam T ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_mul (pow_nonneg hdiam_pos.le d), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (cellDiam T) d, ← Real.rpow_mul hdiam_pos.le]
        change cellDiam T ^ ((d : ℝ) * (1 / 2)) * C_vol = _
        ring_nf
      exact (Real.sqrt_le_sqrt hvle).trans_eq hsq
    have hpow_wq : cellDiam T ^ ((d : ℝ) / 2) * cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2) =
        cellDiam T ^ 2 := by
      rw [← Real.rpow_add hdiam_pos, ← Real.rpow_natCast]; congr 1; push_cast; ring
    calc Real.sqrt (∫ x in T.closedInterior, (q₁ x - w x) ^ 2)
        ≤ Real.sqrt (volume.real T.closedInterior * S_sup ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = Real.sqrt (volume.real T.closedInterior) * S_sup := by
          rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hsup_nn]
      _ ≤ (C_vol * cellDiam T ^ ((d : ℝ) / 2)) *
            (C_linf * cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2) * S) :=
          mul_le_mul hvol_sqrt hw_est hsup_nn (by positivity)
      _ = C_vol * C_linf * (cellDiam T ^ ((d : ℝ) / 2) *
            cellDiam T ^ ((2 : ℝ) - (d : ℝ) / 2)) * S := by ring
      _ = C_vol * C_linf * cellDiam T ^ 2 * S := by rw [hpow_wq]
  have hzqbh_l2 : Real.sqrt (∫ x in T.closedInterior, (w x - q_bh x) ^ 2) ≤
      C_bh * cellDiam T ^ 2 * S := by
    have h0 := hqbh_est 0 (Nat.zero_le 2)
    rw [sobolevSeminorm_zero_order, ← Real.sqrt_sq (norm_nonneg _),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq] at h0
    have heq_int : ∫ x in ↑(simplexOpens T), ‖TauCeti.Wkp.value 2 (zT - qbhWkp) x‖ ^ 2 =
        ∫ x in T.closedInterior, (w x - q_bh x) ^ 2 := by
      refine (integral_congr_ae ?_).trans (setIntegral_congr_set (ae_eq_volume_simplexOpens T))
      filter_upwards [wkp_value_sub_ae' T 2 hw_ae hqbh_ae] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [heq_int] at h0
    have hcd : Metric.diam T.closedInterior = cellDiam T := rfl
    dsimp only [S]; rw [← hcd]
    simpa only [Nat.reduceAdd, Nat.sub_zero] using h0
  have hq2_qbh_l2 : Real.sqrt (∫ x in T.closedInterior, (q₂ x - q_bh x) ^ 2) ≤
      C_l2_diff * cellDiam T ^ 2 * S := by
    have h1 := sqrt_setIntegral_sub_le (hq₂_cont.continuousOn (s := T.closedInterior))
      (hq₁_cont.continuousOn (s := T.closedInterior))
      (hqbh_cont.continuousOn (s := T.closedInterior))
    have h2 := sqrt_setIntegral_sub_le (hq₁_cont.continuousOn (s := T.closedInterior))
      hw_cont (hqbh_cont.continuousOn (s := T.closedInterior))
    calc Real.sqrt (∫ x in T.closedInterior, (q₂ x - q_bh x) ^ 2)
        ≤ Real.sqrt (∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2) +
            Real.sqrt (∫ x in T.closedInterior, (q₁ x - w x) ^ 2) +
            Real.sqrt (∫ x in T.closedInterior, (w x - q_bh x) ^ 2) := by linarith
      _ ≤ Real.sqrt (C_nod * N_p) * C_linf * cellDiam T ^ 2 * S +
            C_vol * C_linf * cellDiam T ^ 2 * S + C_bh * cellDiam T ^ 2 * S := by linarith
      _ = C_l2_diff * cellDiam T ^ 2 * S := by dsimp only [C_l2_diff]; ring
  have hpoly_diff : sobolevSeminorm (simplexOpens T) k.1 2 (by omega)
        (polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp) ≤
      C_inv_max * C_l2_diff * cellDiam T ^ (2 - k.1) * S := by
    let pd : Euc[d] → ℝ := fun x ↦ q₂ x - q_bh x
    have hpd_mem : pd ∈ Module.polyFunSubmodule Euc[d] p :=
      Submodule.sub_mem _ hq₂_mem hqbh_mem_p
    have hpd_cd : ContDiffOn ℝ 2 pd (simplexOpens T) :=
      ((analyticOnNhd_of_mem_polyFunSubmodule hpd_mem).contDiff.of_le le_top).contDiffOn
    have hpd_ae : (TauCeti.Wkp.value 2 (polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp) :
        Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] pd :=
      wkp_value_sub_ae' T 2 (value_polyToCellWkp_ae T 2 p ⟨q₂, hq₂_mem⟩) hqbh_ae
    have hinv := hCinv_le k T hσ hpd_mem
    have hsem_eq : sobolevSeminorm (simplexOpens T) k.1 2 (by omega)
          (polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp) =
        Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ k.1 pd x‖ ^ 2) := by
      rw [sobolevSeminorm_of_contDiffOn (simplexOpens T) k.1 2 (by omega) _ hpd_cd hpd_ae,
        lpNorm_two_eq_sqrt_setIntegral _ T
          ((analyticOnNhd_of_mem_polyFunSubmodule hpd_mem).contDiff.continuous_iteratedFDeriv
            (m := k.1) le_top).continuousOn]
    have hCk : C_inv k ≤ C_inv_max := by
      fin_cases k
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hpow_sub : (cellDiam T)⁻¹ ^ k.1 * cellDiam T ^ 2 = cellDiam T ^ (2 - k.1) := by
      have hk2 : k.1 ≤ 2 := by omega
      have hpow : cellDiam T ^ 2 = cellDiam T ^ k.1 * cellDiam T ^ (2 - k.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hk2]
      rw [inv_pow, hpow, inv_mul_cancel_left₀ (pow_ne_zero k.1 hdiam_pos.ne')]
    rw [hsem_eq]
    calc Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ k.1 pd x‖ ^ 2)
        ≤ C_inv k * (cellDiam T)⁻¹ ^ k.1 *
            Real.sqrt (∫ x in T.closedInterior, (pd x) ^ 2) := hinv
      _ ≤ C_inv_max * (cellDiam T)⁻¹ ^ k.1 * (C_l2_diff * cellDiam T ^ 2 * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCk (by positivity)) hq2_qbh_l2
            (Real.sqrt_nonneg _) (by positivity)
      _ = C_inv_max * C_l2_diff * ((cellDiam T)⁻¹ ^ k.1 * cellDiam T ^ 2) * S := by ring
      _ = C_inv_max * C_l2_diff * cellDiam T ^ (2 - k.1) * S := by rw [hpow_sub]
  have hsplit : zT - polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ =
      (zT - qbhWkp) + -(polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp) := by abel
  rw [hsplit]
  have htri := sobolevSeminorm_add_le (simplexOpens T) k.1 2 (by omega)
    (zT - qbhWkp) (-(polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp))
  rw [sobolevSeminorm_neg] at htri
  calc sobolevSeminorm (simplexOpens T) k.1 2 (by omega)
        ((zT - qbhWkp) + -(polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp))
      ≤ sobolevSeminorm (simplexOpens T) k.1 2 (by omega) (zT - qbhWkp) +
          sobolevSeminorm (simplexOpens T) k.1 2 (by omega)
            (polyToCellWkp T 2 p ⟨q₂, hq₂_mem⟩ - qbhWkp) := htri
    _ ≤ C_bh * cellDiam T ^ (2 - k.1) * S +
          C_inv_max * C_l2_diff * cellDiam T ^ (2 - k.1) * S :=
        add_le_add (hqbh_est k.1 (by omega)) hpoly_diff
    _ = C_approx * cellDiam T ^ (2 - k.1) * S := by dsimp only [C_approx]; ring

private lemma dual_interp_brokenEnergy_le {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {p : ℕ}
    {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hz : z ∈ dirichletZeroSubmodule hmesh hpart)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (hzCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value z : Euc[d] → ℝ))
    (z_h : ConformingScalarFE hmesh p) (hz_h_dir : z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D)
    {C_approx : ℝ}
    (hcell_approx : ∀ (T : {S // S ∈ mesh}) (k : Fin 3),
      sobolevSeminorm (simplexOpens T.1) k.1 2 (by omega)
          (wkpOpenToOpens T.1 2
            (zCells T - dgCellW2p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h) T)) ≤
        C_approx * cellDiam T.1 ^ (2 - k.1) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T))) :
    dgEnergyNormSq data hmesh Γ_D
        (w1pToBrokenH1 hmesh z -
          brokenDGToBrokenH1 hmesh p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h)) ≤
      C_approx ^ 2 * ∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := by
  let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  let e_z := w1pToBrokenH1 hmesh z - brokenDGToBrokenH1 hmesh p z_h_dg
  have hz_h_W1p : scalarFEToW1p hmesh z_h ∈ dirichletZeroSubmodule hmesh hpart :=
    scalarFEToW1p_mem_dirichletZero hmesh hpart fun b hb x hx ↦
      (mem_zeroOnFacetsScalarSubmodule_iff.mp hz_h_dir) b hb x hx
  have hez_dir : w1pToBrokenH1 hmesh (z - scalarFEToW1p hmesh z_h) = e_z := by
    rw [map_sub]; congr 1; ext T
    rw [w1pToBrokenH1_cell]
    have h1 := TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2)
      (scalarFEToW1p hmesh z_h)
    have h2 := ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl)
      (value_scalarFEToW1p_ae hmesh z_h)
    rw [← coe_simplexOpen T.1] at h2
    have h3 := value_brokenDGToBrokenH1_ae z_h_dg T
    filter_upwards [h1, h2, h3, ae_restrict_mem (simplexOpen T.1).isOpen.measurableSet]
      with x hx1 hx2 hx3 hxm
    have hxm' : x ∈ interior T.1.closedInterior := by rwa [← coe_simplexOpen T.1]
    rw [hx1, hx2, hx3, BrokenDGSpace.conformingToBrokenDG_cellPoly]
    exact eqOn_localPolyRep T.2 (ConformingFE.toSubmoduleLM z_h) (interior_subset hxm')
  have hjmp_zero : ∀ F ∈ orientedInteriorFacets hmesh,
      e_z.facetJump F =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1 F.2)] 0 := fun F hF ↦ by
    rw [← hez_dir]
    exact facetJump_w1pToBrokenH1_interior_ae hmesh (z - scalarFEToW1p hmesh z_h)
      (orientedInteriorFacets_subset hmesh hF)
  have hdir_zero : ∀ F ∈ Γ_D,
      e_z.facetJump F =ᵐ[(μHE[d - 1]).restrict (simplexFace F.1 F.2)] 0 := fun F hF ↦ by
    rw [← hez_dir]
    have hFb := hpart.subset_dirichlet hF
    have hnot : F ∉ interiorMeshFacets Ω mesh := by
      rw [mem_interiorMeshFacets_iff, not_and]; intro _; push Not
      exact (mem_boundaryMeshFacets_iff.mp hFb).2
    filter_upwards [(Submodule.sub_mem _ hz hz_h_W1p) ⟨F, hF⟩] with x hx
    rw [facetJump_def', dite_eq_right hnot, dite_eq_left hFb]; exact hx
  have hdgn_eq_broken : dgEnergyNormSq data hmesh Γ_D e_z = brokenEnergyNormSq data hmesh e_z := by
    rw [dgEnergyNormSq_def'']
    have h1 : (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (e_z.facetJump F x) ^ 2 ∂μHE[d - 1]) = 0 :=
      Finset.sum_eq_zero fun F hF ↦ by
        rw [integral_eq_zero_of_ae ((hjmp_zero F hF).mono fun x hx ↦ by simp [hx]), mul_zero]
    have h2 : (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (e_z.facetJump F x) ^ 2 ∂μHE[d - 1]) = 0 :=
      Finset.sum_eq_zero fun F hF ↦ by
        rw [integral_eq_zero_of_ae ((hdir_zero F hF).mono fun x hx ↦ by simp [hx]), mul_zero]
    rw [h1, h2, add_zero, add_zero]
  have hcell_ez : ∀ T : {S // S ∈ mesh},
      e_z.cell T = (TauCeti.Wkp.lowerOrder 1 (zCells T - dgCellW2p z_h_dg T) :
        TauCeti.W1p volume (simplexOpen T.1) 2) := fun T ↦ by
    rw [BrokenH1Fun.sub_cell, ← lowerOrder_dgCellW2p z_h_dg T,
      ← lowerOrder_uCells_eq_cell hmesh z (zCells T) (hzCells T)]
    exact (wkp_lowerOrder_one_sub (zCells T) (dgCellW2p z_h_dg T)).symm
  rw [hdgn_eq_broken, brokenEnergyNormSq_def'', brokenContBilinear_def'', Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  have hi_le := brokenEnergy_cell_le_kMax data T (e_z.cell T)
  have h0_norm : ‖TauCeti.W1p.value (e_z.cell T)‖ =
      sobolevSeminorm (simplexOpens T.1) 0 2 (Nat.zero_le 2)
        (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) := by
    rw [hcell_ez T, wkpOpenToOpens_sobolevSeminorm_zero]
  have h1_norm : ‖TauCeti.W1p.gradient (e_z.cell T)‖ =
      sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
        (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) := by
    rw [hcell_ez T, wkpOpenToOpens_sobolevSeminorm_one]
  have h0_est := hcell_approx T 0
  have h1_est := hcell_approx T 1
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.reduceSub, pow_one] at h0_est h1_est
  have h0_sq : ‖TauCeti.W1p.value (e_z.cell T)‖ ^ 2 ≤
      C_approx ^ 2 * cellDiam T.1 ^ 4 *
        sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := by
    rw [h0_norm]
    exact (pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) h0_est 2).trans_eq (by ring)
  have h1_sq : ‖TauCeti.W1p.gradient (e_z.cell T)‖ ^ 2 ≤
      C_approx ^ 2 * cellDiam T.1 ^ 2 *
        sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := by
    rw [h1_norm]
    exact (pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) h1_est 2).trans_eq (by ring)
  calc ∫ x in interior T.1.closedInterior, _
      ≤ data.μ * ‖TauCeti.W1p.value (e_z.cell T)‖ ^ 2 +
          data.kMaxCell T.1 * ‖TauCeti.W1p.gradient (e_z.cell T)‖ ^ 2 := hi_le
    _ ≤ data.μ * (C_approx ^ 2 * cellDiam T.1 ^ 4 *
            sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) +
          data.kMaxCell T.1 * (C_approx ^ 2 * cellDiam T.1 ^ 2 *
            sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) := by
        have hk_nn := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
        gcongr; exact data.hμ.le
    _ = C_approx ^ 2 * ((data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
            (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) := by ring

private lemma dual_interp_gradBoundary_le {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hmesh : IsConformingMesh Ω mesh σ Q)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {p : ℕ}
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (z_h : ConformingScalarFE hmesh p) {C_approx : ℝ} (hCapp_nn : 0 ≤ C_approx)
    (hcell_approx : ∀ (T : {S // S ∈ mesh}) (k : Fin 3),
      sobolevSeminorm (simplexOpens T.1) k.1 2 (by omega)
          (wkpOpenToOpens T.1 2
            (zCells T - dgCellW2p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h) T)) ≤
        C_approx * cellDiam T.1 ^ (2 - k.1) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T))) :
    (∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T
        (zCells T - dgCellW2p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h) T)) ≤
      2 * (((d : ℝ) + 1) * (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2) *
          C_approx ^ 2 * ∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := by
  let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  let C_tr : ℝ := ((d : ℝ) + 1) * (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2
  have hCtr_nn : 0 ≤ C_tr := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  have hdiam_pos : 0 < cellDiam T.1 := diam_closedInterior_pos T.1
  have hcell := cellGradBoundaryNormSq_le_sobolev' data hmesh (zCells T - dgCellW2p z_h_dg T)
  have h2_norm : ‖TauCeti.Wkp.iteratedGradient 1 (zCells T - dgCellW2p z_h_dg T)‖ =
      sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
        (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) :=
    (wkpOpenToOpens_sobolevSeminorm_two T.1 (zCells T - dgCellW2p z_h_dg T)).symm
  have h1_norm : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1
        (zCells T - dgCellW2p z_h_dg T))‖ =
      sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
        (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) :=
    (wkpOpenToOpens_sobolevSeminorm_one T.1 (zCells T - dgCellW2p z_h_dg T)).symm
  have h2_est := hcell_approx T 2
  have h1_est := hcell_approx T 1
  simp only [Fin.val_two, Fin.val_one, Nat.sub_self, Nat.reduceSub, pow_zero, pow_one,
    mul_one] at h2_est h1_est
  rw [h2_norm, h1_norm] at hcell
  have hsum_est : sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) +
        (cellDiam T.1)⁻¹ * sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) ≤
      2 * C_approx *
        sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) := by
    have hinv1 : (cellDiam T.1)⁻¹ * sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) ≤
        C_approx * sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
          (wkpOpenToOpens T.1 2 (zCells T)) := by
      calc (cellDiam T.1)⁻¹ * _ ≤ (cellDiam T.1)⁻¹ *
            (C_approx * cellDiam T.1 * sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T))) :=
            mul_le_mul_of_nonneg_left h1_est (inv_nonneg.mpr hdiam_pos.le)
        _ = ((cellDiam T.1)⁻¹ * cellDiam T.1) *
              (C_approx * sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
                (wkpOpenToOpens T.1 2 (zCells T))) := by ring
        _ = C_approx * sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) := by
            rw [inv_mul_cancel₀ hdiam_pos.ne', one_mul]
    linarith
  have hk_nn := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
  have hprod_le : (sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) +
        (cellDiam T.1)⁻¹ * sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T))) *
        sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) ≤
      2 * C_approx ^ 2 * cellDiam T.1 *
        sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) ^ 2 := by
    calc _ ≤ (2 * C_approx * sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
            (wkpOpenToOpens T.1 2 (zCells T))) *
          (C_approx * cellDiam T.1 * sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
            (wkpOpenToOpens T.1 2 (zCells T))) :=
          mul_le_mul hsum_est h1_est (sobolevSeminorm_nonneg _ _ _ _ _)
            (mul_nonneg (mul_nonneg (by positivity) hCapp_nn) (sobolevSeminorm_nonneg _ _ _ _ _))
      _ = _ := by ring
  have hle_mu : data.kMaxCell T.1 * cellDiam T.1 ^ 2 ≤
      data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2 :=
    le_add_of_nonneg_left (mul_nonneg data.hμ.le (pow_nonneg hdiam_pos.le 4))
  calc cellDiam T.1 * cellGradBoundaryNormSq data T (zCells T - dgCellW2p z_h_dg T)
      ≤ cellDiam T.1 * (C_tr * data.kMaxCell T.1 *
          ((sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) +
            (cellDiam T.1)⁻¹ * sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
              (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T))) *
            sobolevSeminorm (simplexOpens T.1) 1 2 (by norm_num)
              (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)))) :=
        mul_le_mul_of_nonneg_left (hcell.trans_eq (by dsimp only [C_tr]; ring)) hdiam_pos.le
    _ ≤ cellDiam T.1 * (C_tr * data.kMaxCell T.1 *
          (2 * C_approx ^ 2 * cellDiam T.1 *
            sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg hCtr_nn hk_nn)) hdiam_pos.le
    _ = 2 * C_tr * C_approx ^ 2 * ((data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
            (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) := by ring
    _ ≤ 2 * C_tr * C_approx ^ 2 *
          ((data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
            sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
              (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) := by
        gcongr

private lemma dual_w_eqOn_interior_and_dir {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hz : z ∈ dirichletZeroSubmodule hmesh hpart)
    (w : {S // S ∈ mesh} → Euc[d] → ℝ)
    (hw_cont : ∀ T, ContinuousOn (w T) T.1.closedInterior)
    (hw_ae : ∀ T : {S // S ∈ mesh},
      (TauCeti.W1p.value z : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)] w T) :
    (∀ {T₁ T₂ : {S // S ∈ mesh}} {i₁ i₂ : Fin (d + 1)},
      (T₁.1, i₁) ∈ interiorMeshFacets Ω mesh →
      simplexFace T₁.1 i₁ = simplexFace T₂.1 i₂ →
      EqOn (w T₁) (w T₂) (simplexFace T₁.1 i₁)) ∧
    (∀ b : {q // q ∈ Γ_D},
      EqOn (w ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩) 0
        (simplexFace b.1.1 b.1.2)) := by
  have hw_trace_ae : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)),
      (w1pToBrokenH1 hmesh z).facetTrace T i
        =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T.1 i)] w T := fun T i ↦ by
    have hft : (w1pToBrokenH1 hmesh z).facetTrace T i =
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_simplexOpen T.1) i
          (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) z) : Euc[d] → ℝ) := rfl
    rw [hft, ← BrokenH1Fun.measure_facet_eq T.1 i]
    have hw_cl : ContinuousOn (w T) (closure (simplexOpen T.1 : Set Euc[d])) := by
      rw [coe_simplexOpen, closure_interior_closedInterior]; exact hw_cont T
    have hw_z : (TauCeti.W1p.value (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) z) :
        Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)] w T :=
      (TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) z).trans (hw_ae T)
    exact TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) i hw_cl hw_z
  refine ⟨?_, ?_⟩
  · intro T₁ T₂ i₁ i₂ hF hfeq
    by_cases hT : T₁ = T₂
    · subst hT; intro _ _; rfl
    · have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hT (Subtype.ext h)
      have hnorm : simplexOutwardNormal T₂.1 i₂ = -simplexOutwardNormal T₁.1 i₁ :=
        simplexOutwardNormal_eq_neg_of_simplexFace_eq
          (hmesh.disjoint_interior T₂.2 T₁.2 hTne.symm) hfeq.symm
      have hFb : (T₂.1, i₂) ∈ interiorMeshFacets Ω mesh :=
        mem_interiorMeshFacets_iff.mpr ⟨T₂.2, fun hfr ↦
          (mem_interiorMeshFacets_iff.mp hF).2 (hfeq ▸ hfr)⟩
      have hpart_eq : hmesh.interiorPartner (T₁.1, i₁) = (T₂.1, i₂) :=
        (hmesh.existsUnique_interiorPartner hF).unique (hmesh.interiorPartner_spec hF)
          ⟨hFb, hfeq, hnorm⟩
      have hjmp := facetJump_w1pToBrokenH1_interior_ae hmesh z hF
      have htr1 := hw_trace_ae T₁ i₁
      have htr2 := hw_trace_ae T₂ i₂
      rw [← hfeq] at htr2
      have hae_sub : (fun x ↦ w T₁ x - w T₂ x)
          =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace T₁.1 i₁)] 0 := by
        filter_upwards [hjmp, htr1, htr2] with x hxj hx1 hx2
        have hjx : (w1pToBrokenH1 hmesh z).facetTrace T₁ i₁ x -
            (w1pToBrokenH1 hmesh z).facetTrace T₂ i₂ x = 0 := by
          rw [facetJump_def', dite_eq_left hF] at hxj
          simpa [hpart_eq] using hxj
        dsimp only [Pi.zero_apply]; linarith
      have hcont_sub : ContinuousOn (fun x ↦ w T₁ x - w T₂ x) (simplexFace T₁.1 i₁) :=
        ((hw_cont T₁).mono fun _ (hx : _ ∈ simplexFace T₁.1 i₁) ↦ hx.1).sub
          ((hw_cont T₂).mono fun _ (hx : _ ∈ simplexFace T₁.1 i₁) ↦ (hfeq ▸ hx).1)
      have hzero :=
        eqOn_simplexFace_zero_of_ae_eq_zero_of_continuousOn T₁.1 i₁ hcont_sub hae_sub
      intro x hx; exact sub_eq_zero.mp (hzero hx)
  · intro b
    let Tb : {S // S ∈ mesh} :=
      ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩
    have hae : w Tb =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace b.1.1 b.1.2)] 0 :=
      (hw_trace_ae Tb b.1.2).symm.trans (hz b)
    exact eqOn_simplexFace_zero_of_ae_eq_zero_of_continuousOn b.1.1 b.1.2
      ((hw_cont Tb).mono fun _ (hx : _ ∈ simplexFace b.1.1 b.1.2) ↦ hx.1) hae

private lemma assembleConforming_lagrange_zeroDir_cell {p : ℕ} (hp : 1 ≤ p)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (hconn : ∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
      IsFacetConnectedAt Ω mesh (T.principalNode α))
    (w : {S // S ∈ mesh} → Euc[d] → ℝ)
    (hw_eqOn_interior : ∀ {T₁ T₂ : {S // S ∈ mesh}} {i₁ i₂ : Fin (d + 1)},
      (T₁.1, i₁) ∈ interiorMeshFacets Ω mesh →
      simplexFace T₁.1 i₁ = simplexFace T₂.1 i₂ →
      EqOn (w T₁) (w T₂) (simplexFace T₁.1 i₁))
    (hw_eqOn_dir : ∀ b : {q // q ∈ Γ_D},
      EqOn (w ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet b.2)).1⟩) 0
        (simplexFace b.1.1 b.1.2)) :
    ∃ z_h : ConformingScalarFE hmesh p,
      z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D ∧
      ∀ T : {S // S ∈ mesh},
        ((BrokenDGSpace.conformingToBrokenDG hmesh p z_h).cellPoly T : Euc[d] → ℝ) =
          localLagrangeInterp T.1 p (w T) := by
  let val : Euc[d] → ℝ := fun s ↦
    @dite _ (∃ T ∈ mesh, s ∈ T.closedInterior) (Classical.dec _)
      (fun h ↦ w ⟨h.choose, h.choose_spec.1⟩ s) (fun _ ↦ 0)
  have hval_node : ∀ (T : {S // S ∈ mesh}) (α : MvPolynomial.PrincipalLattice d p),
      val (T.1.principalNode α) = w T (T.1.principalNode α) := by
    intro T α
    let s := T.1.principalNode α
    have hs_mem : s ∈ T.1.closedInterior := T.1.principalNode_mem_closedInterior α
    have hex : ∃ T' ∈ mesh, s ∈ T'.closedInterior := ⟨T.1, T.2, hs_mem⟩
    dsimp only [val]; rw [dite_eq_left hex]
    have hchain_eq : ∀ {a b : MeshSimplex[d]},
        Relation.ReflTransGen (FacetStepAt Ω mesh s) a b →
        ∀ (ha : a ∈ mesh) (hb : b ∈ mesh), w ⟨a, ha⟩ s = w ⟨b, hb⟩ s := by
      intro a b hchain
      induction hchain using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ _; rfl
      | @head a c hac _ ih =>
        intro ha hc
        rcases hac with ⟨ha', hb', i₁, i₂, hF, hfeq, hsf⟩
        exact (hw_eqOn_interior (T₁ := ⟨a, ha'⟩) (T₂ := ⟨c, hb'⟩) hF hfeq hsf).trans
          (ih hb' hc)
    exact hchain_eq (hconn T.1 T.2 α (mem_nodePatch_iff.mpr hex.choose_spec)
      (mem_nodePatch_iff.mpr ⟨T.2, hs_mem⟩)) hex.choose_spec.1 T.2
  have hval_dir : ∀ b ∈ Γ_D, ∀ α : MvPolynomial.PrincipalLattice d p,
      b.1.principalNode α ∈ simplexFace b.1 b.2 → val (b.1.principalNode α) = 0 := by
    intro b hb α hmem
    rw [hval_node ⟨b.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).1⟩ α]
    exact hw_eqOn_dir ⟨b, hb⟩ hmem
  let z_h : ConformingScalarFE hmesh p := assembleConformingLagrangeFE hmesh hface hp val
  have hz_h_dir : z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D := by
    rw [mem_zeroOnFacetsScalarSubmodule_iff]
    intro b hb x hx
    have hbm : b.1 ∈ mesh := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hb)).1
    have hcell := assembleConformingLagrangeFE_eqOn_cell hmesh hface hp val hbm hx.1
    have hvan := eqOn_simplexFace_zero_of_eq_on_principalNodes b.1 hp b.2
      (localLagrangeInterp_mem b.1 p val) fun α hα ↦ by
        rw [localLagrangeInterp_apply_principalNode]; exact hval_dir b hb α hα
    exact hcell.trans (hvan hx)
  let z_h_dg : BrokenDGSpace hmesh p := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  have hzh_cell_eq : ∀ T : {S // S ∈ mesh},
      (z_h_dg.cellPoly T : Euc[d] → ℝ) = localLagrangeInterp T.1 p (w T) := fun T ↦ by
    have h1 := assembleConformingLagrangeFE_eqOn_cell hmesh hface hp val T.2
    have hpoly_eq : (z_h_dg.cellPoly T : Euc[d] → ℝ) = localLagrangeInterp T.1 p val := by
      apply (T.1.isUnisolvent_polyFunSubmodule_euclidean_principalNode p).eq_of_forall_apply_eq
        (z_h_dg.cellPoly T).2 (localLagrangeInterp_mem T.1 p val)
      intro α; dsimp only [LinearMap.proj_apply]
      rw [localLagrangeInterp_apply_principalNode, BrokenDGSpace.conformingToBrokenDG_cellPoly,
        ← eqOn_localPolyRep T.2 (ConformingFE.toSubmoduleLM z_h)
          (T.1.principalNode_mem_closedInterior α)]
      change (z_h : Euc[d] → ℝ) (T.1.principalNode α) = val (T.1.principalNode α)
      rw [h1 (T.1.principalNode_mem_closedInterior α), localLagrangeInterp_apply_principalNode]
    have h2 : localLagrangeInterp T.1 p val = localLagrangeInterp T.1 p (w T) := by
      apply (T.1.isUnisolvent_polyFunSubmodule_euclidean_principalNode p).eq_of_forall_apply_eq
        (localLagrangeInterp_mem T.1 p val) (localLagrangeInterp_mem T.1 p (w T))
      intro α; dsimp only [LinearMap.proj_apply]
      rw [localLagrangeInterp_apply_principalNode, localLagrangeInterp_apply_principalNode,
        hval_node T α]
    exact hpoly_eq.trans h2
  exact ⟨z_h, hz_h_dir, hzh_cell_eq⟩

private lemma dual_lagrange_interpolant_exists {p : ℕ} (hp : 1 ≤ p) {σ C_linf : ℝ}
    (hlinf : ∀ T : MeshSimplex[d], IsShapeRegularSimplex T σ →
      ∀ u : TauCeti.Wkp volume (simplexOpens T) 2 2,
        ∃ q₁ ∈ Module.polyFunSubmodule Euc[d] 1, ∃ w : Euc[d] → ℝ,
          ContinuousOn w T.closedInterior ∧
          (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] w ∧
          supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ≤
            C_linf * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T) 2 2 le_rfl u)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (hconn : ∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
      IsFacetConnectedAt Ω mesh (T.principalNode α))
    {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hz : z ∈ dirichletZeroSubmodule hmesh hpart)
    (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2)
    (hzCells : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value z : Euc[d] → ℝ)) :
    ∃ z_h : ConformingScalarFE hmesh p,
      z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D ∧
      ∀ T : {S // S ∈ mesh},
        ∃ w q₁ : Euc[d] → ℝ,
          q₁ ∈ Module.polyFunSubmodule Euc[d] 1 ∧ ContinuousOn w T.1.closedInterior ∧
          (TauCeti.Wkp.value 2 (wkpOpenToOpens T.1 2 (zCells T)) : Euc[d] → ℝ)
            =ᵐ[volume.restrict (simplexOpens T.1)] w ∧
          supNormOn T.1.closedInterior (fun x ↦ w x - q₁ x) ≤
            C_linf * (Metric.diam T.1.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) ∧
          ((BrokenDGSpace.conformingToBrokenDG hmesh p z_h).cellPoly T : Euc[d] → ℝ) =
            localLagrangeInterp T.1 p w := by
  choose q₁ hq₁_mem w hw_cont hw_ae hw_est using fun T : {S // S ∈ mesh} ↦
    hlinf T.1 (hmesh.isShapeRegularSimplex T.2) (wkpOpenToOpens T.1 2 (zCells T))
  obtain ⟨hw_eqOn_interior, hw_eqOn_dir⟩ :=
    dual_w_eqOn_interior_and_dir hmesh hpart hz w hw_cont
      (fun T ↦ wkp_ae_eq_w_simplexOpen (hzCells T) (hw_ae T))
  obtain ⟨z_h, hz_h_dir, hzh_cell_eq⟩ :=
    assembleConforming_lagrange_zeroDir_cell hp hmesh hface hpart hconn w
      hw_eqOn_interior hw_eqOn_dir
  exact ⟨z_h, hz_h_dir, fun T ↦ ⟨w T, q₁ T, hq₁_mem T, hw_cont T, hw_ae T, hw_est T,
    hzh_cell_eq T⟩⟩

theorem dual_lagrange_interpolant_approx (hd3 : d ≤ 3) {p : ℕ} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C_int > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
        (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
        (∀ T ∈ mesh, ∀ α : MvPolynomial.PrincipalLattice d p,
          IsFacetConnectedAt Ω mesh (T.principalNode α)) →
        {z : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} →
        z ∈ dirichletZeroSubmodule hmesh hpart →
        (zCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2) →
        (∀ T : {S // S ∈ mesh},
          (TauCeti.Wkp.value 2 (zCells T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
            (TauCeti.W1p.value z : Euc[d] → ℝ)) →
        ∃ z_h : ConformingScalarFE hmesh p,
          z_h ∈ zeroOnFacetsScalarSubmodule hmesh p Γ_D ∧
          dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh z -
                brokenDGToBrokenH1 hmesh p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h)) +
            (∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T
              (zCells T - dgCellW2p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h) T)) ≤
            C_int * (∑ T ∈ mesh.attach,
              (data.μ * cellDiam T.1 ^ 4 + data.kMaxCell T.1 * cellDiam T.1 ^ 2) *
                sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl
                  (wkpOpenToOpens T.1 2 (zCells T)) ^ 2) := by
  obtain ⟨C_linf, hClinf, hlinf_raw⟩ :=
    exists_linfty_sobolev_approx_simplex (d := d) hd3 (k := 1) le_rfl σ
  obtain ⟨C_approx, hCapp_pos, hcell_est⟩ := dual_cell_sobolev_approx (d := d) hp σ hClinf
  have hlinf : ∀ T : MeshSimplex[d], IsShapeRegularSimplex T σ →
      ∀ u : TauCeti.Wkp volume (simplexOpens T) 2 2,
        ∃ q₁ ∈ Module.polyFunSubmodule Euc[d] 1, ∃ w : Euc[d] → ℝ,
          ContinuousOn w T.closedInterior ∧
          (TauCeti.Wkp.value 2 u : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] w ∧
          supNormOn T.closedInterior (fun x ↦ w x - q₁ x) ≤
            C_linf * (Metric.diam T.closedInterior) ^ ((2 : ℝ) - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T) 2 2 le_rfl u := fun T hT u ↦ by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_add_one_eq_two]
      using hlinf_raw T hT u
  let C_tr : ℝ := ((d : ℝ) + 1) * (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2
  have hCtr_pos : 0 < C_tr := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hmax_s : 0 < max σ 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hmax_d : 0 < max (d : ℝ) 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  let C_int : ℝ := C_approx ^ 2 * (1 + 2 * C_tr)
  refine ⟨C_int, by positivity,
    fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data hconn {z} hz zCells hzCells ↦ ?_⟩
  obtain ⟨z_h, hz_h_dir, hcell_data⟩ :=
    dual_lagrange_interpolant_exists hp hlinf hmesh hface hpart hconn hz zCells hzCells
  let z_h_dg := BrokenDGSpace.conformingToBrokenDG hmesh p z_h
  refine ⟨z_h, hz_h_dir, ?_⟩
  have hcell_approx : ∀ (T : {S // S ∈ mesh}) (k : Fin 3),
      sobolevSeminorm (simplexOpens T.1) k.1 2 (by omega)
          (wkpOpenToOpens T.1 2 (zCells T - dgCellW2p z_h_dg T)) ≤
        C_approx * cellDiam T.1 ^ (2 - k.1) *
          sobolevSeminorm (simplexOpens T.1) 2 2 le_rfl (wkpOpenToOpens T.1 2 (zCells T)) := by
    intro T k
    obtain ⟨w, q₁, hq₁_mem, hw_cont, hw_ae, hw_est, hzh_cell⟩ := hcell_data T
    rw [wkpOpenToOpens_sub, wkpOpenToOpens_dgCellW2p]
    exact hcell_est T.1 (hmesh.isShapeRegularSimplex T.2) (wkpOpenToOpens T.1 2 (zCells T))
      w q₁ hq₁_mem hw_cont hw_ae hw_est (z_h_dg.cellPoly T : Euc[d] → ℝ)
        (z_h_dg.cellPoly T).2
      (fun α ↦ by rw [hzh_cell, localLagrangeInterp_apply_principalNode]) k
  have hbroken_le := dual_interp_brokenEnergy_le hmesh hpart data hz zCells hzCells z_h hz_h_dir
    hcell_approx
  have hbd_le := dual_interp_gradBoundary_le hmesh data zCells z_h hCapp_pos.le hcell_approx
  calc dgEnergyNormSq data hmesh Γ_D
          (w1pToBrokenH1 hmesh z -
            brokenDGToBrokenH1 hmesh p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h)) +
        ∑ T ∈ mesh.attach, cellDiam T.1 * cellGradBoundaryNormSq data T
          (zCells T - dgCellW2p (BrokenDGSpace.conformingToBrokenDG hmesh p z_h) T)
      ≤ C_approx ^ 2 * _ + 2 * C_tr * C_approx ^ 2 * _ := add_le_add hbroken_le hbd_le
    _ = C_int * _ := by dsimp only [C_int, C_tr]; ring

end DualInterpolant

end Papers.arxiv_2611_13588

end
