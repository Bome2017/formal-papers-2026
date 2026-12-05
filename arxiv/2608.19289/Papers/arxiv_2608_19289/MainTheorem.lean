module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania M. Demaria, Fernando D. Mazzone,
   "Existence of periodic solutions for Hamiltonian inclusion systems using Clarke duality",
   arXiv:2608.19289, https://arxiv.org/abs/2608.19289. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19289.PerturbedAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Main Existence Theorem and Quadratic Witness (`arXiv:2608.19289`)

Step 5 and the Final Step of Theorem `teominimoacciondual` in Section 4 of `arXiv:2608.19289`,
together with a concrete non-vacuity witness `teominimoacciondual_quadratic_witness` on a
time-dependent quadratic Hamiltonian system in `PhaseSpace 1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19289.teominimoacciondual`
* `Papers.arxiv_2608_19289.teominimoacciondual_quadratic_witness`

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`),
Section 1 (, L198–220) and Section 4 (, Step 5 and
Final Step, L689–814), proved under standard Lean axioms.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_19289

public section

section GradientAndConvergenceHelpers

private lemma intervalIntegral_eq_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) : ∫ t in (0 : ℝ)..T, f t = ∫ t in Ioo 0 T, f t := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]

private lemma norm_gradient_le_of_isRealGFunction {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG : IsRealGFunction G) (hG_diff : Differentiable ℝ G) (R : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ x : PhaseSpace n, ‖x‖ ≤ R → ‖gradient G x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hG.bddAbove_closedBall (0 : PhaseSpace n) (max R 0 + 1)
  have hB₀_nn : 0 ≤ B₀ := by
    have h0 : (0 : PhaseSpace n) ∈ closedBall 0 (max R 0 + 1) := by
      rw [mem_closedBall, dist_zero_right, norm_zero]
      linarith [le_max_right R 0]
    exact hG.map_zero ▸ hB₀ ⟨0, h0, rfl⟩
  refine ⟨B₀, hB₀_nn, fun x hx ↦ ?_⟩
  have hinner_le : ∀ y : PhaseSpace n, ‖y‖ ≤ 1 → ⟪gradient G x, y⟫_ℝ ≤ B₀ := fun y hy ↦ by
    have htan := hG.convexOn.inner_gradient_sub_le (hG_diff x) (x + y)
    rw [add_sub_cancel_left] at htan
    have hxy : x + y ∈ closedBall (0 : PhaseSpace n) (max R 0 + 1) := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le x y).trans (add_le_add (hx.trans (le_max_left R 0)) hy)
    have hG_xy : G (x + y) ≤ B₀ := hB₀ ⟨x + y, hxy, rfl⟩
    linarith [hG.nonneg x]
  rcases eq_or_ne (gradient G x) 0 with h0 | hne
  · simpa [h0] using hB₀_nn
  · have hpos : 0 < ‖gradient G x‖ := norm_pos_iff.2 hne
    have hy1 : ‖‖gradient G x‖⁻¹ • gradient G x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have hin := hinner_le (‖gradient G x‖⁻¹ • gradient G x) hy1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul] at hin
    exact hin

private lemma continuous_gradient_of_isRealGFunction {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG : IsRealGFunction G) (hG_diff : Differentiable ℝ G) : Continuous (gradient G) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hev := TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
    (f := fun z : PhaseSpace n ↦ (G z : EReal))
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _)
    (by simpa only [EReal.toReal_coe] using (hG_diff x).hasGradientAt) (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
  have hepi : Convex ℝ {p : PhaseSpace n × ℝ | (G p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hG.convexOn.convex_epigraph
  have hmem : gradient G x' ∈
      TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun z ↦ (G z : EReal)) x' := by
    simpa only [EReal.toReal_coe] using
      TauCeti.gradient_toReal_mem_subdifferential hepi (fun _ ↦ EReal.coe_ne_bot _)
        (EReal.coe_ne_top _) (by simpa only [EReal.toReal_coe] using hG_diff x')
  exact (hball hx' _ hmem).trans_lt (half_lt_self hε)

private lemma memLp_top_symplecticJ_comp {n : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ψ : ℝ → PhaseSpace n} (hψ_meas : AEStronglyMeasurable ψ μ) (hψ_top : MemLp ψ ∞ μ) :
    MemLp (fun t ↦ symplecticJ n (ψ t)) ∞ μ := by
  have hJ_meas : AEStronglyMeasurable (fun t ↦ symplecticJ n (ψ t)) μ :=
    (symplecticJ n).continuous.comp_aestronglyMeasurable hψ_meas
  have htop : eLpNormEssSup ψ μ ≠ ⊤ :=
    (eLpNorm_exponent_top hψ_meas) ▸ hψ_top.eLpNorm_ne_top
  refine MemLp.of_bound hJ_meas (eLpNormEssSup ψ μ).toReal ?_
  filter_upwards [ae_le_eLpNormEssSup (f := ψ) (μ := μ)] with t ht
  rw [symplecticJ_apply, MeasureTheory.norm_symplecticJ]
  simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono htop ht

private lemma memAnisoOrlicz_symplecticJ_deriv_of_weakStar {n : ℕ} {G : PhaseSpace n → ℝ}
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T B_v' : ℝ} (hT : 0 < T) (hBv' : 0 ≤ B_v')
    (v_der : ℕ → AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T)))
    (u_der : ℕ → AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)))
    (hv'_bd : ∀ k, ‖v_der k‖ ≤ B_v')
    (huv_der : ∀ k, (u_der k : ℝ → PhaseSpace n) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ symplecticJ n (v_der k t))
    (u_lim : AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)))
    (hws : ∀ g ∈ anisoOrliczFiniteSubmodule (PhaseSpace n) (realGConj G)
        (volume.restrict (Ioo 0 T)),
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪u_der k t, g t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_lim t, g t⟫_ℝ))) :
    MemAnisoOrlicz (realGConj G) (fun t ↦ symplecticJ n (u_lim t))
      (volume.restrict (Ioo 0 T)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  refine (dual_norm_characterization_ruf hG.out hG_conj.out
    ((symplecticJ n).continuous.comp_aestronglyMeasurable
      (AnisoOrliczSpace.aestronglyMeasurable u_lim))
    (K := 2 * B_v' + 1) (by positivity) fun ψ hψ_meas hψ_top ↦ ?_).1
  obtain ⟨ψ_orb, _, hψ_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) hψ_top
  obtain ⟨Jψ_orb, hJψ_E, hJψ_ae⟩ := exists_finiteSubmodule_of_memLp_top (realGConj G) (T := T)
    (memLp_top_symplecticJ_comp hψ_meas hψ_top)
  have hnorm_ψ : ‖ψ_orb‖ = anisoLuxemburgNorm G ψ μ := by
    rw [AnisoOrliczSpace.norm_def]
    exact anisoLuxemburgNorm_congr_ae hψ_ae
  have hlim_eq : ∫ t in Ioo 0 T, ⟪symplecticJ n (u_lim t), ψ t⟫_ℝ =
      -(∫ t in Ioo 0 T, ⟪u_lim t, Jψ_orb t⟫_ℝ) := by
    rw [← integral_neg]
    refine integral_congr_ae (hJψ_ae.mono fun t ht ↦ ?_)
    dsimp only at ht ⊢
    simp only [ht, symplecticJ_apply, MeasureTheory.inner_symplecticJ_left]
  have hk_eq : ∀ k : ℕ, ∫ t in Ioo 0 T, ⟪u_der k t, Jψ_orb t⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪v_der k t, ψ_orb t⟫_ℝ := fun k ↦ by
    rw [intervalIntegral_eq_Ioo hT.le]
    refine integral_congr_ae ((huv_der k).mp (hJψ_ae.mp (hψ_ae.mono fun t hψt hJt hut ↦ ?_)))
    dsimp only at hψt hJt hut ⊢
    simp only [hut, hJt, hψt, symplecticJ_apply, MeasureTheory.inner_symplecticJ_symplecticJ]
  have hbd_k : ∀ k : ℕ, |∫ t in Ioo 0 T, ⟪u_der k t, Jψ_orb t⟫_ℝ| ≤
      (2 * B_v' + 1) * anisoLuxemburgNorm G ψ μ := fun k ↦ by
    rw [hk_eq k]
    have hholder := (holder_inner_le hT ψ_orb (v_der k)).trans
      (mul_le_mul_of_nonneg_left (hv'_bd k) (by positivity))
    rw [hnorm_ψ] at hholder
    refine hholder.trans ?_
    have hnn : 0 ≤ anisoLuxemburgNorm G ψ μ := anisoLuxemburgNorm_nonneg G ψ μ
    nlinarith
  have hlim_bd : |∫ t in Ioo 0 T, ⟪u_lim t, Jψ_orb t⟫_ℝ| ≤
      (2 * B_v' + 1) * anisoLuxemburgNorm G ψ μ :=
    le_of_tendsto (hws Jψ_orb hJψ_E).abs (Eventually.of_forall hbd_k)
  rwa [hlim_eq, abs_neg]

private lemma tendsto_integral_hamiltonian_of_uniform {n : ℕ} {G : PhaseSpace n → ℝ}
    [hG : Fact (IsRealGFunction G)] [Fact (IsRealGFunction (realGConj G))]
    {T Lam R_u : ℝ} {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (u_seq : ℕ → AnisoOrliczSobolevPeriodic (PhaseSpace n) G T)
    (u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T)
    (hu_bdd : ∀ k, ∀ t ∈ Icc 0 T, ‖(u_seq k).1 t‖ ≤ R_u)
    (hu_tend : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ (u_seq k).1 t) atTop (𝓝 (u.1 t))) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, H t ((u_seq k).1 t)) atTop
      (𝓝 (∫ t in Ioo 0 T, H t (u.1 t))) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨B₀, hB₀⟩ := hG.out.bddAbove_closedBall (0 : PhaseSpace n) (|Lam| * max R_u 0)
  let maj : ℝ → ℝ := fun t ↦ max B₀ 0 + |α t| + max R_u 0 * ‖ξ t‖
  have hmaj_int : Integrable maj μ :=
    ((integrable_const (max B₀ 0)).add (hamiltonianUpperBound_iff.1 hα).1.abs).add
      ((aniso_integrable ξ).norm.const_mul (max R_u 0))
  have hae_bd : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖H t ((u_seq k).1 t)‖ ≤ maj t := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_forall_hamiltonian_bounds hH hξ hα]
      with t ht_mem ht_bd
    obtain ⟨hlow, hup⟩ := ht_bd ((u_seq k).1 t)
    have hu_le : ‖(u_seq k).1 t‖ ≤ max R_u 0 :=
      (hu_bdd k t (Ioo_subset_Icc_self ht_mem)).trans (le_max_left R_u 0)
    have hG_le : G (Lam • (u_seq k).1 t) ≤ max B₀ 0 :=
      (hB₀ ⟨Lam • (u_seq k).1 t, by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg Lam), rfl⟩).trans (le_max_left B₀ 0)
    have _ := hG.out.nonneg (Lam • (u_seq k).1 t)
    have hxi_le : -(max R_u 0 * ‖ξ t‖) ≤ ⟪ξ t, (u_seq k).1 t⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hu_le (norm_nonneg (ξ t))
      linarith [(abs_le.1 (abs_real_inner_le_norm (ξ t) ((u_seq k).1 t))).1,
        mul_comm (max R_u 0) ‖ξ t‖]
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨by dsimp [maj]; linarith [abs_nonneg (α t), le_max_right B₀ 0], ?_⟩
    dsimp [maj]
    linarith [le_abs_self (α t), mul_nonneg (le_max_right R_u 0) (norm_nonneg (ξ t))]
  have hae_lim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ H t ((u_seq k).1 t)) atTop (𝓝 (H t (u.1 t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, (caratheodoryConvexHamiltonian_iff.1 hH).2]
      with t ht_mem ht_conv
    exact ht_conv.locallyLipschitz.continuous.continuousAt.tendsto.comp
      (hu_tend t (Ioo_subset_Icc_self ht_mem))
  exact tendsto_integral_of_dominated_convergence maj
    (fun k ↦ aestronglyMeasurable_caratheodory_comp hH (u_seq k).1.continuous.aestronglyMeasurable)
    hmaj_int hae_bd hae_lim

private lemma ae_mem_subdifferential_of_subseq {n : ℕ} {G : PhaseSpace n → ℝ}
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    (hG_diff : Differentiable ℝ G)
    {T Lam B_v' R_u : ℝ} (hT : 0 < T) (hBv' : 0 ≤ B_v')
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (eps_seq : ℕ → ℝ) (heps_pos : ∀ k, 0 ≤ eps_seq k) (heps_bdd : ∃ E₀, ∀ k, eps_seq k ≤ E₀)
    (heps_tend : Tendsto eps_seq atTop (𝓝 0))
    (v_seq : ℕ → AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T)
    (u_seq : ℕ → AnisoOrliczSobolevPeriodic (PhaseSpace n) G T)
    (u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T)
    (hv'_bd : ∀ k, ‖(v_seq k).1.derivOrlicz‖ ≤ B_v')
    (huv_der : ∀ k, ((u_seq k).1.derivOrlicz : ℝ → PhaseSpace n) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ symplecticJ n ((v_seq k).1.derivOrlicz t))
    (hu_bdd : ∀ k, ∀ t ∈ Icc 0 T, ‖(u_seq k).1 t‖ ≤ R_u)
    (hu_unif : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T, ‖(u_seq k).1 t - u.1 t‖ < ε)
    (hsub_k : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (v_seq k).1.derivOrlicz t - eps_seq k • gradient G (eps_seq k • (u_seq k).1 t) ∈
        TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal))
          ((u_seq k).1 t))
    (hws : ∀ g ∈ anisoOrliczFiniteSubmodule (PhaseSpace n) (realGConj G)
        (volume.restrict (Ioo 0 T)),
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪(u_seq k).1.derivOrlicz t, g t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u.1.derivOrlicz t, g t⟫_ℝ))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      -symplecticJ n (u.1.derivOrlicz t) ∈
        TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u.1 t) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨E₀, hE₀⟩ := heps_bdd
  have hE₀_nn : 0 ≤ E₀ := (heps_pos 0).trans (hE₀ 0)
  have hR_u_nn : 0 ≤ R_u := (norm_nonneg ((u_seq 0).1 0)).trans (hu_bdd 0 0 (left_mem_Icc.2 hT.le))
  obtain ⟨B_grad, hB_grad, hgrad_bd⟩ :=
    norm_gradient_le_of_isRealGFunction hG.out hG_diff (E₀ * R_u)
  have hgrad_cont : Continuous (gradient G) := continuous_gradient_of_isRealGFunction hG.out hG_diff
  obtain ⟨c₅, hc₅, hP5⟩ := hG_conj.out.exists_pos_mul_norm_le_add_one
  set B_L1 : ℝ := c₅⁻¹ * (1 + T) * B_v'
  have hB_L1_nn : 0 ≤ B_L1 := by positivity
  have hv'_L1 : ∀ k : ℕ, ∫ t in Ioo 0 T, ‖(v_seq k).1.derivOrlicz t‖ ≤ B_L1 := fun k ↦
    integral_norm_le_of_c_norm_le hT hc₅ hP5 (v_seq k).1.derivOrlicz (hv'_bd k)
  have hu_tend : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ (u_seq k).1 t) atTop (𝓝 (u.1 t)) := fun t ht ↦
    Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := hu_unif ε hε; ⟨N, fun k hk ↦ hN k hk t ht⟩
  have hu_sup : ∀ t ∈ Icc 0 T, ‖u.1 t‖ ≤ R_u := fun t ht ↦
    le_of_tendsto (hu_tend t ht).norm (Eventually.of_forall fun k ↦ hu_bdd k t ht)
  have hH_uk_tend := tendsto_integral_hamiltonian_of_uniform hH hξ hα u_seq u hu_bdd hu_tend
  have hH_u_int : IntegrableOn (fun t ↦ H t (u.1 t)) (Ioo 0 T) :=
    integrableOn_hamiltonian_comp_of_bdd hH hξ hα u.1.continuous.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hu_sup t (Ioo_subset_Icc_self ht))
  have hH_uk_int : ∀ k : ℕ, IntegrableOn (fun t ↦ H t ((u_seq k).1 t)) (Ioo 0 T) := fun k ↦
    integrableOn_hamiltonian_comp_of_bdd hH hξ hα (u_seq k).1.continuous.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hu_bdd k t (Ioo_subset_Icc_self ht))
  let q := TopologicalSpace.denseSeq (PhaseSpace n)
  have h_pt_q : ∀ m : ℕ, ∀ᵐ t ∂μ,
      0 ≤ H t (q m) - H t (u.1 t) - ⟪-symplecticJ n (u.1.derivOrlicz t), q m - u.1 t⟫_ℝ := by
    intro m
    let R_ψ : ℝ := max ‖q m‖ R_u
    have hR_ψ_nn : 0 ≤ R_ψ := (norm_nonneg (q m)).trans (le_max_left _ _)
    have hHq_int : IntegrableOn (fun t ↦ H t (q m)) (Ioo 0 T) :=
      integrableOn_hamiltonian_comp_of_bdd hH hξ hα aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ le_rfl)
    have hJu_inner_int :
        IntegrableOn (fun t ↦ ⟪-symplecticJ n (u.1.derivOrlicz t), q m - u.1 t⟫_ℝ) (Ioo 0 T) := by
      have hqm_u_mem : MemLp (fun t ↦ q m - u.1 t) ∞ μ :=
        MemLp.of_bound (continuous_const.sub u.1.continuous).aestronglyMeasurable (‖q m‖ + R_u)
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            (norm_sub_le _ _).trans (add_le_add le_rfl (hu_sup t (Ioo_subset_Icc_self ht))))
      obtain ⟨g_qm, _, hg_qm_ae⟩ := exists_finiteSubmodule_of_memLp_top (realGConj G) (T := T)
        (memLp_top_symplecticJ_comp hqm_u_mem.aestronglyMeasurable hqm_u_mem)
      exact (AnisoOrliczSpace.integrable_inner
        (gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out) u.1.derivOrlicz
        g_qm).congr (hg_qm_ae.mono fun t ht ↦ by
          dsimp only at ht ⊢
          simp only [ht, symplecticJ_apply, inner_neg_left,
            MeasureTheory.inner_symplecticJ_left, neg_neg])
    have hdiff_int : Integrable (fun t ↦
        H t (q m) - H t (u.1 t) - ⟪-symplecticJ n (u.1.derivOrlicz t), q m - u.1 t⟫_ℝ) μ :=
      (hHq_int.sub hH_u_int).sub hJu_inner_int
    refine ae_nonneg_of_forall_setIntegral_nonneg hdiff_int fun s hs _ ↦ ?_
    classical
    let ψ : ℝ → PhaseSpace n := fun t ↦ if t ∈ s then q m else u.1 t
    have hψ_meas : AEStronglyMeasurable ψ μ :=
      (stronglyMeasurable_const.ite hs u.1.continuous.stronglyMeasurable).aestronglyMeasurable
    have hψ_bdd : ∀ᵐ t ∂μ, ‖ψ t‖ ≤ R_ψ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        dsimp only [ψ]
        split_ifs
        · exact le_max_left _ _
        · exact (hu_sup t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _)
    have hHψ_int : IntegrableOn (fun t ↦ H t (ψ t)) (Ioo 0 T) :=
      integrableOn_hamiltonian_comp_of_bdd hH hξ hα hψ_meas hψ_bdd
    have hψ_u_top : MemLp (fun t ↦ ψ t - u.1 t) ∞ μ :=
      MemLp.of_bound (hψ_meas.sub u.1.continuous.aestronglyMeasurable) (R_ψ + R_u)
        ((ae_restrict_mem measurableSet_Ioo).mp (hψ_bdd.mono fun t hψt ht ↦
          (norm_sub_le _ _).trans (add_le_add hψt (hu_sup t (Ioo_subset_Icc_self ht)))))
    obtain ⟨g_J, hg_J_E, hg_J_ae⟩ := exists_finiteSubmodule_of_memLp_top (realGConj G) (T := T)
      (memLp_top_symplecticJ_comp hψ_u_top.aestronglyMeasurable hψ_u_top)
    obtain ⟨g_ψu, _, hg_ψu_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) hψ_u_top
    have h_v_ψu_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ)
        atTop (𝓝 (∫ t in Ioo 0 T, ⟪-symplecticJ n (u.1.derivOrlicz t), ψ t - u.1 t⟫_ℝ)) := by
      have h_lhs : ∀ k : ℕ, ∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ =
          ∫ t in Ioo 0 T, ⟪(u_seq k).1.derivOrlicz t, g_J t⟫_ℝ := fun k ↦
        integral_congr_ae ((huv_der k).mp (hg_J_ae.mono fun t hJt hut ↦ by
          dsimp only at hJt hut ⊢
          simp only [hut, hJt, symplecticJ_apply, MeasureTheory.inner_symplecticJ_symplecticJ]))
      have h_rhs : ∫ t in Ioo 0 T, ⟪-symplecticJ n (u.1.derivOrlicz t), ψ t - u.1 t⟫_ℝ =
          ∫ t in Ioo 0 T, ⟪u.1.derivOrlicz t, g_J t⟫_ℝ :=
        integral_congr_ae (hg_J_ae.mono fun t ht ↦ by
          dsimp only at ht ⊢
          simp only [ht, symplecticJ_apply, inner_neg_left,
            MeasureTheory.inner_symplecticJ_left, neg_neg])
      simp_rw [h_lhs, h_rhs]
      exact hws g_J hg_J_E
    have h_v_uu_tend :
        Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ)
          atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hu_unif (ε / (2 * (B_L1 + 1))) (by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs]
      have hbd_int : |∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ| ≤
          (ε / (2 * (B_L1 + 1))) * ∫ t in Ioo 0 T, ‖(v_seq k).1.derivOrlicz t‖ := by
        have hint_k : Integrable (fun t ↦ ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ)
            μ := by
          have huu_top : MemLp (fun t ↦ u.1 t - (u_seq k).1 t) ∞ μ :=
            MemLp.of_bound (u.1.continuous.sub (u_seq k).1.continuous).aestronglyMeasurable
              (R_u + R_u) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
                (norm_sub_le _ _).trans (add_le_add (hu_sup t (Ioo_subset_Icc_self ht))
                  (hu_bdd k t (Ioo_subset_Icc_self ht))))
          obtain ⟨g_uu, _, hg_uu_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) huu_top
          exact (AnisoOrliczSpace.integrable_inner
            (gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out) g_uu
            (v_seq k).1.derivOrlicz).congr (hg_uu_ae.mono fun t ht ↦ by
              dsimp only; rw [ht, real_inner_comm])
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hint_k.abs
          ((aniso_integrable (v_seq k).1.derivOrlicz).norm.const_mul _) measurableSet_Ioo
          fun t ht ↦ ?_).trans_eq (integral_const_mul _ _))
        rw [mul_comm (ε / (2 * (B_L1 + 1)))]
        have hlt := hN k hk t (Ioo_subset_Icc_self ht)
        rw [norm_sub_rev] at hlt
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _))
      have hmul := hbd_int.trans
        (mul_le_mul_of_nonneg_left ((hv'_L1 k).trans (le_add_of_nonneg_right zero_le_one))
          (by positivity))
      exact hmul.trans_lt (by
        rw [show (ε / (2 * (B_L1 + 1))) * (B_L1 + 1) = ε / 2 by field_simp]
        linarith)
    have hgrad_tend : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ)
        atTop (𝓝 0) := by
      have hdom : ∀ k : ℕ, |∫ t in Ioo 0 T,
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ| ≤
          T * (eps_seq k * B_grad * (R_ψ + R_u)) := fun k ↦ by
        have hmeas_g : AEStronglyMeasurable (fun t ↦
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) μ :=
          (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
            (((continuous_const_smul (eps_seq k)).comp (hgrad_cont.comp
              ((continuous_const_smul (eps_seq k)).comp
                (u_seq k).1.continuous))).aestronglyMeasurable.prodMk
              (hψ_meas.sub (u_seq k).1.continuous.aestronglyMeasurable))
        have hbd_ae : ∀ᵐ t ∂μ,
            ‖⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ‖ ≤
              eps_seq k * B_grad * (R_ψ + R_u) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hψ_bdd] with t ht hψt
          have hnorm_euk : ‖eps_seq k • (u_seq k).1 t‖ ≤ E₀ * R_u := by
            rw [norm_smul, Real.norm_of_nonneg (heps_pos k)]
            exact mul_le_mul (hE₀ k) (hu_bdd k t (Ioo_subset_Icc_self ht))
              (norm_nonneg _) hE₀_nn
          have hgr := hgrad_bd _ hnorm_euk
          have h1 : ‖eps_seq k • gradient G (eps_seq k • (u_seq k).1 t)‖ ≤ eps_seq k * B_grad := by
            rw [norm_smul, Real.norm_of_nonneg (heps_pos k)]
            exact mul_le_mul_of_nonneg_left hgr (heps_pos k)
          have h2 : ‖ψ t - (u_seq k).1 t‖ ≤ R_ψ + R_u :=
            (norm_sub_le _ _).trans (add_le_add hψt (hu_bdd k t (Ioo_subset_Icc_self ht)))
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (heps_pos k) hB_grad))
        have hint_g : Integrable (fun t ↦
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) μ :=
          (integrable_const _).mono' hmeas_g hbd_ae
        refine abs_integral_le_integral_abs.trans ((integral_mono_ae hint_g.abs (integrable_const _)
          (hbd_ae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)).trans_eq ?_)
        rw [integral_const, smul_eq_mul, show μ.real univ = T by simp [μ, Measure.real, hT.le]]
      refine squeeze_zero_norm (fun k ↦ by simpa only [Real.norm_eq_abs] using hdom k) ?_
      have ht0 : Tendsto (fun k ↦ T * (eps_seq k * B_grad * (R_ψ + R_u))) atTop
          (𝓝 (T * (0 * B_grad * (R_ψ + R_u)))) :=
        tendsto_const_nhds.mul (((heps_tend.mul tendsto_const_nhds).mul tendsto_const_nhds))
      simpa using ht0
    have h_ineq_k : ∀ k : ℕ,
        (∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ) +
        (∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ) -
        (∫ t in Ioo 0 T,
          ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) +
        (∫ t in Ioo 0 T, H t ((u_seq k).1 t)) ≤ ∫ t in Ioo 0 T, H t (ψ t) := fun k ↦ by
      have hi1 : Integrable (fun t ↦ ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ) μ :=
        (AnisoOrliczSpace.integrable_inner
          (gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out) g_ψu
          (v_seq k).1.derivOrlicz).congr (hg_ψu_ae.mono fun t ht ↦ by
            dsimp only; rw [ht, real_inner_comm])
      have hi2 : Integrable (fun t ↦ ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ) μ := by
        have huu_top : MemLp (fun t ↦ u.1 t - (u_seq k).1 t) ∞ μ :=
          MemLp.of_bound (u.1.continuous.sub (u_seq k).1.continuous).aestronglyMeasurable
            (R_u + R_u) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
              (norm_sub_le _ _).trans (add_le_add (hu_sup t (Ioo_subset_Icc_self ht))
                (hu_bdd k t (Ioo_subset_Icc_self ht))))
        obtain ⟨g_uu, _, hg_uu_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) huu_top
        exact (AnisoOrliczSpace.integrable_inner
          (gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out) g_uu
          (v_seq k).1.derivOrlicz).congr (hg_uu_ae.mono fun t ht ↦ by
            dsimp only; rw [ht, real_inner_comm])
      have hi3 : Integrable (fun t ↦
          ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) μ := by
        have hmeas_g : AEStronglyMeasurable (fun t ↦
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) μ :=
          (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
            (((continuous_const_smul (eps_seq k)).comp (hgrad_cont.comp
              ((continuous_const_smul (eps_seq k)).comp
                (u_seq k).1.continuous))).aestronglyMeasurable.prodMk
              (hψ_meas.sub (u_seq k).1.continuous.aestronglyMeasurable))
        refine (integrable_const (eps_seq k * B_grad * (R_ψ + R_u))).mono' hmeas_g ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hψ_bdd] with t ht hψt
        have hnorm_euk : ‖eps_seq k • (u_seq k).1 t‖ ≤ E₀ * R_u := by
          rw [norm_smul, Real.norm_of_nonneg (heps_pos k)]
          exact mul_le_mul (hE₀ k) (hu_bdd k t (Ioo_subset_Icc_self ht)) (norm_nonneg _) hE₀_nn
        have hgr := hgrad_bd (eps_seq k • (u_seq k).1 t) hnorm_euk
        have h1 : ‖eps_seq k • gradient G (eps_seq k • (u_seq k).1 t)‖ ≤ eps_seq k * B_grad := by
          rw [norm_smul, Real.norm_of_nonneg (heps_pos k)]
          exact mul_le_mul_of_nonneg_left hgr (heps_pos k)
        have h2 : ‖ψ t - (u_seq k).1 t‖ ≤ R_ψ + R_u :=
          (norm_sub_le _ _).trans (add_le_add hψt (hu_bdd k t (Ioo_subset_Icc_self ht)))
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (heps_pos k) hB_grad))
      have hi12 : Integrable (fun t ↦
          ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ +
          ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ) μ := hi1.add hi2
      have hi123 : Integrable (fun t ↦
          ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ +
          ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ -
          ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) μ :=
        hi12.sub hi3
      have hi_sum : Integrable (fun t ↦
          (⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ +
            ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ -
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) +
          H t ((u_seq k).1 t)) μ :=
        hi123.add (hH_uk_int k)
      have hae_rw : (fun t ↦
          (⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ +
            ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ -
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) +
          H t ((u_seq k).1 t)) =
          fun t ↦
            ⟪(v_seq k).1.derivOrlicz t - eps_seq k • gradient G (eps_seq k • (u_seq k).1 t),
              ψ t - (u_seq k).1 t⟫_ℝ + H t ((u_seq k).1 t) := by
        ext t
        simp only [inner_sub_left, inner_sub_right]
        ring
      have hi_comb : Integrable (fun t ↦
          ⟪(v_seq k).1.derivOrlicz t - eps_seq k • gradient G (eps_seq k • (u_seq k).1 t),
            ψ t - (u_seq k).1 t⟫_ℝ + H t ((u_seq k).1 t)) μ := hae_rw ▸ hi_sum
      have hcomb_eq : (∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ) +
          (∫ t in Ioo 0 T, ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ) -
          (∫ t in Ioo 0 T,
            ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ) +
          (∫ t in Ioo 0 T, H t ((u_seq k).1 t)) =
          ∫ t in Ioo 0 T,
            (⟪(v_seq k).1.derivOrlicz t - eps_seq k • gradient G (eps_seq k • (u_seq k).1 t),
              ψ t - (u_seq k).1 t⟫_ℝ + H t ((u_seq k).1 t)) := by
        change (∫ t, ⟪(v_seq k).1.derivOrlicz t, ψ t - u.1 t⟫_ℝ ∂μ) +
          (∫ t, ⟪(v_seq k).1.derivOrlicz t, u.1 t - (u_seq k).1 t⟫_ℝ ∂μ) -
          (∫ t, ⟪eps_seq k • gradient G (eps_seq k • (u_seq k).1 t), ψ t - (u_seq k).1 t⟫_ℝ ∂μ) +
          (∫ t, H t ((u_seq k).1 t) ∂μ) = _
        rw [← integral_add hi1 hi2, ← integral_sub hi12 hi3,
          ← integral_add hi123 (hH_uk_int k).integrable, hae_rw]
      rw [hcomb_eq]
      refine integral_mono_ae hi_comb hHψ_int.integrable ?_
      filter_upwards [hsub_k k] with t ht_sub
      have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ (PhaseSpace n)) (H t)).1 ht_sub
        (ψ t)
      rw [innerₗ_apply_apply, real_inner_comm] at hmem
      linarith
    have hlim_ineq :
        (∫ t in Ioo 0 T, ⟪-symplecticJ n (u.1.derivOrlicz t), ψ t - u.1 t⟫_ℝ) +
        (∫ t in Ioo 0 T, H t (u.1 t)) ≤ ∫ t in Ioo 0 T, H t (ψ t) := by
      have htend := (((h_v_ψu_tend.add h_v_uu_tend).sub hgrad_tend).add hH_uk_tend)
      simp only [add_zero, sub_zero] at htend
      exact le_of_tendsto htend (Eventually.of_forall h_ineq_k)
    have hH_ind : (∫ t in Ioo 0 T, H t (ψ t)) - (∫ t in Ioo 0 T, H t (u.1 t)) =
        ∫ t in s, (H t (q m) - H t (u.1 t)) ∂μ := by
      change (∫ t, H t (ψ t) ∂μ) - (∫ t, H t (u.1 t) ∂μ) = _
      rw [← integral_sub hHψ_int.integrable hH_u_int.integrable, ← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [ψ]
      by_cases hts : t ∈ s <;> simp [hts]
    have hJ_ind : ∫ t in Ioo 0 T, ⟪-symplecticJ n (u.1.derivOrlicz t), ψ t - u.1 t⟫_ℝ =
        ∫ t in s, ⟪-symplecticJ n (u.1.derivOrlicz t), q m - u.1 t⟫_ℝ ∂μ := by
      change (∫ t, ⟪-symplecticJ n (u.1.derivOrlicz t), ψ t - u.1 t⟫_ℝ ∂μ) = _
      rw [← integral_indicator hs]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [ψ]
      by_cases hts : t ∈ s <;> simp [hts]
    have hdiff_s : ∫ t in s, (H t (q m) - H t (u.1 t) -
        ⟪-symplecticJ n (u.1.derivOrlicz t), q m - u.1 t⟫_ℝ) ∂μ =
        (∫ t in s, (H t (q m) - H t (u.1 t)) ∂μ) -
        (∫ t in s, ⟪-symplecticJ n (u.1.derivOrlicz t), q m - u.1 t⟫_ℝ ∂μ) :=
      integral_sub ((hHq_int.integrable.sub hH_u_int.integrable).restrict)
        hJu_inner_int.integrable.restrict
    rw [hdiff_s, ← hH_ind, ← hJ_ind]
    linarith
  filter_upwards [(caratheodoryConvexHamiltonian_iff.1 hH).2, ae_all_iff.2 h_pt_q]
    with t ht_conv ht_q
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.1
    ((TopologicalSpace.denseRange_denseSeq (PhaseSpace n)).closure_range ▸ mem_univ y)
  have hH_t := ht_conv.locallyLipschitz.continuous.continuousAt.tendsto.comp hs_lim
  have hin_t : Tendsto (fun j ↦ H t (u.1 t) +
      ⟪s j - u.1 t, -symplecticJ n (u.1.derivOrlicz t)⟫_ℝ) atTop
      (𝓝 (H t (u.1 t) + ⟪y - u.1 t, -symplecticJ n (u.1.derivOrlicz t)⟫_ℝ)) :=
    tendsto_const_nhds.add (((hs_lim.sub tendsto_const_nhds).inner tendsto_const_nhds))
  refine le_of_tendsto_of_tendsto hin_t hH_t (Eventually.of_forall fun j ↦ ?_)
  obtain ⟨m, hm⟩ := hs_mem j
  dsimp only
  rw [Function.comp_apply, ← hm, real_inner_comm (y := q m - u.1 t)]
  linarith [ht_q m]

end GradientAndConvergenceHelpers

section MainTheorem

/-- **Main existence theorem for periodic Hamiltonian inclusion systems (`arXiv:2608.19289`,
Theorem `teominimoacciondual`)**: under Carathéodory convexity, an $L^{G^\star}$ affine lower
bound, a subcritical $G(\Lambda y) + \alpha(t)$ upper bound, and averaged coercivity of
$\mathcal{H}$, there exists a periodic Orlicz–Sobolev solution `u ∈ W^{1,G}_T` of
`u'(t) ∈ J ∂H(t, u(t))` such that `v = -J \tilde{u}` minimizes the extended-real Clarke dual
action `dualActionEReal G T H`. -/
theorem teominimoacciondual {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_diff : Differentiable ℝ G)
    (hG_conj_semi : IsSemiSymplecticGFunction (MeasureTheory.realGConj G))
    (hG_conj_delta2 : MeasureTheory.SatisfiesRealAnisoDelta2 (MeasureTheory.realGConj G))
    [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hG_conj : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T Lam : ℝ} (hT : 0 < T)
    (hLam : ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (∀ w : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
          (MeasureTheory.realGConj G) T,
        -(C₁ * ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • w.1.derivOrlicz t)) - C₂ ≤
          ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (w.1.derivOrlicz t), w.1 t⟫_ℝ) ∧
      T * max 1 (C₁ / 2) < Lam⁻¹)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (hcoerc : HamiltonianCoercive T n H) :
    ∃ u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
      ∃ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
          (MeasureTheory.realGConj G) T,
        IsPeriodicHamiltonianSolution G T H u ∧
        (∀ t ∈ Set.Icc 0 T,
          v.1 t = -symplecticJ n (MeasureTheory.intervalOscillation T u.1 t)) ∧
        dualActionEReal G T H v = (dualAction G T H v : EReal) ∧
        ∀ w : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
            (MeasureTheory.realGConj G) T,
          dualActionEReal G T H v ≤ dualActionEReal G T H w := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨C₁, hC₁, C₂, _, hinec16, hLam_ineq⟩ := hLam
  obtain ⟨r, hr, C_chi, hC_chi, B_chi, hLam_pos, _, _, hstep1⟩ :=
    perturbation_step1_bounds hG_conj_delta2 hT hinec16 hLam_ineq hH hξ hα
  let eps : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹ * (r * Lam)
  have heps_mem : ∀ k : ℕ, eps k ∈ Ioo 0 (r * Lam) := fun k ↦
    ⟨mul_pos (inv_pos.2 (by positivity)) (mul_pos hr.1 hLam_pos),
      mul_lt_of_lt_one_left (mul_pos hr.1 hLam_pos)
        (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩
  have heps_tend : Tendsto eps atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [eps] using h0.mul tendsto_const_nhds
  have hstep2_ex : ∀ k : ℕ,
      ∃ v_eps : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
        ∃ u_eps : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
          v_eps.1 ∈ AnisoOrliczSobolevPeriodicZero (PhaseSpace n) (realGConj G) T ∧
          (∀ w : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
            perturbedDualAction G T H (eps k) v_eps ≤ perturbedDualAction G T H (eps k) w) ∧
          ((fun t ↦ u_eps.1.derivOrlicz t) =ᵐ[μ]
            fun t ↦ symplecticJ n (v_eps.1.derivOrlicz t)) ∧
          (∀ t ∈ Icc 0 T, symplecticJ n (v_eps.1 t) = intervalOscillation T u_eps.1 t) ∧
          (∀ᵐ t ∂μ, u_eps.1 t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
            (fun y ↦ (hamiltonianConj (perturbedHamiltonian G (eps k) H) t y : EReal))
            (v_eps.1.derivOrlicz t)) ∧
          (∀ᵐ t ∂μ, v_eps.1.derivOrlicz t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
            (fun x ↦ (perturbedHamiltonian G (eps k) H t x : EReal)) (u_eps.1 t)) := fun k ↦
    perturbation_step2_minimizer hG_conj_delta2 hG_conj_semi hT hLam_pos hH hξ hα hr hC_chi
      (heps_mem k) (hstep1 (eps k) (heps_mem k)).2.2.2.2.2.2
  choose v_raw u_raw hv_zero hv_min hu_der_eq hosc_eq _ hv'_sub using hstep2_ex
  obtain ⟨M₀, hM₀, hstep3⟩ := perturbation_step3_uniform_bound hG_conj_delta2 hT hLam_pos hH hξ hα
    hcoerc hr hC_chi fun e he ↦ (hstep1 e he).2.2.2.2.2.2
  have hM₀_le : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, realGConj G (T • (v_raw k).1.derivOrlicz t) ≤ M₀ :=
    fun k ↦ hstep3 (eps k) (heps_mem k) (v_raw k) (hv_min k)
  obtain ⟨B_v, B_v', B_u, B_tilde, B_mean, B_sob, hBv, hBv', hBu, hBtilde, hBmean, hBsob, hstep4⟩ :=
    perturbation_step4_u_bound hG_diff hG_conj_delta2 hG_conj_semi hT hC₁ hinec16 hH hξ hα hcoerc
      hM₀
  have h4_all : ∀ k : ℕ, ‖(v_raw k).1‖ ≤ B_v ∧ ‖(v_raw k).1.derivOrlicz‖ ≤ B_v' ∧
      ‖(u_raw k).1.derivOrlicz‖ ≤ B_u ∧
      (∀ t ∈ Icc 0 T, ‖intervalOscillation T (u_raw k).1 t‖ ≤ B_tilde) ∧
      ‖intervalMean T (u_raw k).1‖ ≤ B_mean ∧ ‖(u_raw k).1‖ ≤ B_sob ∧
      ∀ᵐ t ∂μ, (v_raw k).1.derivOrlicz t - eps k • gradient G (eps k • (u_raw k).1 t) ∈
        TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal))
          ((u_raw k).1 t) := fun k ↦
    hstep4 (eps k) (heps_mem k).1 (v_raw k) (u_raw k) (hv_zero k) (hu_der_eq k) (hosc_eq k)
      (hv'_sub k) (hM₀_le k)
  -- Step 5a: Extract uniformly convergent + weak* convergent subsequence of `u_raw`
  have hG_fin : ∀ y : PhaseSpace n, gConj (fun x ↦ (G x : EReal)) y ≠ ⊤ :=
    gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  have hG_super : Tendsto (fun x : PhaseSpace n ↦ G x / ‖x‖) (cobounded (PhaseSpace n)) atTop :=
    hG.out.gConj_ne_top_iff_superlinear.1 hG_fin
  obtain ⟨g_u, ns₁, hns₁_mono, hns₁_unif⟩ := anisoOrliczSobolev_tendsto_uniform_subseq hT hG_super
    (u := fun k ↦ (u_raw k).1) fun k ↦ (h4_all k).2.2.2.2.2.1
  have hrr : realGConj (realGConj G) = G := realGConj_realGConj_eq hG.out hG_conj.out
  have _ : Fact (IsRealGFunction (realGConj (realGConj G))) := ⟨by rw [hrr]; exact hG.out⟩
  let u_der_rr : ℕ → AnisoOrliczSpace (PhaseSpace n) (realGConj (realGConj G)) μ := fun j ↦
    (by rw [hrr]; exact AnisoOrliczSpace.memAnisoOrlicz (u_raw (ns₁ j)).1.derivOrlicz :
      MemAnisoOrlicz (realGConj (realGConj G)) ((u_raw (ns₁ j)).1.derivOrlicz : ℝ → PhaseSpace n)
        μ).toAnisoOrliczSpace _
  have hu_der_rr_ae : ∀ j, (u_der_rr j : ℝ → PhaseSpace n) =ᵐ[μ]
      (u_raw (ns₁ j)).1.derivOrlicz := fun j ↦
    AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _
  have hu_der_rr_bd : ∀ j, ‖u_der_rr j‖ ≤ B_u := fun j ↦ by
    rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_congr_ae (hu_der_rr_ae j),
      congrArg (fun φ ↦ anisoLuxemburgNorm φ ((u_raw (ns₁ j)).1.derivOrlicz : ℝ → PhaseSpace n) μ)
        hrr, ← AnisoOrliczSpace.norm_def]
    exact (h4_all (ns₁ j)).2.2.1
  obtain ⟨w_der_rr, ns₂, hns₂_mono, _, hns₂_ws⟩ := exists_subseq_weakStar_tendsto_anisoOrlicz_Ioo
    hT hG_conj.out (by rw [hrr]; exact hG.out) hu_der_rr_bd
  let ns : ℕ → ℕ := ns₁ ∘ ns₂
  have hns_mono : StrictMono ns := hns₁_mono.comp hns₂_mono
  let w_fun : ℝ → PhaseSpace n := w_der_rr
  have hw_mem : MemAnisoOrlicz (realGConj (realGConj G)) w_fun μ :=
    AnisoOrliczSpace.memAnisoOrlicz w_der_rr
  have hu_der_mem : MemAnisoOrlicz G w_fun μ := by rwa [hrr] at hw_mem
  let u_der : AnisoOrliczSpace (PhaseSpace n) G μ := hu_der_mem.toAnisoOrliczSpace w_fun
  have hu_der_ae : (u_der : ℝ → PhaseSpace n) =ᵐ[μ] w_der_rr :=
    AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hu_der_mem
  have hns_ws : ∀ g ∈ anisoOrliczFiniteSubmodule (PhaseSpace n) (realGConj G) μ,
      Tendsto (fun j ↦ ∫ t in Ioo 0 T, ⟪(u_raw (ns j)).1.derivOrlicz t, g t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_der t, g t⟫_ℝ)) := fun g hg ↦ by
    have hlhs : ∀ j, ∫ t in Ioo 0 T, ⟪(u_raw (ns j)).1.derivOrlicz t, g t⟫_ℝ =
        ∫ t in Ioo 0 T, ⟪u_der_rr (ns₂ j) t, g t⟫_ℝ := fun j ↦
      integral_congr_ae ((hu_der_rr_ae (ns₂ j)).symm.mono fun _ ht ↦ by
        dsimp only [ns, Function.comp_apply]; rw [ht])
    have hrhs : ∫ t in Ioo 0 T, ⟪u_der t, g t⟫_ℝ = ∫ t in Ioo 0 T, ⟪w_der_rr t, g t⟫_ℝ :=
      integral_congr_ae (hu_der_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
    simp_rw [hlhs, hrhs]
    exact hns₂_ws g hg
  have hns_unif : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ t (ht : t ∈ Icc 0 T),
      ‖(u_raw (ns j)).1 t - g_u ⟨t, ht⟩‖ < ε := fun ε hε ↦
    let ⟨N, hN⟩ := hns₁_unif ε hε
    ⟨N, fun j hj t ht ↦ hN (ns₂ j) (hj.trans (hns₂_mono.id_le j)) t ht⟩
  have hns_pt : ∀ t (ht : t ∈ Icc 0 T),
      Tendsto (fun j ↦ (u_raw (ns j)).1 t) atTop (𝓝 (g_u ⟨t, ht⟩)) := fun t ht ↦
    Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := hns_unif ε hε; ⟨N, fun j hj ↦ hN j hj t ht⟩
  -- Step 5b: Reconstruct `u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T`
  have hftc_u : ∀ t (ht : t ∈ Icc 0 T),
      g_u ⟨t, ht⟩ = g_u ⟨0, left_mem_Icc.2 hT.le⟩ + ∫ s in (0 : ℝ)..t, u_der s := fun t ht ↦ by
    rw [← sub_eq_iff_eq_add']
    refine ext_inner_right ℝ fun y ↦ ?_
    obtain ⟨ind_t, hind_E, hind_ae⟩ :=
      indicatorConst_mem_E (realGConj G) (T := T) (measurableSet_Ioo (a := 0) (b := t)) y
    have hint_eq : ∀ z : AnisoOrliczSpace (PhaseSpace n) G μ,
        ∫ s in Ioo 0 T, ⟪z s, ind_t s⟫_ℝ = ⟪∫ s in (0 : ℝ)..t, z s, y⟫_ℝ := fun z ↦ by
      have hind_eq : (fun s ↦ ⟪z s, ind_t s⟫_ℝ) =ᵐ[μ] (Ioo 0 t).indicator fun s ↦ ⟪z s, y⟫_ℝ :=
        hind_ae.mono fun s hs ↦ by dsimp only; rw [hs]; by_cases hm : s ∈ Ioo 0 t <;> simp [hm]
      rw [integral_congr_ae hind_eq, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo_right ht.2),
        show (fun s ↦ ⟪z s, y⟫_ℝ) = fun s ↦ (innerSL ℝ y) (z s) from
          funext fun _ ↦ real_inner_comm _ _,
        (innerSL ℝ y).integral_comp_comm ((aniso_integrable z).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)),
        innerSL_apply_apply, real_inner_comm, ← intervalIntegral_eq_Ioo ht.1]
    have hlim2 : Tendsto (fun j ↦ ∫ s in Ioo 0 T, ⟪(u_raw (ns j)).1.derivOrlicz s, ind_t s⟫_ℝ)
        atTop (𝓝 (⟪g_u ⟨t, ht⟩ - g_u ⟨0, left_mem_Icc.2 hT.le⟩, y⟫_ℝ)) := by
      simp_rw [fun j ↦ (hint_eq (u_raw (ns j)).1.derivOrlicz).trans
        (by rw [eq_sub_of_add_eq' ((u_raw (ns j)).1.ftc_apply ht).symm])]
      exact (continuous_id.inner continuous_const).continuousAt.tendsto.comp
        ((hns_pt t ht).sub (hns_pt 0 (left_mem_Icc.2 hT.le)))
    exact tendsto_nhds_unique hlim2 ((hint_eq u_der) ▸ hns_ws ind_t hind_E)
  let u : AnisoOrliczSobolevPeriodic (PhaseSpace n) G T :=
    ⟨{ toCont := g_u, derivOrlicz := u_der, ftc := fun t ↦ hftc_u t.1 t.2 },
      mem_anisoOrliczSobolevPeriodic_iff.2 (by
        rw [AnisoOrliczSobolev.apply_eq_toCont _ (left_mem_Icc.2 hT.le),
          AnisoOrliczSobolev.apply_eq_toCont _ (right_mem_Icc.2 hT.le)]
        have hlim_T := hns_pt T (right_mem_Icc.2 hT.le)
        simp_rw [← fun j ↦ mem_anisoOrliczSobolevPeriodic_iff.1 (u_raw (ns j)).2] at hlim_T
        exact tendsto_nhds_unique (hns_pt 0 (left_mem_Icc.2 hT.le)) hlim_T)⟩
  have hu_unif' : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      ‖(u_raw (ns j)).1 t - u.1 t‖ < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hns_unif ε hε
    exact ⟨N, fun j hj t ht ↦ by
      rw [AnisoOrliczSobolev.apply_eq_toCont u.1 ht]
      exact hN j hj t ht⟩
  have hu_der_eq_u : u.1.derivOrlicz = u_der := rfl
  -- Step 5c: `J u' ∈ L^{G⋆}` via Ruf's Lemma 6.2 and `-J u' ∈ ∂H(t, u)` a.e.
  have hJu'_mem : MemAnisoOrlicz (realGConj G) (fun t ↦ symplecticJ n (u.1.derivOrlicz t)) μ :=
    memAnisoOrlicz_symplecticJ_deriv_of_weakStar hT hBv'
      (fun j ↦ (v_raw (ns j)).1.derivOrlicz) (fun j ↦ (u_raw (ns j)).1.derivOrlicz)
      (fun j ↦ (h4_all (ns j)).2.1) (fun j ↦ hu_der_eq (ns j)) u.1.derivOrlicz
      (fun g hg ↦ by simpa only [hu_der_eq_u] using hns_ws g hg)
  let R_u : ℝ := B_tilde + B_mean
  have hu_raw_bdd : ∀ k, ∀ t ∈ Icc 0 T, ‖(u_raw k).1 t‖ ≤ R_u := fun k t ht ↦ by
    have hsplit : (u_raw k).1 t = intervalOscillation T (u_raw k).1 t +
        intervalMean T (u_raw k).1 := by
      rw [intervalOscillation_apply, sub_add_cancel]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((h4_all k).2.2.2.1 t ht) (h4_all k).2.2.2.2.1)
  have heps_ns_tend : Tendsto (fun j ↦ eps (ns j)) atTop (𝓝 0) :=
    heps_tend.comp hns_mono.tendsto_atTop
  have hm_sub : ∀ᵐ t ∂μ, -symplecticJ n (u.1.derivOrlicz t) ∈
      TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u.1 t) :=
    ae_mem_subdifferential_of_subseq hG_diff hT hBv' hH hξ hα (fun j ↦ eps (ns j))
      (fun j ↦ (heps_mem (ns j)).1.le) ⟨r * Lam, fun j ↦ (heps_mem (ns j)).2.le⟩
      heps_ns_tend (fun j ↦ v_raw (ns j)) (fun j ↦ u_raw (ns j)) u
      (fun j ↦ (h4_all (ns j)).2.1) (fun j ↦ hu_der_eq (ns j)) (fun j ↦ hu_raw_bdd (ns j))
      hu_unif' (fun j ↦ (h4_all (ns j)).2.2.2.2.2.2)
      (fun g hg ↦ by simpa only [hu_der_eq_u] using hns_ws g hg)
  have hu_sol : IsPeriodicHamiltonianSolution G T H u := by
    rw [isPeriodicHamiltonianSolution_iff]
    refine hm_sub.mono fun t ht ↦ ⟨-symplecticJ n (u.1.derivOrlicz t), ht, ?_⟩
    simp only [map_neg, symplecticJ_apply, MeasureTheory.symplecticJ_symplecticJ, neg_neg]
  -- Final step: construct `v = -J \tilde{u}` and show it minimizes `dualActionEReal`
  let v_der : AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ :=
    -(hJu'_mem.toAnisoOrliczSpace _)
  have hv_der_ae : (v_der : ℝ → PhaseSpace n) =ᵐ[μ]
      fun t ↦ -symplecticJ n (u.1.derivOrlicz t) :=
    (AnisoOrliczSpace.coeFn_neg _).trans
      ((AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hJu'_mem).mono fun t ht ↦ by
        dsimp only at ht ⊢
        rw [Pi.neg_apply, ht])
  have hu_der_int0 : ∫ t in Ioo 0 T, u.1.derivOrlicz t = 0 := by
    have hftcT := u.1.ftc_apply (right_mem_Icc.2 hT.le)
    rw [mem_anisoOrliczSobolevPeriodic_iff.1 u.2, left_eq_add,
      intervalIntegral_eq_Ioo hT.le] at hftcT
    exact hftcT
  have hv_der_mean : ∫ t in Ioo 0 T, v_der t = 0 := by
    rw [integral_congr_ae hv_der_ae, integral_neg]
    change -(∫ t in Ioo 0 T, (symplecticJ n).toContinuousLinearMap (u.1.derivOrlicz t)) = 0
    rw [(symplecticJ n).toContinuousLinearMap.integral_comp_comm (aniso_integrable u.1.derivOrlicz),
      hu_der_int0, map_zero, neg_zero]
  let v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T :=
    constPeriodic' (realGConj G) hT (-symplecticJ n (u.1 0 - intervalMean T u.1)) +
      antiderivPeriodic (realGConj G) hT v_der hv_der_mean
  have hv_der_eq : v.1.derivOrlicz = v_der := by
    dsimp only [v]
    rw [Submodule.coe_add, AnisoOrliczSobolev.derivOrlicz_add, constPeriodic'_derivOrlicz,
      antiderivPeriodic_derivOrlicz, zero_add]
  have hv_val_eq : ∀ t ∈ Icc 0 T, v.1 t = -symplecticJ n (intervalOscillation T u.1 t) :=
    fun t ht ↦ by
      dsimp only [v]
      rw [Submodule.coe_add, AnisoOrliczSobolev.coeFn_add, Pi.add_apply,
        constPeriodic'_apply _ _ _ ht, antiderivPeriodic_apply _ _ _ _ ht,
        intervalIntegral_congr_ae_Ioo ht.1
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hv_der_ae),
        intervalIntegral.integral_neg]
      change -symplecticJ n (u.1 0 - intervalMean T u.1) +
          -(∫ s in (0 : ℝ)..t, (symplecticJ n).toContinuousLinearMap (u.1.derivOrlicz s)) = _
      have hsub := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht)
      rw [(symplecticJ n).toContinuousLinearMap.intervalIntegral_comp_comm
        ((intervalIntegrable_anisoOrlicz' hT.le u.1.derivOrlicz).mono_set hsub)]
      change -symplecticJ n (u.1 0 - intervalMean T u.1) +
        -symplecticJ n (∫ s in (0 : ℝ)..t, u.1.derivOrlicz s) = _
      rw [← neg_add, ← map_add, ← add_sub_right_comm, ← u.1.ftc_apply ht, intervalOscillation_apply]
  have hv_unif : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      ‖(v_raw (ns j)).1 t - v.1 t‖ < ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu_unif' (ε / 3) (by positivity)
    refine ⟨N, fun j hj t ht ↦ ?_⟩
    have hvk : (v_raw (ns j)).1 t = -symplecticJ n (intervalOscillation T (u_raw (ns j)).1 t) := by
      simp only [← hosc_eq (ns j) t ht, symplecticJ_apply,
        MeasureTheory.symplecticJ_symplecticJ, neg_neg]
    rw [hvk, hv_val_eq t ht, sub_neg_eq_add, neg_add_eq_sub, ← map_sub, (symplecticJ n).norm_map,
      norm_sub_rev, intervalOscillation_apply, intervalOscillation_apply, sub_sub_sub_comm]
    have hmean_le : ‖intervalMean T (u_raw (ns j)).1 - intervalMean T u.1‖ ≤ ε / 3 := by
      rw [intervalMean_apply, intervalMean_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hT.le), ← intervalIntegral.integral_sub
          (u_raw (ns j)).1.intervalIntegrable u.1.intervalIntegrable]
      have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans
        (intervalIntegral.integral_mono_on hT.le
          ((u_raw (ns j)).1.intervalIntegrable.sub u.1.intervalIntegrable).norm
          intervalIntegrable_const fun s hs ↦ (hN j hj s hs).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm_int
      have hmul := mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.2 hT.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at hmul
    exact (norm_sub_le _ _).trans_lt (by linarith [hN j hj t ht])
  have hv_act_tend : Tendsto (fun j ↦ perturbedDualAction G T H (eps (ns j)) (v_raw (ns j)))
      atTop (𝓝 (dualAction G T H v)) := by
    have hH_uk_tend := tendsto_integral_hamiltonian_of_uniform hH hξ hα (fun j ↦ u_raw (ns j)) u
      (fun j ↦ hu_raw_bdd (ns j)) (fun t ht ↦ by
        rw [AnisoOrliczSobolev.apply_eq_toCont u.1 ht]
        exact hns_pt t ht)
    have hG_eps_tend : Tendsto (fun j ↦ ∫ t in Ioo 0 T,
        G (eps (ns j) • (u_raw (ns j)).1 t)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hG_small⟩ := Metric.continuousAt_iff.1 hG.out.continuous.continuousAt
        (ε / (2 * T)) (by positivity)
      have hR1 : 0 < R_u + 1 := by
        have h0 := norm_nonneg ((u_raw 0).1 0)
        linarith [hu_raw_bdd 0 0 (left_mem_Icc.2 hT.le)]
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 heps_ns_tend) (δ / (R_u + 1)) (by positivity)
      refine ⟨N, fun j hj ↦ ?_⟩
      have he_lt : eps (ns j) < δ / (R_u + 1) := by
        have h := hN j hj
        rw [dist_zero_right, Real.norm_of_nonneg (heps_mem (ns j)).1.le] at h
        exact h
      have hpt_G : ∀ t ∈ Ioo 0 T, G (eps (ns j) • (u_raw (ns j)).1 t) ≤ ε / (2 * T) :=
        fun t ht ↦ by
          have hnorm : dist (eps (ns j) • (u_raw (ns j)).1 t) 0 < δ := by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (heps_mem (ns j)).1.le]
            calc eps (ns j) * ‖(u_raw (ns j)).1 t‖
                ≤ eps (ns j) * R_u :=
                  mul_le_mul_of_nonneg_left (hu_raw_bdd (ns j) t (Ioo_subset_Icc_self ht))
                    (heps_mem (ns j)).1.le
              _ ≤ eps (ns j) * (R_u + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (heps_mem (ns j)).1.le
              _ < (δ / (R_u + 1)) * (R_u + 1) := mul_lt_mul_of_pos_right he_lt hR1
              _ = δ := div_mul_cancel₀ _ hR1.ne'
          have hg := hG_small hnorm
          rw [hG.out.map_zero, dist_zero_right, Real.norm_eq_abs,
            abs_of_nonneg (hG.out.nonneg _)] at hg
          exact hg.le
      have hint_Gj : Integrable (fun t ↦ G (eps (ns j) • (u_raw (ns j)).1 t)) μ :=
        (hG.out.continuous.comp ((continuous_const_smul (eps (ns j))).comp
          (u_raw (ns j)).1.continuous)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hle_int := setIntegral_mono_on hint_Gj (integrableOn_const (hs := by simp))
        measurableSet_Ioo hpt_G
      rw [setIntegral_const, smul_eq_mul,
        show volume.real (Ioo 0 T) = T by simp [Measure.real, hT.le]] at hle_int
      have hnn_int : 0 ≤ ∫ t in Ioo 0 T, G (eps (ns j) • (u_raw (ns j)).1 t) :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hG.out.nonneg _
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn_int]
      have hT_eq : T * (ε / (2 * T)) = ε / 2 := by field_simp [hT.ne']
      linarith
    have hv_mem_top : MemLp (fun t ↦ v.1 t) ∞ μ := by
      obtain ⟨M_v, hM_v⟩ := isCompact_Icc.bddAbove_image v.1.continuous.continuousOn.norm
      exact MemLp.of_bound v.1.continuous.aestronglyMeasurable (max M_v 0)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          (hM_v ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _))
    obtain ⟨v_orb, hv_E, hv_ae⟩ := exists_finiteSubmodule_of_memLp_top (realGConj G) (T := T)
      hv_mem_top
    obtain ⟨c₅, hc₅, hP5⟩ := hG_conj.out.exists_pos_mul_norm_le_add_one
    set B_L1 : ℝ := c₅⁻¹ * (1 + T) * B_v'
    have hv'_L1 : ∀ k : ℕ, ∫ t in Ioo 0 T, ‖(v_raw k).1.derivOrlicz t‖ ≤ B_L1 := fun k ↦
      integral_norm_le_of_c_norm_le hT hc₅ hP5 (v_raw k).1.derivOrlicz (h4_all k).2.1
    have hquad_tend : Tendsto (fun j ↦ ∫ t in Ioo 0 T,
          ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), (v_raw (ns j)).1 t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ)) := by
      have hws_v : Tendsto (fun j ↦ ∫ t in Ioo 0 T,
            ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), v.1 t⟫_ℝ) atTop
          (𝓝 (∫ t in Ioo 0 T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ)) := by
        have hlhs : ∀ j : ℕ, ∫ t in Ioo 0 T,
              ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), v.1 t⟫_ℝ =
            ∫ t in Ioo 0 T, ⟪(u_raw (ns j)).1.derivOrlicz t, v_orb t⟫_ℝ := fun j ↦
          integral_congr_ae ((hu_der_eq (ns j)).mp (hv_ae.mono fun _ hvt hut ↦ by
            dsimp only at hvt hut ⊢; rw [hut, hvt]))
        have hrhs : ∫ t in Ioo 0 T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ =
            ∫ t in Ioo 0 T, ⟪u.1.derivOrlicz t, v_orb t⟫_ℝ := by
          refine integral_congr_ae (hv_der_ae.mp (hv_ae.mono fun _ hvt hvt' ↦ ?_))
          dsimp only at hvt hvt' ⊢
          simp only [hv_der_eq, hvt', hvt, map_neg, symplecticJ_apply,
            MeasureTheory.symplecticJ_symplecticJ, neg_neg]
        simp_rw [hlhs, hrhs]
        simpa only [hu_der_eq_u] using hns_ws v_orb hv_E
      have hdiff_v : Tendsto (fun j ↦ (∫ t in Ioo 0 T,
            ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), (v_raw (ns j)).1 t⟫_ℝ) -
          (∫ t in Ioo 0 T, ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), v.1 t⟫_ℝ)) atTop
          (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hB_L1_nn : 0 ≤ B_L1 := by positivity
        obtain ⟨N, hN⟩ := hv_unif (ε / (2 * (B_L1 + 1))) (by positivity)
        refine ⟨N, fun j hj ↦ ?_⟩
        have hi1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1
          (intervalIntegrable_inner_symplecticJ hT.le (v_raw (ns j)).1.derivOrlicz
            (v_raw (ns j)).1.continuous)
        have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1
          (intervalIntegrable_inner_symplecticJ hT.le (v_raw (ns j)).1.derivOrlicz v.1.continuous)
        rw [dist_zero_right, Real.norm_eq_abs, ← integral_sub hi1 hi2]
        have hbd_int : |∫ t in Ioo 0 T,
              (⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), (v_raw (ns j)).1 t⟫_ℝ -
                ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), v.1 t⟫_ℝ)| ≤
            (ε / (2 * (B_L1 + 1))) * ∫ t in Ioo 0 T, ‖(v_raw (ns j)).1.derivOrlicz t‖ := by
          refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hi1.sub hi2).abs
            ((aniso_integrable (v_raw (ns j)).1.derivOrlicz).norm.const_mul _) measurableSet_Ioo
            fun t ht ↦ ?_).trans_eq (integral_const_mul _ _))
          rw [Pi.sub_apply, ← inner_sub_right, mul_comm (ε / (2 * (B_L1 + 1)))]
          exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [(symplecticJ n).norm_map])).trans
            (mul_le_mul_of_nonneg_left (hN j hj t (Ioo_subset_Icc_self ht)).le (norm_nonneg _))
        have hmul := hbd_int.trans (mul_le_mul_of_nonneg_left
          ((hv'_L1 (ns j)).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
        exact hmul.trans_lt (by
          rw [show (ε / (2 * (B_L1 + 1))) * (B_L1 + 1) = ε / 2 by field_simp]
          linarith)
      simpa only [sub_add_cancel, zero_add] using hdiff_v.add hws_v
    have huv'_eq_k : ∀ j : ℕ,
        ∫ t in Ioo 0 T, ⟪(u_raw (ns j)).1 t, (v_raw (ns j)).1.derivOrlicz t⟫_ℝ =
        -(∫ t in Ioo 0 T,
          ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), (v_raw (ns j)).1 t⟫_ℝ) := fun j ↦ by
      have hcongr : EqOn (fun t ↦ ⟪(u_raw (ns j)).1 t, (v_raw (ns j)).1.derivOrlicz t⟫_ℝ)
          (fun t ↦ -⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), (v_raw (ns j)).1 t⟫_ℝ +
            ⟪(v_raw (ns j)).1.derivOrlicz t, intervalMean T (u_raw (ns j)).1⟫_ℝ) (uIcc 0 T) :=
        fun t ht ↦ by
          have hsub : (u_raw (ns j)).1 t - intervalMean T (u_raw (ns j)).1 =
              symplecticJ n ((v_raw (ns j)).1 t) := by
            rw [← intervalOscillation_apply]
            exact (hosc_eq (ns j) t (uIcc_of_le hT.le ▸ ht)).symm
          dsimp only
          rw [eq_add_of_sub_eq hsub, inner_add_left, inner_symplecticJ_comm_neg n,
            real_inner_comm (y := intervalMean T (u_raw (ns j)).1)]
      have hadd := intervalIntegral.integral_add
        (intervalIntegrable_inner_symplecticJ hT.le (v_raw (ns j)).1.derivOrlicz
          (v_raw (ns j)).1.continuous).neg
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
          (inner_const_integrable (v_raw (ns j)).1.derivOrlicz
            (intervalMean T (u_raw (ns j)).1)))
      simp only [Pi.neg_apply] at hadd
      rw [← intervalIntegral_eq_Ioo hT.le, ← intervalIntegral_eq_Ioo hT.le,
        intervalIntegral.integral_congr hcongr, hadd, intervalIntegral.integral_neg,
        integral_inner_const_eq_zero hT (v_raw (ns j)) (intervalMean T (u_raw (ns j)).1),
        add_zero]
    have huv'_eq : ∫ t in Ioo 0 T, ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ =
        -(∫ t in Ioo 0 T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ) := by
      have hcongr : EqOn (fun t ↦ ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ)
          (fun t ↦ -⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ +
            ⟪v.1.derivOrlicz t, intervalMean T u.1⟫_ℝ) (uIcc 0 T) := fun t ht ↦ by
        have hsub : u.1 t - intervalMean T u.1 = symplecticJ n (v.1 t) := by
          simp only [hv_val_eq t (uIcc_of_le hT.le ▸ ht), map_neg, symplecticJ_apply,
            MeasureTheory.symplecticJ_symplecticJ, neg_neg, intervalOscillation_apply]
        dsimp only
        rw [eq_add_of_sub_eq hsub, inner_add_left, inner_symplecticJ_comm_neg n,
          real_inner_comm (y := intervalMean T u.1)]
      have hadd := intervalIntegral.integral_add
        (intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz v.1.continuous).neg
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
          (inner_const_integrable v.1.derivOrlicz (intervalMean T u.1)))
      simp only [Pi.neg_apply] at hadd
      rw [← intervalIntegral_eq_Ioo hT.le, ← intervalIntegral_eq_Ioo hT.le,
        intervalIntegral.integral_congr hcongr, hadd, intervalIntegral.integral_neg,
        integral_inner_const_eq_zero hT v (intervalMean T u.1), add_zero]
    have h_pda_eq : ∀ j : ℕ, perturbedDualAction G T H (eps (ns j)) (v_raw (ns j)) =
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T,
          ⟪symplecticJ n ((v_raw (ns j)).1.derivOrlicz t), (v_raw (ns j)).1 t⟫_ℝ) +
        (∫ t in Ioo 0 T, ⟪(u_raw (ns j)).1 t, (v_raw (ns j)).1.derivOrlicz t⟫_ℝ) -
        (∫ t in Ioo 0 T, H t ((u_raw (ns j)).1 t)) -
        (∫ t in Ioo 0 T, G (eps (ns j) • (u_raw (ns j)).1 t)) := fun j ↦ by
      have hst1 := hstep1 (eps (ns j)) (heps_mem (ns j))
      have hconj_int := integrableOn_perturbedConj_deriv hG_conj_delta2 hst1.2.2.1 hst1.2.2.2.1
        (hamiltonianUpperBound_iff.1 hα).1
        (hst1.2.2.2.2.2.1.mono fun t ht y ↦ ⟨(ht.1 y).2.1, (ht.1 y).2.2⟩)
        (v_raw (ns j)).1.derivOrlicz
      rw [perturbedDualAction_eq hT H (eps (ns j)) (v_raw (ns j)) hconj_int,
        intervalIntegral_eq_Ioo hT.le, intervalIntegral_eq_Ioo hT.le]
      have hae_fen : (fun t ↦ hamiltonianConj (perturbedHamiltonian G (eps (ns j)) H) t
            ((v_raw (ns j)).1.derivOrlicz t)) =ᵐ[μ] fun t ↦
          ⟪(u_raw (ns j)).1 t, (v_raw (ns j)).1.derivOrlicz t⟫_ℝ -
            H t ((u_raw (ns j)).1 t) - G (eps (ns j) • (u_raw (ns j)).1 t) :=
        (hv'_sub (ns j)).mono fun t ht_sub ↦ by
          have hfen := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
            (innerₗ (PhaseSpace n)) ht_sub
          rw [EReal.toReal_coe, innerₗ_apply_apply, ← gConj_apply, ← hamiltonianConjEReal_apply,
            ← hamiltonianConj_apply, perturbedHamiltonian_apply] at hfen
          linarith
      have hi_uv : Integrable (fun t ↦ ⟪(u_raw (ns j)).1 t, (v_raw (ns j)).1.derivOrlicz t⟫_ℝ) μ :=
        by
        have hu_top : MemLp (fun t ↦ (u_raw (ns j)).1 t) ∞ μ :=
          MemLp.of_bound (u_raw (ns j)).1.continuous.aestronglyMeasurable R_u
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
              hu_raw_bdd (ns j) t (Ioo_subset_Icc_self ht))
        obtain ⟨u_orb, _, hu_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) hu_top
        exact (AnisoOrliczSpace.integrable_inner hG_fin u_orb
          (v_raw (ns j)).1.derivOrlicz).congr (hu_ae.mono fun t ht ↦ by dsimp only; rw [ht])
      have hi_H := integrableOn_hamiltonian_comp_of_bdd hH hξ hα
        (u_raw (ns j)).1.continuous.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          hu_raw_bdd (ns j) t (Ioo_subset_Icc_self ht))
      have hi_G : Integrable (fun t ↦ G (eps (ns j) • (u_raw (ns j)).1 t)) μ :=
        (hG.out.continuous.comp ((continuous_const_smul (eps (ns j))).comp
          (u_raw (ns j)).1.continuous)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi_sub : Integrable (fun t ↦ ⟪(u_raw (ns j)).1 t, (v_raw (ns j)).1.derivOrlicz t⟫_ℝ -
          H t ((u_raw (ns j)).1 t)) μ := hi_uv.sub hi_H
      rw [integral_congr_ae hae_fen, integral_sub hi_sub hi_G, integral_sub hi_uv hi_H]
      ring
    have h_da_eq : dualAction G T H v =
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ) +
        (∫ t in Ioo 0 T, ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ) -
        (∫ t in Ioo 0 T, H t (u.1 t)) := by
      have hae_v_sub : ∀ᵐ t ∂μ, v.1.derivOrlicz t ∈
          TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u.1 t) :=
        hv_der_ae.mp (hm_sub.mono fun t ht hvt ↦ by rwa [hv_der_eq, hvt])
      have hae_fen : (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t)) =ᵐ[μ]
          fun t ↦ ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ - H t (u.1 t) :=
        hae_v_sub.mono fun t ht_sub ↦ by
          have hfen := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
            (innerₗ (PhaseSpace n)) ht_sub
          rw [EReal.toReal_coe, innerₗ_apply_apply, ← gConj_apply, ← hamiltonianConjEReal_apply,
            ← hamiltonianConj_apply] at hfen
          linarith
      have hi_uv : Integrable (fun t ↦ ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ) μ := by
        have hu_top : MemLp (fun t ↦ u.1 t) ∞ μ :=
          MemLp.of_bound u.1.continuous.aestronglyMeasurable (max R_u 0)
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
              (le_of_tendsto (hns_pt t (Ioo_subset_Icc_self ht)).norm (Eventually.of_forall fun k ↦
                hu_raw_bdd (ns k) t (Ioo_subset_Icc_self ht)) |>.trans_eq' (by
                rw [AnisoOrliczSobolev.apply_eq_toCont u.1 (Ioo_subset_Icc_self ht)])).trans
                (le_max_left _ _))
        obtain ⟨u_orb, _, hu_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) hu_top
        exact (AnisoOrliczSpace.integrable_inner hG_fin u_orb v.1.derivOrlicz).congr
          (hu_ae.mono fun t ht ↦ by dsimp only; rw [ht])
      have hi_H := integrableOn_hamiltonian_comp_of_bdd hH hξ hα
        u.1.continuous.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          (le_of_tendsto (hns_pt t (Ioo_subset_Icc_self ht)).norm (Eventually.of_forall fun k ↦
            hu_raw_bdd (ns k) t (Ioo_subset_Icc_self ht))).trans_eq' (by
            rw [AnisoOrliczSobolev.apply_eq_toCont u.1 (Ioo_subset_Icc_self ht)]))
      have hi_conj : IntegrableOn (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t)) (Ioo 0 T) :=
        (hi_uv.sub hi_H).congr hae_fen.symm
      rw [dualAction_apply, intervalIntegral.integral_add
          ((intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz v.1.continuous).const_mul _)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hi_conj),
        intervalIntegral.integral_const_mul, intervalIntegral_eq_Ioo hT.le,
        intervalIntegral_eq_Ioo hT.le, integral_congr_ae hae_fen, integral_sub hi_uv hi_H]
      ring
    simp_rw [h_pda_eq, huv'_eq_k]
    rw [h_da_eq, huv'_eq]
    simpa only [sub_zero] using
      ((((tendsto_const_nhds (x := (1 / 2 : ℝ)).mul hquad_tend).add hquad_tend.neg).sub
        hH_uk_tend).sub hG_eps_tend)
  have hv_ereal : dualActionEReal G T H v = (dualAction G T H v : EReal) := by
    have hae_v_sub : ∀ᵐ t ∂μ, v.1.derivOrlicz t ∈
        TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u.1 t) :=
      hv_der_ae.mp (hm_sub.mono fun t ht hvt ↦ by rwa [hv_der_eq, hvt])
    have hv_fin : ∀ᵐ t ∂μ, hamiltonianConjEReal H t (v.1.derivOrlicz t) ≠ ⊤ :=
      hae_v_sub.mono fun t ht_sub ↦ by
        rw [hamiltonianConjEReal_apply, gConj_apply]
        exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ (PhaseSpace n)) ht_sub
    have hae_fen : (fun t ↦ hamiltonianConj H t (v.1.derivOrlicz t)) =ᵐ[μ]
        fun t ↦ ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ - H t (u.1 t) :=
      hae_v_sub.mono fun t ht_sub ↦ by
        have hfen := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential
          (innerₗ (PhaseSpace n)) ht_sub
        rw [EReal.toReal_coe, innerₗ_apply_apply, ← gConj_apply, ← hamiltonianConjEReal_apply,
          ← hamiltonianConj_apply] at hfen
        linarith
    have hi_uv : Integrable (fun t ↦ ⟪u.1 t, v.1.derivOrlicz t⟫_ℝ) μ := by
      have hu_top : MemLp (fun t ↦ u.1 t) ∞ μ :=
        MemLp.of_bound u.1.continuous.aestronglyMeasurable (max R_u 0)
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            (le_of_tendsto (hns_pt t (Ioo_subset_Icc_self ht)).norm (Eventually.of_forall fun k ↦
              hu_raw_bdd (ns k) t (Ioo_subset_Icc_self ht)) |>.trans_eq' (by
              rw [AnisoOrliczSobolev.apply_eq_toCont u.1 (Ioo_subset_Icc_self ht)])).trans
              (le_max_left _ _))
      obtain ⟨u_orb, _, hu_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T) hu_top
      exact (AnisoOrliczSpace.integrable_inner hG_fin u_orb v.1.derivOrlicz).congr
        (hu_ae.mono fun t ht ↦ by dsimp only; rw [ht])
    have hi_H := integrableOn_hamiltonian_comp_of_bdd hH hξ hα
      u.1.continuous.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        (le_of_tendsto (hns_pt t (Ioo_subset_Icc_self ht)).norm (Eventually.of_forall fun k ↦
          hu_raw_bdd (ns k) t (Ioo_subset_Icc_self ht))).trans_eq' (by
          rw [AnisoOrliczSobolev.apply_eq_toCont u.1 (Ioo_subset_Icc_self ht)]))
    exact dualActionEReal_eq_coe_of_integrable G hv_fin ((hi_uv.sub hi_H).congr hae_fen.symm)
  refine ⟨u, v, hu_sol, hv_val_eq, hv_ereal, fun w ↦ ?_⟩
  by_cases hw : (∀ᵐ t ∂μ, hamiltonianConjEReal H t (w.1.derivOrlicz t) ≠ ⊤) ∧
      IntegrableOn (fun t ↦ hamiltonianConj H t (w.1.derivOrlicz t)) (Ioo 0 T)
  · rw [hv_ereal, dualActionEReal_eq_coe_of_integrable G hw.1 hw.2, EReal.coe_le_coe_iff]
    refine le_of_tendsto hv_act_tend (Eventually.of_forall fun j ↦ ?_)
    refine (hv_min (ns j) w).trans ?_
    have hst1 := hstep1 (eps (ns j)) (heps_mem (ns j))
    have hconj_int_w := integrableOn_perturbedConj_deriv hG_conj_delta2 hst1.2.2.1 hst1.2.2.2.1
      (hamiltonianUpperBound_iff.1 hα).1
      (hst1.2.2.2.2.2.1.mono fun t ht y ↦ ⟨(ht.1 y).2.1, (ht.1 y).2.2⟩) w.1.derivOrlicz
    rw [perturbedDualAction_eq hT H (eps (ns j)) w hconj_int_w,
      dualAction_apply, intervalIntegral.integral_add
        ((intervalIntegrable_inner_symplecticJ hT.le w.1.derivOrlicz w.1.continuous).const_mul _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hw.2),
      intervalIntegral.integral_const_mul]
    simp_rw [intervalIntegral_eq_Ioo hT.le]
    refine add_le_add_right (integral_mono_ae hconj_int_w hw.2 (hw.1.mono fun t ht ↦ ?_)) _
    exact (hamiltonianConj_le_of_le_of_ne_top (fun x ↦ by
      rw [perturbedHamiltonian_apply]; exact le_add_of_nonneg_right (hG.out.nonneg _)) ht).2
  · rw [dualActionEReal_eq_top_of_not G hw]
    exact le_top

end MainTheorem

section QuadraticWitness

/-- **Non-vacuity witness for `teominimoacciondual`**: a non-degenerate time-dependent convex
Hamiltonian system `H(t, x) = (1/16)‖x‖² + sin(2πt)⟪e₀, x⟫` on `PhaseSpace 1` with `T = 1`,
`Λ = 1/2`, and `G(x) = (1/2)‖x‖²` satisfies all hypotheses of `teominimoacciondual` and admits a
nontrivial periodic Hamiltonian solution `u ≠ 0` and dual action minimizer `v = -J \tilde{u}`. -/
theorem teominimoacciondual_quadratic_witness :
    let G : PhaseSpace 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let H : ℝ → PhaseSpace 1 → ℝ := fun t x ↦
      (1 / 16 : ℝ) * ‖x‖ ^ 2 +
        Real.sin (2 * Real.pi * t) * ⟪EuclideanSpace.single (Sum.inl 0) (1 : ℝ), x⟫_ℝ
    let : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G)) :=
      ⟨by
        rw [MeasureTheory.realGConj_half_norm_sq]
        exact MeasureTheory.isRealGFunction_half_norm_sq⟩
    ∃ u : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace 1) G 1,
      ∃ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace 1)
          (MeasureTheory.realGConj G) 1,
        u ≠ 0 ∧
        IsPeriodicHamiltonianSolution G 1 H u ∧
        (∀ t ∈ Set.Icc 0 1,
          v.1 t = -symplecticJ 1 (MeasureTheory.intervalOscillation 1 u.1 t)) ∧
        dualActionEReal G 1 H v = (dualAction G 1 H v : EReal) ∧
        ∀ w : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace 1)
            (MeasureTheory.realGConj G) 1,
          dualActionEReal G 1 H v ≤ dualActionEReal G 1 H w := by
  let G : PhaseSpace 1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let e₀ : PhaseSpace 1 := EuclideanSpace.single (Sum.inl 0) (1 : ℝ)
  let H : ℝ → PhaseSpace 1 → ℝ := fun t x ↦
    (1 / 16 : ℝ) * ‖x‖ ^ 2 + Real.sin (2 * Real.pi * t) * ⟪e₀, x⟫_ℝ
  let : Fact (MeasureTheory.IsRealGFunction G) := ⟨MeasureTheory.isRealGFunction_half_norm_sq⟩
  let hG_conj_fact : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G)) :=
    ⟨by rw [MeasureTheory.realGConj_half_norm_sq]; exact MeasureTheory.isRealGFunction_half_norm_sq⟩
  have hG_diff : Differentiable ℝ G := MeasureTheory.differentiable_half_norm_sq
  have hG_conj_semi : IsSemiSymplecticGFunction (MeasureTheory.realGConj G) := by
    rw [isSemiSymplecticGFunction_iff, MeasureTheory.realGConj_half_norm_sq]
    exact (MeasureTheory.isSymplecticGFunction_half_norm_sq 1).isSemiSymplecticGFunction
  have hG_conj_delta2 : MeasureTheory.SatisfiesRealAnisoDelta2 (MeasureTheory.realGConj G) := by
    rw [MeasureTheory.realGConj_half_norm_sq]
    exact (MeasureTheory.satisfiesGlobalAnisoDelta2_half_norm_sq).satisfiesRealAnisoDelta2
  have hLam : ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      (∀ w : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace 1)
          (MeasureTheory.realGConj G) 1,
        -(C₁ * ∫ t in (0 : ℝ)..1, MeasureTheory.realGConj G ((1 : ℝ) • w.1.derivOrlicz t)) -
            C₂ ≤
          ∫ t in (0 : ℝ)..1, ⟪symplecticJ 1 (w.1.derivOrlicz t), w.1 t⟫_ℝ) ∧
      (1 : ℝ) * max 1 (C₁ / 2) < (1 / 2 : ℝ)⁻¹ := by
    refine ⟨2, by norm_num, 1, by norm_num, fun w ↦ ?_, by norm_num⟩
    have hdom : ∀ x : PhaseSpace 1,
        MeasureTheory.realGConj (MeasureTheory.realGConj G) (symplecticJ 1 x) ≤
          MeasureTheory.realGConj G ((1 : ℝ) • x) + 0 := fun x ↦ by
      rw [MeasureTheory.realGConj_half_norm_sq, MeasureTheory.realGConj_half_norm_sq]
      dsimp only
      rw [symplecticJ_apply, MeasureTheory.norm_symplecticJ, one_smul, add_zero]
    have hintG := integrableOn_smul_of_delta2 hG_conj_delta2 w.1.derivOrlicz 1
    have hbd := symplecticQuadBound_of_const_integrableOn hG_conj_semi zero_lt_one le_rfl hdom
      zero_lt_one hintG
    simpa [MeasureTheory.symplecticQuadConst₁_apply] using hbd
  have hH : CaratheodoryConvexHamiltonian 1 1 H := by
    rw [caratheodoryConvexHamiltonian_iff]
    refine ⟨fun y ↦ ?_, Eventually.of_forall fun t ↦ ?_⟩
    · exact (continuous_const.add ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).measurable
    · have h1 : ConvexOn ℝ Set.univ (fun x : PhaseSpace 1 ↦ (1 / 16 : ℝ) * ‖x‖ ^ 2) := by
        exact ((MeasureTheory.isRealGFunction_half_norm_sq.convexOn).smul
          (by norm_num : (0 : ℝ) ≤ 1 / 8)).congr (fun x _ ↦ by dsimp only; ring)
      have h2 : ConvexOn ℝ Set.univ
          (fun x : PhaseSpace 1 ↦ Real.sin (2 * Real.pi * t) * ⟪e₀, x⟫_ℝ) :=
        ((Real.sin (2 * Real.pi * t) • (innerSL ℝ e₀).toLinearMap).convexOn convex_univ).congr
          (fun _ _ ↦ by simp [smul_eq_mul])
      exact h1.add h2
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let ξ_fun : ℝ → PhaseSpace 1 := fun t ↦ Real.sin (2 * Real.pi * t) • e₀
  have hξ_mem : MemAnisoOrlicz (MeasureTheory.realGConj G) ξ_fun μ :=
    memAnisoOrlicz_of_memLp_top <| MemLp.of_bound
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul
        continuous_const).aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have he₀ : ‖e₀‖ = 1 := by simp [e₀]
          rw [he₀, mul_one]
          exact Real.abs_sin_le_one _)
  let ξ := hξ_mem.toAnisoOrliczSpace ξ_fun
  have hξ_ae : (ξ : ℝ → PhaseSpace 1) =ᵐ[μ] ξ_fun :=
    AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hξ_mem
  have hξ : HamiltonianLowerBound G 1 H ξ := by
    rw [hamiltonianLowerBound_iff]
    intro y
    exact hξ_ae.mono fun t ht ↦ by
      dsimp only [ξ_fun, H] at ht ⊢
      rw [ht, real_inner_smul_left]
      exact le_add_of_nonneg_left (by positivity)
  have hα : HamiltonianUpperBound G 1 H (1 / 2) (fun _ ↦ 4) := by
    rw [hamiltonianUpperBound_iff]
    refine ⟨integrableOn_const (hs := by simp), fun y ↦ Eventually.of_forall fun t ↦ ?_⟩
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hin : Real.sin (2 * Real.pi * t) * ⟪e₀, y⟫_ℝ ≤ ‖y‖ := by
      have h1 : |Real.sin (2 * Real.pi * t) * ⟪e₀, y⟫_ℝ| ≤ 1 * ‖y‖ := by
        rw [abs_mul]
        exact mul_le_mul (Real.abs_sin_le_one _)
          ((abs_real_inner_le_norm e₀ y).trans_eq (by rw [he₀, one_mul]))
          (abs_nonneg _) zero_le_one
      linarith [(abs_le.1 h1).2]
    have hG_eq : G ((1 / 2 : ℝ) • y) = (1 / 8 : ℝ) * ‖y‖ ^ 2 := by
      dsimp only [G]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    dsimp only [H]
    rw [hG_eq]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) * ‖y‖ - 2)]
  have hcoerc : HamiltonianCoercive 1 1 H := by
    rw [hamiltonianCoercive_iff]
    have hlb : ∀ y : PhaseSpace 1, (1 / 16 : ℝ) * ‖y‖ ^ 2 - ‖y‖ ≤ ∫ t in (0 : ℝ)..1, H t y :=
      fun y ↦ by
        have he₀ : ‖e₀‖ = 1 := by simp [e₀]
        have hcont : Continuous (fun t ↦ H t y) := continuous_const.add
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const)
        have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 16 : ℝ) * ‖y‖ ^ 2 - ‖y‖ ≤ H t y := fun t _ ↦ by
          have h1 : -(1 * ‖y‖) ≤ Real.sin (2 * Real.pi * t) * ⟪e₀, y⟫_ℝ := by
            have habs : |Real.sin (2 * Real.pi * t) * ⟪e₀, y⟫_ℝ| ≤ 1 * ‖y‖ := by
              rw [abs_mul]
              exact mul_le_mul (Real.abs_sin_le_one _)
                ((abs_real_inner_le_norm e₀ y).trans_eq (by rw [he₀, one_mul]))
                (abs_nonneg _) zero_le_one
            linarith [(abs_le.1 habs).1]
          dsimp only [H]
          linarith
        have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          intervalIntegrable_const (hcont.intervalIntegrable 0 1) hpt
        simpa using hint
    have htend_lb : Tendsto (fun y : PhaseSpace 1 ↦ (1 / 16 : ℝ) * ‖y‖ ^ 2 - ‖y‖)
        (cobounded (PhaseSpace 1)) atTop := by
      refine tendsto_atTop_mono' _ ?_ tendsto_norm_cobounded_atTop
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 32] with y hy
      nlinarith
    exact tendsto_atTop_mono hlb htend_lb
  obtain ⟨u, v, hu_sol, hv_val, hv_er, hv_min⟩ :=
    teominimoacciondual hG_diff hG_conj_semi hG_conj_delta2 zero_lt_one hLam hH hξ hα hcoerc
  refine ⟨u, v, ?_, hu_sol, hv_val, hv_er, hv_min⟩
  intro hu0
  have hae0 : (u.1.derivOrlicz : ℝ → PhaseSpace 1) =ᵐ[μ] 0 := by
    have h0 : u.1.derivOrlicz = 0 := by rw [hu0]; rfl
    rw [h0]; exact AnisoOrliczSpace.coeFn_zero
  have hu_sol' := (isPeriodicHamiltonianSolution_iff.1 hu_sol)
  have hae_sin0 : ∀ᵐ t ∂μ, Real.sin (2 * Real.pi * t) = 0 := by
    filter_upwards [hu_sol', hae0] with t ⟨w, hw_sub, hw_eq⟩ h0
    have hw0 : w = 0 := (symplecticJ 1).injective (by
      simpa only [h0, Pi.zero_apply, map_zero] using hw_eq)
    rw [hw0, hu0] at hw_sub
    have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ (PhaseSpace 1)) (H t)).1 hw_sub
      ((-8 * Real.sin (2 * Real.pi * t)) • e₀)
    have h0_eval : H t ((0 : AnisoOrliczSobolevPeriodic (PhaseSpace 1) G 1).1 t) = 0 := by
      rw [Submodule.coe_zero, AnisoOrliczSobolev.coeFn_zero, Pi.zero_apply]
      simp [H]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [h0_eval, innerₗ_apply_apply, inner_zero_right, add_zero] at hmem
    dsimp only [H] at hmem
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, one_pow, mul_one, sq_abs] at hmem
    nlinarith [sq_nonneg (Real.sin (2 * Real.pi * t))]
  have hpos_set : 0 < μ (Ioo (0 : ℝ) (1 / 2)) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_right (by norm_num))]
    simp [Real.volume_Ioo]
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ {t | Real.sin (2 * Real.pi * t) ≠ 0} := fun s hs ↦
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2])).ne'
  exact hpos_set.ne' (measure_mono_null hsub (ae_iff.1 hae_sin0))

end QuadraticWitness

end

end Papers.arxiv_2608_19289
