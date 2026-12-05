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

public import Papers.arxiv_2608_19289.PerturbedBounds

import PaperLib.Analysis.AnisotropicOrlicz.SymplecticSobolev
import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Perturbed Dual Action Minimizers and A Priori Estimates (`arXiv:2608.19289`)

Formalization of Steps 2–4 of Theorem `teominimoacciondual` in Section 4 of `arXiv:2608.19289`:

1. `perturbation_step2_minimizer`: existence of a zero-mean periodic minimizer $v_\epsilon$ of
   $\chi_\epsilon$ and dual critical path $u_\epsilon \in W^{1,G}_T$.
2. `perturbation_step3_uniform_bound`: uniform-in-$\epsilon$ modular bound on $T v_\epsilon'$.
3. `perturbation_step4_u_bound`: uniform-in-$\epsilon$ bounds on $v_\epsilon$, $v_\epsilon'$,
   $u_\epsilon'$, $\tilde{u}_\epsilon$, $\bar{u}_\epsilon$, $\|u_\epsilon\|_{W^{1,G}_T}$, and
   the decomposed subdifferential inclusion.

## Main declarations

* `Papers.arxiv_2608_19289.perturbation_step2_minimizer`
* `Papers.arxiv_2608_19289.perturbation_step3_uniform_bound`
* `Papers.arxiv_2608_19289.perturbation_step4_u_bound`

## Source correspondence

Corresponds to `SistHamiltoniano.tex` (`arXiv:2608.19289`),
Section 4 (, Theorem , Steps 2–4, L560–688), proved
under standard Lean axioms.

## Formalization Notes

None.
-/

open Bornology Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2608_19289

public section

private lemma intervalIntegral_eq_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) : ∫ t in (0 : ℝ)..T, f t = ∫ t in Ioo 0 T, f t := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]

private lemma tendsto_nat_inv_succ :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
    Eventually.of_forall fun _ ↦ inv_pos.2 (by positivity)⟩

private lemma mul_intervalIntegral_sub_const {C T B : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    C * ∫ t in (0 : ℝ)..T, f t - B = C * (∫ t in (0 : ℝ)..T, f t) - C * T * B := by
  rw [intervalIntegral.integral_sub hf intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

section Step2Minimizer

private lemma perturbedDualAction_sub_constPeriodic {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} (hT : 0 < T) (H : ℝ → PhaseSpace n → ℝ) (eps : ℝ)
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T)
    (hint_conj : IntegrableOn
      (fun t ↦ hamiltonianConj (perturbedHamiltonian G eps H) t (v.1.derivOrlicz t)) (Ioo 0 T))
    (c : PhaseSpace n) :
    perturbedDualAction G T H eps (v - constPeriodic' (realGConj G) hT c) =
      perturbedDualAction G T H eps v := by
  let v₀ := v - constPeriodic' (realGConj G) hT c
  have hv₀_der : v₀.1.derivOrlicz = v.1.derivOrlicz := by
    dsimp [v₀]
    rw [AnisoOrliczSobolev.derivOrlicz_sub, constPeriodic'_derivOrlicz, sub_zero]
  have hv₀_val : ∀ t ∈ Icc 0 T, v₀.1 t = v.1 t - c := fun t ht ↦ by
    dsimp [v₀]
    rw [AnisoOrliczSobolev.coeFn_sub, Pi.sub_apply, constPeriodic'_apply _ _ _ ht]
  have hconst_int : ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), c⟫_ℝ = 0 := by
    rw [show (fun t ↦ ⟪symplecticJ n (v.1.derivOrlicz t), c⟫_ℝ) =
        fun t ↦ -⟪v.1.derivOrlicz t, symplecticJ n c⟫_ℝ from
        funext fun _ ↦ by rw [inner_symplecticJ_comm_neg, real_inner_comm],
      intervalIntegral.integral_neg, integral_inner_const_eq_zero hT v _, neg_zero]
  have hq : ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), v₀.1 t⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ by
        rw [hv₀_val t (uIcc_of_le hT.le ▸ ht), inner_sub_right]),
      intervalIntegral.integral_sub
        (intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz v.1.continuous)
        (intervalIntegrable_inner_symplecticJ hT.le v.1.derivOrlicz continuous_const),
      hconst_int, sub_zero]
  rw [perturbedDualAction_eq hT H eps v₀ (hv₀_der ▸ hint_conj),
    perturbedDualAction_eq hT H eps v hint_conj, hv₀_der, hq]

private lemma sub_constPeriodic_intervalMean_mem_zero {n : ℕ} {φ : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction φ)] {T : ℝ} (hT : 0 < T)
    (v : AnisoOrliczSobolevPeriodic (PhaseSpace n) φ T) :
    (v - constPeriodic' φ hT (intervalMean T v.1)).1 ∈
      AnisoOrliczSobolevPeriodicZero (PhaseSpace n) φ T := by
  let v₀ := v - constPeriodic' φ hT (intervalMean T v.1)
  refine mem_anisoOrliczSobolevPeriodicZero_iff.2 ⟨mem_anisoOrliczSobolevPeriodic_iff.1 v₀.2, ?_⟩
  have hcongr : EqOn (fun t ↦ v₀.1 t) (fun t ↦ v.1 t - intervalMean T v.1) (uIcc 0 T) :=
    fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht; dsimp [v₀]
      rw [AnisoOrliczSobolev.coeFn_sub, Pi.sub_apply, constPeriodic'_apply _ _ _ ht]
  rw [intervalMean_congr hcongr, show (fun t ↦ v.1 t - intervalMean T v.1) =
      (v.1 : ℝ → PhaseSpace n) - fun _ ↦ intervalMean T v.1 from rfl,
    intervalMean_sub v.1.intervalIntegrable intervalIntegrable_const,
    intervalMean_const hT, sub_self]

private noncomputable def bestIdx (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | N + 1, t => let k := bestIdx f N t; if f k t < f (N + 1) t then N + 1 else k

private lemma bestIdx_le (f : ℕ → ℝ → ℝ) : ∀ N t, bestIdx f N t ≤ N
  | 0, _ => le_rfl
  | N + 1, t => by dsimp only [bestIdx]; split_ifs <;>
      first | exact le_rfl | exact (bestIdx_le f N t).trans (Nat.le_succ N)

private lemma bestIdx_ge (f : ℕ → ℝ → ℝ) : ∀ N m, m ≤ N → ∀ t, f m t ≤ f (bestIdx f N t) t
  | 0, m, hm, _ => by obtain rfl : m = 0 := Nat.le_zero.1 hm; exact le_rfl
  | N + 1, m, hm, t => by
    dsimp only [bestIdx]; split_ifs with hlt
    · rcases Nat.lt_or_eq_of_le hm with h | rfl
      exacts [(bestIdx_ge f N m (Nat.lt_succ_iff.1 h) t).trans hlt.le, le_rfl]
    · rcases Nat.lt_or_eq_of_le hm with h | rfl
      exacts [bestIdx_ge f N m (Nat.lt_succ_iff.1 h) t, not_lt.1 hlt]

private lemma measurable_bestIdx (f : ℕ → ℝ → ℝ) (hf : ∀ m, Measurable (f m)) :
    ∀ N, Measurable (bestIdx f N) ∧ Measurable (fun t ↦ f (bestIdx f N t) t)
  | 0 => ⟨measurable_const, hf 0⟩
  | N + 1 => by
    obtain ⟨hm_idx, hm_val⟩ := measurable_bestIdx f hf N
    have h_eq : (fun t ↦ f (bestIdx f (N + 1) t) t) =
        fun t ↦ max (f (bestIdx f N t) t) (f (N + 1) t) := by
      ext t; dsimp only [bestIdx]; split_ifs with hlt
      exacts [(max_eq_right hlt.le).symm, (max_eq_left (not_lt.1 hlt)).symm]
    exact ⟨Measurable.ite (measurableSet_lt hm_val (hf (N + 1))) measurable_const hm_idx,
      h_eq ▸ hm_val.max (hf (N + 1))⟩

private lemma weakStar_lsc_perturbedDualAction {n : ℕ} {G : PhaseSpace n → ℝ}
    [hG : Fact (IsRealGFunction G)] [hG_conj : Fact (IsRealGFunction (realGConj G))]
    {T Lam eps m : ℝ} (hT : 0 < T)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : AnisoOrliczSpace (PhaseSpace n) (realGConj G) (volume.restrict (Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (hH_eps : CaratheodoryConvexHamiltonian T n (perturbedHamiltonian G eps H))
    (hae_conj : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ y : PhaseSpace n, hamiltonianConjEReal (perturbedHamiltonian G eps H) t y ≠ ⊤)
    (v_seq : ℕ → AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T)
    (v_eps : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T)
    (hconj_int_all : ∀ v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      IntegrableOn (fun t ↦ hamiltonianConj (perturbedHamiltonian G eps H) t (v.1.derivOrlicz t))
        (Ioo 0 T))
    (hv_act : ∀ k, perturbedDualAction G T H eps (v_seq k) < m + ((k : ℝ) + 1)⁻¹)
    {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hns_ws : ∀ g ∈ anisoOrliczFiniteSubmodule (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
      Tendsto (fun j ↦ ∫ t in Ioo 0 T, ⟪(v_seq (ns j)).1.derivOrlicz t, g t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪v_eps.1.derivOrlicz t, g t⟫_ℝ)))
    (hquad_tend : Tendsto (fun j ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), (v_seq (ns j)).1 t⟫_ℝ) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        ⟪symplecticJ n (v_eps.1.derivOrlicz t), v_eps.1 t⟫_ℝ))) :
    perturbedDualAction G T H eps v_eps ≤ m := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T); have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let H_eps := perturbedHamiltonian G eps H; let w₀ := v_eps.1.derivOrlicz
  have hG_fin := gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  let q := TopologicalSpace.denseSeq (PhaseSpace n)
  have hq_dense : DenseRange q := TopologicalSpace.denseRange_denseSeq (PhaseSpace n)
  let w₀_fun : ℝ → PhaseSpace n := (AnisoOrliczSpace.aestronglyMeasurable w₀).mk w₀
  have hw₀_ae : (w₀ : ℝ → PhaseSpace n) =ᵐ[μ] w₀_fun :=
    (AnisoOrliczSpace.aestronglyMeasurable w₀).ae_eq_mk
  let f : ℕ → ℝ → ℝ := fun k t ↦ ⟪q k, w₀_fun t⟫_ℝ - H_eps t (q k)
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ by
    let _ : MeasurableSpace (PhaseSpace n) := borel (PhaseSpace n)
    have _ : BorelSpace (PhaseSpace n) := ⟨rfl⟩
    exact ((continuous_const.inner continuous_id).measurable.comp
      (AnisoOrliczSpace.aestronglyMeasurable w₀).stronglyMeasurable_mk.measurable).sub
      ((caratheodoryConvexHamiltonian_iff.1 hH_eps).1 (q k))
  let F : ℕ → ℝ → ℝ := fun N t ↦ f (bestIdx f N t) t
  have hFN_le_m : ∀ N : ℕ, ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
      ⟪symplecticJ n (w₀ t), v_eps.1 t⟫_ℝ) + ∫ t in Ioo 0 T, F N t ≤ m := fun N ↦ by
    let idx := bestIdx f N; let x_N : ℝ → PhaseSpace n := fun t ↦ q (idx t)
    have hxN_sm : StronglyMeasurable x_N := by
      rw [show x_N = ∑ i ∈ Finset.range (N + 1), (idx ⁻¹' {i}).indicator (fun _ ↦ q i) from by
        funext t; dsimp only [x_N]; rw [Finset.sum_apply, Finset.sum_eq_single (idx t)]
        · simp
        · intro i _ hi; simp [indicator_of_notMem, mem_preimage, mem_singleton_iff, Ne.symm hi]
        · exact fun hn ↦ False.elim (hn (Finset.mem_range.2 (Nat.lt_succ_of_le
            (bestIdx_le f N t))))]
      exact Finset.stronglyMeasurable_sum _ fun i _ ↦ stronglyMeasurable_const.indicator
        ((measurable_bestIdx f hf_meas N).1 (measurableSet_singleton i))
    let R_N : ℝ :=
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ fun i ↦ ‖q i‖
    have hxN_bdd : ∀ t, ‖x_N t‖ ≤ R_N := fun t ↦
      Finset.le_sup' (fun i ↦ ‖q i‖) (Finset.mem_range.2 (Nat.lt_succ_of_le (bestIdx_le f N t)))
    have hxN_Heps_int : IntegrableOn (fun t ↦ H_eps t (x_N t)) (Ioo 0 T) := by
      obtain ⟨B_G, hB_G⟩ := hG.out.bddAbove_closedBall (0 : PhaseSpace n) (|eps| * R_N)
      have hxN_G : IntegrableOn (fun t ↦ G (eps • x_N t)) (Ioo 0 T) :=
        (integrable_const (max B_G 0)).mono' (hG.out.continuous.comp_aestronglyMeasurable
          (hxN_sm.aestronglyMeasurable.const_smul eps)) (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hG.out.nonneg _)]
            exact (hB_G ⟨eps • x_N t, by
              rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hxN_bdd t) (abs_nonneg _), rfl⟩).trans
              (le_max_left _ _))
      have hxN_sum : IntegrableOn (fun t ↦ H t (x_N t) + G (eps • x_N t)) (Ioo 0 T) :=
        (integrableOn_hamiltonian_comp_of_bdd hH hξ hα hxN_sm.aestronglyMeasurable
          (Eventually.of_forall hxN_bdd)).add hxN_G
      simpa only [H_eps, perturbedHamiltonian_apply] using hxN_sum
    obtain ⟨xN_orb, hxN_E, hxN_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T)
      (MemLp.of_bound (μ := μ) hxN_sm.aestronglyMeasurable R_N (Eventually.of_forall hxN_bdd))
    have hws_xN : Tendsto (fun j ↦ ∫ t in Ioo 0 T, ⟪(v_seq (ns j)).1.derivOrlicz t, x_N t⟫_ℝ)
        atTop (𝓝 (∫ t in Ioo 0 T, ⟪w₀_fun t, x_N t⟫_ℝ)) := by
      have h_rhs : (fun t ↦ ⟪w₀_fun t, x_N t⟫_ℝ) =ᵐ[μ] fun t ↦ ⟪w₀ t, xN_orb t⟫_ℝ :=
        hw₀_ae.mp (hxN_ae.mono fun _ hx hw ↦ by dsimp only; rw [← hw, ← hx])
      have h_lhs : ∀ j, (fun t ↦ ⟪(v_seq (ns j)).1.derivOrlicz t, x_N t⟫_ℝ) =ᵐ[μ]
          fun t ↦ ⟪(v_seq (ns j)).1.derivOrlicz t, xN_orb t⟫_ℝ := fun _ ↦
        hxN_ae.mono fun _ hx ↦ by dsimp only; rw [hx]
      rw [integral_congr_ae h_rhs]
      exact (hns_ws xN_orb hxN_E).congr fun j ↦ integral_congr_ae (h_lhs j).symm
    have hxw_int : IntegrableOn (fun t ↦ ⟪w₀_fun t, x_N t⟫_ℝ) (Ioo 0 T) :=
      (AnisoOrliczSpace.integrable_inner hG_fin xN_orb w₀).congr
        (hw₀_ae.mp (hxN_ae.mono fun _ hx hw ↦ by dsimp only; rw [hx, hw, real_inner_comm]))
    have h_j_bd : ∀ j : ℕ, ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
          ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), (v_seq (ns j)).1 t⟫_ℝ) +
        (∫ t in Ioo 0 T, ⟪(v_seq (ns j)).1.derivOrlicz t, x_N t⟫_ℝ) -
        (∫ t in Ioo 0 T, H_eps t (x_N t)) ≤ m + ((ns j : ℝ) + 1)⁻¹ := fun j ↦ by
      have hjc := hconj_int_all (v_seq (ns j))
      have hji : IntegrableOn (fun t ↦ ⟪(v_seq (ns j)).1.derivOrlicz t, x_N t⟫_ℝ) (Ioo 0 T) :=
        (AnisoOrliczSpace.integrable_inner hG_fin xN_orb (v_seq (ns j)).1.derivOrlicz).congr
          (hxN_ae.mono fun _ ht ↦ by dsimp only; rw [ht, real_inner_comm])
      have hcle : (∫ t in Ioo 0 T, ⟪(v_seq (ns j)).1.derivOrlicz t, x_N t⟫_ℝ) -
            (∫ t in Ioo 0 T, H_eps t (x_N t)) ≤
          ∫ t in (0 : ℝ)..T, hamiltonianConj H_eps t ((v_seq (ns j)).1.derivOrlicz t) := by
        rw [← integral_sub hji hxN_Heps_int, intervalIntegral_eq_Ioo hT.le]
        exact integral_mono_ae (hji.sub hxN_Heps_int) hjc (hae_conj.mono fun t ht ↦ by
          dsimp only; rw [real_inner_comm]; exact inner_sub_le_hamiltonianConj (ht _))
      linarith [perturbedDualAction_eq hT H eps (v_seq (ns j)) hjc, hv_act (ns j)]
    have hinv_ns : Tendsto (fun j : ℕ ↦ ((ns j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp
        hns_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hlim := le_of_tendsto_of_tendsto ((hquad_tend.add hws_xN).sub tendsto_const_nhds)
      (by simpa using tendsto_const_nhds.add hinv_ns) (Eventually.of_forall h_j_bd)
    rw [show ∫ t in Ioo 0 T, F N t =
        (∫ t in Ioo 0 T, ⟪w₀_fun t, x_N t⟫_ℝ) - ∫ t in Ioo 0 T, H_eps t (x_N t) from by
      rw [← integral_sub hxw_int hxN_Heps_int]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [F, f]; rw [real_inner_comm])]
    linarith
  have hF0_int : Integrable (F 0) μ := by
    have hq0_ae : (fun t ↦ ⟪w₀ t, q 0⟫_ℝ) =ᵐ[μ] fun t ↦ ⟪q 0, w₀_fun t⟫_ℝ :=
      hw₀_ae.mono fun _ ht ↦ by dsimp only; rw [real_inner_comm, ht]
    have hq0 := (inner_const_integrable w₀ (q 0)).congr hq0_ae
    have hH0 := integrableOn_hamiltonian_comp_of_bdd hH hξ hα aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ le_rfl (a := ‖q 0‖))
    have hsum : Integrable (fun t ↦ ⟪q 0, w₀_fun t⟫_ℝ - (H t (q 0) + G (eps • q 0))) μ :=
      hq0.sub (hH0.add (integrable_const (G (eps • q 0))))
    simpa only [F, bestIdx, f, H_eps, perturbedHamiltonian_apply] using hsum
  have hF_bd : ∀ N, ∀ᵐ t ∂μ, ‖F N t‖ ≤ |F 0 t| + |hamiltonianConj H_eps t (w₀ t)| := fun N ↦ by
    filter_upwards [hae_conj, hw₀_ae] with t ht ht_w
    have hlo : F 0 t ≤ F N t := bestIdx_ge f N 0 (Nat.zero_le N) t
    have hhi : F N t ≤ hamiltonianConj H_eps t (w₀ t) := by
      dsimp only [F, f]; rw [← ht_w]; exact inner_sub_le_hamiltonianConj (ht (w₀ t))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (F 0 t), abs_nonneg (hamiltonianConj H_eps t (w₀ t))],
      by linarith [le_abs_self (hamiltonianConj H_eps t (w₀ t)), abs_nonneg (F 0 t)]⟩
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun N ↦ F N t) atTop (𝓝 (hamiltonianConj H_eps t (w₀ t))) := by
    filter_upwards [(caratheodoryConvexHamiltonian_iff.1 hH_eps).2, hae_conj, hw₀_ae]
      with t ht_conv ht_conj ht_w
    rw [Metric.tendsto_atTop]; intro ε hε
    let S_t := hamiltonianConj H_eps t (w₀ t)
    have hcoe := coe_hamiltonianConj_of_ne_top (ht_conj (w₀ t))
    rw [hamiltonianConjEReal_apply, gConj_apply, TauCeti.fenchelConjugate_apply] at hcoe
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 (by
      simpa only [innerₗ_apply_apply, EReal.coe_sub] using
        (EReal.coe_lt_coe_iff.2 (by linarith : S_t - ε < S_t)).trans_eq hcoe)
    obtain ⟨m₀, hm₀⟩ := hq_dense.exists_mem_open (isOpen_lt continuous_const
      ((continuous_id.inner continuous_const).sub ht_conv.locallyLipschitz.continuous))
      ⟨x, EReal.coe_lt_coe_iff.1 hx⟩
    refine ⟨m₀, fun N hN ↦ ?_⟩
    have hge : S_t - ε < F N t := by
      have h_idx := bestIdx_ge f N m₀ hN t
      dsimp only [F, f] at h_idx ⊢; rw [← ht_w] at h_idx ⊢; exact hm₀.trans_le h_idx
    have hle : F N t ≤ S_t := by
      dsimp only [F, f]; rw [← ht_w]; exact inner_sub_le_hamiltonianConj (ht_conj (w₀ t))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hlim := le_of_tendsto (tendsto_const_nhds.add (tendsto_integral_of_dominated_convergence
    (fun t ↦ |F 0 t| + |hamiltonianConj H_eps t (w₀ t)|)
    (fun N ↦ (measurable_bestIdx f hf_meas N).2.aestronglyMeasurable)
    (hF0_int.abs.add (hconj_int_all v_eps).abs) hF_bd hF_lim)) (Eventually.of_forall hFN_le_m)
  rw [perturbedDualAction_eq hT H eps v_eps (hconj_int_all v_eps)]
  simpa only [μ, ← intervalIntegral_eq_Ioo hT.le] using hlim

/-- **Step 2 of `teominimoacciondual`**: existence of a zero-mean periodic minimizer $v_\epsilon$
of $\chi_\epsilon$ and a corresponding dual critical path $u_\epsilon \in W^{1, G}_T$ solving
the perturbed Hamiltonian differential inclusion. -/
theorem perturbation_step2_minimizer {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_delta2 : MeasureTheory.SatisfiesRealAnisoDelta2 (MeasureTheory.realGConj G))
    (hG_conj_semi : IsSemiSymplecticGFunction (MeasureTheory.realGConj G))
    [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hG_conj : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T Lam : ℝ} (hT : 0 < T) (hLam_pos : 0 < Lam)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    {r C_chi B_chi eps : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hC_chi : 0 < C_chi)
    (heps : eps ∈ Set.Ioo (0 : ℝ) (r * Lam))
    (hchi_lb : ∀ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
        (MeasureTheory.realGConj G) T,
      C_chi * ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v.1.derivOrlicz t) - B_chi ≤
        perturbedDualAction G T H eps v) :
    ∃ v_eps : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
        (MeasureTheory.realGConj G) T,
      ∃ u_eps : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
        v_eps.1 ∈ MeasureTheory.AnisoOrliczSobolevPeriodicZero (PhaseSpace n)
          (MeasureTheory.realGConj G) T ∧
        (∀ w : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
            (MeasureTheory.realGConj G) T,
          perturbedDualAction G T H eps v_eps ≤ perturbedDualAction G T H eps w) ∧
        ((fun t ↦ u_eps.1.derivOrlicz t) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 T)]
          fun t ↦ symplecticJ n (v_eps.1.derivOrlicz t)) ∧
        (∀ t ∈ Set.Icc 0 T,
          symplecticJ n (v_eps.1 t) = MeasureTheory.intervalOscillation T u_eps.1 t) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
          u_eps.1 t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
            (fun y ↦ (hamiltonianConj (perturbedHamiltonian G eps H) t y : EReal))
            (v_eps.1.derivOrlicz t)) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
          v_eps.1.derivOrlicz t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
            (fun x ↦ (perturbedHamiltonian G eps H t x : EReal)) (u_eps.1 t)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioo 0 T); have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let H_eps := perturbedHamiltonian G eps H
  obtain ⟨hlam'_pos, _, hH_eps, hint_xi, hpt_bd, hae_conj⟩ :=
    perturbed_bounds_of_eps hG_conj_delta2 hLam_pos hH hξ hα hr heps
  have hα_int : IntegrableOn α (Ioo 0 T) := (hamiltonianUpperBound_iff.1 hα).1
  have hconj_int_all : ∀ v : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      IntegrableOn (fun t ↦ hamiltonianConj H_eps t (v.1.derivOrlicz t)) (Ioo 0 T) := fun v ↦
    integrableOn_perturbedConj_deriv hG_conj_delta2 hH_eps hint_xi hα_int
      (hae_conj.mono fun t ht y ↦ ⟨(ht.1 y).2.1, (ht.1 y).2.2⟩) v.1.derivOrlicz
  have hchi_lb' : ∀ w : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      C_chi * (∫ t in (0 : ℝ)..T, realGConj G (T • w.1.derivOrlicz t)) - C_chi * T * B_chi ≤
        perturbedDualAction G T H eps w := fun w ↦ by
    rw [← mul_intervalIntegral_sub_const ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
      (integrableOn_smul_of_delta2 hG_conj_delta2 w.1.derivOrlicz T))]; exact hchi_lb w
  let S : Set ℝ := range (perturbedDualAction G T H eps)
  have hS_bdd : BddBelow S := ⟨-(C_chi * T * B_chi), by
    rintro _ ⟨w, rfl⟩
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, realGConj G (T • w.1.derivOrlicz t) :=
      intervalIntegral.integral_nonneg hT.le fun t _ ↦ hG_conj.out.nonneg _
    exact (by linarith [mul_nonneg hC_chi.le hnn] : -(C_chi * T * B_chi) ≤ _).trans (hchi_lb' w)⟩
  set m : ℝ := sInf S
  have hw_ex : ∀ k : ℕ, ∃ w, perturbedDualAction G T H eps w < m + ((k : ℝ) + 1)⁻¹ := fun k ↦
    let ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_csInf_lt (range_nonempty _)
      (lt_add_of_pos_right m (inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)))
    ⟨w, hw⟩
  choose w_seq hw_seq using hw_ex
  let v_seq : ℕ → AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T := fun k ↦
    w_seq k - constPeriodic' (realGConj G) hT (intervalMean T (w_seq k).1)
  have hv_zero : ∀ k, (v_seq k).1 ∈ AnisoOrliczSobolevPeriodicZero (PhaseSpace n) (realGConj G) T :=
    fun k ↦ sub_constPeriodic_intervalMean_mem_zero hT (w_seq k)
  have hv_act : ∀ k, perturbedDualAction G T H eps (v_seq k) < m + ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    rw [perturbedDualAction_sub_constPeriodic hT H eps (w_seq k) (hconj_int_all (w_seq k))]
    exact hw_seq k
  set M₁ : ℝ := max ((m + 1 + C_chi * T * B_chi) / C_chi) 0; set M_der : ℝ := T⁻¹ * (M₁ + 1)
  have hder_bd : ∀ k, ‖(v_seq k).1.derivOrlicz‖ ≤ M_der := fun k ↦
    norm_deriv_le_of_integral_le hG_conj_delta2 hT (v_seq k) (((le_div_iff₀ hC_chi).2 (by
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith)
      linarith [hchi_lb' (v_seq k), hv_act k])).trans (le_max_left _ _))
  obtain ⟨C_z, hC_z_pos, hz_equiv⟩ :=
    anisoOrliczSobolevPeriodicZero_norm_equiv (E := PhaseSpace n) (φ := realGConj G) hT
  have hsob_bd : ∀ k, ‖(v_seq k).1‖ ≤ C_z * M_der := fun k ↦
    (hz_equiv (v_seq k).1 (hv_zero k)).2.trans (mul_le_mul_of_nonneg_left (hder_bd k) hC_z_pos.le)
  have hG_fin := gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  obtain ⟨g_lim, ns₁, hns₁_mono, hns₁_unif⟩ := anisoOrliczSobolev_tendsto_uniform_subseq_conj
    hG.out hG_fin hT (u := fun k ↦ (v_seq k).1) hsob_bd
  obtain ⟨w₀, ns₂, hns₂_mono, _, hns₂_ws⟩ := exists_subseq_weakStar_tendsto_anisoOrlicz_Ioo
    hT hG.out hG_conj.out (w := fun j ↦ (v_seq (ns₁ j)).1.derivOrlicz) (fun j ↦ hder_bd (ns₁ j))
  let ns : ℕ → ℕ := ns₁ ∘ ns₂; have hns_mono : StrictMono ns := hns₁_mono.comp hns₂_mono
  have hns_unif : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ t (ht : t ∈ Icc 0 T),
      ‖(v_seq (ns j)).1 t - g_lim ⟨t, ht⟩‖ < ε := fun ε hε ↦ let ⟨N, hN⟩ := hns₁_unif ε hε
    ⟨N, fun j hj t ht ↦ hN (ns₂ j) (hj.trans (hns₂_mono.id_le j)) t ht⟩
  have hns_pt : ∀ t (ht : t ∈ Icc 0 T),
      Tendsto (fun j ↦ (v_seq (ns j)).1 t) atTop (𝓝 (g_lim ⟨t, ht⟩)) := fun t ht ↦
    Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := hns_unif ε hε; ⟨N, fun j hj ↦ hN j hj t ht⟩
  have hftc_g : ∀ t (ht : t ∈ Icc 0 T),
      g_lim ⟨t, ht⟩ = g_lim ⟨0, left_mem_Icc.2 hT.le⟩ + ∫ s in (0 : ℝ)..t, w₀ s := fun t ht ↦ by
    rw [← sub_eq_iff_eq_add']; refine ext_inner_right ℝ fun y ↦ ?_
    obtain ⟨ind_t, hind_E, hind_ae⟩ :=
      indicatorConst_mem_E G (T := T) (measurableSet_Ioo (a := 0) (b := t)) y
    have hint_eq : ∀ z : AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ,
        ∫ s in Ioo 0 T, ⟪z s, ind_t s⟫_ℝ = ⟪∫ s in (0 : ℝ)..t, z s, y⟫_ℝ := fun z ↦ by
      have hind_eq : (fun s ↦ ⟪z s, ind_t s⟫_ℝ) =ᵐ[μ] (Ioo 0 t).indicator fun s ↦ ⟪z s, y⟫_ℝ :=
        hind_ae.mono fun s hs ↦ by dsimp only; rw [hs]; by_cases hm : s ∈ Ioo 0 t <;> simp [hm]
      rw [integral_congr_ae hind_eq,
        integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo_right ht.2), show (fun s ↦ ⟪z s, y⟫_ℝ) =
          fun s ↦ (innerSL ℝ y) (z s) from funext fun _ ↦ real_inner_comm _ _,
        (innerSL ℝ y).integral_comp_comm ((aniso_integrable z).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)),
        innerSL_apply_apply, real_inner_comm, ← intervalIntegral_eq_Ioo ht.1]
    have hlim2 : Tendsto (fun j ↦ ∫ s in Ioo 0 T, ⟪(v_seq (ns j)).1.derivOrlicz s, ind_t s⟫_ℝ)
        atTop (𝓝 (⟪g_lim ⟨t, ht⟩ - g_lim ⟨0, left_mem_Icc.2 hT.le⟩, y⟫_ℝ)) := by
      simp_rw [fun j ↦ (hint_eq (v_seq (ns j)).1.derivOrlicz).trans
        (by rw [eq_sub_of_add_eq' ((v_seq (ns j)).1.ftc_apply ht).symm])]
      exact (continuous_id.inner continuous_const).continuousAt.tendsto.comp
        ((hns_pt t ht).sub (hns_pt 0 (left_mem_Icc.2 hT.le)))
    exact tendsto_nhds_unique hlim2 ((hint_eq w₀) ▸ hns₂_ws ind_t hind_E)
  let v_eps : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T :=
    ⟨{ toCont := g_lim, derivOrlicz := w₀, ftc := fun t ↦ hftc_g t.1 t.2 },
      mem_anisoOrliczSobolevPeriodic_iff.2 (by
        rw [AnisoOrliczSobolev.apply_eq_toCont _ (left_mem_Icc.2 hT.le),
          AnisoOrliczSobolev.apply_eq_toCont _ (right_mem_Icc.2 hT.le)]
        have hlim_T := hns_pt T (right_mem_Icc.2 hT.le)
        simp_rw [← fun j ↦ mem_anisoOrliczSobolevPeriodic_iff.1 (v_seq (ns j)).2] at hlim_T
        exact tendsto_nhds_unique (hns_pt 0 (left_mem_Icc.2 hT.le)) hlim_T)⟩
  have hv_eps_mean : intervalMean T v_eps.1 = 0 := by
    have hmean_tend : Tendsto (fun j ↦ intervalMean T (v_seq (ns j)).1) atTop
        (𝓝 (intervalMean T v_eps.1)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hns_unif (ε / 2) (by positivity)
      refine ⟨N, fun j hj ↦ ?_⟩
      rw [dist_eq_norm, intervalMean_apply, intervalMean_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hT.le), ← intervalIntegral.integral_sub
          (v_seq (ns j)).1.intervalIntegrable v_eps.1.intervalIntegrable]
      have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm hT.le).trans
        (intervalIntegral.integral_mono_on hT.le
          ((v_seq (ns j)).1.intervalIntegrable.sub v_eps.1.intervalIntegrable).norm
          intervalIntegrable_const fun t ht ↦ by
            rw [AnisoOrliczSobolev.apply_eq_toCont v_eps.1 ht]; exact (hN j hj t ht).le)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm_int
      have hmul := mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.2 hT.le)
      rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at hmul; linarith
    simp_rw [fun j ↦ (mem_anisoOrliczSobolevPeriodicZero_iff.1 (hv_zero (ns j))).2] at hmean_tend
    exact tendsto_nhds_unique hmean_tend tendsto_const_nhds
  have hv_eps_zero : v_eps.1 ∈ AnisoOrliczSobolevPeriodicZero (PhaseSpace n) (realGConj G) T :=
    mem_anisoOrliczSobolevPeriodicZero_iff.2
      ⟨mem_anisoOrliczSobolevPeriodic_iff.1 v_eps.2, hv_eps_mean⟩
  have hquad_tend : Tendsto (fun j ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), (v_seq (ns j)).1 t⟫_ℝ) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
        ⟪symplecticJ n (v_eps.1.derivOrlicz t), v_eps.1 t⟫_ℝ)) := by
    refine tendsto_const_nhds.mul ?_
    obtain ⟨c_conj, hc_conj, hP5⟩ := hG_conj.out.exists_pos_mul_norm_le_add_one
    set C₁' : ℝ := c_conj⁻¹ * (1 + T) * M_der + 1
    have hC₁'_pos : 0 < C₁' := by
      have : 0 ≤ M_der := (norm_nonneg _).trans (hder_bd 0); positivity
    let Jv_fun : ℝ → PhaseSpace n := fun t ↦ -(symplecticJ n (v_eps.1 t))
    have hJv_cont : Continuous Jv_fun := ((symplecticJ n).continuous.comp v_eps.1.continuous).neg
    obtain ⟨M_J, hM_J⟩ := isCompact_Icc.bddAbove_image hJv_cont.continuousOn.norm
    obtain ⟨Jv_orb, hJv_E, hJv_ae⟩ := exists_finiteSubmodule_of_memLp_top G (T := T)
      (MemLp.of_bound (μ := μ) hJv_cont.aestronglyMeasurable (max M_J 0)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
          (hM_J ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)))
    have hws_Jv : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..T,
          ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), v_eps.1 t⟫_ℝ) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v_eps.1.derivOrlicz t), v_eps.1 t⟫_ℝ)) := by
      have hswap : ∀ z : AnisoOrliczSpace (PhaseSpace n) (realGConj G) μ,
          ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (z t), v_eps.1 t⟫_ℝ =
            ∫ t in Ioo 0 T, ⟪z t, Jv_orb t⟫_ℝ := fun z ↦ by
        rw [intervalIntegral_eq_Ioo hT.le]; exact integral_congr_ae (hJv_ae.mono fun _ ht ↦ by
          dsimp only; dsimp only [Jv_fun] at ht
          rw [ht, inner_neg_right, inner_symplecticJ_comm_neg n, real_inner_comm])
      simp_rw [hswap]; exact hns₂_ws Jv_orb hJv_E
    have hdiff_zero : Tendsto (fun j ↦ (∫ t in (0 : ℝ)..T,
          ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), (v_seq (ns j)).1 t⟫_ℝ) -
        (∫ t in (0 : ℝ)..T, ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), v_eps.1 t⟫_ℝ))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := hns_unif (ε / (2 * C₁')) (by positivity); refine ⟨N, fun j hj ↦ ?_⟩
      have hi1 := intervalIntegrable_inner_symplecticJ hT.le (v_seq (ns j)).1.derivOrlicz
        (v_seq (ns j)).1.continuous
      have hi2 := intervalIntegrable_inner_symplecticJ hT.le (v_seq (ns j)).1.derivOrlicz
        v_eps.1.continuous
      rw [dist_zero_right, Real.norm_eq_abs, ← intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral_eq_Ioo hT.le]
      have hbd_int : |∫ t in Ioo 0 T,
            (⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), (v_seq (ns j)).1 t⟫_ℝ -
              ⟪symplecticJ n ((v_seq (ns j)).1.derivOrlicz t), v_eps.1 t⟫_ℝ)| ≤
          (ε / (2 * C₁')) * ∫ t in Ioo 0 T, ‖(v_seq (ns j)).1.derivOrlicz t‖ := by
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hi1.sub hi2)).abs
          ((aniso_integrable (v_seq (ns j)).1.derivOrlicz).norm.const_mul (ε / (2 * C₁')))
          measurableSet_Ioo fun t ht ↦ ?_).trans_eq (integral_const_mul _ _))
        rw [← inner_sub_right, mul_comm (ε / (2 * C₁'))]
        have hlt := hN j hj t (Ioo_subset_Icc_self ht)
        rw [← AnisoOrliczSobolev.apply_eq_toCont v_eps.1 (Ioo_subset_Icc_self ht)] at hlt
        exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [(symplecticJ n).norm_map])).trans
          (mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _))
      have hL1 := (integral_norm_le_of_c_norm_le hT hc_conj hP5 _ (hder_bd (ns j))).trans
        (by linarith : _ ≤ C₁')
      nlinarith [show (ε / (2 * C₁')) * C₁' = ε / 2 by field_simp [hC₁'_pos.ne']]
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hws_Jv
  have hv_min : ∀ w : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T,
      perturbedDualAction G T H eps v_eps ≤ perturbedDualAction G T H eps w := fun w ↦
    (weakStar_lsc_perturbedDualAction hT hH hξ hα hH_eps
      (hae_conj.mono fun t ht y ↦ (ht.1 y).1) v_seq v_eps hconj_int_all hv_act hns_mono hns₂_ws
      hquad_tend).trans (csInf_le hS_bdd ⟨w, rfl⟩)
  have hv_hull : v_eps.1.derivOrlicz ∈ orliczOpenHull (realGConj G) T ((1 - r) * eps) := by
    rw [orliczOpenHull_eq_univ_of_eq_top (orliczFiniteSubspace_eq_top_of_delta2 T hG_conj_delta2)
      hlam'_pos]; exact mem_univ _
  have hv_crit : (0 : AnisoOrliczSobolevPeriodic (PhaseSpace n) (realGConj G) T →L[ℝ] ℝ) ∈
      clarkeSubdiff (dualAction G T H_eps) v_eps :=
    zero_mem_clarkeSubdiff_of_isLocalMin (Eventually.of_forall fun w ↦ by
      simpa only [perturbedDualAction_apply] using hv_min w)
  obtain ⟨u_eps, hu_conj_sub, hu_sol, hu_der_eq⟩ :=
    clarke_duality_critical_point hG_conj_semi hT hlam'_pos
      (mul_pos (by linarith [hr.1]) hLam_pos) hH_eps hint_xi hα_int hpt_bd hv_hull hv_crit
  have hosc_eq : ∀ t ∈ Icc 0 T, symplecticJ n (v_eps.1 t) = intervalOscillation T u_eps.1 t := by
    let c₀ : PhaseSpace n := u_eps.1 0 - symplecticJ n (v_eps.1 0)
    have hu_eq : ∀ s ∈ Icc 0 T, u_eps.1 s = symplecticJ n (v_eps.1 s) + c₀ := fun s hs ↦ by
      have hcomp := (symplecticJ n).toContinuousLinearMap.intervalIntegral_comp_comm
        ((intervalIntegrable_anisoOrlicz' hT.le v_eps.1.derivOrlicz).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ hs)))
      rw [u_eps.1.ftc_apply hs, intervalIntegral_congr_ae_Ioo hs.1
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs.2) hu_der_eq)]
      change u_eps.1 0 + ∫ r in (0 : ℝ)..s,
          (symplecticJ n).toContinuousLinearMap (v_eps.1.derivOrlicz r) = _
      rw [hcomp]; change u_eps.1 0 + symplecticJ n (∫ r in (0 : ℝ)..s, v_eps.1.derivOrlicz r) = _
      rw [eq_sub_of_add_eq' (v_eps.1.ftc_apply hs).symm, map_sub]; dsimp only [c₀]; abel
    have hmean_eq : intervalMean T u_eps.1 = c₀ := by
      have hJv_mean : intervalMean T (fun s ↦ symplecticJ n (v_eps.1 s)) = 0 := by
        rw [intervalMean_apply]
        change T⁻¹ • ∫ s in (0 : ℝ)..T, (symplecticJ n).toContinuousLinearMap (v_eps.1 s) = 0
        rw [(symplecticJ n).toContinuousLinearMap.intervalIntegral_comp_comm
          v_eps.1.intervalIntegrable, ← map_smul, ← intervalMean_apply, hv_eps_mean, map_zero]
      have hint_Jv : IntervalIntegrable (fun s ↦ symplecticJ n (v_eps.1 s)) volume 0 T :=
        ((symplecticJ n).continuous.comp v_eps.1.continuous).intervalIntegrable 0 T
      rw [intervalMean_congr (fun s hs ↦ hu_eq s (uIcc_of_le hT.le ▸ hs)),
        show (fun s ↦ symplecticJ n (v_eps.1 s) + c₀) =
          (fun s ↦ symplecticJ n (v_eps.1 s)) + fun _ ↦ c₀ from rfl,
        intervalMean_add hint_Jv intervalIntegrable_const,
        hJv_mean, intervalMean_const hT, zero_add]
    intro t ht; rw [intervalOscillation_apply, hu_eq t ht, hmean_eq, add_sub_cancel_right]
  have hv'_sub : ∀ᵐ t ∂μ, v_eps.1.derivOrlicz t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
      (fun x ↦ (H_eps t x : EReal)) (u_eps.1 t) := by
    rw [isPeriodicHamiltonianSolution_iff] at hu_sol
    filter_upwards [hu_sol, hu_der_eq] with t ⟨w, _, hw_eq⟩ ht_der
    rw [ht_der] at hw_eq; rwa [← (symplecticJ n).injective hw_eq]
  exact ⟨v_eps, u_eps, hv_eps_zero, hv_min, hu_der_eq, hosc_eq, hu_conj_sub, hv'_sub⟩

end Step2Minimizer

section Step3UniformBound

private lemma rightDirDeriv_H_smul_ae {n : ℕ} {G : PhaseSpace n → ℝ} [Fact (IsRealGFunction G)]
    {T : ℝ} (H : ℝ → PhaseSpace n → ℝ) (x₀ : PhaseSpace n)
    (g : AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)))
    {c : ℝ} (hc : 0 ≤ c) :
    (fun t ↦ TauCeti.rightDirDeriv (H t) x₀ ((c • g) t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ c * TauCeti.rightDirDeriv (H t) x₀ (g t) :=
  (AnisoOrliczSpace.coeFn_smul c g).mono fun _ ht ↦ by
    dsimp only; rw [ht, Pi.smul_apply, TauCeti.rightDirDeriv_smul_of_nonneg _ _ _ hc]

private lemma rightDirDeriv_H_tendsto_nat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : ℝ → E → ℝ) (x₀ : E) (t : ℝ) (ht_conv : ConvexOn ℝ univ (H t)) (y : E) :
    Tendsto (fun k : ℕ ↦ (H t (x₀ + ((k : ℝ) + 1)⁻¹ • y) - H t x₀) / ((k : ℝ) + 1)⁻¹) atTop
      (𝓝 (TauCeti.rightDirDeriv (H t) x₀ y)) := by
  have ht := TauCeti.tendsto_rightDirDerivOn (u := y) ht_conv (mem_univ x₀)
    ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  rw [TauCeti.rightDirDerivOn_univ] at ht; exact ht.comp tendsto_nat_inv_succ

private lemma rightDirDeriv_H_integral_bound {n : ℕ} {G : PhaseSpace n → ℝ}
    [Fact (IsRealGFunction G)] {T : ℝ} (H : ℝ → PhaseSpace n → ℝ)
    (hH : CaratheodoryConvexHamiltonian T n H) (x₀ : PhaseSpace n) {δ M_H : ℝ} (hδ : 0 < δ)
    (w₀ : AnisoOrliczSpace (PhaseSpace n) G (volume.restrict (Ioo 0 T)))
    (hw₀_ae : (w₀ : ℝ → PhaseSpace n) =ᵐ[volume.restrict (Ioo 0 T)] fun _ ↦ x₀)
    (hball : ∀ z : anisoOrliczFiniteSubmodule (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
      z.1 ∈ ball w₀ δ →
      IntegrableOn (fun t ↦ H t (z.1 t)) (Ioo 0 T) ∧ |∫ t in Ioo 0 T, H t (z.1 t)| ≤ M_H) :
    ∀ g : anisoOrliczFiniteSubmodule (PhaseSpace n) G (volume.restrict (Ioo 0 T)),
      IntegrableOn (fun t ↦ TauCeti.rightDirDeriv (H t) x₀ (g.1 t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ (g.1 t)| ≤ (4 * M_H / δ) * ‖g‖ ∧
      (‖g‖ < δ → Tendsto (fun k : ℕ ↦ ((∫ t in Ioo 0 T, H t ((w₀ + ((k : ℝ) + 1)⁻¹ • g.1) t)) -
          ∫ t in Ioo 0 T, H t (w₀ t)) / ((k : ℝ) + 1)⁻¹)
        atTop (𝓝 (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ (g.1 t)))) := by
  let μ := volume.restrict (Ioo 0 T); let E_fin := anisoOrliczFiniteSubmodule (PhaseSpace n) G μ
  have hw₀_E : w₀ ∈ E_fin :=
    mem_anisoOrliczFiniteSubmodule_of_memLp_top ((memLp_top_const x₀).ae_eq hw₀_ae.symm)
  have haux : ∀ g : E_fin, ‖g‖ < δ →
      IntegrableOn (fun t ↦ TauCeti.rightDirDeriv (H t) x₀ (g.1 t)) (Ioo 0 T) ∧
      |∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ (g.1 t)| ≤ 2 * M_H ∧
      Tendsto (fun k : ℕ ↦ ((∫ t in Ioo 0 T, H t ((w₀ + ((k : ℝ) + 1)⁻¹ • g.1) t)) -
          ∫ t in Ioo 0 T, H t (w₀ t)) / ((k : ℝ) + 1)⁻¹)
        atTop (𝓝 (∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ (g.1 t))) := fun g hg ↦ by
    let q_pt : ℕ → ℝ → ℝ := fun k t ↦
      (H t (x₀ + ((k : ℝ) + 1)⁻¹ • g.1 t) - H t x₀) / ((k : ℝ) + 1)⁻¹
    let D_lo : ℝ → ℝ := fun t ↦ H t x₀ - H t (x₀ - g.1 t)
    let D_hi : ℝ → ℝ := fun t ↦ H t (x₀ + g.1 t) - H t x₀
    let w_p := w₀ + g.1; let w_m := w₀ - g.1
    have hD_lo_ae : D_lo =ᵐ[μ] fun t ↦ H t (w₀ t) - H t (w_m t) :=
      hw₀_ae.mp ((AnisoOrliczSpace.coeFn_sub w₀ g.1).mono fun _ hs h0 ↦ by
        dsimp only [D_lo, w_m]; rw [hs, Pi.sub_apply, h0])
    have hD_hi_ae : D_hi =ᵐ[μ] fun t ↦ H t (w_p t) - H t (w₀ t) :=
      hw₀_ae.mp ((AnisoOrliczSpace.coeFn_add w₀ g.1).mono fun _ ha h0 ↦ by
        dsimp only [D_hi, w_p]; rw [ha, Pi.add_apply, h0])
    have hb0 := hball ⟨w₀, hw₀_E⟩ (mem_ball_self hδ)
    have hbp := hball ⟨w_p, E_fin.add_mem hw₀_E g.2⟩ (by simpa [w_p, dist_eq_norm] using hg)
    have hbm := hball ⟨w_m, E_fin.sub_mem hw₀_E g.2⟩
      (by simpa [w_m, dist_eq_norm, norm_neg] using hg)
    have hD_lo_int : Integrable D_lo μ := (hb0.1.sub hbm.1).congr hD_lo_ae.symm
    have hD_hi_int : Integrable D_hi μ := (hbp.1.sub hb0.1).congr hD_hi_ae.symm
    have hq_ae : ∀ k : ℕ, q_pt k =ᵐ[μ] fun t ↦
        (H t ((w₀ + ((k : ℝ) + 1)⁻¹ • g.1) t) - H t (w₀ t)) / ((k : ℝ) + 1)⁻¹ := fun k ↦
      hw₀_ae.mp ((AnisoOrliczSpace.coeFn_add w₀ (((k : ℝ) + 1)⁻¹ • g.1)).mp
        ((AnisoOrliczSpace.coeFn_smul (((k : ℝ) + 1)⁻¹) g.1).mono fun _ hsm hadd h0 ↦ by
          dsimp only [q_pt]; rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, h0]))
    have hbt : ∀ k : ℕ, IntegrableOn (fun t ↦ H t ((w₀ + ((k : ℝ) + 1)⁻¹ • g.1) t)) (Ioo 0 T) :=
      fun k ↦ (hball ⟨w₀ + ((k : ℝ) + 1)⁻¹ • g.1, E_fin.add_mem hw₀_E (E_fin.smul_mem _ g.2)⟩
        (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity)]
            exact (mul_le_of_le_one_left (norm_nonneg g.1)
              ((inv_le_one₀ (by positivity)).2 (by linarith))).trans_lt hg)).1
    have hq_int : ∀ k : ℕ, Integrable (q_pt k) μ := fun k ↦
      (((hbt k).sub hb0.1).div_const _).congr (hq_ae k).symm
    have hae_conv := (caratheodoryConvexHamiltonian_iff.1 hH).2
    have hq_bound (k : ℕ) : ∀ᵐ t ∂μ, ‖q_pt k t‖ ≤ |D_lo t| + |D_hi t| := by
      refine hae_conv.mono fun t ht_conv ↦ ?_
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hlo : D_lo t ≤ q_pt k t := by
        have hsec := TauCeti.secant_backward_le_forward ht_conv (x := x₀) (v := g.1 t)
          zero_lt_one hk (mem_univ _) (mem_univ _)
        simpa only [D_lo, q_pt, one_smul, div_one] using hsec
      have hhi : q_pt k t ≤ D_hi t := by
        have hsec := TauCeti.secant_mono_forward ht_conv (mem_univ x₀) (v := g.1 t)
          hk ((inv_le_one₀ (by positivity)).2 (by linarith)) (mem_univ _)
        simpa only [D_hi, q_pt, one_smul, div_one] using hsec
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (D_lo t), abs_nonneg (D_hi t)],
        by linarith [le_abs_self (D_hi t), abs_nonneg (D_lo t)]⟩
    have hq_lim : ∀ᵐ t ∂μ, Tendsto (fun k : ℕ ↦ q_pt k t) atTop
        (𝓝 (TauCeti.rightDirDeriv (H t) x₀ (g.1 t))) :=
      hae_conv.mono fun t ht ↦ rightDirDeriv_H_tendsto_nat H x₀ t ht (g.1 t)
    have hdom_int := hD_lo_int.abs.add hD_hi_int.abs
    have hdct := tendsto_integral_of_dominated_convergence (fun t ↦ |D_lo t| + |D_hi t|)
      (fun k ↦ (hq_int k).aestronglyMeasurable) hdom_int hq_bound hq_lim
    have hdir_int : IntegrableOn (fun t ↦ TauCeti.rightDirDeriv (H t) x₀ (g.1 t)) (Ioo 0 T) :=
      hdom_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ (hq_int k).aestronglyMeasurable) hq_lim)
        ((ae_all_iff.2 hq_bound).mp (hq_lim.mono fun _ ht_lim ht_bd ↦
          le_of_tendsto ht_lim.norm (Eventually.of_forall ht_bd)))
    have hbd_dir : |∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ (g.1 t)| ≤ 2 * M_H := by
      have h1 := integral_mono_ae hD_lo_int hdir_int (hae_conv.mono fun t ht ↦ by
        simpa [D_lo, TauCeti.rightDirDerivOn_univ] using
          (TauCeti.secant_le_leftDirDerivOn (x := x₀) (u := g.1 t) ht
            ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _)).trans
            (TauCeti.leftDirDerivOn_le_rightDirDerivOn (x := x₀) (u := g.1 t) ht
              ⟨1, zero_lt_one, mem_univ _⟩ ⟨1, zero_lt_one, mem_univ _⟩))
      have h2 := integral_mono_ae hdir_int hD_hi_int (hae_conv.mono fun t ht ↦ by
        simpa [D_hi, TauCeti.rightDirDerivOn_univ] using TauCeti.rightDirDerivOn_le_secant
          (x := x₀) (u := g.1 t) ht ⟨1, zero_lt_one, mem_univ _⟩ zero_lt_one (mem_univ _))
      rw [integral_congr_ae hD_lo_ae, integral_sub hb0.1 hbm.1] at h1
      rw [integral_congr_ae hD_hi_ae, integral_sub hbp.1 hb0.1] at h2
      exact abs_le.2 ⟨by linarith [(abs_le.1 hb0.2).1, (abs_le.1 hbm.2).2],
        by linarith [(abs_le.1 hbp.2).2, (abs_le.1 hb0.2).1]⟩
    refine ⟨hdir_int, hbd_dir, hdct.congr fun k ↦ ?_⟩
    rw [integral_congr_ae (hq_ae k), integral_div, integral_sub (hbt k) hb0.1]
  intro g; rcases eq_or_ne g 0 with rfl | hne
  · have hae0 : (fun t ↦ TauCeti.rightDirDeriv (H t) x₀
        (((0 : E_fin).1 : ℝ → PhaseSpace n) t)) =ᵐ[μ] 0 :=
      AnisoOrliczSpace.coeFn_zero.mono fun _ ht ↦ by
        dsimp only; simp only [Pi.zero_apply] at ht ⊢
        rw [Submodule.coe_zero, ht, TauCeti.rightDirDeriv_zero_right]
    refine ⟨(integrable_zero _ _ μ).congr hae0.symm, ?_, fun _ ↦ (haux 0 (by simpa using hδ)).2.2⟩
    rw [integral_eq_zero_of_ae hae0, abs_zero, norm_zero, mul_zero]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hne
    set c := (δ / 2) / ‖g‖; have hc_pos : 0 < c := by positivity
    obtain ⟨hint_cg, hbd_cg, _⟩ := haux (c • g) (by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
        show c * ‖g‖ = δ / 2 by dsimp [c]; exact div_mul_cancel₀ _ hg_pos.ne']; linarith)
    have hae_eq : (fun t ↦ TauCeti.rightDirDeriv (H t) x₀ (g.1 t)) =ᵐ[μ]
        fun t ↦ c⁻¹ * TauCeti.rightDirDeriv (H t) x₀ ((c • g).1 t) :=
      (rightDirDeriv_H_smul_ae H x₀ g.1 hc_pos.le).mono fun _ ht ↦ by
        dsimp only at ht ⊢; rw [Submodule.coe_smul, ht, inv_mul_cancel_left₀ hc_pos.ne']
    refine ⟨(hint_cg.const_mul c⁻¹).congr hae_eq.symm, ?_, fun hg_lt ↦ (haux g hg_lt).2.2⟩
    rw [integral_congr_ae hae_eq, integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hc_pos)]
    exact (mul_le_mul_of_nonneg_left hbd_cg (inv_nonneg.2 hc_pos.le)).trans_eq
      (by dsimp [c]; field_simp [hδ.ne', hg_pos.ne']; ring)

/-- **Step 3 of `teominimoacciondual`**: uniform-in-$\epsilon$ modular bound
$\int_0^T G^\star(T v_\epsilon'(t))\,dt \le M_0$ for all minimizers $v_\epsilon$ of
$\chi_\epsilon$ and $\epsilon \in (0, r\Lambda)$. -/
theorem perturbation_step3_uniform_bound {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_conj_delta2 : MeasureTheory.SatisfiesRealAnisoDelta2 (MeasureTheory.realGConj G))
    [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hG_conj : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T Lam : ℝ} (hT : 0 < T) (hLam_pos : 0 < Lam)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (hcoerc : HamiltonianCoercive T n H) {r C_chi B_chi : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hC_chi : 0 < C_chi)
    (hchi_lb : ∀ eps ∈ Set.Ioo (0 : ℝ) (r * Lam),
      ∀ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
          (MeasureTheory.realGConj G) T,
        C_chi * ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v.1.derivOrlicz t) - B_chi ≤
          perturbedDualAction G T H eps v) :
    ∃ M₀ ≥ (0 : ℝ), ∀ eps ∈ Set.Ioo (0 : ℝ) (r * Lam),
      ∀ v_eps : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
          (MeasureTheory.realGConj G) T,
        (∀ w : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
            (MeasureTheory.realGConj G) T,
          perturbedDualAction G T H eps v_eps ≤ perturbedDualAction G T H eps w) →
        ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v_eps.1.derivOrlicz t) ≤ M₀ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T); have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hα_int : IntegrableOn α (Ioo 0 T) := (hamiltonianUpperBound_iff.1 hα).1
  let Hbar : PhaseSpace n → ℝ := fun x ↦ ∫ t in (0 : ℝ)..T, H t x
  have hH_const_int : ∀ x : PhaseSpace n, IntegrableOn (fun t ↦ H t x) (Ioo 0 T) := fun x ↦
    integrableOn_hamiltonian_comp_of_bdd hH hξ hα aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ le_rfl (a := ‖x‖))
  have hHbar_conv : ConvexOn ℝ univ Hbar := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [Hbar, intervalIntegral_eq_Ioo hT.le]
    exact (integral_mono_ae (hH_const_int _) (((hH_const_int x).const_mul a).add
      ((hH_const_int y).const_mul b)) ((caratheodoryConvexHamiltonian_iff.1 hH).2.mono
        fun _ ht ↦ ht.2 (mem_univ x) (mem_univ y) ha hb hab)).trans_eq
      (by simpa only [Pi.add_apply, integral_const_mul, smul_eq_mul] using
        integral_add ((hH_const_int x).const_mul a) ((hH_const_int y).const_mul b))⟩
  obtain ⟨x₀, hx₀_min⟩ := hHbar_conv.locallyLipschitz.continuous.exists_forall_le
    (by rw [← Metric.cobounded_eq_cocompact, ← hamiltonianCoercive_iff]; exact hcoerc :
      Tendsto Hbar (cocompact (PhaseSpace n)) atTop)
  let E_fin := anisoOrliczFiniteSubmodule (PhaseSpace n) G μ
  let const_raw : PhaseSpace n → AnisoOrliczSpace (PhaseSpace n) G μ := fun x ↦
    AnisoOrliczSpace.indicatorConst (φ := G) (μ := μ) MeasurableSet.univ (by simp) x
  have hconst_ae : ∀ x : PhaseSpace n, (const_raw x : ℝ → PhaseSpace n) =ᵐ[μ] fun _ ↦ x :=
    fun x ↦ coeFn_indicatorConst_univ (φ := G) (T := T) x
  have hconst_E : ∀ x : PhaseSpace n, const_raw x ∈ E_fin := fun x ↦
    mem_anisoOrliczFiniteSubmodule_of_memLp_top ((memLp_top_const x).ae_eq (hconst_ae x).symm)
  let const_E_lm : PhaseSpace n →ₗ[ℝ] E_fin :=
    { toFun := fun x ↦ ⟨const_raw x, hconst_E x⟩
      map_add' := fun x y ↦ Subtype.ext <| AnisoOrliczSpace.ext <| by
        filter_upwards [hconst_ae (x + y), AnisoOrliczSpace.coeFn_add (const_raw x) (const_raw y),
          hconst_ae x, hconst_ae y] with _ h1 h2 hx hy
        simp only [Pi.add_apply] at h2 ⊢; rw [Submodule.coe_add, h1, h2, hx, hy]
      map_smul' := fun c x ↦ Subtype.ext <| AnisoOrliczSpace.ext <| by
        filter_upwards [hconst_ae (c • x), AnisoOrliczSpace.coeFn_smul c (const_raw x),
          hconst_ae x] with _ h1 h2 hx
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 ⊢; rw [Submodule.coe_smul, h1, h2, hx] }
  let w₀ := const_raw x₀
  have hw₀_hull : w₀ ∈ orliczOpenHull G T Lam⁻¹ := by
    rw [mem_orliczOpenHull_iff, orliczFiniteSubspace_eq_anisoOrliczFiniteSubmodule]
    exact ⟨w₀, hconst_E x₀, by simpa [sub_self] using inv_pos.2 hLam_pos⟩
  obtain ⟨δ, hδ, _, _, M_G, _, hball_G⟩ :=
    integrableOn_of_mem_orliczOpenHull hT (inv_pos.2 hLam_pos) hw₀_hull
  have hint_xi_Lam := integrableOn_smul_of_delta2 hG_conj_delta2 ξ Lam⁻¹
  set M_H : ℝ := M_G + (∫ t in Ioo 0 T, |α t|) + ∫ t in Ioo 0 T, realGConj G (Lam⁻¹ • ξ t)
  have hG_fin := gConj_ne_top_of_isRealGFunction_realGConj hG.out hG_conj.out
  have hball_H : ∀ z : E_fin, z.1 ∈ ball w₀ δ →
      IntegrableOn (fun t ↦ H t (z.1 t)) (Ioo 0 T) ∧ |∫ t in Ioo 0 T, H t (z.1 t)| ≤ M_H :=
    fun z hz ↦ by
      obtain ⟨_, hint_Lam, _, hint_Lam_le⟩ := hball_G z.1 hz
      have hint_Lam' : IntegrableOn (fun t ↦ G (Lam • z.1 t)) (Ioo 0 T) := by simpa using hint_Lam
      have hint_inner : IntegrableOn (fun t ↦ ⟪ξ t, z.1 t⟫_ℝ) (Ioo 0 T) :=
        (AnisoOrliczSpace.integrable_inner hG_fin z.1 ξ).congr
          (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      have hae_bd : ∀ᵐ t ∂μ, ‖H t (z.1 t)‖ ≤ (|⟪ξ t, z.1 t⟫_ℝ| + G (Lam • z.1 t)) + |α t| ∧
          |H t (z.1 t)| ≤ (G (Lam • z.1 t) + |α t|) + realGConj G (Lam⁻¹ • ξ t) :=
        (ae_forall_hamiltonian_bounds hH hξ hα).mono fun t ht ↦ by
          obtain ⟨hlow, hup⟩ := ht (z.1 t)
          have hfy := hG.out.inner_le_add_gConj (Lam • (-(z.1 t))) (hG_fin (Lam⁻¹ • ξ t))
          rw [smul_neg, inner_neg_left, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            mul_inv_cancel₀ hLam_pos.ne', one_mul, real_inner_comm, hG.out.map_neg] at hfy
          have _ := hG.out.nonneg (Lam • z.1 t); have _ := hG_conj.out.nonneg (Lam⁻¹ • ξ t)
          rw [Real.norm_eq_abs]
          exact ⟨abs_le.2 ⟨by linarith [neg_abs_le ⟪ξ t, z.1 t⟫_ℝ, abs_nonneg (α t)],
              by linarith [abs_nonneg ⟪ξ t, z.1 t⟫_ℝ, le_abs_self (α t)]⟩,
            abs_le.2 ⟨by linarith [abs_nonneg (α t)], by linarith [le_abs_self (α t)]⟩⟩
      have hz_int : IntegrableOn (fun t ↦ H t (z.1 t)) (Ioo 0 T) :=
        ((hint_inner.abs.add hint_Lam').add hα_int.abs).mono'
          (aestronglyMeasurable_caratheodory_comp hH (AnisoOrliczSpace.aestronglyMeasurable z.1))
          (hae_bd.mono fun _ h ↦ by simpa only [Pi.add_apply] using h.1)
      have hint_mono := integral_mono_ae hz_int.abs ((hint_Lam'.add hα_int.abs).add hint_xi_Lam)
        (hae_bd.mono fun _ h ↦ by simpa only [Pi.add_apply] using h.2)
      have h1 := integral_add (hint_Lam'.add hα_int.abs) hint_xi_Lam
      have h2 := integral_add hint_Lam' hα_int.abs; simp only [Pi.add_apply] at hint_mono h1 h2
      exact ⟨hz_int, abs_integral_le_integral_abs.trans (by
        linarith [show ∫ t in Ioo 0 T, G (Lam • z.1 t) ≤ M_G by simpa using hint_Lam_le])⟩
  have hdir_bd := rightDirDeriv_H_integral_bound H hH x₀ hδ w₀ (hconst_ae x₀) hball_H
  let p : E_fin → ℝ := fun g ↦ ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ (g.1 t)
  have hp_hom : ∀ c : ℝ, 0 < c → ∀ g : E_fin, p (c • g) = c * p g := fun c hc g ↦ by
    change ∫ t in Ioo 0 T, TauCeti.rightDirDeriv (H t) x₀ ((c • g.1) t) = _
    rw [integral_congr_ae (rightDirDeriv_H_smul_ae H x₀ g.1 hc.le), integral_const_mul]
  have hp_add : ∀ g₁ g₂ : E_fin, p (g₁ + g₂) ≤ p g₁ + p g₂ := fun g₁ g₂ ↦
    (integral_mono_ae (hdir_bd (g₁ + g₂)).1 ((hdir_bd g₁).1.add (hdir_bd g₂).1)
      ((caratheodoryConvexHamiltonian_iff.1 hH).2.mp
        ((AnisoOrliczSpace.coeFn_add g₁.1 g₂.1).mono fun t ht_eq ht_conv ↦ by
          simp only [Pi.add_apply] at ht_eq ⊢
          change TauCeti.rightDirDeriv (H t) x₀ ((g₁.1 + g₂.1) t) ≤ _; rw [ht_eq]
          simpa only [TauCeti.rightDirDerivOn_univ] using TauCeti.rightDirDerivOn_add_le ht_conv
            (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩) (g₁.1 t) (g₂.1 t)))).trans_eq
      (integral_add (hdir_bd g₁).1 (hdir_bd g₂).1)
  have hp_const_nonneg : ∀ y : PhaseSpace n, 0 ≤ p (const_E_lm y) := fun y ↦ by
    set c : ℝ := (δ / 2) / (‖const_E_lm y‖ + 1); have hc_pos : 0 < c := by positivity
    have hcg_lt : ‖const_E_lm (c • y)‖ < δ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith [hδ, norm_nonneg (const_E_lm y)])
    refine nonneg_of_mul_nonneg_right (((hp_hom c hc_pos (const_E_lm y)).symm.trans
      (congrArg p (map_smul const_E_lm c y).symm)) ▸ ge_of_tendsto
      ((hdir_bd (const_E_lm (c • y))).2.2 hcg_lt) (Eventually.of_forall fun k ↦ ?_)) hc_pos
    have hae1 : (fun t ↦ H t ((w₀ + ((k : ℝ) + 1)⁻¹ • (const_E_lm (c • y)).1) t)) =ᵐ[μ]
        fun t ↦ H t (x₀ + ((k : ℝ) + 1)⁻¹ • (c • y)) :=
      (hconst_ae x₀).mp ((AnisoOrliczSpace.coeFn_add w₀ _).mp
        ((AnisoOrliczSpace.coeFn_smul (((k : ℝ) + 1)⁻¹) (const_E_lm (c • y)).1).mp
          ((hconst_ae (c • y)).mono fun _ hcy hsm hadd h0 ↦ by
            change H _ ((w₀ + _) _) = _; rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, h0]
            change H _ (x₀ + _ • (const_raw (c • y) : ℝ → PhaseSpace n) _) = _; rw [hcy])))
    have hae0 : (fun t ↦ H t (w₀ t)) =ᵐ[μ] fun t ↦ H t x₀ :=
      (hconst_ae x₀).mono fun _ ht ↦ by dsimp only; rw [ht]
    rw [integral_congr_ae hae1, integral_congr_ae hae0,
      ← intervalIntegral_eq_Ioo hT.le, ← intervalIntegral_eq_Ioo hT.le]
    exact div_nonneg (sub_nonneg.2 (hx₀_min _)) (by positivity)
  obtain ⟨Λ_lin, hΛ_ext, hΛ_le⟩ :=
    exists_extension_of_le_sublinear { domain := LinearMap.range const_E_lm, toFun := 0 }
      p hp_hom hp_add (by rintro ⟨_, y, rfl⟩; exact hp_const_nonneg y)
  have hΛ_bd : ∀ g : E_fin, ‖Λ_lin g‖ ≤ (4 * M_H / δ) * ‖g‖ := fun g ↦ by
    have hbd : ∀ g' : E_fin, Λ_lin g' ≤ (4 * M_H / δ) * ‖g'‖ := fun g' ↦
      (hΛ_le g').trans ((le_abs_self _).trans (hdir_bd g').2.1)
    have hneg := hbd (-g); rw [map_neg, norm_neg] at hneg
    rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, hbd g⟩
  let Λ : StrongDual ℝ E_fin := Λ_lin.mkContinuous (4 * M_H / δ) hΛ_bd
  obtain ⟨η, _, hη_rep⟩ :=
    exists_anisoOrlicz_realGConj_rep_strongDual_Ioo (φ := G) hG.out hG_conj.out Λ
  have hη_mean : ∫ t in Ioo 0 T, η t = 0 := ext_inner_right ℝ fun y ↦ by
    have h0 : Λ ⟨const_raw y, hconst_E y⟩ = 0 := hΛ_ext ⟨const_E_lm y, y, rfl⟩
    have h0_eq : (fun t ↦ ⟪η t, const_raw y t⟫_ℝ) =ᵐ[μ] fun t ↦ ⟪η t, y⟫_ℝ :=
      (hconst_ae y).mono fun _ ht ↦ by dsimp only; rw [ht]
    rw [hη_rep (const_raw y) (hconst_E y), integral_congr_ae h0_eq] at h0
    dsimp only [μ] at h0; rw [integral_inner_const] at h0; rw [h0, inner_zero_left]
  let w := antiderivPeriodic (realGConj G) hT η hη_mean
  have hη_sub_y : ∀ y : PhaseSpace n, ∀ᵐ t ∂μ, ⟪η t, y⟫_ℝ ≤ TauCeti.rightDirDeriv (H t) x₀ y :=
    fun y ↦ by
      have hint_dir : Integrable (fun t ↦ TauCeti.rightDirDeriv (H t) x₀ y) μ :=
        (hdir_bd ⟨const_raw y, hconst_E y⟩).1.congr
          ((hconst_ae y).mono fun _ ht ↦ by dsimp only; rw [ht])
      have hint_eta := inner_const_integrable η y
      refine (ae_nonneg_of_forall_setIntegral_nonneg (hint_dir.sub hint_eta) fun s hs _ ↦ ?_).mono
        fun _ ht ↦ sub_nonneg.1 ht
      obtain ⟨g_s, hgs_E, hgs_ae⟩ := indicatorConst_mem_E G (T := T) hs y
      have h_ind : ∀ (F : ℝ → PhaseSpace n → ℝ), (∀ t, F t 0 = 0) →
          ∫ t in Ioo 0 T, F t (g_s t) = ∫ t in s, F t y ∂μ := fun F hF0 ↦ by
        rw [← integral_indicator hs]; exact integral_congr_ae (hgs_ae.mono fun t ht ↦ by
          dsimp only; rw [ht]; by_cases hts : t ∈ s <;> simp [hts, hF0])
      have hΛ_ineq := (hη_rep g_s hgs_E).symm.trans_le (hΛ_le ⟨g_s, hgs_E⟩)
      dsimp only [p] at hΛ_ineq
      rw [h_ind (fun t z ↦ ⟪η t, z⟫_ℝ) (fun _ ↦ inner_zero_right _),
        h_ind (fun t z ↦ TauCeti.rightDirDeriv (H t) x₀ z)
          (fun _ ↦ TauCeti.rightDirDeriv_zero_right _ _)] at hΛ_ineq
      change 0 ≤ ∫ t in s, (TauCeti.rightDirDeriv (H t) x₀ y - ⟪η t, y⟫_ℝ) ∂μ
      rw [integral_sub hint_dir.integrableOn hint_eta.integrableOn]; linarith
  have hη_sub : ∀ᵐ t ∂μ, η t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
      (fun x ↦ (H t x : EReal)) x₀ := by
    let q := TopologicalSpace.denseSeq (PhaseSpace n)
    filter_upwards [(caratheodoryConvexHamiltonian_iff.1 hH).2,
      ae_all_iff.2 fun m ↦ hη_sub_y (q m)] with t ht_conv ht_q
    rw [mem_subdifferential_iff_forall_le_rightDirDeriv ht_conv]; intro y
    obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.1
      ((TopologicalSpace.denseRange_denseSeq (PhaseSpace n)).closure_range ▸ mem_univ y)
    have hcont : Tendsto (fun k ↦ TauCeti.rightDirDeriv (H t) x₀ (s k)) atTop
        (𝓝 (TauCeti.rightDirDeriv (H t) x₀ y)) := by
      have hc := (TauCeti.continuous_rightDirDerivOn (x := x₀) ht_conv (by simp)
        ht_conv.locallyLipschitz.continuous.continuousAt).continuousAt.tendsto.comp hs_lim
      simp only [Function.comp_def, TauCeti.rightDirDerivOn_univ] at hc
      exact hc
    have hlhs : Tendsto (fun k ↦ ⟪η t, s k⟫_ℝ) atTop (𝓝 ⟪η t, y⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hs_lim
    exact le_of_tendsto_of_tendsto hlhs hcont (Eventually.of_forall fun k ↦ by
      obtain ⟨m, hm⟩ := hs_mem k; simpa only [← hm] using ht_q m)
  have h_eta_conj_ae : ∀ᵐ t ∂μ,
      hamiltonianConjEReal H t (η t) ≠ ⊤ ∧ hamiltonianConj H t (η t) = ⟪x₀, η t⟫_ℝ - H t x₀ :=
    hη_sub.mono fun t ht_sub ↦ by
      have heq :=
        TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (PhaseSpace n)) ht_sub
      rw [← gConj_apply, ← hamiltonianConjEReal_apply, innerₗ_apply_apply, ← EReal.coe_sub] at heq
      exact ⟨by rw [heq]; exact EReal.coe_ne_top _, by rw [hamiltonianConj_apply, heq]; rfl⟩
  have h_in_int : IntegrableOn (fun t ↦ ⟪x₀, η t⟫_ℝ) (Ioo 0 T) :=
    (inner_const_integrable η x₀).congr (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  set Q_w : ℝ :=
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ⟪symplecticJ n (w.1.derivOrlicz t), w.1 t⟫_ℝ) - Hbar x₀
  set M₀ : ℝ := max ((Q_w + C_chi * T * B_chi) / C_chi) 0
  refine ⟨M₀, le_max_right _ _, fun eps heps v_eps hv_min ↦ ?_⟩
  obtain ⟨_, _, hH_eps, hint_xi, _, hae_conj⟩ :=
    perturbed_bounds_of_eps hG_conj_delta2 hLam_pos hH hξ hα hr heps
  have hw_der : w.1.derivOrlicz = η := antiderivPeriodic_derivOrlicz _ _ _ _
  have hint_w_conj := integrableOn_perturbedConj_deriv hG_conj_delta2 hH_eps hint_xi hα_int
    (hae_conj.mono fun t ht y ↦ ⟨(ht.1 y).2.1, (ht.1 y).2.2⟩) w.1.derivOrlicz
  have hw_conj_le :
      ∫ t in (0 : ℝ)..T, hamiltonianConj (perturbedHamiltonian G eps H) t (w.1.derivOrlicz t) ≤
        -Hbar x₀ := by
    rw [intervalIntegral_eq_Ioo hT.le, hw_der]
    have h_eq : ∫ t in Ioo 0 T, (⟪x₀, η t⟫_ℝ - H t x₀) = -Hbar x₀ := by
      rw [integral_sub h_in_int (hH_const_int x₀),
        integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _),
        integral_inner_const, hη_mean, inner_zero_left, zero_sub]
      dsimp only [Hbar]; rw [intervalIntegral_eq_Ioo hT.le]
    rw [← h_eq]
    exact integral_mono_ae (by rwa [hw_der] at hint_w_conj) (h_in_int.sub (hH_const_int x₀))
      (h_eta_conj_ae.mono fun t ⟨hne, hval⟩ ↦ ((hamiltonianConj_le_of_le_of_ne_top (fun x ↦ by
        rw [perturbedHamiltonian_apply]; exact le_add_of_nonneg_right (hG.out.nonneg _))
        hne).2).trans_eq hval)
  have hw_act : perturbedDualAction G T H eps w ≤ Q_w := by
    rw [perturbedDualAction_eq hT H eps w hint_w_conj]; dsimp only [Q_w]; linarith
  have hchi_v := (hchi_lb eps heps v_eps).trans ((hv_min w).trans hw_act)
  rw [mul_intervalIntegral_sub_const ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
    (integrableOn_smul_of_delta2 hG_conj_delta2 v_eps.1.derivOrlicz T))] at hchi_v
  exact ((le_div_iff₀ hC_chi).2 (by linarith)).trans (le_max_left _ _)

end Step3UniformBound

section Step4UBound

private lemma sub_grad_mem_subdifferential_of_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ x z : E}
    (hf₁ : HasFDerivAt f₁ (InnerProductSpace.toDual ℝ E g₁) x) (hf₂ : ConvexOn ℝ univ f₂)
    (hz : z ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f₁ y + f₂ y : EReal)) x) :
    z - g₁ ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f₂ y : EReal)) x := by
  rw [mem_subdifferential_iff_forall_le_rightDirDeriv hf₂]; intro y
  have hline : HasDerivAt (fun t : ℝ ↦ f₁ (x + t • y)) ⟪g₁, y⟫_ℝ 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    have hc := (by simpa only [zero_smul, add_zero] using hf₁ : HasFDerivAt f₁
      (InnerProductSpace.toDual ℝ E g₁) (x + (0 : ℝ) • y)).comp_hasDerivAt 0 hg
    rwa [InnerProductSpace.toDual_apply_apply] at hc
  have hlim1 : Tendsto (fun k : ℕ ↦ (f₁ (x + ((k : ℝ) + 1)⁻¹ • y) - f₁ x) / ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 ⟪g₁, y⟫_ℝ) :=
    ((hasDerivAt_iff_tendsto_slope.1 hline).comp (tendsto_nat_inv_succ.mono_right
      (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht))).congr fun k ↦ by
      simp only [Function.comp_apply, slope_def_field, zero_smul, add_zero, sub_zero]
  have hlim2 := rightDirDeriv_H_tendsto_nat (fun _ w ↦ f₂ w) x 0 hf₂ y
  have hlim_sum := ge_of_tendsto (hlim1.add hlim2) (Eventually.of_forall fun k ↦ by
    have hadd := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hz (x + ((k : ℝ) + 1)⁻¹ • y)
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at hadd
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hadd
    rw [← add_div, le_div_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]; linarith)
  rw [inner_sub_left]; linarith

/-- **Step 4 of `teominimoacciondual`**: uniform-in-$\epsilon$ a priori bounds on $v_\epsilon$,
$v_\epsilon'$, $u_\epsilon'$, $\tilde{u}_\epsilon$, $\bar{u}_\epsilon$, and
$\|u_\epsilon\|_{W^{1, G}_T}$, together with the decomposed subdifferential inclusion
$v_\epsilon'(t) - \epsilon \nabla G(\epsilon u_\epsilon(t)) \in \partial \mathcal{H}(t,
u_\epsilon(t))$. -/
theorem perturbation_step4_u_bound {n : ℕ} {G : PhaseSpace n → ℝ}
    (hG_diff : Differentiable ℝ G)
    (hG_conj_delta2 : MeasureTheory.SatisfiesRealAnisoDelta2 (MeasureTheory.realGConj G))
    (hG_conj_semi : IsSemiSymplecticGFunction (MeasureTheory.realGConj G))
    [hG : Fact (MeasureTheory.IsRealGFunction G)]
    [hG_conj : Fact (MeasureTheory.IsRealGFunction (MeasureTheory.realGConj G))]
    {T Lam C₁ C₂ : ℝ} (hT : 0 < T) (hC₁ : 0 < C₁)
    (hinec16 : ∀ v : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
        (MeasureTheory.realGConj G) T,
      -(C₁ * ∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v.1.derivOrlicz t)) - C₂ ≤
        ∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v.1.derivOrlicz t), v.1 t⟫_ℝ)
    {H : ℝ → PhaseSpace n → ℝ} (hH : CaratheodoryConvexHamiltonian T n H)
    {ξ : MeasureTheory.AnisoOrliczSpace (PhaseSpace n) (MeasureTheory.realGConj G)
      (MeasureTheory.volume.restrict (Set.Ioo 0 T))}
    (hξ : HamiltonianLowerBound G T H ξ) {α : ℝ → ℝ} (hα : HamiltonianUpperBound G T H Lam α)
    (hcoerc : HamiltonianCoercive T n H) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ B_v B_v' B_u B_tilde B_mean B_sob : ℝ,
      0 ≤ B_v ∧ 0 ≤ B_v' ∧ 0 ≤ B_u ∧ 0 ≤ B_tilde ∧ 0 ≤ B_mean ∧ 0 ≤ B_sob ∧
      ∀ eps > (0 : ℝ),
        ∀ v_eps : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n)
            (MeasureTheory.realGConj G) T,
          ∀ u_eps : MeasureTheory.AnisoOrliczSobolevPeriodic (PhaseSpace n) G T,
            v_eps.1 ∈ MeasureTheory.AnisoOrliczSobolevPeriodicZero (PhaseSpace n)
              (MeasureTheory.realGConj G) T →
            ((fun t ↦ u_eps.1.derivOrlicz t) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 T)]
              fun t ↦ symplecticJ n (v_eps.1.derivOrlicz t)) →
            (∀ t ∈ Set.Icc 0 T,
              symplecticJ n (v_eps.1 t) = MeasureTheory.intervalOscillation T u_eps.1 t) →
            (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
              v_eps.1.derivOrlicz t ∈ TauCeti.subdifferential (innerₗ (PhaseSpace n))
                (fun x ↦ (perturbedHamiltonian G eps H t x : EReal)) (u_eps.1 t)) →
            (∫ t in (0 : ℝ)..T, MeasureTheory.realGConj G (T • v_eps.1.derivOrlicz t) ≤ M₀) →
            (‖v_eps.1‖ ≤ B_v ∧ ‖v_eps.1.derivOrlicz‖ ≤ B_v' ∧ ‖u_eps.1.derivOrlicz‖ ≤ B_u ∧
              (∀ t ∈ Set.Icc 0 T, ‖MeasureTheory.intervalOscillation T u_eps.1 t‖ ≤ B_tilde) ∧
              ‖MeasureTheory.intervalMean T u_eps.1‖ ≤ B_mean ∧ ‖u_eps.1‖ ≤ B_sob ∧
              ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T)),
                v_eps.1.derivOrlicz t - eps • gradient G (eps • u_eps.1 t) ∈
                  TauCeti.subdifferential (innerₗ (PhaseSpace n))
                    (fun x ↦ (H t x : EReal)) (u_eps.1 t)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T); have _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  set B_v' : ℝ := T⁻¹ * (M₀ + 1)
  obtain ⟨C_z, hC_z_pos, hz_equiv⟩ :=
    anisoOrliczSobolevPeriodicZero_norm_equiv (E := PhaseSpace n) (φ := realGConj G) hT
  set B_v : ℝ := C_z * B_v'
  have hrr : realGConj (realGConj G) = G := realGConj_realGConj_eq hG.out hG_conj.out
  have _ : Fact (IsRealGFunction (realGConj (realGConj G))) := ⟨by rw [hrr]; exact hG.out⟩
  have hG_conj_semi' := isSemiSymplecticGFunction_iff.1 hG_conj_semi
  obtain ⟨K_emb, hK_emb, C_emb, hC_emb, _, hsym_bd⟩ :=
    MeasureTheory.symplecticEmbedding_norm_le hG_conj_semi' hT
  set B_u : ℝ := K_emb * (C_emb * T + 1) * B_v'
  obtain ⟨C_sup, hC_sup, hsup_bd⟩ :=
    AnisoOrliczSobolev.norm_apply_le (E := PhaseSpace n) (φ := realGConj G) hT
  set B_tilde : ℝ := C_sup * B_v
  have hint_H0 : IntegrableOn (fun t ↦ H t 0) (Ioo 0 T) :=
    integrableOn_hamiltonian_comp_of_bdd hH hξ hα aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ le_rfl (a := ‖(0 : PhaseSpace n)‖))
  obtain ⟨B_G0, hB_G0⟩ := hG.out.bddAbove_closedBall (0 : PhaseSpace n) (|Lam| * B_tilde)
  have hα_int : IntegrableOn α (Ioo 0 T) := (hamiltonianUpperBound_iff.1 hα).1
  set C_mid : ℝ := (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..T, H t 0) + (C₁ * M₀ + C₂) +
    T * max B_G0 0 + ∫ t in (0 : ℝ)..T, α t)
  obtain ⟨R_mid, -, hR_mid⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : PhaseSpace n)).eventually_iff.mp
      ((hamiltonianCoercive_iff.1 hcoerc).eventually (eventually_gt_atTop C_mid))
  set B_mean : ℝ := 2 * max R_mid 0
  obtain ⟨C_sob, hC_sob, hsob_equiv⟩ := periodicSobolev_norm_equiv (E := PhaseSpace n) (φ := G) hT
  set B_sob : ℝ := C_sob * (B_mean + B_u)
  refine ⟨B_v, B_v', B_u, B_tilde, B_mean, B_sob, (by positivity), (by positivity),
    (by positivity), (by positivity), (by positivity), (by positivity),
    fun eps _ v_eps u_eps hv_zero hu_der hosc hv'_sub hM₀_le ↦ ?_⟩
  have hv'_bd := norm_deriv_le_of_integral_le hG_conj_delta2 hT v_eps hM₀_le
  have hv_bd : ‖v_eps.1‖ ≤ B_v :=
    (hz_equiv v_eps.1 hv_zero).2.trans (mul_le_mul_of_nonneg_left hv'_bd hC_z_pos.le)
  have hu'_bd : ‖u_eps.1.derivOrlicz‖ ≤ B_u := by
    let emb := symplecticEmbedding hG_conj_semi' hT v_eps.1.derivOrlicz
    rw [AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_congr_ae (hu_der.trans
      ((symplecticEmbedding_apply hG_conj_semi' hT v_eps.1.derivOrlicz).symm.mono fun t ht ↦ by
        simpa only [symplecticJ_apply] using ht)),
      congrArg (fun φ ↦ anisoLuxemburgNorm φ (emb : ℝ → PhaseSpace n) μ) hrr.symm,
      ← AnisoOrliczSpace.norm_def]
    exact (hsym_bd v_eps.1.derivOrlicz).trans (mul_le_mul_of_nonneg_left hv'_bd (by positivity))
  have hosc_bd : ∀ t ∈ Icc 0 T, ‖intervalOscillation T u_eps.1 t‖ ≤ B_tilde := fun t ht ↦ by
    rw [← hosc t ht, symplecticJ_apply, (MeasureTheory.symplecticJ n).norm_map]
    exact (hsup_bd v_eps.1 ht).trans (mul_le_mul_of_nonneg_left hv_bd hC_sup.le)
  have hsub_dec : ∀ᵐ t ∂μ, v_eps.1.derivOrlicz t - eps • gradient G (eps • u_eps.1 t) ∈
      TauCeti.subdifferential (innerₗ (PhaseSpace n)) (fun x ↦ (H t x : EReal)) (u_eps.1 t) := by
    filter_upwards [(caratheodoryConvexHamiltonian_iff.1 hH).2, hv'_sub] with t ht_conv ht_sub
    have hf₁ : HasFDerivAt (fun x : PhaseSpace n ↦ G (eps • x))
        (InnerProductSpace.toDual ℝ (PhaseSpace n) (eps • gradient G (eps • u_eps.1 t)))
        (u_eps.1 t) :=
      ((hG_diff (eps • u_eps.1 t)).hasGradientAt.hasFDerivAt.comp (u_eps.1 t)
        ((hasFDerivAt_id (u_eps.1 t)).const_smul eps)).congr_fderiv (by ext v; simp)
    exact sub_grad_mem_subdifferential_of_add hf₁ ht_conv
      ((show (fun x ↦ (perturbedHamiltonian G eps H t x : EReal)) =
          fun x ↦ (G (eps • x) : EReal) + (H t x : EReal) from
        funext fun x ↦ by rw [perturbedHamiltonian_apply, add_comm, EReal.coe_add]) ▸ ht_sub)
  have hmean_bd : ‖intervalMean T u_eps.1‖ ≤ B_mean := by
    let u_bar := intervalMean T u_eps.1
    obtain ⟨M_u, hM_u⟩ := isCompact_Icc.bddAbove_image u_eps.1.continuous.continuousOn.norm
    have hint_vu : Integrable (fun t ↦ ⟪v_eps.1.derivOrlicz t, u_eps.1 t⟫_ℝ) μ :=
      ((aniso_integrable v_eps.1.derivOrlicz).norm.const_mul (max M_u 0)).mono'
        ((continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
          ((AnisoOrliczSpace.aestronglyMeasurable v_eps.1.derivOrlicz).prodMk
            u_eps.1.continuous.aestronglyMeasurable))
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, mul_comm]; exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hM_u ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans
              (le_max_left _ _)) (norm_nonneg _)))
    have hint_vu_le : ∫ t in (0 : ℝ)..T, ⟪v_eps.1.derivOrlicz t, u_eps.1 t⟫_ℝ ≤ C₁ * M₀ + C₂ := by
      have hint_eq : ∫ t in (0 : ℝ)..T, ⟪v_eps.1.derivOrlicz t, u_eps.1 t⟫_ℝ =
          -(∫ t in (0 : ℝ)..T, ⟪symplecticJ n (v_eps.1.derivOrlicz t), v_eps.1 t⟫_ℝ) := by
        have hcongr : EqOn (fun t ↦ ⟪v_eps.1.derivOrlicz t, u_eps.1 t⟫_ℝ)
            (fun t ↦ -⟪symplecticJ n (v_eps.1.derivOrlicz t), v_eps.1 t⟫_ℝ +
              ⟪v_eps.1.derivOrlicz t, u_bar⟫_ℝ) (uIcc 0 T) := fun t ht ↦ by
          have hsub : u_eps.1 t - u_bar = symplecticJ n (v_eps.1 t) := by
            rw [← intervalOscillation_apply]; exact (hosc t (uIcc_of_le hT.le ▸ ht)).symm
          dsimp only; rw [eq_add_of_sub_eq hsub, inner_add_right,
            real_inner_comm (y := v_eps.1.derivOrlicz t), inner_symplecticJ_comm_neg n]
        have hadd := intervalIntegral.integral_add
          (intervalIntegrable_inner_symplecticJ hT.le v_eps.1.derivOrlicz v_eps.1.continuous).neg
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
            (inner_const_integrable v_eps.1.derivOrlicz u_bar))
        simp only [Pi.neg_apply] at hadd
        rw [intervalIntegral.integral_congr hcongr, hadd, intervalIntegral.integral_neg,
          integral_inner_const_eq_zero hT v_eps u_bar, add_zero]
      linarith [hinec16 v_eps, mul_le_mul_of_nonneg_left hM₀_le hC₁.le]
    have hpt_mid : ∀ᵐ t ∂μ, H t ((1 / 2 : ℝ) • u_bar) ≤
        (1 / 2 : ℝ) * ((H t 0 + ⟪v_eps.1.derivOrlicz t, u_eps.1 t⟫_ℝ) + (max B_G0 0 + α t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, (caratheodoryConvexHamiltonian_iff.1 hH).2,
        ae_forall_hamiltonian_bounds hH hξ hα, hsub_dec] with t ht ht_conv ht_bd ht_z
      have hcv := ht_conv.2 (mem_univ (u_eps.1 t)) (mem_univ (-intervalOscillation T u_eps.1 t))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • u_eps.1 t + (1 / 2 : ℝ) • (-intervalOscillation T u_eps.1 t) =
          (1 / 2 : ℝ) • u_bar by rw [intervalOscillation_apply, smul_neg, smul_sub]; abel,
        smul_eq_mul, smul_eq_mul] at hcv
      have htan := TauCeti.add_le_of_mem_subdifferential (innerₗ (PhaseSpace n)) ht_z 0
      rw [zero_sub, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_neg_left,
        inner_sub_right, real_inner_comm (y := u_eps.1 t),
        real_inner_comm (y := u_eps.1 t)] at htan
      have hgrad_nn : 0 ≤ ⟪eps • gradient G (eps • u_eps.1 t), u_eps.1 t⟫_ℝ := by
        rw [real_inner_smul_left, ← real_inner_smul_right]
        exact hG.out.inner_gradient_nonneg (hG_diff (eps • u_eps.1 t))
      have hG_osc : G (Lam • (-intervalOscillation T u_eps.1 t)) ≤ max B_G0 0 :=
        (hB_G0 (mem_image_of_mem G (mem_closedBall.2 (by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, norm_neg]
          exact mul_le_mul_of_nonneg_left (hosc_bd t (Ioo_subset_Icc_self ht))
            (abs_nonneg Lam))))).trans (le_max_left _ _)
      linarith [(ht_bd (-intervalOscillation T u_eps.1 t)).2]
    have hmid_le : ∫ t in (0 : ℝ)..T, H t ((1 / 2 : ℝ) • u_bar) ≤ C_mid := by
      have hcg : IntegrableOn (fun _ : ℝ ↦ max B_G0 0) (Ioo 0 T) :=
        integrableOn_const (hs := by simp)
      have hint_mono := integral_mono_ae (integrableOn_hamiltonian_comp_of_bdd hH hξ hα
        aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ le_rfl))
        (((hint_H0.add hint_vu).add (hcg.add hα_int)).const_mul _) hpt_mid
      have ha1 := integral_add (hint_H0.add hint_vu) (hcg.add hα_int)
      have ha2 := integral_add hint_H0 hint_vu; have ha3 := integral_add hcg hα_int
      rw [integral_const_mul] at hint_mono; simp only [Pi.add_apply] at hint_mono ha1 ha2 ha3
      rw [integral_const, smul_eq_mul,
        show μ.real univ = T by simp [μ, Measure.real, hT.le]] at ha3
      rw [intervalIntegral_eq_Ioo hT.le] at hint_vu_le ⊢
      dsimp only [C_mid]; simp_rw [intervalIntegral_eq_Ioo hT.le]; linarith
    have hball_mem : (1 / 2 : ℝ) • u_bar ∈ closedBall (0 : PhaseSpace n) R_mid :=
      by_contra fun hnot ↦ absurd (hR_mid hnot) (not_lt.2 hmid_le)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hball_mem
    dsimp only [B_mean]; linarith [hball_mem.trans (le_max_left R_mid 0)]
  exact ⟨hv_bd, hv'_bd, hu'_bd, hosc_bd, hmean_bd, (hsob_equiv u_eps).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add hmean_bd hu'_bd) hC_sob.le), hsub_dec⟩

end Step4UBound

end

end Papers.arxiv_2608_19289
