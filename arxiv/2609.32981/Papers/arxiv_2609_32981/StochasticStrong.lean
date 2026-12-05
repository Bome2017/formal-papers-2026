module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.StronglyMonotone
public import Papers.arxiv_2609_32981.StochasticMonotone

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.Holder

/-!
# Stochastic OPCGM: Strongly Monotone Rates and Positive-Variance Witness

This module formalizes the strongly monotone half of Section 8 (`\label{sec:stochastic}`:
Algorithm 4 `\label{alg:stochastic}` and Theorem 8.1 `\label{thm:stochastic}`) of *Primal Methods
for Constrained Variational Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower Bounds*
(`arXiv:2609.32981`, compiled source `main_5.tex`).

## Main declarations

* `algStochStrongAvg`:
  linearly weighted stochastic iterate average
  $\bar{x}_T(\omega) = \frac{2}{T(T-1)} \sum_{t=1}^{T-1} t\, x_t(\omega)$.
* `thm_stochastic_strong`:
  combined expected $\mathcal{O}(1/T)$ variational inequality optimality gap, expected last-iterate
  squared distance to $x^*$ (under the exterior VI condition
  $0 \le \langle F(x^*), z - x^* \rangle$ on $\overline{B}(0, R)$), and expected last-iterate /
  averaged-iterate constraint violation rates (when $0 \in \mathcal{C}$) for canonical parameters
  $\alpha = M / D$ (deriving $\alpha \ge 2\mu$ from oracle unbiasedness `hunb` on
  $\overline{B}(0, R)$), $R = 2D + 4M/\alpha$, $\eta_t = 1/(\mu(t+1))$, decaying QP precision
  `epsQP t ≤ c_eps / (t + 1)^2`, and constant batch size $b \ge 48\sigma^2 / \bar V^2$.
* `thm_stochastic_strong_chung`:
  infinite-horizon $\mathcal{O}(1/T)$ expected squared-distance rate derived from primitive
  mini-batch oracle assumptions via `ProbabilityTheory.chung_rate_harmonic_bigO`.
* `stochastic_strong_unitDisk_witness`:
  non-degenerate 2D strongly monotone stochastic witness with genuine noise (`sigma = 1 > 0`).

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:stochastic}`:
* Algorithm 4 (`\label{alg:stochastic}`, strongly monotone averaging): `algStochStrongAvg`.
* Theorem 8.1 (`\label{thm:stochastic}`, strongly monotone case, lines 841, 883–894):
  `thm_stochastic_strong`, `thm_stochastic_strong_chung`, `stochastic_strong_unitDisk_witness`.

## Formalization Notes

See `Papers.«arxiv-2609.32981».StochasticErrata` for the four compiling counterexamples covering
constant QP precision, the $1 - 1/(2(t+1))$ recursion factor, global boundedness of unbiased
strongly monotone oracles, and infeasible safeguard boundary lock when $0 \notin \mathcal{C}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2609_32981

/-! ### Linearly Weighted Stochastic Averaged Iterate -/

section WeightedAverage

variable {Ω : Type*} {d : ℕ}

/-- Linearly weighted stochastic averaged iterate
$\bar{x}_T(\omega) = \frac{2}{T(T-1)}\sum_{t=1}^{T-1} t\, x_t(\omega)$ for strongly monotone
Stochastic OPCGM. -/
def algStochStrongAvg (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  algStrongAvg T (fun t ↦ x t ω)

/-- Definitional unfolding of `algStochStrongAvg` in terms of `Finset.Ico 1 T`. -/
theorem algStochStrongAvg_def (T : ℕ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    algStochStrongAvg T x ω =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) • ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t ω := rfl

@[simp, grind =] theorem algStochStrongAvg_apply (T : ℕ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    algStochStrongAvg T x ω = algStrongAvg T (fun t ↦ x t ω) := rfl

private lemma sum_Ico_one_natCast_stoch (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  have h0 : ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = ∑ t ∈ Finset.range T, (t : ℝ) := by
    rw [show Finset.range T = insert 0 (Finset.Ico 1 T) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have hnat : 2 * ∑ t ∈ Finset.range T, t = T * (T - 1) := by
    rw [Finset.sum_range_id]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self T).two_dvd
  have heq : (2 : ℝ) * ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
    have := congr_arg (Nat.cast (R := ℝ)) hnat; push_cast [hT] at this; exact this
  rw [h0]; linarith

private lemma algStochStrongAvg_sub_eq {T : ℕ} (hT : 2 ≤ T)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) :
    algStochStrongAvg T x ω - z =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) • ∑ t ∈ Finset.range T, (t : ℝ) • (x t ω - z) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  have hw_sum : (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = 1 := by
    rw [sum_Ico_one_natCast_stoch T (by omega)]; field_simp [hT_pos.ne', hTm1_pos.ne']
  rw [algStochStrongAvg_def, show ∑ t ∈ Finset.range T, (t : ℝ) • (x t ω - z) =
      ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • (x t ω - z) by
    rw [show Finset.range T = insert 0 (Finset.Ico 1 T) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_smul, zero_add]]
  have hz : z = (2 / ((T : ℝ) * ((T : ℝ) - 1))) • (∑ t ∈ Finset.Ico 1 T, (t : ℝ)) • z := by
    rw [smul_smul, hw_sum, one_smul]
  conv_lhs => rhs; rw [hz]
  rw [← smul_sub, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun t _ ↦ by rw [smul_sub])

private lemma convexOn_algStochStrongAvg_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {T : ℕ} (hT : 2 ≤ T)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    f (algStochStrongAvg T x ω) ≤
      ∑ t ∈ Finset.Ico 1 T, (2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * f (x t ω) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  let w : ℕ → ℝ := fun t ↦ 2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))
  have hw_sum : ∑ t ∈ Finset.Ico 1 T, w t = 1 := by
    rw [show ∑ t ∈ Finset.Ico 1 T, w t =
        (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.Ico 1 T, (t : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [w]; ring,
      sum_Ico_one_natCast_stoch T (by omega)]; field_simp [hT_pos.ne', hTm1_pos.ne']
  rw [show algStochStrongAvg T x ω = ∑ t ∈ Finset.Ico 1 T, w t • x t ω by
    rw [algStochStrongAvg_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]; dsimp only [w]; ring_nf]
  simpa only [smul_eq_mul] using
    hf.map_sum_le (fun t _ ↦ by positivity) hw_sum (fun _ _ ↦ mem_univ _) (p := fun t ↦ x t ω)

end WeightedAverage

/-! ### Repaired Strongly Monotone Stochastic Optimality, Distance, and Feasibility Rates -/

section StronglyMonotoneRates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m b : ℕ}

private theorem stoch_strong_opt
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R D Lg lg mu alpha V_exp_sq c_eps : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hDR : D ≤ R) (halpha : 2 * mu ≤ alpha)
    (heta : ∀ t < T, eta t = 1 / (mu * ((t : ℝ) + 1)))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t < T, epsQP t ≤ c_eps / ((t : ℝ) + 1) ^ 2)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hdelta_md : IsMartingaleDifference
      (fun t ω ↦ if t < T then Fbar t ω - F (x t ω) else 0) ℱ μ)
    (hdelta_L2 : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ)
    (hV_nn : 0 ≤ V_exp_sq) (hv_int : ∀ t < T, Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ)
    (hv_exp : ∀ t < T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ V_exp_sq)
    (hT : 2 ≤ T) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ feasibleSet g) :
    ∫ ω, ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ ∂μ ≤
      (V_exp_sq / mu + 4 * R * Real.sqrt c_eps) / ((T : ℝ) - 1) := by
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hzR : ‖z‖ ≤ R := (hg.norm_le_D hz).trans hDR
  have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzR
  obtain ⟨zStar, hzStar⟩ := hg.nonempty
  have hdiff_L2 : ∀ t ≤ T, MemLp (fun ω ↦ x t ω - z) 2 μ :=
    fun t ht ↦ (hrun.memLp_two_x hg hDR ht).sub (memLp_const z)
  have hdist_sq_int : ∀ t ≤ T, Integrable (fun ω ↦ ‖z - x t ω‖ ^ 2) μ := fun t ht ↦ by
    simpa [norm_sub_rev] using (hdiff_L2 t ht).integrable_norm_pow two_ne_zero
  have hstep_exp : ∀ t < T, (t : ℝ) * ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ ≤
      (mu / 2) * ((t : ℝ) * ((t : ℝ) - 1) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
          ((t : ℝ) + 1) * (t : ℝ) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) +
        (V_exp_sq / (2 * mu) + 2 * R * Real.sqrt c_eps) := by
    intro t ht
    let eta_t : ℝ := 1 / (mu * ((t : ℝ) + 1))
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have heta_pos : 0 < eta_t := by positivity
    have heta_eq : eta t = eta_t := heta t ht
    let delta_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Fbar t ω - F (x t ω)
    have hpt : ∀ ω, ⟪F z, x t ω - z⟫_ℝ ≤
        (mu * ((t : ℝ) - 1) / 2) * ‖z - x t ω‖ ^ 2 -
          (mu * ((t : ℝ) + 1) / 2) * ‖z - x (t + 1) ω‖ ^ 2 +
          (eta_t / 2) * ‖v t ω‖ ^ 2 - ⟪x t ω - z, delta_t ω⟫_ℝ +
          2 * R * (Real.sqrt c_eps / ((t : ℝ) + 1)) := by
      intro ω
      have hxtR : ‖x t ω‖ ≤ R := hrun.x_norm_le hg hDR ht.le ω
      have hqp := approxQP_vi_ineq (F := fun _ ↦ Fbar t ω) hg.convex
        (fun i ↦ (hg.smooth i).hasFDerivAt (x t ω)) (by linarith) le_rfl
        (by linarith [norm_nonneg (Fbar t ω)]) hzStar
        ((hg.norm_le_D hzStar).trans hDR) hxtR (hrun.2.2.2 t ht ω).2.1 hz hzR
      have hstr := hstrongF (x t ω) (mem_univ _) z (mem_univ _)
      rw [inner_sub_left, norm_sub_rev (x t ω) z] at hstr
      have hF_split : ⟪F (x t ω), x t ω - z⟫_ℝ =
          ⟪Fbar t ω, x t ω - z⟫_ℝ - ⟪x t ω - z, delta_t ω⟫_ℝ := by
        have hc : ⟪x t ω - z, delta_t ω⟫_ℝ =
            ⟪Fbar t ω, x t ω - z⟫_ℝ - ⟪F (x t ω), x t ω - z⟫_ℝ := by
          dsimp only [delta_t]; rw [real_inner_comm, inner_sub_left]
        linarith
      have hpol : ⟪v t ω, z - x t ω⟫_ℝ =
          (1 / (2 * eta_t)) * (‖z - x t ω‖ ^ 2 - ‖z - y (t + 1) ω‖ ^ 2) +
            (eta_t / 2) * ‖v t ω‖ ^ 2 := by
        have hsq : ‖z - y (t + 1) ω‖ ^ 2 =
            ‖z - x t ω‖ ^ 2 - 2 * eta_t * ⟪v t ω, z - x t ω⟫_ℝ + eta_t ^ 2 * ‖v t ω‖ ^ 2 := by
          rw [show z - y (t + 1) ω = (z - x t ω) - eta_t • v t ω by
                rw [(hrun.2.2.2 t ht ω).2.2.1, heta_eq]; abel,
            norm_sub_sq_real, norm_smul, Real.norm_of_nonneg heta_pos.le, real_inner_smul_right,
            real_inner_comm (z - x t ω) (v t ω)]; ring
        field_simp [heta_pos.ne']; linarith
      have hnonexp : ‖z - x (t + 1) ω‖ ^ 2 ≤ ‖z - y (t + 1) ω‖ ^ 2 := by
        rw [norm_sub_rev z (x (t + 1) ω), norm_sub_rev z (y (t + 1) ω), (hrun.2.2.2 t ht ω).2.2.2]
        exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (t + 1) ω) hz_ball
      have h1 := mul_le_mul_of_nonneg_left (show ‖z - x t ω‖ ^ 2 - ‖z - y (t + 1) ω‖ ^ 2 ≤
        ‖z - x t ω‖ ^ 2 - ‖z - x (t + 1) ω‖ ^ 2 by linarith) (by positivity : 0 ≤ 1 / (2 * eta_t))
      have hc1 : 1 / (2 * eta_t) - mu = mu * ((t : ℝ) - 1) / 2 := by
        dsimp only [eta_t]; field_simp [hmu.ne', ht1_pos.ne']; ring
      have hc2 : 1 / (2 * eta_t) = mu * ((t : ℝ) + 1) / 2 := by
        dsimp only [eta_t]; field_simp [hmu.ne', ht1_pos.ne']
      have h4 : (1 / (2 * eta_t) - mu) * ‖z - x t ω‖ ^ 2 -
          (1 / (2 * eta_t)) * ‖z - x (t + 1) ω‖ ^ 2 =
          (mu * ((t : ℝ) - 1) / 2) * ‖z - x t ω‖ ^ 2 -
            (mu * ((t : ℝ) + 1) / 2) * ‖z - x (t + 1) ω‖ ^ 2 := by rw [hc1, hc2]
      have hsqrt_eps : Real.sqrt (epsQP t) ≤ Real.sqrt c_eps / ((t : ℝ) + 1) := by
        have hle := Real.sqrt_le_sqrt (heps t ht)
        rwa [Real.sqrt_div hc_eps, Real.sqrt_sq ht1_pos.le] at hle
      have h5 := mul_le_mul_of_nonneg_left hsqrt_eps (by linarith : 0 ≤ 2 * R)
      linarith
    have hint_lhs : Integrable (fun ω ↦ ⟪F z, x t ω - z⟫_ℝ) μ :=
      (innerSL ℝ (F z)).integrable_comp ((hdiff_L2 t ht.le).integrable one_le_two)
    have hint_noise : Integrable (fun ω ↦ ⟪x t ω - z, delta_t ω⟫_ℝ) μ := by
      have hsub : Integrable (fun ω ↦
          ⟪x t ω - z, if t < T then Fbar t ω - F (x t ω) else 0⟫_ℝ) μ :=
        hdelta_md.integrable_inner_left (hdiff_L2 t ht.le)
          (by simpa [ht] using hdelta_L2 t ht)
      simpa [delta_t, ht] using hsub
    have hnoise_zero : ∫ ω, ⟪x t ω - z, delta_t ω⟫_ℝ ∂μ = 0 := by
      have hz0 := hdelta_md.integral_inner_left_eq_zero
        ((hrun.stronglyMeasurable_x hR_pos.le ht.le).sub stronglyMeasurable_const)
        (hdiff_L2 t ht.le) (by simpa [ht] using hdelta_L2 t ht)
      simpa [delta_t, ht] using hz0
    let f_d : Ω → ℝ := fun ω ↦
      (mu * ((t : ℝ) - 1) / 2) * ‖z - x t ω‖ ^ 2 -
        (mu * ((t : ℝ) + 1) / 2) * ‖z - x (t + 1) ω‖ ^ 2
    let f_v : Ω → ℝ := fun ω ↦ (eta_t / 2) * ‖v t ω‖ ^ 2
    let c_eps_t : ℝ := 2 * R * (Real.sqrt c_eps / ((t : ℝ) + 1))
    have hf_d : Integrable f_d μ :=
      ((hdist_sq_int t ht.le).const_mul _).sub ((hdist_sq_int (t + 1) ht).const_mul _)
    have hf_v : Integrable f_v μ := (hv_int t ht).const_mul _
    have hf_dv : Integrable (fun ω ↦ f_d ω + f_v ω) μ := hf_d.add hf_v
    have hf_sub : Integrable (fun ω ↦ f_d ω + f_v ω - ⟪x t ω - z, delta_t ω⟫_ℝ) μ :=
      hf_dv.sub hint_noise
    have hint_rhs : Integrable (fun ω ↦ f_d ω + f_v ω - ⟪x t ω - z, delta_t ω⟫_ℝ + c_eps_t) μ :=
      hf_sub.add (integrable_const _)
    have hmono_int := integral_mono hint_lhs hint_rhs hpt
    have hrhs_eq : ∫ ω, (f_d ω + f_v ω - ⟪x t ω - z, delta_t ω⟫_ℝ + c_eps_t) ∂μ =
        (mu * ((t : ℝ) - 1) / 2) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
          (mu * ((t : ℝ) + 1) / 2) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ +
          (eta_t / 2) * ∫ ω, ‖v t ω‖ ^ 2 ∂μ + c_eps_t := by
      rw [integral_add hf_sub (integrable_const _), integral_sub hf_dv hint_noise,
        integral_add hf_d hf_v]
      dsimp only [f_d, f_v]
      rw [integral_sub ((hdist_sq_int t ht.le).const_mul _)
          ((hdist_sq_int (t + 1) ht).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hnoise_zero, sub_zero,
        integral_const, probReal_univ, one_smul]
    rw [hrhs_eq] at hmono_int
    have hv_le : (eta_t / 2) * ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ (eta_t / 2) * V_exp_sq :=
      mul_le_mul_of_nonneg_left (hv_exp t ht) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (show ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ ≤
        (mu * ((t : ℝ) - 1) / 2) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
          (mu * ((t : ℝ) + 1) / 2) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ +
          (eta_t / 2) * V_exp_sq + c_eps_t by linarith) (Nat.cast_nonneg t)
    have hfrac_le : (t : ℝ) / ((t : ℝ) + 1) ≤ 1 := (div_le_one ht1_pos).mpr (by linarith)
    have hrem_le : (t : ℝ) * ((eta_t / 2) * V_exp_sq + c_eps_t) ≤
        V_exp_sq / (2 * mu) + 2 * R * Real.sqrt c_eps := by
      have heq_rem : (t : ℝ) * ((eta_t / 2) * V_exp_sq + c_eps_t) =
          (V_exp_sq / (2 * mu) + 2 * R * Real.sqrt c_eps) * ((t : ℝ) / ((t : ℝ) + 1)) := by
        dsimp only [eta_t, c_eps_t]; field_simp [hmu.ne', ht1_pos.ne']
      rw [heq_rem]
      exact mul_le_of_le_one_right (by positivity) hfrac_le
    linarith [show (t : ℝ) * ((mu * ((t : ℝ) - 1) / 2) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
        (mu * ((t : ℝ) + 1) / 2) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) =
        (mu / 2) * ((t : ℝ) * ((t : ℝ) - 1) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
          ((t : ℝ) + 1) * (t : ℝ) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) by ring]
  have hT_pos : (0 : ℝ) < T := by positivity
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
  have hsum_le : ∑ t ∈ Finset.range T, (t : ℝ) * ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ ≤
      (T : ℝ) * (V_exp_sq / (2 * mu) + 2 * R * Real.sqrt c_eps) := by
    have hle := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦
      hstep_exp t (Finset.mem_range.mp ht)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hle
    let a : ℕ → ℝ := fun t ↦ (t : ℝ) * ((t : ℝ) - 1) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ
    have htel : ∑ t ∈ Finset.range T, ((t : ℝ) * ((t : ℝ) - 1) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
        ((t : ℝ) + 1) * (t : ℝ) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) ≤ 0 := by
      have heq_a : ∑ t ∈ Finset.range T, ((t : ℝ) * ((t : ℝ) - 1) * ∫ ω, ‖z - x t ω‖ ^ 2 ∂μ -
          ((t : ℝ) + 1) * (t : ℝ) * ∫ ω, ‖z - x (t + 1) ω‖ ^ 2 ∂μ) =
          ∑ t ∈ Finset.range T, (a t - a (t + 1)) :=
        Finset.sum_congr rfl fun t _ ↦ by dsimp only [a]; push_cast; ring
      rw [heq_a, Finset.sum_range_sub' a T]
      have ha0 : a 0 = 0 := by simp [a]
      have haT : 0 ≤ a T := mul_nonneg (mul_nonneg (Nat.cast_nonneg T) hTm1_pos.le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ mu / 2) htel]
  have hint_t : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ (t : ℝ) * ⟪F z, x t ω - z⟫_ℝ) μ :=
    fun t ht ↦ ((innerSL ℝ (F z)).integrable_comp
      ((hdiff_L2 t (Finset.mem_range.mp ht).le).integrable one_le_two)).const_mul _
  have havg_eq : ∫ ω, ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ ∂μ =
      (2 / ((T : ℝ) * ((T : ℝ) - 1))) *
        ∑ t ∈ Finset.range T, (t : ℝ) * ∫ ω, ⟪F z, x t ω - z⟫_ℝ ∂μ := by
    have hfun : (fun ω ↦ ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ) =
        fun ω ↦ (2 / ((T : ℝ) * ((T : ℝ) - 1))) *
          ∑ t ∈ Finset.range T, (t : ℝ) * ⟪F z, x t ω - z⟫_ℝ := by
      ext ω
      rw [algStochStrongAvg_sub_eq hT x ω z, real_inner_smul_right, inner_sum]
      exact congr_arg _ (Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_smul_right])
    rw [hfun, integral_const_mul,
      integral_finsetSum (Finset.range T) (f := fun t ω ↦ (t : ℝ) * ⟪F z, x t ω - z⟫_ℝ) hint_t]
    exact congr_arg _ (Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _)
  rw [havg_eq]
  have hfinal := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : 0 ≤ 2 / ((T : ℝ) * ((T : ℝ) - 1)))
  linarith [show (2 / ((T : ℝ) * ((T : ℝ) - 1))) *
      ((T : ℝ) * (V_exp_sq / (2 * mu) + 2 * R * Real.sqrt c_eps)) =
      (V_exp_sq / mu + 4 * R * Real.sqrt c_eps) / ((T : ℝ) - 1) by
    field_simp [hT_pos.ne', hTm1_pos.ne', hmu.ne']; ring]

private lemma step_expected_dist_sq_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R D Lg lg mu alpha V_exp_sq c_eps : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hDR : D ≤ R) (halpha : 0 < alpha)
    (heta : ∀ t < T, eta t = 1 / (mu * ((t : ℝ) + 1)))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t < T, epsQP t ≤ c_eps / ((t : ℝ) + 1) ^ 2)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hdelta_md : IsMartingaleDifference
      (fun t ω ↦ if t < T then Fbar t ω - F (x t ω) else 0) ℱ μ)
    (hdelta_L2 : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ)
    (hv_int : ∀ t < T, Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ)
    (hv_exp : ∀ t < T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ V_exp_sq)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      0 ≤ ⟪F xStar, z - xStar⟫_ℝ)
    {t : ℕ} (ht : t < T) :
    ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - 2 / ((t : ℝ) + 1)) * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ +
        (V_exp_sq / mu ^ 2 + 4 * R * Real.sqrt c_eps / mu) / ((t : ℝ) + 1) ^ 2 := by
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hxStar_R : ‖xStar‖ ≤ R := (hg.norm_le_D hxStar.1).trans hDR
  have hxStar_ball : xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxStar_R
  have hdiff_L2 : ∀ s ≤ T, MemLp (fun ω ↦ x s ω - xStar) 2 μ :=
    fun s hs ↦ (hrun.memLp_two_x hg hDR hs).sub (memLp_const xStar)
  have hdist_int : ∀ s ≤ T, Integrable (fun ω ↦ ‖x s ω - xStar‖ ^ 2) μ :=
    fun s hs ↦ (hdiff_L2 s hs).integrable_norm_pow two_ne_zero
  let eta_t : ℝ := 1 / (mu * ((t : ℝ) + 1))
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have heta_pos : 0 < eta_t := by positivity
  let delta_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ Fbar t ω - F (x t ω)
  have hpt : ∀ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ≤
      (1 - 2 / ((t : ℝ) + 1)) * ‖x t ω - xStar‖ ^ 2 + eta_t ^ 2 * ‖v t ω‖ ^ 2 -
        2 * eta_t * ⟪x t ω - xStar, delta_t ω⟫_ℝ +
        (4 * R * Real.sqrt c_eps / mu) / ((t : ℝ) + 1) ^ 2 := by
    intro ω
    have hxt_ball := hrun.x_mem_closedBall hg hDR ht.le ω
    have hxt_R := hrun.x_norm_le hg hDR ht.le ω
    have hqp := approxQP_vi_ineq (F := fun _ ↦ Fbar t ω) hg.convex
      (fun i ↦ (hg.smooth i).hasFDerivAt (x t ω)) halpha.le le_rfl
      (by linarith [norm_nonneg (Fbar t ω)]) hxStar.1 hxStar_R hxt_R
      (hrun.2.2.2 t ht ω).2.1 hxStar.1 hxStar_R
    have hstr := hstrongF (x t ω) (mem_univ _) xStar (mem_univ _)
    have hext := hxStar_ext (x t ω) hxt_ball
    rw [inner_sub_left] at hstr
    have hF_split : ⟪F (x t ω), x t ω - xStar⟫_ℝ =
        ⟪Fbar t ω, x t ω - xStar⟫_ℝ - ⟪x t ω - xStar, delta_t ω⟫_ℝ := by
      have hc : ⟪x t ω - xStar, delta_t ω⟫_ℝ =
          ⟪Fbar t ω, x t ω - xStar⟫_ℝ - ⟪F (x t ω), x t ω - xStar⟫_ℝ := by
        dsimp only [delta_t]; rw [real_inner_comm, inner_sub_left]
      linarith
    have hsqrt_eps : Real.sqrt (epsQP t) ≤ Real.sqrt c_eps / ((t : ℝ) + 1) := by
      have hle := Real.sqrt_le_sqrt (heps t ht)
      rwa [Real.sqrt_div hc_eps, Real.sqrt_sq ht1_pos.le] at hle
    have h5 := mul_le_mul_of_nonneg_left hsqrt_eps (by linarith : 0 ≤ 2 * R)
    have hv_inner : ⟪x t ω - xStar, v t ω⟫_ℝ ≤
        -mu * ‖x t ω - xStar‖ ^ 2 - ⟪x t ω - xStar, delta_t ω⟫_ℝ +
          2 * R * (Real.sqrt c_eps / ((t : ℝ) + 1)) := by
      rw [real_inner_comm, show ⟪v t ω, x t ω - xStar⟫_ℝ = -⟪v t ω, xStar - x t ω⟫_ℝ by
        rw [← neg_sub xStar (x t ω), inner_neg_right]]; linarith
    have hy_sub : y (t + 1) ω - xStar = (x t ω - xStar) + eta_t • v t ω := by
      rw [(hrun.2.2.2 t ht ω).2.2.1, heta t ht]; abel
    have hnonexp : ‖x (t + 1) ω - xStar‖ ^ 2 ≤ ‖y (t + 1) ω - xStar‖ ^ 2 := by
      rw [(hrun.2.2.2 t ht ω).2.2.2]
      exact TauCeti.norm_projClosedBall_sub_sq_le 0 R (y (t + 1) ω) hxStar_ball
    have hy_sq : ‖y (t + 1) ω - xStar‖ ^ 2 =
        ‖x t ω - xStar‖ ^ 2 + 2 * eta_t * ⟪x t ω - xStar, v t ω⟫_ℝ + eta_t ^ 2 * ‖v t ω‖ ^ 2 := by
      rw [hy_sub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg heta_pos.le,
        real_inner_smul_right]; ring
    have hmul_inner := mul_le_mul_of_nonneg_left hv_inner (by positivity : 0 ≤ 2 * eta_t)
    have hcoef1 : 1 - 2 * eta_t * mu = 1 - 2 / ((t : ℝ) + 1) := by
      dsimp only [eta_t]; field_simp [hmu.ne', ht1_pos.ne']
    have hcoef2 : 2 * eta_t * (2 * R * (Real.sqrt c_eps / ((t : ℝ) + 1))) =
        (4 * R * Real.sqrt c_eps / mu) / ((t : ℝ) + 1) ^ 2 := by
      dsimp only [eta_t]; field_simp [hmu.ne', ht1_pos.ne']; ring
    linarith [show ‖x t ω - xStar‖ ^ 2 + 2 * eta_t * (-mu * ‖x t ω - xStar‖ ^ 2 -
        ⟪x t ω - xStar, delta_t ω⟫_ℝ + 2 * R * (Real.sqrt c_eps / ((t : ℝ) + 1))) =
        (1 - 2 * eta_t * mu) * ‖x t ω - xStar‖ ^ 2 - 2 * eta_t * ⟪x t ω - xStar, delta_t ω⟫_ℝ +
        2 * eta_t * (2 * R * (Real.sqrt c_eps / ((t : ℝ) + 1))) by ring,
      show (1 - 2 * eta_t * mu) * ‖x t ω - xStar‖ ^ 2 =
        (1 - 2 / ((t : ℝ) + 1)) * ‖x t ω - xStar‖ ^ 2 by rw [hcoef1]]
  have hint_noise : Integrable (fun ω ↦ ⟪x t ω - xStar, delta_t ω⟫_ℝ) μ := by
    have hsub : Integrable (fun ω ↦
        ⟪x t ω - xStar, if t < T then Fbar t ω - F (x t ω) else 0⟫_ℝ) μ :=
      hdelta_md.integrable_inner_left (hdiff_L2 t ht.le) (by simpa [ht] using hdelta_L2 t ht)
    simpa [delta_t, ht] using hsub
  have hnoise_zero : ∫ ω, ⟪x t ω - xStar, delta_t ω⟫_ℝ ∂μ = 0 := by
    have hz0 := hdelta_md.integral_inner_left_eq_zero
      ((hrun.stronglyMeasurable_x hR_pos.le ht.le).sub stronglyMeasurable_const)
      (hdiff_L2 t ht.le) (by simpa [ht] using hdelta_L2 t ht)
    simpa [delta_t, ht] using hz0
  let f1 : Ω → ℝ := fun ω ↦ (1 - 2 / ((t : ℝ) + 1)) * ‖x t ω - xStar‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ eta_t ^ 2 * ‖v t ω‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ 2 * eta_t * ⟪x t ω - xStar, delta_t ω⟫_ℝ
  let c4 : ℝ := (4 * R * Real.sqrt c_eps / mu) / ((t : ℝ) + 1) ^ 2
  have hf1 : Integrable f1 μ := (hdist_int t ht.le).const_mul _
  have hf2 : Integrable f2 μ := (hv_int t ht).const_mul _
  have hf3 : Integrable f3 μ := hint_noise.const_mul _
  have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) μ := hf1.add hf2
  have hf123 : Integrable (fun ω ↦ f1 ω + f2 ω - f3 ω) μ := hf12.sub hf3
  have hint_rhs : Integrable (fun ω ↦ f1 ω + f2 ω - f3 ω + c4) μ :=
    hf123.add (integrable_const _)
  have hmono_int := integral_mono (hdist_int (t + 1) ht) hint_rhs hpt
  have hrhs_eq : ∫ ω, (f1 ω + f2 ω - f3 ω + c4) ∂μ =
      (1 - 2 / ((t : ℝ) + 1)) * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ +
        eta_t ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ + c4 := by
    rw [integral_add hf123 (integrable_const _), integral_sub hf12 hf3, integral_add hf1 hf2]
    dsimp only [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hnoise_zero, mul_zero,
      sub_zero, integral_const, probReal_univ, one_smul]
  rw [hrhs_eq] at hmono_int
  have hv_le : eta_t ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ (V_exp_sq / mu ^ 2) / ((t : ℝ) + 1) ^ 2 := by
    calc eta_t ^ 2 * ∫ ω, ‖v t ω‖ ^ 2 ∂μ
        ≤ eta_t ^ 2 * V_exp_sq := mul_le_mul_of_nonneg_left (hv_exp t ht) (sq_nonneg _)
      _ = (V_exp_sq / mu ^ 2) / ((t : ℝ) + 1) ^ 2 := by
          dsimp only [eta_t]; field_simp [hmu.ne', ht1_pos.ne']
  linarith [show (V_exp_sq / mu ^ 2) / ((t : ℝ) + 1) ^ 2 + c4 =
    (V_exp_sq / mu ^ 2 + 4 * R * Real.sqrt c_eps / mu) / ((t : ℝ) + 1) ^ 2 by
      dsimp only [c4]; ring]

private theorem stoch_strong_dist
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R D Lg lg mu alpha V_exp_sq c_eps : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hmu : 0 < mu) (hDR : D ≤ R) (halpha : 0 < alpha)
    (heta : ∀ t < T, eta t = 1 / (mu * ((t : ℝ) + 1)))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t < T, epsQP t ≤ c_eps / ((t : ℝ) + 1) ^ 2)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hdelta_md : IsMartingaleDifference
      (fun t ω ↦ if t < T then Fbar t ω - F (x t ω) else 0) ℱ μ)
    (hdelta_L2 : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ)
    (hV_nn : 0 ≤ V_exp_sq) (hv_int : ∀ t < T, Integrable (fun ω ↦ ‖v t ω‖ ^ 2) μ)
    (hv_exp : ∀ t < T, ∫ ω, ‖v t ω‖ ^ 2 ∂μ ≤ V_exp_sq)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      0 ≤ ⟪F xStar, z - xStar⟫_ℝ)
    (hT : 1 ≤ T) :
    ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤
      (V_exp_sq / mu ^ 2 + 4 * R * Real.sqrt c_eps / mu) / (T : ℝ) := by
  let K : ℝ := V_exp_sq / mu ^ 2 + 4 * R * Real.sqrt c_eps / mu
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hK_nn : 0 ≤ K := by positivity
  let u : ℕ → ℝ := fun s ↦ ∫ ω, ‖x s ω - xStar‖ ^ 2 ∂μ
  have hu_nn : ∀ s, 0 ≤ u s := fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hind : ∀ s ≤ T, (s : ℝ) ^ 2 * u s ≤ (s : ℝ) * K := by
    intro s hs
    induction s with
    | zero => simp
    | succ k ih =>
        have hk : k < T := hs
        have hrec := step_expected_dist_sq_le hg hstrongF hmu hDR halpha heta hc_eps heps hrun
          hdelta_md hdelta_L2 hv_int hv_exp hxStar hxStar_ext hk
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hrec (sq_nonneg ((k : ℝ) + 1))
        have hc1 : ((k : ℝ) + 1) ^ 2 * ((1 - 2 / ((k : ℝ) + 1)) * u k + K / ((k : ℝ) + 1) ^ 2) =
            ((k : ℝ) ^ 2 - 1) * u k + K := by field_simp [hk1_pos.ne']; ring
        rw [Nat.cast_succ]
        linarith [ih hk.le, hu_nn k]
  have hT_pos : (0 : ℝ) < T := by positivity
  rw [le_div_iff₀ hT_pos]
  exact le_of_mul_le_mul_right
    (by linarith [hind T le_rfl, show (T : ℝ) ^ 2 * u T = (u T * (T : ℝ)) * (T : ℝ) by ring])
    hT_pos

private lemma continuous_finset_sup'_real_strong {ι X : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · have heq : (fun x ↦ (insert a s).sup' hs fun i ↦ f i x) =
            fun x ↦ max (f a x) (s.sup' hs' fun i ↦ f i x) := by
          ext x; exact Finset.sup'_insert hs' (fun i ↦ f i x)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a s)).max
          (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst hse
        have heq : (fun x ↦ ({a} : Finset ι).sup' hs fun i ↦ f i x) = f a := by
          ext x; exact Finset.sup'_singleton (fun i ↦ f i x)
        exact heq.symm ▸ hf a (Finset.mem_singleton_self a)

private theorem stoch_strong_feas_of_zero_mem
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {R D Lg lg mu alpha V_M : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : AssumpG g gradG D Lg lg) (hDR : D ≤ R)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (hmu : 0 < mu) (halpha : 2 * mu ≤ alpha)
    (heta : ∀ t < T, eta t = 1 / (mu * ((t : ℝ) + 1)))
    (hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar)
    (hVM : 0 ≤ V_M) (hv_bd : ∀ t < T, ∀ ω, ‖v t ω‖ ≤ V_M) :
    let T₀ : ℕ := max (Nat.ceil (alpha / mu)) 1
    let C : ℝ := max (Lg * R * (T₀ : ℝ))
      (max (2 * Lg * V_M / mu) (lg * V_M ^ 2 / (2 * mu ^ 2)))
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩
    (∀ t ≤ T, ∀ ω i, max (g i (x t ω)) 0 ≤ C / max (t : ℝ) 1) ∧
    (1 ≤ T → ∀ i, ∫ ω, g i (x T ω) ∂μ ≤ C / (T : ℝ)) ∧
    (1 ≤ T → ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (x T ω)) ∂μ ≤ C / (T : ℝ)) ∧
    (2 ≤ T → ∀ ω i, g i (algStochStrongAvg T x ω) ≤ 2 * C / (T : ℝ)) ∧
    (2 ≤ T → ∀ i, ∫ ω, g i (algStochStrongAvg T x ω) ∂μ ≤ 2 * C / (T : ℝ)) ∧
    (2 ≤ T → ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochStrongAvg T x ω)) ∂μ ≤
      2 * C / (T : ℝ)) := by
  intro T₀ C hne
  have hR_pos : 0 < R := lt_of_lt_of_le hg.D_pos hDR
  have hLg_nn : 0 ≤ Lg := hg.Lg_nonneg
  have hlg_nn : 0 ≤ lg := hg.lg_nonneg
  have hC1 : Lg * R * (T₀ : ℝ) ≤ C := le_max_left _ _
  have hC2 : 2 * Lg * V_M / mu ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : lg * V_M ^ 2 / (2 * mu ^ 2) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC_nn : 0 ≤ C := le_trans (by positivity) hC2
  have hT0_ge1 : 1 ≤ T₀ := le_max_right _ _
  have hpt_step : ∀ t ≤ T, ∀ ω i, max (g i (x t ω)) 0 ≤ C / max (t : ℝ) 1 := by
    intro t ht ω i
    induction t with
    | zero =>
        simp only [Nat.cast_zero, zero_le_one, max_eq_right, div_one]
        exact max_le ((hrun.2.1 ω i).trans hC_nn) hC_nn
    | succ k ih =>
        have hkT : k < T := ht
        rw [show max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 by
          rw [Nat.cast_succ]; exact max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        by_cases hk_low : k + 1 ≤ T₀
        · have hlip := (abs_le.mp (hg.lipschitz i (x (k + 1) ω) 0)).2
          rw [sub_zero] at hlip
          have hgx : g i (x (k + 1) ω) ≤ Lg * R := by
            linarith [hzero i, mul_le_mul_of_nonneg_left (hrun.x_norm_le hg hDR ht ω) hLg_nn]
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hle_div : Lg * R ≤ C / ((k : ℝ) + 1) := by
            rw [le_div_iff₀ hk1_pos]
            have hk_le : (k : ℝ) + 1 ≤ T₀ := by exact_mod_cast hk_low
            linarith [mul_le_mul_of_nonneg_left hk_le (mul_nonneg hLg_nn hR_pos.le)]
          exact max_le (hgx.trans hle_div) (by positivity)
        · have hk_ge : T₀ ≤ k := by omega
          have hk_pos_nat : 1 ≤ k := hT0_ge1.trans hk_ge
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos_nat
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hgk : g i (x k ω) ≤ C / (k : ℝ) :=
            ((le_max_left _ 0).trans (ih hkT.le)).trans_eq
              (congr_arg _ (max_eq_left (by exact_mod_cast hk_pos_nat : (1 : ℝ) ≤ k)))
          let eta_k : ℝ := 1 / (mu * ((k : ℝ) + 1))
          have heta_pos : 0 < eta_k := by positivity
          have hdesc := (hg.smooth i).apply_le_add_inner_add_div_norm_sq (x k ω) (y (k + 1) ω)
          rw [show y (k + 1) ω - x k ω = eta_k • v k ω by
                rw [(hrun.2.2.2 k hkT ω).2.2.1, heta k hkT]; abel,
            real_inner_smul_right, norm_smul, Real.norm_of_nonneg heta_pos.le, mul_pow] at hdesc
          have hquad : lg / 2 * (eta_k ^ 2 * ‖v k ω‖ ^ 2) ≤ C / ((k : ℝ) + 1) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hv_bd k hkT ω) 2) (sq_nonneg eta_k))
              (by linarith : 0 ≤ lg / 2)
            have h2 : lg / 2 * (eta_k ^ 2 * V_M ^ 2) =
                (lg * V_M ^ 2 / (2 * mu ^ 2)) / ((k : ℝ) + 1) ^ 2 := by
              dsimp only [eta_k]; field_simp [hmu.ne', hk1_pos.ne']
            exact h1.trans (h2.symm ▸ div_le_div_of_nonneg_right hC3 (by positivity))
          have hy_le : g i (y (k + 1) ω) ≤ C / ((k : ℝ) + 1) := by
            by_cases hact : 0 ≤ g i (x k ω)
            · have hvel := (hrun.2.2.2 k hkT ω).2.1.2.1.1 i hact
              have hlin : eta_k * ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ -(alpha * eta_k) * g i (x k ω) := by
                have hm := mul_le_mul_of_nonneg_left
                  (show ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ -alpha * g i (x k ω) by linarith) heta_pos.le
                linarith [show eta_k * (-alpha * g i (x k ω)) = -(alpha * eta_k) * g i (x k ω) by
                  ring]
              have ha_le1 : alpha * eta_k ≤ 1 := by
                dsimp only [eta_k]
                rw [mul_one_div, div_le_one (by positivity)]
                have hceil : alpha / mu ≤ (T₀ : ℝ) :=
                  (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
                have hk_ge_r : (T₀ : ℝ) ≤ (k : ℝ) + 1 := by
                  have : (T₀ : ℝ) ≤ k := by exact_mod_cast hk_ge
                  linarith
                have hm := mul_le_mul_of_nonneg_right (hceil.trans hk_ge_r) hmu.le
                rwa [div_mul_cancel₀ _ hmu.ne', mul_comm] at hm
              have ha_ge2 : 2 / ((k : ℝ) + 1) ≤ alpha * eta_k := by
                dsimp only [eta_k]; rw [mul_one_div]
                calc 2 / ((k : ℝ) + 1)
                    = (2 * mu) / (mu * ((k : ℝ) + 1)) := by
                      field_simp [hmu.ne', hk1_pos.ne']
                  _ ≤ alpha / (mu * ((k : ℝ) + 1)) :=
                      div_le_div_of_nonneg_right halpha (by positivity)
              have h1_le : (1 - alpha * eta_k) * g i (x k ω) ≤
                  (1 - 2 / ((k : ℝ) + 1)) * (C / (k : ℝ)) := by
                calc (1 - alpha * eta_k) * g i (x k ω)
                    ≤ (1 - alpha * eta_k) * (C / (k : ℝ)) :=
                      mul_le_mul_of_nonneg_left hgk (sub_nonneg.mpr ha_le1)
                  _ ≤ (1 - 2 / ((k : ℝ) + 1)) * (C / (k : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hC_nn hk_pos.le)
              linarith [show 0 ≤ C / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) by positivity,
                show C / ((k : ℝ) + 1) -
                    ((1 - 2 / ((k : ℝ) + 1)) * (C / (k : ℝ)) + C / ((k : ℝ) + 1) ^ 2) =
                  C / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) by field_simp [hk_pos.ne', hk1_pos.ne']; ring]
            · have hlin : eta_k * ⟪gradG i (x k ω), v k ω⟫_ℝ ≤ C / (2 * ((k : ℝ) + 1)) := by
                have hcs := (real_inner_le_norm (gradG i (x k ω)) (v k ω)).trans
                  (mul_le_mul (hg.grad_norm_le i (x k ω)) (hv_bd k hkT ω) (norm_nonneg _) hLg_nn)
                have heq : eta_k * (Lg * V_M) = (2 * Lg * V_M / mu) / (2 * ((k : ℝ) + 1)) := by
                  dsimp only [eta_k]; field_simp [hmu.ne', hk1_pos.ne']
                exact (mul_le_mul_of_nonneg_left hcs heta_pos.le).trans
                  (heq.symm ▸ div_le_div_of_nonneg_right hC2 (by positivity))
              have hquad_half : C / ((k : ℝ) + 1) ^ 2 ≤ C / (2 * ((k : ℝ) + 1)) :=
                div_le_div_of_nonneg_left hC_nn (by positivity)
                  (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk_pos_nat])
              linarith [(not_le.mp hact).le,
                show C / (2 * ((k : ℝ) + 1)) + C / (2 * ((k : ℝ) + 1)) = C / ((k : ℝ) + 1) by
                  field_simp [hk1_pos.ne']; ring]
          rw [(hrun.2.2.2 k hkT ω).2.2.2]
          exact max_le
            ((g_projClosedBall_le_max_zero (hg.convex i) (hzero i) hR_pos _).trans
              (max_le hy_le (by positivity))) (by positivity)
  have hint_bdd : ∀ (f : Ω → EuclideanSpace ℝ (Fin d)),
      StronglyMeasurable f → (∀ ω, ‖f ω‖ ≤ R) →
      (∀ i, Integrable (fun ω ↦ g i (f ω)) μ) ∧
      Integrable (fun ω ↦ Finset.univ.sup' hne fun i ↦ g i (f ω)) μ := by
    intro f hf_meas hf_bd
    refine ⟨fun i ↦ ?_, ?_⟩
    · exact (MemLp.of_bound
        ((hg.smooth i).continuous.comp_stronglyMeasurable hf_meas).aestronglyMeasurable
        (Lg * R + |g i 0|) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have hlip := abs_le.mp (hg.lipschitz i (f ω) 0)
          rw [sub_zero] at hlip
          have h1 := mul_le_mul_of_nonneg_left (hf_bd ω) hLg_nn
          have h2 := neg_abs_le (g i 0)
          have h3 := le_abs_self (g i 0)
          constructor <;> linarith)).integrable one_le_two
    · let B : ℝ := Lg * R + Finset.univ.sup' hne fun k ↦ |g k 0|
      have hcont_sup : Continuous (fun z ↦ Finset.univ.sup' hne fun i ↦ g i z) :=
        continuous_finset_sup'_real_strong hne _ fun i _ ↦ (hg.smooth i).continuous
      exact (MemLp.of_bound
        (hcont_sup.comp_stronglyMeasurable hf_meas).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have hup : Finset.univ.sup' hne (fun i ↦ g i (f ω)) ≤ B :=
            Finset.sup'_le hne _ fun i _ ↦ by
              have hlip := (abs_le.mp (hg.lipschitz i (f ω) 0)).2
              rw [sub_zero] at hlip
              have h1 := mul_le_mul_of_nonneg_left (hf_bd ω) hLg_nn
              have h2 := le_abs_self (g i 0)
              have h3 : |g i 0| ≤ Finset.univ.sup' hne fun k ↦ |g k 0| :=
                Finset.le_sup' (fun k ↦ |g k 0|) (Finset.mem_univ i)
              linarith
          have hlo : -B ≤ Finset.univ.sup' hne (fun i ↦ g i (f ω)) := by
            let i0 := hne.choose
            have hlip := (abs_le.mp (hg.lipschitz i0 (f ω) 0)).1
            rw [sub_zero] at hlip
            have h1 := mul_le_mul_of_nonneg_left (hf_bd ω) hLg_nn
            have h2 := neg_abs_le (g i0 0)
            have h3 : |g i0 0| ≤ Finset.univ.sup' hne fun k ↦ |g k 0| :=
              Finset.le_sup' (fun k ↦ |g k 0|) (Finset.mem_univ i0)
            have h4 : g i0 (f ω) ≤ Finset.univ.sup' hne (fun i ↦ g i (f ω)) :=
              Finset.le_sup' (fun i ↦ g i (f ω)) (Finset.mem_univ i0)
            linarith
          exact ⟨hlo, hup⟩)).integrable one_le_two
  have havg_pt : 2 ≤ T → ∀ ω i, g i (algStochStrongAvg T x ω) ≤ 2 * C / (T : ℝ) := by
    intro hT ω i
    have hT_pos : (0 : ℝ) < T := by positivity
    have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
      have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
    have hjensen := convexOn_algStochStrongAvg_le (hg.convex i) hT x ω
    have hsum_le := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico 1 T) ↦ by
      rw [Finset.mem_Ico] at ht
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht.1
      have hgt : g i (x t ω) ≤ C / (t : ℝ) :=
        ((le_max_left _ 0).trans (hpt_step t ht.2.le ω i)).trans_eq
          (congr_arg _ (max_eq_left (by exact_mod_cast ht.1 : (1 : ℝ) ≤ t)))
      have h1 := mul_le_mul_of_nonneg_left hgt
        (by positivity : 0 ≤ 2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)))
      exact show (2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * g i (x t ω) ≤
          2 * C / ((T : ℝ) * ((T : ℝ) - 1)) by
        linarith [show (2 * (t : ℝ) / ((T : ℝ) * ((T : ℝ) - 1))) * (C / (t : ℝ)) =
          2 * C / ((T : ℝ) * ((T : ℝ) - 1)) by
            field_simp [ht_pos.ne', hT_pos.ne', hTm1_pos.ne']]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega),
      Nat.cast_one] at hsum_le
    linarith [show ((T : ℝ) - 1) * (2 * C / ((T : ℝ) * ((T : ℝ) - 1))) = 2 * C / (T : ℝ) by
      field_simp [hT_pos.ne', hTm1_pos.ne']]
  have havg_meas_bd : 2 ≤ T →
      StronglyMeasurable (algStochStrongAvg T x) ∧ ∀ ω, ‖algStochStrongAvg T x ω‖ ≤ R := by
    intro hT
    have hT_pos : (0 : ℝ) < T := by positivity
    have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
      have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
    refine ⟨?_, fun ω ↦ ?_⟩
    · have hsum_m : StronglyMeasurable (∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t) :=
        Finset.stronglyMeasurable_sum (Finset.Ico 1 T) fun t ht ↦
          (((hrun.stronglyMeasurable_x hR_pos.le (Finset.mem_Ico.mp ht).2.le).mono
            (ℱ.le t)).const_smul (t : ℝ))
      have heq : algStochStrongAvg T x =
          (2 / ((T : ℝ) * ((T : ℝ) - 1))) • ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t := by
        ext ω; rw [algStochStrongAvg_def, Pi.smul_apply, Finset.sum_apply]
        simp only [Pi.smul_apply]
      rw [heq]; exact hsum_m.const_smul _
    · rw [algStochStrongAvg_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ‖∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t ω‖
          ≤ (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.Ico 1 T, ‖(t : ℝ) • x t ω‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (2 / ((T : ℝ) * ((T : ℝ) - 1))) * ∑ t ∈ Finset.Ico 1 T, (t : ℝ) * R :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ by
              rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg t)]
              exact mul_le_mul_of_nonneg_left
                (hrun.x_norm_le hg hDR (Finset.mem_Ico.mp ht).2.le ω) (Nat.cast_nonneg t))
              (by positivity)
        _ = R := by
            rw [← Finset.sum_mul, sum_Ico_one_natCast_stoch T (by omega)]
            field_simp [hT_pos.ne', hTm1_pos.ne']
  have hxT_int : (∀ i, Integrable (fun ω ↦ g i (x T ω)) μ) ∧
      Integrable (fun ω ↦ Finset.univ.sup' hne fun i ↦ g i (x T ω)) μ :=
    hint_bdd (x T) ((hrun.stronglyMeasurable_x hR_pos.le le_rfl).mono (ℱ.le T))
      (fun ω ↦ hrun.x_norm_le hg hDR le_rfl ω)
  refine ⟨hpt_step, fun hT i ↦ ?_, fun hT ↦ ?_, havg_pt, fun hT i ↦ ?_, fun hT ↦ ?_⟩
  · have hpt : ∀ ω, g i (x T ω) ≤ C / (T : ℝ) := fun ω ↦
      ((le_max_left _ 0).trans (hpt_step T le_rfl ω i)).trans_eq
        (congr_arg _ (max_eq_left (by exact_mod_cast hT : (1 : ℝ) ≤ T)))
    calc ∫ ω, g i (x T ω) ∂μ ≤ ∫ _, (C / (T : ℝ)) ∂μ :=
          integral_mono (hxT_int.1 i) (integrable_const _) hpt
      _ = C / (T : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  · have hpt : ∀ ω, (Finset.univ.sup' hne fun i ↦ g i (x T ω)) ≤ C / (T : ℝ) := fun ω ↦
      Finset.sup'_le hne _ fun i _ ↦
        ((le_max_left _ 0).trans (hpt_step T le_rfl ω i)).trans_eq
          (congr_arg _ (max_eq_left (by exact_mod_cast hT : (1 : ℝ) ≤ T)))
    calc ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (x T ω)) ∂μ ≤ ∫ _, (C / (T : ℝ)) ∂μ :=
          integral_mono hxT_int.2 (integrable_const _) hpt
      _ = C / (T : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  · obtain ⟨hmeas, hbd⟩ := havg_meas_bd hT
    calc ∫ ω, g i (algStochStrongAvg T x ω) ∂μ ≤ ∫ _, (2 * C / (T : ℝ)) ∂μ :=
          integral_mono ((hint_bdd _ hmeas hbd).1 i) (integrable_const _) fun ω ↦ havg_pt hT ω i
      _ = 2 * C / (T : ℝ) := by rw [integral_const, probReal_univ, one_smul]
  · obtain ⟨hmeas, hbd⟩ := havg_meas_bd hT
    calc ∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochStrongAvg T x ω)) ∂μ
        ≤ ∫ _, (2 * C / (T : ℝ)) ∂μ :=
          integral_mono (hint_bdd _ hmeas hbd).2 (integrable_const _) fun ω ↦
            Finset.sup'_le hne _ fun i _ ↦ havg_pt hT ω i
      _ = 2 * C / (T : ℝ) := by rw [integral_const, probReal_univ, one_smul]

/-- Expected $\mathcal{O}(1/T)$ variational inequality optimality gap, last-iterate squared
distance to $x^*$, and constraint violation bounds for strongly monotone mini-batch Stochastic
OPCGM with canonical parameters $\alpha = M / D$, $R = 2D + 4M/\alpha$,
$\eta_t = 1/(\mu(t+1))$, decaying QP precision $\varepsilon_{\mathrm{QP},t} \le c_\varepsilon /
(t+1)^2$, and constant batch size $b \ge 48\sigma^2 / \bar V^2$. -/
theorem thm_stochastic_strong
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {LF D Lg lg mu M sigma c_eps : ℝ} {eta epsQP : ℕ → ℝ} {T : ℕ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hmu : 0 < mu) (hg : AssumpG g gradG D Lg lg)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ feasibleSet g)
    (hF : AssumpF F (2 * D + 4 * M / (M / D)) LF)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hb : 1 ≤ b)
    (hb_ge : 48 * sigma ^ 2 / (48 * LF ^ 2 + 12 * (M / D) ^ 2 * (2 * D + 4 * M / (M / D)) ^ 2) ≤
      (b : ℝ))
    (htilde_bd : ∀ t < T, ∀ j : Fin b, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (2 * D + 4 * M / (M / D)), ∀ ω, ‖Ftilde t j z ω‖ ≤ M)
    (hunb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (2 * D + 4 * M / (M / D)),
      Integrable (Ftilde 0 ⟨0, by omega⟩ z) μ ∧ ∫ ω, Ftilde 0 ⟨0, by omega⟩ z ω ∂μ = F z)
    (heta : ∀ t < T, eta t = 1 / (mu * ((t : ℝ) + 1)))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t < T, epsQP t ≤ c_eps / ((t : ℝ) + 1) ^ 2)
    (hrun : IsAlgStochRun Ftilde g gradG ℱ (M / D) eta epsQP (2 * D + 4 * M / (M / D)) T x y v Fbar)
    (hmeas : ∀ t < T, ∀ j : Fin b,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)))
    (hL2 : ∀ t < T, ∀ j : Fin b, MemLp (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) 2 μ)
    (hmean : ∀ t < T, ∀ j : Fin b,
      μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ] 0)
    (hvar : ∀ t < T, ∀ j : Fin b,
      ∫ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2)
    (horth : ∀ t < T, ∀ j k : Fin b, j ≠ k →
      ∫ ω, ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ ∂μ = 0)
    (hT : 2 ≤ T) :
    let alpha := M / D
    let R := 2 * D + 4 * M / alpha
    let Vbar_sq := 48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2
    let V_M := 4 * M + 2 * alpha * R
    let T₀ := max (Nat.ceil (alpha / mu)) 1
    let C_opt := 2 * Vbar_sq / mu + 4 * R * Real.sqrt c_eps
    let C_dist := 2 * Vbar_sq / mu ^ 2 + 4 * R * Real.sqrt c_eps / mu
    let C_feas := max (Lg * R * (T₀ : ℝ))
      (max (2 * Lg * V_M / mu) (lg * V_M ^ 2 / (2 * mu ^ 2)))
    let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩
    (∀ z ∈ feasibleSet g, ∫ ω, ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ ∂μ ≤
      C_opt / ((T : ℝ) - 1)) ∧
    (∀ xStar, GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar →
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, 0 ≤ ⟪F xStar, z - xStar⟫_ℝ) →
      ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤ C_dist / (T : ℝ)) ∧
    (∀ i, ∫ ω, g i (x T ω) ∂μ ≤ C_feas / (T : ℝ)) ∧
    (∫ ω, (Finset.univ.sup' hne fun i ↦ g i (x T ω)) ∂μ ≤ C_feas / (T : ℝ)) ∧
    (∀ i, ∫ ω, g i (algStochStrongAvg T x ω) ∂μ ≤ 2 * C_feas / (T : ℝ)) ∧
    (∫ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochStrongAvg T x ω)) ∂μ ≤
      2 * C_feas / (T : ℝ)) := by
  intro alpha R Vbar_sq V_M T₀ C_opt C_dist C_feas hne
  have hD_pos := hg.D_pos
  have halpha : 0 < alpha := div_pos hM hD_pos
  have hR_eq : R = 6 * D := by dsimp only [R, alpha]; field_simp [hM.ne', hD_pos.ne']; ring
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have hDR : D ≤ R := by rw [hR_eq]; linarith
  have hLF_nn := hF.nonneg
  have hLg_nn := hg.Lg_nonneg
  have hlg_nn := hg.lg_nonneg
  have h2Vbar_nn : 0 ≤ 2 * Vbar_sq := by dsimp only [Vbar_sq]; positivity
  have hVM_nn : 0 ≤ V_M := by dsimp only [V_M]; positivity
  have hC_opt_nn : 0 ≤ C_opt := by dsimp only [C_opt]; positivity
  have hC_dist_nn : 0 ≤ C_dist := by dsimp only [C_dist]; positivity
  have hC_feas_nn : 0 ≤ C_feas := le_trans (by positivity) (le_max_left _ _)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨hmd, hdelta_L2, hdelta_var⟩ :=
    isMartingaleDifference_miniBatch hb hrun hmeas hL2 hmean hvar horth
  have hdelta_L2' : ∀ t < T, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ := fun t ht ↦ by
    simpa only [ht, ↓reduceIte] using hdelta_L2 t
  have hdelta_var' : ∀ t < T, ∫ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2 / (b : ℝ) :=
    fun t ht ↦ by simpa only [ht, ↓reduceIte] using hdelta_var t ht
  have hv_mom := hrun.integral_norm_v_sq_le hF hg hDR halpha hdelta_L2' hdelta_var' hb_pos hb_ge
  have hv_bd : ∀ t < T, ∀ ω, ‖v t ω‖ ≤ V_M := fun t ht ω ↦ by
    have hFb_norm : ‖Fbar t ω‖ ≤ M := by
      rw [(hrun.2.2.2 t ht ω).1]
      exact miniBatchEst_norm_le hb fun j ↦
        htilde_bd t ht j (x t ω) (hrun.x_mem_closedBall hg hDR ht.le ω) ω
    have hv_safeguard := (hrun.2.2.2 t ht ω).2.1.2.1.2
    dsimp only [V_M, R, alpha] at hv_safeguard ⊢
    linarith
  have hdist : ∀ xStar, GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar →
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, 0 ≤ ⟪F xStar, z - xStar⟫_ℝ) →
      ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ≤ C_dist / (T : ℝ) := fun xStar hxStar hxStar_ext ↦
    stoch_strong_dist hg hstrongF hmu hDR halpha heta hc_eps heps hrun hmd hdelta_L2'
      h2Vbar_nn (fun t ht ↦ (hv_mom t ht).1) (fun t ht ↦ (hv_mom t ht).2) hxStar hxStar_ext
      (by omega : 1 ≤ T)
  by_cases hd : 0 < d
  · have halpha_ge : 2 * mu ≤ alpha := by
      let i0 : Fin d := ⟨0, hd⟩
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      let p : EuclideanSpace ℝ (Fin d) := R • e0
      have hp_norm : ‖p‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR_pos.le, he0_norm, mul_one]
      have hp_ball : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right, hp_norm]
      have hnp_ball : -p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, hp_norm]
      have hF_le : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖F z‖ ≤ M :=
        fun z hz ↦ by
          rw [← (hunb z hz).2]
          calc ‖∫ ω, Ftilde 0 ⟨0, by omega⟩ z ω ∂μ‖
              ≤ ∫ ω, ‖Ftilde 0 ⟨0, by omega⟩ z ω‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ∫ _, M ∂μ := integral_mono (hunb z hz).1.norm (integrable_const M)
                (htilde_bd 0 (by omega) ⟨0, by omega⟩ z hz)
            _ = M := by rw [integral_const, probReal_univ, one_smul]
      have hsub_eq : p - (-p) = (2 : ℝ) • p := by
        rw [sub_neg_eq_add, two_smul]
      have hsub_norm : ‖p - (-p)‖ = 2 * R := by
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg zero_le_two, hp_norm]
      have hsm := hstrongF p (mem_univ _) (-p) (mem_univ _)
      rw [hsub_norm] at hsm
      have hcs : ⟪F p - F (-p), p - (-p)⟫_ℝ ≤ 4 * M * R := by
        calc ⟪F p - F (-p), p - (-p)⟫_ℝ
            ≤ ‖F p - F (-p)‖ * ‖p - (-p)‖ := real_inner_le_norm _ _
          _ ≤ (M + M) * (2 * R) := by
              rw [hsub_norm]
              exact mul_le_mul_of_nonneg_right
                ((norm_sub_le _ _).trans (add_le_add (hF_le p hp_ball) (hF_le (-p) hnp_ball)))
                (by positivity)
          _ = 4 * M * R := by ring
      have hmuR : mu * R ≤ M := by
        have h1 : (mu * R) * (4 * R) ≤ M * (4 * R) := by nlinarith
        exact le_of_mul_le_mul_right h1 (by positivity)
      rw [hR_eq] at hmuR
      dsimp only [alpha]
      rw [le_div_iff₀ hD_pos]
      linarith
    have hopt : ∀ z ∈ feasibleSet g, ∫ ω, ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ ∂μ ≤
        C_opt / ((T : ℝ) - 1) := fun z hz ↦
      stoch_strong_opt hg hstrongF hmu hDR halpha_ge heta hc_eps heps hrun hmd hdelta_L2'
        h2Vbar_nn (fun t ht ↦ (hv_mom t ht).1) (fun t ht ↦ (hv_mom t ht).2) hT hz
    have hfeas := stoch_strong_feas_of_zero_mem (μ := μ) hg hDR hzero hmu halpha_ge heta
      hrun hVM_nn hv_bd
    exact ⟨hopt, hdist, hfeas.2.1 (by omega), hfeas.2.2.1 (by omega), hfeas.2.2.2.2.1 hT,
      hfeas.2.2.2.2.2 hT⟩
  · obtain rfl : d = 0 := by omega
    have hT_pos : (0 : ℝ) < T := by positivity
    have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
      have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; linarith
    have hzero_vec : ∀ u v : EuclideanSpace ℝ (Fin 0), u = v := Subsingleton.elim
    have hg_le0 : ∀ u : EuclideanSpace ℝ (Fin 0), ∀ i, g i u ≤ 0 := fun u i ↦ by
      rw [hzero_vec u 0]; exact hzero i
    refine ⟨fun z _ ↦ ?_, hdist, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · have hpt : ∀ ω, ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ = 0 := fun ω ↦ by
        rw [hzero_vec (algStochStrongAvg T x ω - z) 0, inner_zero_right]
      simp_rw [hpt, integral_zero]; exact div_nonneg hC_opt_nn hTm1_pos.le
    · have hpt : ∀ ω, g i (x T ω) = g i 0 := fun ω ↦ congr_arg (g i) (hzero_vec _ 0)
      simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
      exact (hzero i).trans (div_nonneg hC_feas_nn hT_pos.le)
    · have hpt : ∀ ω, (Finset.univ.sup' hne fun i ↦ g i (x T ω)) =
          (Finset.univ.sup' hne fun i ↦ g i 0) :=
        fun ω ↦ Finset.sup'_congr hne rfl fun i _ ↦ congr_arg (g i) (hzero_vec _ 0)
      simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
      exact (Finset.sup'_le hne _ fun i _ ↦ hzero i).trans (div_nonneg hC_feas_nn hT_pos.le)
    · have hpt : ∀ ω, g i (algStochStrongAvg T x ω) = g i 0 :=
        fun ω ↦ congr_arg (g i) (hzero_vec _ 0)
      simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
      exact (hzero i).trans (div_nonneg (mul_nonneg zero_le_two hC_feas_nn) hT_pos.le)
    · have hpt : ∀ ω, (Finset.univ.sup' hne fun i ↦ g i (algStochStrongAvg T x ω)) =
          (Finset.univ.sup' hne fun i ↦ g i 0) :=
        fun ω ↦ Finset.sup'_congr hne rfl fun i _ ↦ congr_arg (g i) (hzero_vec _ 0)
      simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
      exact (Finset.sup'_le hne _ fun i _ ↦ hzero i).trans
        (div_nonneg (mul_nonneg zero_le_two hC_feas_nn) hT_pos.le)

/-- Infinite-horizon $\mathcal{O}(1/T)$ expected squared-distance rate for strongly monotone
mini-batch Stochastic OPCGM derived from the primitive mini-batch oracle assumptions via Chung's
harmonic stochastic approximation lemma (`ProbabilityTheory.chung_rate_harmonic_bigO` with
$\gamma = 1$, $q = 1$, $\mu_{\mathrm{Chung}} = 2$). -/
theorem thm_stochastic_strong_chung
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ftilde : ℕ → Fin b → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {LF D Lg lg mu M sigma c_eps : ℝ} {eta epsQP : ℕ → ℝ}
    {x y v Fbar : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hmu : 0 < mu) (hg : AssumpG g gradG D Lg lg)
    (hF : AssumpF F (2 * D + 4 * M / (M / D)) LF)
    (hstrongF : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F)
    (hb : 1 ≤ b)
    (hb_ge : 48 * sigma ^ 2 / (48 * LF ^ 2 + 12 * (M / D) ^ 2 * (2 * D + 4 * M / (M / D)) ^ 2) ≤
      (b : ℝ))
    (heta : ∀ t, eta t = 1 / (mu * ((t : ℝ) + 1)))
    (hc_eps : 0 ≤ c_eps) (heps : ∀ t, epsQP t ≤ c_eps / ((t : ℝ) + 1) ^ 2)
    (hrun : ∀ T, IsAlgStochRun Ftilde g gradG ℱ (M / D) eta epsQP (2 * D + 4 * M / (M / D)) T
      x y v Fbar)
    (hmeas : ∀ t, ∀ j : Fin b,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)))
    (hL2 : ∀ t, ∀ j : Fin b, MemLp (fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω)) 2 μ)
    (hmean : ∀ t, ∀ j : Fin b,
      μ[fun ω ↦ Ftilde t j (x t ω) ω - F (x t ω) | ℱ t] =ᵐ[μ] 0)
    (hvar : ∀ t, ∀ j : Fin b,
      ∫ ω, ‖Ftilde t j (x t ω) ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2)
    (horth : ∀ t, ∀ j k : Fin b, j ≠ k →
      ∫ ω, ⟪Ftilde t j (x t ω) ω - F (x t ω), Ftilde t k (x t ω) ω - F (x t ω)⟫_ℝ ∂μ = 0)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar)
    (hxStar_ext : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (2 * D + 4 * M / (M / D)), 0 ≤ ⟪F xStar, z - xStar⟫_ℝ) :
    ∃ M_rate ≥ 0, ∀ n : ℕ, ((n : ℝ) + 1) * ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤ M_rate := by
  let alpha : ℝ := M / D
  let R : ℝ := 2 * D + 4 * M / alpha
  let Vbar_sq : ℝ := 48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2
  let K : ℝ := 2 * Vbar_sq / mu ^ 2 + 4 * R * Real.sqrt c_eps / mu
  have hD_pos := hg.D_pos
  have halpha : 0 < alpha := div_pos hM hD_pos
  have hR_eq : R = 6 * D := by dsimp only [R, alpha]; field_simp [hM.ne', hD_pos.ne']; ring
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have hDR : D ≤ R := by rw [hR_eq]; linarith
  have hLF_nn := hF.nonneg
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hrec : ∀ n ≥ 0, (∫ ω, ‖x (n + 1) ω - xStar‖ ^ 2 ∂μ) ≤
      (1 - 2 / ((n : ℝ) + 1)) * (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) +
        K / ((n : ℝ) + 1) ^ (1 + (1 : ℝ)) := by
    intro n _
    obtain ⟨hmd, hdelta_L2, hdelta_var⟩ := isMartingaleDifference_miniBatch hb (hrun (n + 1))
      (fun t _ ↦ hmeas t) (fun t _ ↦ hL2 t) (fun t _ ↦ hmean t) (fun t _ ↦ hvar t)
      (fun t _ ↦ horth t)
    have hdelta_L2' : ∀ t < n + 1, MemLp (fun ω ↦ Fbar t ω - F (x t ω)) 2 μ := fun t ht ↦ by
      simpa only [ht, ↓reduceIte] using hdelta_L2 t
    have hdelta_var' : ∀ t < n + 1, ∫ ω, ‖Fbar t ω - F (x t ω)‖ ^ 2 ∂μ ≤ sigma ^ 2 / (b : ℝ) :=
      fun t ht ↦ by simpa only [ht, ↓reduceIte] using hdelta_var t ht
    have hv_mom := (hrun (n + 1)).integral_norm_v_sq_le hF hg hDR halpha hdelta_L2' hdelta_var'
      hb_pos hb_ge
    have hstep := step_expected_dist_sq_le hg hstrongF hmu hDR halpha
      (fun t _ ↦ heta t) hc_eps (fun t _ ↦ heps t) (hrun (n + 1)) hmd hdelta_L2'
      (fun t ht ↦ (hv_mom t ht).1) (fun t ht ↦ (hv_mom t ht).2) hxStar hxStar_ext
      (Nat.lt_succ_self n)
    rwa [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  obtain ⟨M_rate, hM_nn, hM_bd⟩ := ProbabilityTheory.chung_rate_harmonic_bigO
    (u := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    one_pos one_pos one_lt_two (by dsimp only [K, Vbar_sq]; positivity) hrec
  refine ⟨M_rate, hM_nn, fun n ↦ ?_⟩
  simpa only [Real.rpow_one] using hM_bd n

end StronglyMonotoneRates

/-! ### Non-Degenerate Strongly Monotone Stochastic Witness (`sigma > 0`) -/

section StrongWitness

/-- Non-degenerate 2D strongly monotone Stochastic OPCGM witness on `smoothedBallG (d := 2)` with
$F = \mathrm{id}$ ($\mu = 1$), $0 \in \mathcal{C}$, $x^* = 0$ satisfying the exterior VI condition
on $\overline{B}(0, R)$, genuine stochastic noise ($\sigma = 1 > 0$) on `coinProb T b`, and joint
satisfaction of all hypotheses and conclusions of `thm_stochastic_strong`. -/
theorem stochastic_strong_unitDisk_witness (T b : ℕ) (hT : 2 ≤ T) (hb : 1 ≤ b) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Ftilde := coinAddOracle T b F e0
    let D : ℝ := 1
    let mu : ℝ := 1
    let LF : ℝ := 6
    let M : ℝ := 7
    let sigma : ℝ := 1
    let alpha : ℝ := M / D
    let R : ℝ := 2 * D + 4 * M / alpha
    let Vbar_sq : ℝ := 48 * LF ^ 2 + 12 * alpha ^ 2 * R ^ 2
    let eta : ℕ → ℝ := fun t ↦ 1 / (mu * ((t : ℝ) + 1))
    let epsQP : ℕ → ℝ := fun _ ↦ 0
    let μ := coinProb T b
    let ℱ := coinFiltration T b
    let V_M : ℝ := 4 * M + 2 * alpha * R
    let T₀ : ℕ := max (Nat.ceil (alpha / mu)) 1
    let C_opt : ℝ := 2 * Vbar_sq / mu + 4 * R * Real.sqrt 0
    let C_dist : ℝ := 2 * Vbar_sq / mu ^ 2 + 4 * R * Real.sqrt 0 / mu
    let C_feas : ℝ := max (1 * R * (T₀ : ℝ))
      (max (2 * 1 * V_M / mu) (1 * V_M ^ 2 / (2 * mu ^ 2)))
    let hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ _⟩
    IsProbabilityMeasure μ ∧ 0 < sigma ∧
      ∃ x y v Fbar : ℕ → (Fin T → Fin b → Bool) → EuclideanSpace ℝ (Fin 2),
        (∀ ω, x 0 ω = WithLp.toLp 2 ![1 / 2, 0]) ∧
        IsAlgStochRun Ftilde (smoothedBallG (d := 2)) smoothedBallGradG ℱ alpha eta epsQP R T
          x y v Fbar ∧
        (∀ z ∈ feasibleSet (smoothedBallG (d := 2)),
          ∫ ω, ⟪F z, algStochStrongAvg T x ω - z⟫_ℝ ∂μ ≤ C_opt / ((T : ℝ) - 1)) ∧
        ∫ ω, ‖x T ω - 0‖ ^ 2 ∂μ ≤ C_dist / (T : ℝ) ∧
        (∀ i, ∫ ω, smoothedBallG (d := 2) i (x T ω) ∂μ ≤ C_feas / (T : ℝ)) ∧
        (∫ ω, (Finset.univ.sup' hne fun i ↦ smoothedBallG (d := 2) i (x T ω)) ∂μ ≤
          C_feas / (T : ℝ)) ∧
        (∀ i, ∫ ω, smoothedBallG (d := 2) i (algStochStrongAvg T x ω) ∂μ ≤
          2 * C_feas / (T : ℝ)) ∧
        (∫ ω, (Finset.univ.sup' hne fun i ↦ smoothedBallG (d := 2) i (algStochStrongAvg T x ω)) ∂μ ≤
          2 * C_feas / (T : ℝ)) := by
  intro F e0 Ftilde D mu LF M sigma alpha R Vbar_sq eta epsQP μ ℱ V_M T₀ C_opt C_dist C_feas hne
  let : IsProbabilityMeasure μ := isProbabilityMeasure_coinProb T b
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F := fun x _ y _ ↦ by
    dsimp only [F, mu]; rw [id_eq, id_eq, real_inner_self_eq_norm_sq, one_mul]
  have hR_val : R = 6 := by dsimp only [R, alpha, M, D]; norm_num
  have hF : AssumpF F R LF := ⟨by dsimp only [LF]; norm_num, hstrong.isMonotoneOperatorOn
    (by dsimp only [mu]; norm_num), continuous_id, fun z hz ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right, F, id_eq, hR_val] using hz⟩
  have hg := smoothedBall_assumpG (d := 2)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet (smoothedBallG (d := 2)) := by
    rw [feasibleSet_smoothedBallG]; exact Metric.mem_closedBall_self zero_le_one
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hx0 : x0 ∈ feasibleSet (smoothedBallG (d := 2)) := by
    rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x0, show ‖x0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 by
      dsimp only [x0]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num]
  have hDR : D ≤ R := by dsimp only [D]; rw [hR_val]; norm_num
  have he0_norm : ‖e0‖ = 1 := by
    nlinarith [norm_nonneg e0, show ‖e0‖ ^ 2 = 1 by
      dsimp only [e0]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num]
  obtain ⟨x, y, v, Fbar, hx0_eq, hrun, hmeas, hL2, hmean, hvar, horth⟩ :=
    exists_isAlgStochRun_coinAdd (F := F) (alpha := alpha) (R := R) hg hDR
      (by dsimp only [alpha, M, D]; norm_num) he0_norm hx0 eta epsQP (fun _ ↦ le_rfl) T b
  have htilde_bd : ∀ t < T, ∀ j : Fin b, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ ω, ‖Ftilde t j z ω‖ ≤ M := fun t _ j z hz ω ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right, hR_val] at hz
    dsimp only [Ftilde]
    rw [coinAddOracle_def]
    dsimp only [F, id_eq]
    have h1 := norm_add_le z (coinSign T b t j ω • e0)
    have h2 : ‖coinSign T b t j ω • e0‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one, coinSign_def]
      split_ifs <;> norm_num
    dsimp only [M]; linarith
  have hnoise_zero : ∫ ω, coinSign T b 0 ⟨0, by omega⟩ ω • e0 ∂μ = 0 := by
    let j0 : Fin b := ⟨0, by omega⟩
    have h0T : 0 < T := by omega
    have hdiff_eq : (fun ω ↦ Ftilde 0 j0 (x 0 ω) ω - F (x 0 ω)) =
        fun ω ↦ coinSign T b 0 j0 ω • e0 := by
      ext ω; dsimp only [Ftilde]; rw [coinAddOracle_def, add_sub_cancel_left]
    have hcond := hmean 0 h0T j0
    have hint_diff : Integrable (fun ω ↦ Ftilde 0 j0 (x 0 ω) ω - F (x 0 ω)) μ :=
      (hL2 0 h0T j0).integrable one_le_two
    have hset := setIntegral_condExp (ℱ.le 0) hint_diff MeasurableSet.univ
    have hzero_int : ∫ ω in Set.univ, (μ[fun ω ↦ Ftilde 0 j0 (x 0 ω) ω - F (x 0 ω) | ℱ 0]) ω ∂μ =
        0 := by
      rw [MeasureTheory.setIntegral_univ]
      calc ∫ ω, (μ[fun ω ↦ Ftilde 0 j0 (x 0 ω) ω - F (x 0 ω) | ℱ 0]) ω ∂μ
          = ∫ _, (0 : EuclideanSpace ℝ (Fin 2)) ∂μ := integral_congr_ae hcond
        _ = 0 := integral_zero _ _
    rw [← hdiff_eq, ← MeasureTheory.setIntegral_univ, ← hset, hzero_int]
  have hunb : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      Integrable (Ftilde 0 ⟨0, by omega⟩ z) μ ∧ ∫ ω, Ftilde 0 ⟨0, by omega⟩ z ω ∂μ = F z :=
    fun z _ ↦ by
      have heq : Ftilde 0 ⟨0, by omega⟩ z = fun ω ↦ F z + coinSign T b 0 ⟨0, by omega⟩ ω • e0 := by
        ext ω; dsimp only [Ftilde]; rw [coinAddOracle_def]
      refine ⟨Integrable.of_finite, ?_⟩
      rw [heq, integral_add (integrable_const (F z)) Integrable.of_finite,
        integral_const, probReal_univ, one_smul, hnoise_zero, add_zero]
  have hb_ge : 48 * sigma ^ 2 / Vbar_sq ≤ (b : ℝ) := by
    have hVbar_ge : 48 * sigma ^ 2 ≤ Vbar_sq := by
      dsimp only [Vbar_sq, sigma, LF, alpha, R, M, D]; norm_num
    exact (div_le_one (by dsimp only [Vbar_sq, LF, alpha, R, M, D]; norm_num)).mpr hVbar_ge |>.trans
      (by exact_mod_cast hb)
  have hrate := thm_stochastic_strong (μ := μ) (ℱ := ℱ) (F := F) (Ftilde := Ftilde)
    (M := M) (mu := mu) (LF := LF) (sigma := sigma) (c_eps := 0) (eta := eta) (epsQP := epsQP)
    (by dsimp only [M]; norm_num) (by dsimp only [mu]; norm_num) hg hzero
    hF hstrong hb hb_ge htilde_bd hunb (fun _ _ ↦ rfl) le_rfl
    (fun _ _ ↦ by dsimp only [epsQP]; positivity) hrun hmeas hL2 hmean hvar horth hT
  have hxStar0 : GameTheory.IsVariationalInequalitySol (feasibleSet (smoothedBallG (d := 2))) F 0 :=
    ⟨hzero, fun z _ ↦ by simp [F]⟩
  have hext0 : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, 0 ≤ ⟪F 0, z - 0⟫_ℝ :=
    fun _ _ ↦ by simp [F]
  have heq_hne : (⟨hg.2.2.2.2.2.2.2.2.choose, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin 1)).Nonempty) = hne := Subsingleton.elim _ _
  have hsup1 := hrate.2.2.2.1
  have hsup2 := hrate.2.2.2.2.2
  rw [heq_hne] at hsup1 hsup2
  exact ⟨inferInstance, by dsimp only [sigma]; norm_num, x, y, v, Fbar, hx0_eq, hrun, hrate.1,
    hrate.2.1 0 hxStar0 hext0, hrate.2.2.1, hsup1, hrate.2.2.2.2.1, hsup2⟩

end StrongWitness

end Papers.arxiv_2609_32981
end
