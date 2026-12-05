module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.ConvexIntegrationStep

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Limit Passage, Main Non-Uniqueness Theorem, and Dispersive Variants

Completes the convex integration argument from the Inductive Proposition
(`inductive_proposition_dispersive`): passes to the limit $u_q \to u$ in
$C_t^0 L_x^{k-\epsilon} \cap C_t^0 H_x^{\frac{1}{2}-\frac{1}{k}-\epsilon}$, establishes absolute
Fourier summability of $\mathbb{P}_{\neq 0}(u^k)$ in $C_t^0 \dot{H}_x^{-s}$, verifies the weak
singular formulation by passing to the limit in `\eqref{eq:weak_form_relax}`, and specializes the
general dispersive theorem to periodic $k$-gKdV, generalized Benjamin–Ono, and the dispersive
models of Section 6.3.

## Main declarations

* `non_uniqueness_dispersive`: non-uniqueness of weak singular solutions with zero initial data for
  any odd dispersive symbol $\ell$ satisfying $|\ell(\xi)/\xi| \le C_\ell |\xi|^r$ and $s > r + 1$.
* `non_uniqueness_gkdv`, `non_uniqueness_gkdv_k2`, `non_uniqueness_gkdv_ge3`: main non-uniqueness
  theorem for periodic $k$-gKdV (`\label{thm:main}`, `k = 2` and `k ≥ 3`, `s > 3`).
* `non_uniqueness_gbo`: non-uniqueness for periodic $k$-gBO (`\label{sec:gBO-variant}`, `s > 2`).
* `molinetTanakaSymbol`, `non_uniqueness_molinet_tanaka`: generalized Molinet–Tanaka dispersive
  models ($1 \le \alpha \le 2$, $s > \alpha + 1$).
* `mixedDispersiveSymbol`, `non_uniqueness_mixed_dispersive`: mixed constant-coefficient dispersion
  $c_3 \partial_x^3 - c_2 \mathcal{H}\partial_x^2 + c_1 \partial_x$ ($s > 3$).
* `fifthOrderKdVSymbol`, `non_uniqueness_fifth_order_kdv`: fifth-order dispersive model
  $\partial_t u + \partial_x^5 u + \sigma \partial_x(u^k) = 0$ ($s > 5$).

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * Section 1 (`\label{thm:main}`, L404–416).
  * Section 4 (Proof of Theorem `\ref{thm:main}` from Proposition `\ref{prop:ind}`, L993–1077).
  * Section 6.2 (`\label{sec:gBO-variant}`, L3775–3882).
  * Section 6.3 (`\label{sec:other-dispersive-variants}`, L3884–3982).
-/

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal BigOperators ContDiff
open PeriodicGKdV TauCeti

namespace Papers.arxiv_2606_06916

public section

noncomputable section

/-! ### 1. Private Limit-Passage Helpers -/

private theorem continuous_eval_slice'' (u : SmoothSpacetimeFun) (t : ℝ) :
    Continuous (u.eval t) :=
  u.slice_eval t ▸ (u.slice t).continuous_eval

private theorem memLp_smooth_eval (u : SmoothSpacetimeFun) (t : ℝ) (p : ℝ≥0∞) :
    MemLp (u.eval t) p circleMeasure := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image
    (continuous_eval_slice'' u t).norm.continuousOn
  exact MemLp.of_bound (continuous_eval_slice'' u t).aestronglyMeasurable (max M 0)
    (Eventually.of_forall fun x ↦ (hM ⟨x, Set.mem_univ x, rfl⟩).trans (le_max_left _ _))

private def smoothToLp (u : SmoothSpacetimeFun) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(TimeIcc, Lp ℝ p circleMeasure) where
  toFun t := (memLp_smooth_eval u t.1 p).toLp (u.eval t.1)
  continuous_toFun := by
    have huc : UniformContinuous (fun z : TimeIcc × UnitCircle ↦ u.eval z.1.1 z.2) :=
      CompactSpace.uniformContinuous_of_continuous
        (u.continuous_eval_uncurry.comp (continuous_subtype_val.prodMap continuous_id))
    rw [Metric.continuous_iff]
    intro t ε hε
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hst ↦ ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hae : (((memLp_smooth_eval u s.1 p).toLp (u.eval s.1) -
        (memLp_smooth_eval u t.1 p).toLp (u.eval t.1) : Lp ℝ p circleMeasure) :
          UnitCircle → ℝ) =ᵐ[circleMeasure] (u.eval s.1 - u.eval t.1) :=
      (Lp.coeFn_sub _ _).trans
        ((memLp_smooth_eval u s.1 p).coeFn_toLp.sub (memLp_smooth_eval u t.1 p).coeFn_toLp)
    rw [eLpNorm_congr_ae hae]
    have hle : eLpNorm (u.eval s.1 - u.eval t.1) p circleMeasure ≤ ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_le_of_ae_bound
        ((continuous_eval_slice'' u s.1).sub (continuous_eval_slice'' u t.1)).aestronglyMeasurable
        (C := ε / 2) (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp)
      exact le_of_lt (by
        simpa [Real.dist_eq, Real.norm_eq_abs] using hdist
          (by simpa [Prod.dist_eq, dist_self] using hst : dist (s, x) (t, x) < δ))
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)

private theorem norm_smoothToLp_sub (u v : SmoothSpacetimeFun) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : TimeIcc) : ‖smoothToLp u p t - smoothToLp v p t‖ =
      (eLpNorm (u.eval t.1 - v.eval t.1) p circleMeasure).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub (smoothToLp u p t) (smoothToLp v p t)).trans
    ((memLp_smooth_eval u t.1 p).coeFn_toLp.sub (memLp_smooth_eval v t.1 p).coeFn_toLp))]

private theorem norm_smoothToLp_apply (u : SmoothSpacetimeFun) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : TimeIcc) : ‖smoothToLp u p t‖ = (eLpNorm (u.eval t.1) p circleMeasure).toReal := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (memLp_smooth_eval u t.1 p).coeFn_toLp)

private theorem lpOneFourierCoeff_smoothToLp (u : SmoothSpacetimeFun) (ξ : ℤ) (t : TimeIcc) :
    lpOneFourierCoeff (smoothToLp u 1) ξ t = u.toTimeCoeff ξ t := by
  rw [lpOneFourierCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply]
  exact realFourierCoeff_congr_ae (memLp_smooth_eval u t.1 1).coeFn_toLp ξ

private theorem smoothToLp_zero_at (u : SmoothSpacetimeFun) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : TimeIcc) (ht : u.eval t.1 = 0) : smoothToLp u p t = 0 :=
  norm_eq_zero.1 (by rw [norm_smoothToLp_apply, ht, eLpNorm_zero, ENNReal.toReal_zero])

private theorem tendsto_of_geometric_diff {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → C(TimeIcc, E)} {M : ℝ} (hM : 0 ≤ M)
    (hdiff : ∀ q : ℕ, ∀ t : TimeIcc, ‖f (q + 1) t - f q t‖ ≤ M * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) :
    ∃ F : C(TimeIcc, E), Tendsto f atTop (𝓝 F) := by
  have hcauchy : CauchySeq f := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) M (by norm_num) fun q ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ (hdiff q t).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ one_le_two (Nat.le_succ q)
  exact cauchySeq_tendsto_of_complete hcauchy

private theorem tendsto_eval_of_tendsto_continuousMap {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → C(TimeIcc, E)} {F : C(TimeIcc, E)} (hf : Tendsto f atTop (𝓝 F)) (t : TimeIcc) :
    Tendsto (fun q ↦ f q t) atTop (𝓝 (F t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun q ↦ ContinuousMap.norm_coe_le_norm (f q - F) t) hf

private theorem lp_limit_ae_eq {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {uSeq : ℕ → SmoothSpacetimeFun} {u : C(TimeIcc, Lp ℝ 1 circleMeasure)}
    {u_p : C(TimeIcc, Lp ℝ p circleMeasure)}
    (hu1 : Tendsto (fun q ↦ smoothToLp (uSeq q) 1) atTop (𝓝 u))
    (hup : Tendsto (fun q ↦ smoothToLp (uSeq q) p) atTop (𝓝 u_p)) (t : TimeIcc) :
    (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ) := by
  let g1 : Lp ℝ 1 circleMeasure := ((Lp.memLp (u_p t)).mono_exponent hp.out).toLp (u_p t)
  have hg1_ae : (g1 : UnitCircle → ℝ) =ᵐ[circleMeasure] (u_p t : UnitCircle → ℝ) :=
    ((Lp.memLp (u_p t)).mono_exponent hp.out).coeFn_toLp
  have h1 : Tendsto (fun q ↦ smoothToLp (uSeq q) 1 t) atTop (𝓝 (u t)) :=
    tendsto_eval_of_tendsto_continuousMap hu1 t
  have hp_t : Tendsto (fun q ↦ smoothToLp (uSeq q) p t) atTop (𝓝 (u_p t)) :=
    tendsto_eval_of_tendsto_continuousMap hup t
  have h1_g1 : Tendsto (fun q ↦ smoothToLp (uSeq q) 1 t) atTop (𝓝 g1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hp_t ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hp_t
    rw [Lp.norm_def, Lp.norm_def]
    have hae1 : ((smoothToLp (uSeq q) 1 t - g1 : Lp ℝ 1 circleMeasure) :
        UnitCircle → ℝ) =ᵐ[circleMeasure]
        ((smoothToLp (uSeq q) p t - u_p t : Lp ℝ p circleMeasure) : UnitCircle → ℝ) :=
      ((Lp.coeFn_sub (smoothToLp (uSeq q) 1 t) g1).trans
        (((memLp_smooth_eval (uSeq q) t.1 1).coeFn_toLp.trans
          (memLp_smooth_eval (uSeq q) t.1 p).coeFn_toLp.symm).sub hg1_ae)).trans
        (Lp.coeFn_sub (smoothToLp (uSeq q) p t) (u_p t)).symm
    rw [eLpNorm_congr_ae hae1]
    have hle : eLpNorm ((smoothToLp (uSeq q) p t - u_p t : Lp ℝ p circleMeasure) :
        UnitCircle → ℝ) 1 circleMeasure ≤
      eLpNorm ((smoothToLp (uSeq q) p t - u_p t : Lp ℝ p circleMeasure) :
        UnitCircle → ℝ) p circleMeasure := eLpNorm_le_eLpNorm_of_exponent_le hp.out
    exact ENNReal.toReal_mono (Lp.memLp (smoothToLp (uSeq q) p t - u_p t)).eLpNorm_lt_top.ne hle
  exact hg1_ae.symm.trans (by rw [tendsto_nhds_unique h1_g1 h1])

private theorem norm_tsum_le_of_le {ι E : Type*} [NormedAddCommGroup E] {f : ι → E} {g : ι → ℝ}
    (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i :=
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h hg
  (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum h hsn hg)

private theorem lt_abs_of_notMem_Icc_ceil {R : ℝ} {ξ : ℤ}
    (hξ : ξ ∉ Finset.Icc (-(⌈max R 0⌉₊ : ℤ)) (⌈max R 0⌉₊ : ℤ)) : R < |(ξ : ℝ)| := by
  have hnot : ¬ (-(⌈max R 0⌉₊ : ℤ) ≤ ξ ∧ ξ ≤ (⌈max R 0⌉₊ : ℤ)) := by
    simpa [Finset.mem_Icc] using hξ
  have hgt : (⌈max R 0⌉₊ : ℝ) < |(ξ : ℝ)| := by
    rcases lt_or_ge ξ (-(⌈max R 0⌉₊ : ℤ)) with h1 | h1
    · have : ((⌈max R 0⌉₊ : ℤ) : ℝ) < -(ξ : ℝ) := by
        exact_mod_cast Int.lt_neg_of_lt_neg (by simpa using h1)
      exact this.trans_le (neg_le_abs _)
    · have h2 : (⌈max R 0⌉₊ : ℤ) < ξ := lt_of_not_ge fun hle ↦ hnot ⟨h1, hle⟩
      have : ((⌈max R 0⌉₊ : ℤ) : ℝ) < (ξ : ℝ) := by exact_mod_cast h2
      exact this.trans_le (le_abs_self _)
  exact (le_max_left R 0).trans_lt ((Nat.le_ceil (max R 0)).trans_lt hgt)

private def smoothToCircleSobolev (α : ℝ) (u : SmoothSpacetimeFun) {R : ℝ}
    (_hR : ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0) :
    C(TimeIcc, CircleSobolev α ℂ) :=
  let S : Finset ℤ := Finset.Icc (-(⌈max R 0⌉₊ : ℤ)) (⌈max R 0⌉₊ : ℤ)
  ∑ ξ ∈ S, ⟨fun t ↦ CircleSobolev.single (s := α) ξ (u.toTimeCoeff ξ t),
    (CircleSobolev.single (s := α) ξ).continuous.comp (u.toTimeCoeff ξ).continuous⟩

private theorem smoothToCircleSobolev_coeff (α : ℝ) (u : SmoothSpacetimeFun) {R : ℝ}
    (hR : ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0)
    (t : TimeIcc) (ξ : ℤ) :
    (smoothToCircleSobolev α u hR t).coeff ξ = realFourierCoeff (u.eval t.1) ξ := by
  let S : Finset ℤ := Finset.Icc (-(⌈max R 0⌉₊ : ℤ)) (⌈max R 0⌉₊ : ℤ)
  have heval : smoothToCircleSobolev α u hR t =
      ∑ η ∈ S, CircleSobolev.single (s := α) η (u.toTimeCoeff η t) := by
    change (∑ η ∈ S, (⟨fun s ↦ CircleSobolev.single (s := α) η (u.toTimeCoeff η s),
      (CircleSobolev.single (s := α) η).continuous.comp (u.toTimeCoeff η).continuous⟩ :
        C(TimeIcc, CircleSobolev α ℂ))) t = _
    simp [ContinuousMap.coe_sum]
  rw [heval, CircleSobolev.coeff_sum, Finset.sum_apply]
  have hterm : ∀ η ∈ S, (CircleSobolev.single (s := α) η (u.toTimeCoeff η t)).coeff ξ =
      if η = ξ then realFourierCoeff (u.eval t.1) ξ else 0 := fun η _ ↦ by
    rw [CircleSobolev.coeff_single, Pi.single_apply]
    by_cases h : ξ = η
    · subst h; simp [SmoothSpacetimeFun.toTimeCoeff_apply]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hξ
  · rfl
  · exact (hR t.1 ξ (lt_abs_of_notMem_Icc_ceil hξ)).symm

private theorem circleSobolev_norm_le_dotSobolevNorm {α α' : ℝ} (hα : α ≤ α')
    (a : CircleSobolev α ℂ) (ha0 : a.coeff 0 = 0) (hm : MemDotSobolev α' a.coeff) :
    ‖a‖ ≤ (2 : ℝ) ^ (max α 0) * dotSobolevNorm α' a.coeff := by
  rw [memDotSobolev_def] at hm
  have hsq : ‖a‖ ^ 2 ≤ ((2 : ℝ) ^ (max α 0) * dotSobolevNorm α' a.coeff) ^ 2 := by
    rw [CircleSobolev.norm_sq_eq_tsum, mul_pow, dotSobolevNorm_sq, dotSobolevNormSq_def,
      ← tsum_mul_left]
    have hbound : ∀ n : ℤ, CircleSobolev.weight (2 * α) n * ‖a.coeff n‖ ^ 2 ≤
        ((2 : ℝ) ^ (max α 0)) ^ 2 *
          (if n = 0 then 0 else |(n : ℝ)| ^ (2 * α') * ‖a.coeff n‖ ^ 2) := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [ha0]
      · simp only [hn, ↓reduceIte, CircleSobolev.weight_def]
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have hn0 : (0 : ℝ) < |(n : ℝ)| := zero_lt_one.trans_le hn1
        have hw : (1 + |(n : ℝ)|) ^ (2 * α) ≤
            ((2 : ℝ) ^ (max α 0)) ^ 2 * |(n : ℝ)| ^ (2 * α') := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (max α 0)) 2, ← Real.rpow_mul zero_le_two,
            Nat.cast_ofNat, mul_comm (max α 0) 2]
          by_cases hneg : α ≤ 0
          · rw [max_eq_right hneg, mul_zero, Real.rpow_zero, one_mul]
            exact (Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          · push Not at hneg
            rw [max_eq_left hneg.le]
            calc (1 + |(n : ℝ)|) ^ (2 * α)
                ≤ (2 * |(n : ℝ)|) ^ (2 * α) :=
                  Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              _ = (2 : ℝ) ^ (2 * α) * |(n : ℝ)| ^ (2 * α) :=
                  Real.mul_rpow zero_le_two hn0.le
              _ ≤ (2 : ℝ) ^ (2 * α) * |(n : ℝ)| ^ (2 * α') :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
        calc (1 + |(n : ℝ)|) ^ (2 * α) * ‖a.coeff n‖ ^ 2
            ≤ (((2 : ℝ) ^ (max α 0)) ^ 2 * |(n : ℝ)| ^ (2 * α')) * ‖a.coeff n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hw (sq_nonneg _)
          _ = ((2 : ℝ) ^ (max α 0)) ^ 2 * (|(n : ℝ)| ^ (2 * α') * ‖a.coeff n‖ ^ 2) := by ring
    exact Summable.tsum_le_tsum hbound (CircleSobolev.hasSum_norm_sq a).summable (hm.mul_left _)
  have hR_nn : 0 ≤ (2 : ℝ) ^ (max α 0) * dotSobolevNorm α' a.coeff :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (dotSobolevNorm_nonneg _ _)
  nlinarith [norm_nonneg a, sq_nonneg (‖a‖ - (2 : ℝ) ^ (max α 0) * dotSobolevNorm α' a.coeff)]

private theorem const_zero_coeff (s : ℝ) (ξ : ℤ) :
    (RealCircleSobolev.const s 0).toCircleSobolev.coeff ξ = 0 := by
  rw [RealCircleSobolev.const_toCircleSobolev, CircleSobolev.coeff_single, Complex.ofReal_zero]
  simp [Pi.single_apply]

private theorem isWeakSingularDispersiveSol_of_coeff_eq {k : ℕ} {σ : ℝ} {ℓ : ℤ → ℝ} {s₁ s₂ : ℝ}
    {u₁ : C(TimeIcc, RealCircleSobolev s₁)} {u₂ : C(TimeIcc, RealCircleSobolev s₂)}
    (hcoeff : ∀ (t : TimeIcc) (ξ : ℤ),
      (u₁ t).toCircleSobolev.coeff ξ = (u₂ t).toCircleSobolev.coeff ξ)
    (hsol : IsWeakSingularDispersiveSol k σ ℓ s₁ (RealCircleSobolev.const s₁ 0) u₁) :
    IsWeakSingularDispersiveSol k σ ℓ s₂ (RealCircleSobolev.const s₂ 0) u₂ := by
  have htc : sobolevFourierCoeff u₁ = sobolevFourierCoeff u₂ := by
    ext ξ t; rw [sobolevFourierCoeff_apply, sobolevFourierCoeff_apply]; exact hcoeff t ξ
  rw [isWeakSingularDispersiveSol_def] at hsol ⊢
  rcases hsol with ⟨s', hsum, hweak⟩
  refine ⟨s', htc ▸ hsum, fun φ ↦ ?_⟩
  have hzero : fourierPairing (fun ξ ↦ (RealCircleSobolev.const s₁ 0).toCircleSobolev.coeff ξ)
        (realFourierCoeff (φ.eval 0)) =
      fourierPairing (fun ξ ↦ (RealCircleSobolev.const s₂ 0).toCircleSobolev.coeff ξ)
        (realFourierCoeff (φ.eval 0)) := by
    congr 1; ext ξ; rw [const_zero_coeff, const_zero_coeff]
  rw [← hzero, ← hweak φ]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  split_ifs with ht
  · congr 1
    · congr 1
      · exact congrArg (fun a ↦ fourierPairing a _) (funext fun ξ ↦ (hcoeff ⟨t, ht⟩ ξ).symm)
      · exact congrArg (fun a ↦ dotFourierPairing a _) (funext fun ξ ↦ (hcoeff ⟨t, ht⟩ ξ).symm)
    · rw [htc]
  · rfl

private theorem intervalIntegrable_Icc_if (F : C(TimeIcc, ℝ)) :
    IntervalIntegrable
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then F ⟨t, ht⟩ else 0) volume 0 1 := by
  refine (ContinuousOn.congr (f := fun t ↦ F (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    (F.continuous.comp continuous_projIcc).continuousOn fun t ht ↦ ?_).intervalIntegrable_of_Icc
      zero_le_one
  simp only [ht, ↓reduceDIte]
  exact congrArg F (Set.projIcc_of_mem zero_le_one ht).symm

private theorem integral_Icc_if_abs_le {F : C(TimeIcc, ℝ)} {B : ℝ}
    (hB : ∀ t : TimeIcc, |F t| ≤ B) :
    |∫ t in (0 : ℝ)..1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then F ⟨t, ht⟩ else 0| ≤ B := by
  calc |∫ t in (0 : ℝ)..1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then F ⟨t, ht⟩ else 0|
      ≤ ∫ t in (0 : ℝ)..1, |if ht : t ∈ Set.Icc (0 : ℝ) 1 then F ⟨t, ht⟩ else 0| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, B := by
        refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_Icc_if F).abs
          intervalIntegrable_const fun t ht ↦ ?_
        simp only [ht, ↓reduceDIte]; exact hB ⟨t, ht⟩
    _ = B := by simp

private theorem lam_ge_two_pow {lam : ℕ → ℝ}
    (hpow : ∀ q, ∃ m : ℕ, lam q = (2 : ℝ) ^ m)
    (hinc : ∀ q, lam q < lam (q + 1)) (q : ℕ) : (2 : ℝ) ^ q ≤ lam q := by
  induction q with
  | zero =>
    obtain ⟨m, hm⟩ := hpow 0
    rw [hm, pow_zero]; exact one_le_pow₀ one_le_two
  | succ q ih =>
    obtain ⟨m₁, hm₁⟩ := hpow q
    obtain ⟨m₂, hm₂⟩ := hpow (q + 1)
    have hlt : m₁ < m₂ := by
      by_contra hle; push Not at hle
      have : lam (q + 1) ≤ lam q := by
        rw [hm₁, hm₂]; exact pow_le_pow_right₀ one_le_two hle
      linarith [hinc q]
    have hm1_ge : q ≤ m₁ := by
      by_contra hlt'; push Not at hlt'
      have : lam q < (2 : ℝ) ^ q := by
        rw [hm₁]; exact pow_lt_pow_right₀ one_lt_two hlt'
      linarith
    rw [hm₂]; exact pow_le_pow_right₀ one_le_two (by omega)

private theorem tendsto_lam_rpow_atTop {lam : ℕ → ℝ}
    (hpow : ∀ q, ∃ m : ℕ, lam q = (2 : ℝ) ^ m) (hinc : ∀ q, lam q < lam (q + 1)) :
    Tendsto (fun q : ℕ ↦ lam q ^ ((3 : ℝ) / 2)) atTop atTop := by
  refine tendsto_atTop_mono (fun q ↦ ?_)
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).mono_right le_rfl)
  calc (2 : ℝ) ^ q ≤ lam q := lam_ge_two_pow hpow hinc q
    _ = lam q ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ lam q ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le
          ((one_le_pow₀ one_le_two).trans (lam_ge_two_pow hpow hinc q)) (by norm_num)

private theorem absSummable_fiber_bounds {k : ℕ} {s : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k (-s) (fun _ ↦ u)) {φ : SmoothPeriodicTimeTestFun 1}
    {Cφ : ℝ} (hCφ : ∀ η : ℤ, η ≠ 0 → ‖((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η‖ ≤
      Cφ * |(η : ℝ)| ^ (-s)) :
    (Summable fun η : ℤ ↦ ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
      if η = 0 then (0 : ℝ) else ‖∏ i, u (ξ.1 i)‖ * |(η : ℝ)| ^ (-s)) ∧
    (∀ (η : ℤ) (t : TimeIcc),
      ‖if η = 0 then (0 : ℂ) else nonZeroFourierProdCoeff k (fun _ ↦ u) η t *
          starRingEnd ℂ (realFourierCoeff (φ.dx 1 t.1) η)‖ ≤
        Cφ * ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
          if η = 0 then (0 : ℝ) else ‖∏ i, u (ξ.1 i)‖ * |(η : ℝ)| ^ (-s)) := by
  let g : (Fin k → ℤ) → ℝ := fun ξ ↦
    if (∑ i, ξ i) = 0 then 0 else ‖∏ i, u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)
  have hg : Summable g := (isAbsSummableProduct_def k (-s) (fun _ ↦ u)).1 hu
  have hfib : ∀ η : ℤ, Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
      if η = 0 then (0 : ℝ) else ‖∏ i, u (ξ.1 i)‖ * |(η : ℝ)| ^ (-s) := fun η ↦
    (hg.subtype (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = η)).congr fun ξ ↦ by
      rw [Function.comp_apply]; dsimp only [g]; rw [ξ.2]
  have houter : Summable fun η : ℤ ↦ ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
      if η = 0 then (0 : ℝ) else ‖∏ i, u (ξ.1 i)‖ * |(η : ℝ)| ^ (-s) := by
    have hsig : Summable fun p : Σ η : ℤ, {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ g p.2.1 :=
      (Equiv.sigmaFiberEquiv (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i)).summable_iff.2 hg
    refine hsig.sigma.congr fun η ↦ tsum_congr fun ξ ↦ ?_
    dsimp only [g]; rw [ξ.2]
  refine ⟨houter, fun η t ↦ ?_⟩
  by_cases hη : η = 0
  · simp [hη]
  · simp only [hη, ↓reduceIte, norm_mul, RCLike.norm_conj,
      nonZeroFourierProdCoeff_of_ne_zero k _ hη]
    have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ (-s) :=
      Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 hη)) _
    have hfib_η : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ ‖∏ i, u (ξ.1 i)‖ :=
      ((hfib η).mul_right (|(η : ℝ)| ^ (-s))⁻¹).congr fun ξ ↦ by
        simp [hη, mul_inv_cancel_right₀ hη_pos.ne']
    have hts : ‖∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, u (ξ.1 i) t‖ ≤
        ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ‖∏ i, u (ξ.1 i)‖ :=
      norm_tsum_le_of_le hfib_η fun ξ ↦ by
        simpa [Finset.prod_apply] using ContinuousMap.norm_coe_le_norm (∏ i, u (ξ.1 i)) t
    have hdx : ‖realFourierCoeff (φ.dx 1 t.1) η‖ ≤ Cφ * |(η : ℝ)| ^ (-s) := by
      have h := (ContinuousMap.norm_coe_le_norm
        (((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η) t).trans (hCφ η hη)
      simpa [SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dxFun_eval,
        testFunToSmoothSpacetime_dx] using h
    calc ‖∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, u (ξ.1 i) t‖ *
          ‖realFourierCoeff (φ.dx 1 t.1) η‖
        ≤ (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ‖∏ i, u (ξ.1 i)‖) * (Cφ * |(η : ℝ)| ^ (-s)) :=
          mul_le_mul hts hdx (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
      _ = Cφ * ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ‖∏ i, u (ξ.1 i)‖ * |(η : ℝ)| ^ (-s) := by
          rw [tsum_mul_right]; ring

private theorem continuous_nonZeroProd_pairing {k : ℕ} {s : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k (-s) (fun _ ↦ u)) {φ : SmoothPeriodicTimeTestFun 1}
    {Cφ : ℝ} (hCφ : ∀ η : ℤ, η ≠ 0 → ‖((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η‖ ≤
      Cφ * |(η : ℝ)| ^ (-s)) :
    Continuous fun t : TimeIcc ↦
      dotFourierPairing (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ u) η t)
        (realFourierCoeff (φ.dx 1 t.1)) := by
  obtain ⟨houter, hbd⟩ := absSummable_fiber_bounds hu hCφ
  have hfun : (fun t : TimeIcc ↦
      dotFourierPairing (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ u) η t)
        (realFourierCoeff (φ.dx 1 t.1))) =
    fun t ↦ (∑' η : ℤ, if η = 0 then (0 : ℂ) else nonZeroFourierProdCoeff k (fun _ ↦ u) η t *
      starRingEnd ℂ (realFourierCoeff (φ.dx 1 t.1) η)).re := funext fun t ↦ by
    rw [dotFourierPairing_def]
  rw [hfun]
  refine Complex.continuous_re.comp (continuous_tsum (fun η ↦ ?_) (houter.mul_left Cφ) hbd)
  by_cases hη : η = 0
  · simp only [hη, ↓reduceIte]; exact continuous_const
  · simp only [hη, ↓reduceIte]
    have hφc : Continuous fun t : TimeIcc ↦ realFourierCoeff (φ.dx 1 t.1) η :=
      (((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η).continuous.congr fun t ↦ by
        simp [SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dxFun_eval,
          testFunToSmoothSpacetime_dx]
    exact (continuous_nonZeroFourierProdCoeff hu η).mul (Complex.conjCLE.continuous.comp hφc)

private theorem summable_nonZeroProd_pairing {k : ℕ} {s : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k (-s) (fun _ ↦ u)) {φ : SmoothPeriodicTimeTestFun 1}
    {Cφ : ℝ} (hCφ : ∀ η : ℤ, η ≠ 0 → ‖((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η‖ ≤
      Cφ * |(η : ℝ)| ^ (-s)) (t : TimeIcc) :
    Summable fun η : ℤ ↦ if η = 0 then (0 : ℂ) else nonZeroFourierProdCoeff k (fun _ ↦ u) η t *
      starRingEnd ℂ (realFourierCoeff (φ.dx 1 t.1) η) := by
  obtain ⟨houter, hbd⟩ := absSummable_fiber_bounds hu hCφ
  exact Summable.of_norm_bounded (houter.mul_left Cφ) (fun η ↦ hbd η t)

private theorem lpOne_fc_norm_le (v : C(TimeIcc, Lp ℝ 1 circleMeasure)) (ξ : ℤ) (t : TimeIcc) :
    ‖lpOneFourierCoeff v ξ t‖ ≤ ‖v‖ := by
  rw [lpOneFourierCoeff_apply]
  exact (norm_realFourierCoeff_lp_le (v t) ξ).trans (ContinuousMap.norm_coe_le_norm v t)

private theorem lpOne_fc_sub_smooth_le (u : C(TimeIcc, Lp ℝ 1 circleMeasure))
    (uq : SmoothSpacetimeFun) (ξ : ℤ) (t : TimeIcc) :
    ‖lpOneFourierCoeff u ξ t - realFourierCoeff (uq.eval t.1) ξ‖ ≤
      ‖smoothToLp uq 1 - u‖ := by
  rw [← SmoothSpacetimeFun.toTimeCoeff_apply, ← lpOneFourierCoeff_smoothToLp, norm_sub_rev,
    lpOneFourierCoeff_apply, lpOneFourierCoeff_apply, ← lpOneFourierCLM_apply,
    ← lpOneFourierCLM_apply, ← map_sub, lpOneFourierCLM_apply]
  exact (norm_realFourierCoeff_lp_le (smoothToLp uq 1 t - u t) ξ).trans
    (ContinuousMap.norm_coe_le_norm (smoothToLp uq 1 - u) t)

private theorem continuous_pair_dt (φ : SmoothPeriodicTimeTestFun 1)
    (v : C(TimeIcc, Lp ℝ 1 circleMeasure)) :
    Continuous fun t : TimeIcc ↦
      fourierPairing (fun ξ ↦ lpOneFourierCoeff v ξ t) (realFourierCoeff (φ.dt t.1)) := by
  let ψdt := (testFunToSmoothSpacetime φ).dtFun
  have hsum : Summable fun ξ : ℤ ↦ ‖ψdt.toTimeCoeff ξ‖ := by
    simpa using (memWienerST_def 0 ψdt.toTimeCoeff).1 (ψdt.memWienerST 0)
  have hfun : (fun t : TimeIcc ↦
      fourierPairing (fun ξ ↦ lpOneFourierCoeff v ξ t) (realFourierCoeff (φ.dt t.1))) =
    fun t ↦ (∑' ξ : ℤ, lpOneFourierCoeff v ξ t * starRingEnd ℂ (ψdt.toTimeCoeff ξ t)).re :=
    funext fun t ↦ by
      rw [fourierPairing_def]; congr 1; refine tsum_congr fun ξ ↦ ?_
      rw [SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dtFun_eval,
        testFunToSmoothSpacetime_dt]
  rw [hfun]
  refine Complex.continuous_re.comp (continuous_tsum (fun ξ ↦
    (lpOneFourierCoeff v ξ).continuous.mul
      (Complex.conjCLE.continuous.comp (ψdt.toTimeCoeff ξ).continuous))
    (hsum.mul_left ‖v‖) fun ξ t ↦ by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (lpOne_fc_norm_le v ξ t) (ContinuousMap.norm_coe_le_norm _ t)
      (norm_nonneg _) (norm_nonneg _))

private theorem pair_dt_diff_le (φ : SmoothPeriodicTimeTestFun 1)
    (u : C(TimeIcc, Lp ℝ 1 circleMeasure)) (uq : SmoothSpacetimeFun) (t : TimeIcc) :
    |fourierPairing (fun ξ ↦ lpOneFourierCoeff u ξ t) (realFourierCoeff (φ.dt t.1)) -
      fourierPairing (fun ξ ↦ realFourierCoeff (uq.eval t.1) ξ) (realFourierCoeff (φ.dt t.1))| ≤
      (∑' ξ : ℤ, ‖((testFunToSmoothSpacetime φ).dtFun).toTimeCoeff ξ‖) *
        ‖smoothToLp uq 1 - u‖ := by
  let ψdt := (testFunToSmoothSpacetime φ).dtFun
  have hsum : Summable fun ξ : ℤ ↦ ‖ψdt.toTimeCoeff ξ‖ := by
    simpa using (memWienerST_def 0 ψdt.toTimeCoeff).1 (ψdt.memWienerST 0)
  have hev : ∀ ξ : ℤ, realFourierCoeff (φ.dt t.1) ξ = ψdt.toTimeCoeff ξ t := fun ξ ↦ by
    rw [SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dtFun_eval,
      testFunToSmoothSpacetime_dt]
  have hs_u : Summable fun ξ : ℤ ↦ lpOneFourierCoeff u ξ t *
      starRingEnd ℂ (realFourierCoeff (φ.dt t.1) ξ) :=
    Summable.of_norm_bounded (hsum.mul_left ‖u‖) fun ξ ↦ by
      rw [hev, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (lpOne_fc_norm_le u ξ t) (ContinuousMap.norm_coe_le_norm _ t)
        (norm_nonneg _) (norm_nonneg _)
  have hs_q : Summable fun ξ : ℤ ↦ realFourierCoeff (uq.eval t.1) ξ *
      starRingEnd ℂ (realFourierCoeff (φ.dt t.1) ξ) :=
    Summable.of_norm_bounded (hsum.mul_left ‖smoothToLp uq 1‖) fun ξ ↦ by
      rw [hev, ← SmoothSpacetimeFun.toTimeCoeff_apply uq, ← lpOneFourierCoeff_smoothToLp uq,
        norm_mul, RCLike.norm_conj]
      exact mul_le_mul (lpOne_fc_norm_le _ ξ t) (ContinuousMap.norm_coe_le_norm _ t)
        (norm_nonneg _) (norm_nonneg _)
  rw [fourierPairing_def, fourierPairing_def, ← Complex.sub_re, ← hs_u.tsum_sub hs_q]
  exact (Complex.abs_re_le_norm _).trans <|
    (norm_tsum_le_of_le (hsum.mul_left ‖smoothToLp uq 1 - u‖) fun ξ ↦ by
      rw [← sub_mul, hev, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (lpOne_fc_sub_smooth_le u uq ξ t) (ContinuousMap.norm_coe_le_norm _ t)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by rw [tsum_mul_left, mul_comm])

private theorem summable_disp_test {ℓ : ℤ → ℝ} {r Cℓ : ℝ}
    (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (φ : SmoothPeriodicTimeTestFun 1) :
    Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else
      |ℓ ξ| * ‖(testFunToSmoothSpacetime φ).toTimeCoeff ξ‖ := by
  let ψ := testFunToSmoothSpacetime φ
  have hdot := (memDotWienerST_def (r + 1) ψ.toTimeCoeff).1 (ψ.memDotWienerST (r + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ ?_)
    (hdot.mul_left Cℓ)
  split_ifs with hξ
  · simp
  · have hξ0 : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hξ)
    have hb := hbound ξ hξ; rw [abs_div, div_le_iff₀ hξ0] at hb
    have hℓ : |ℓ ξ| ≤ Cℓ * |(ξ : ℝ)| ^ (r + 1) := by
      calc |ℓ ξ| ≤ Cℓ * |(ξ : ℝ)| ^ r * |(ξ : ℝ)| := hb
        _ = Cℓ * (|(ξ : ℝ)| ^ r * |(ξ : ℝ)| ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
        _ = Cℓ * |(ξ : ℝ)| ^ (r + 1) := by rw [← Real.rpow_add hξ0]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)

private theorem disp_term_bound {ℓ : ℤ → ℝ} (φ : SmoothPeriodicTimeTestFun 1)
    {c : ℂ} {M : ℝ} (hc : ‖c‖ ≤ M) (ξ : ℤ) (t : TimeIcc) :
    ‖if ξ = 0 then (0 : ℂ) else c * starRingEnd ℂ (I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ)‖
      ≤ M * (if ξ = 0 then (0 : ℝ) else |ℓ ξ| * ‖(testFunToSmoothSpacetime φ).toTimeCoeff ξ‖) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, ↓reduceIte, norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hφ : ‖realFourierCoeff (φ.eval t.1) ξ‖ ≤ ‖(testFunToSmoothSpacetime φ).toTimeCoeff ξ‖ := by
      rw [← testFunToSmoothSpacetime_eval, ← SmoothSpacetimeFun.toTimeCoeff_apply]
      exact ContinuousMap.norm_coe_le_norm _ t
    exact mul_le_mul hc (mul_le_mul_of_nonneg_left hφ (abs_nonneg _)) (by positivity)
      ((norm_nonneg c).trans hc)

private theorem continuous_pair_disp {ℓ : ℤ → ℝ} {r Cℓ : ℝ}
    (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (φ : SmoothPeriodicTimeTestFun 1) (v : C(TimeIcc, Lp ℝ 1 circleMeasure)) :
    Continuous fun t : TimeIcc ↦
      dotFourierPairing (fun ξ ↦ lpOneFourierCoeff v ξ t)
        (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ) := by
  let ψ := testFunToSmoothSpacetime φ
  have hfun : (fun t : TimeIcc ↦
      dotFourierPairing (fun ξ ↦ lpOneFourierCoeff v ξ t)
        (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ)) =
    fun t ↦ (∑' ξ : ℤ, if ξ = 0 then (0 : ℂ) else lpOneFourierCoeff v ξ t *
      starRingEnd ℂ (I * (ℓ ξ : ℂ) * ψ.toTimeCoeff ξ t)).re := funext fun t ↦ by
    rw [dotFourierPairing_def]; congr 1; refine tsum_congr fun ξ ↦ ?_
    split_ifs <;> simp [ψ, SmoothSpacetimeFun.toTimeCoeff_apply]
  rw [hfun]
  refine Complex.continuous_re.comp (continuous_tsum (fun ξ ↦ by
    by_cases hξ : ξ = 0
    · simp only [hξ, ↓reduceIte]; exact continuous_const
    · simp only [hξ, ↓reduceIte]
      exact (lpOneFourierCoeff v ξ).continuous.mul (Complex.conjCLE.continuous.comp
        (continuous_const.mul (ψ.toTimeCoeff ξ).continuous)))
    ((summable_disp_test hbound φ).mul_left ‖v‖) fun ξ t ↦ by
    simpa [ψ, SmoothSpacetimeFun.toTimeCoeff_apply] using
      disp_term_bound (ℓ := ℓ) φ (lpOne_fc_norm_le v ξ t) ξ t)

private theorem pair_disp_diff_le {ℓ : ℤ → ℝ} {r Cℓ : ℝ}
    (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (φ : SmoothPeriodicTimeTestFun 1) (u : C(TimeIcc, Lp ℝ 1 circleMeasure))
    (uq : SmoothSpacetimeFun) (t : TimeIcc) :
    |dotFourierPairing (fun ξ ↦ lpOneFourierCoeff u ξ t)
        (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ) -
      dotFourierPairing (fun ξ ↦ realFourierCoeff (uq.eval t.1) ξ)
        (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ)| ≤
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else
        |ℓ ξ| * ‖(testFunToSmoothSpacetime φ).toTimeCoeff ξ‖) * ‖smoothToLp uq 1 - u‖ := by
  have hℓ_sum := summable_disp_test hbound φ
  have hs_u := Summable.of_norm_bounded (hℓ_sum.mul_left ‖u‖) fun ξ ↦
    disp_term_bound (ℓ := ℓ) φ (lpOne_fc_norm_le u ξ t) ξ t
  have hs_q := Summable.of_norm_bounded (hℓ_sum.mul_left ‖smoothToLp uq 1‖) fun ξ ↦
    disp_term_bound (ℓ := ℓ) (c := realFourierCoeff (uq.eval t.1) ξ) φ (by
      rw [← SmoothSpacetimeFun.toTimeCoeff_apply uq, ← lpOneFourierCoeff_smoothToLp uq]
      exact lpOne_fc_norm_le _ ξ t) ξ t
  rw [dotFourierPairing_def, dotFourierPairing_def, ← Complex.sub_re, ← hs_u.tsum_sub hs_q]
  exact (Complex.abs_re_le_norm _).trans <|
    (norm_tsum_le_of_le (hℓ_sum.mul_left ‖smoothToLp uq 1 - u‖) fun ξ ↦ by
      have h := disp_term_bound (ℓ := ℓ) φ (lpOne_fc_sub_smooth_le u uq ξ t) ξ t
      by_cases hξ : ξ = 0 <;> simp only [hξ, ↓reduceIte, sub_self, norm_zero, mul_zero] at h ⊢
      · exact le_rfl
      · rw [← sub_mul]; exact h).trans_eq (by rw [tsum_mul_left, mul_comm])

private theorem pair_nonlin_diff_le {k : ℕ} {s R : ℝ}
    {u : C(TimeIcc, Lp ℝ 1 circleMeasure)} {uq : SmoothSpacetimeFun}
    (habs_u : IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u))
    (habs_q : IsAbsSummableProduct k (-s) (fun _ ↦ uq.toTimeCoeff))
    (htrunc : ∀ ξ : ℤ, |(ξ : ℝ)| ≤ R → uq.toTimeCoeff ξ = lpOneFourierCoeff u ξ)
    (hfreq : ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (uq.eval t) ξ = 0)
    {φ : SmoothPeriodicTimeTestFun 1} {Cφ : ℝ} (hCφ_nn : 0 ≤ Cφ)
    (hCφ_s : ∀ η : ℤ, η ≠ 0 →
      ‖((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η‖ ≤ Cφ * |(η : ℝ)| ^ (-s))
    (t : TimeIcc) :
    |dotFourierPairing (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ lpOneFourierCoeff u) η t)
        (realFourierCoeff (φ.dx 1 t.1)) -
      dotFourierPairing (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ uq.toTimeCoeff) η t)
        (realFourierCoeff (φ.dx 1 t.1))| ≤
      Cφ * ∑' ξ : Fin k → ℤ,
        if (∑ i, ξ i) = 0 ∨ ∀ i : Fin k, |(ξ i : ℝ)| ≤ R then 0
        else ‖∏ i, lpOneFourierCoeff u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) := by
  let tail : (Fin k → ℤ) → ℝ := fun ξ ↦
    if (∑ i, ξ i) = 0 ∨ ∀ i : Fin k, |(ξ i : ℝ)| ≤ R then 0
    else ‖∏ i, lpOneFourierCoeff u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)
  have hgU : Summable fun ξ : Fin k → ℤ ↦
      if (∑ i, ξ i) = 0 then (0 : ℝ)
      else ‖∏ i, lpOneFourierCoeff u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s) :=
    (isAbsSummableProduct_def k (-s) _).1 habs_u
  have htail_sum : Summable tail :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [tail]; split_ifs <;> positivity) (fun ξ ↦ by
      dsimp [tail]; by_cases h0 : (∑ i, ξ i) = 0
      · simp [h0]
      · simp only [h0, false_or, ↓reduceIte]; split_ifs
        · positivity
        · exact le_rfl) hgU
  have hsig : Summable fun p : Σ η : ℤ, {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ tail p.2.1 :=
    (Equiv.sigmaFiberEquiv (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i)).summable_iff.2 htail_sum
  have hfib_eq : (∑' η : ℤ, ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1) =
      ∑' ξ : Fin k → ℤ, tail ξ := by
    rw [← hsig.tsum_sigma' (fun η ↦ htail_sum.subtype _)]
    exact (Equiv.sigmaFiberEquiv (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i)).tsum_eq tail
  have hmode : ∀ η : ℤ,
      ‖(if η = 0 then (0 : ℂ) else nonZeroFourierProdCoeff k (fun _ ↦ lpOneFourierCoeff u) η t *
          starRingEnd ℂ (realFourierCoeff (φ.dx 1 t.1) η)) -
        (if η = 0 then (0 : ℂ) else nonZeroFourierProdCoeff k (fun _ ↦ uq.toTimeCoeff) η t *
          starRingEnd ℂ (realFourierCoeff (φ.dx 1 t.1) η))‖ ≤
        Cφ * ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1 := by
    intro η; by_cases hη : η = 0
    · simp only [hη, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg hCφ_nn (tsum_nonneg fun _ ↦ by dsimp [tail]; split_ifs <;> positivity)
    · simp only [hη, ↓reduceIte, ← sub_mul, norm_mul, RCLike.norm_conj,
        nonZeroFourierProdCoeff_of_ne_zero k _ hη]
      have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ (-s) :=
        Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 hη)) _
      have hsu : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
          ∏ i, lpOneFourierCoeff u (ξ.1 i) t :=
        Summable.of_norm_bounded (((hgU.subtype _).mul_right (|(η : ℝ)| ^ (-s))⁻¹).congr
          (g := fun ξ ↦ ‖∏ i, lpOneFourierCoeff u (ξ.1 i)‖) fun ξ ↦ by
            rw [Function.comp_apply, ξ.2]; simp [hη, mul_inv_cancel_right₀ hη_pos.ne']) fun ξ ↦ by
          simpa [Finset.prod_apply] using
            ContinuousMap.norm_coe_le_norm (∏ i, lpOneFourierCoeff u (ξ.1 i)) t
      have hsq : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
          ∏ i, uq.toTimeCoeff (ξ.1 i) t :=
        have hgQ := (isAbsSummableProduct_def k (-s) _).1 habs_q
        Summable.of_norm_bounded (((hgQ.subtype _).mul_right (|(η : ℝ)| ^ (-s))⁻¹).congr
          (g := fun ξ ↦ ‖∏ i, uq.toTimeCoeff (ξ.1 i)‖) fun ξ ↦ by
            rw [Function.comp_apply, ξ.2]; simp [hη, mul_inv_cancel_right₀ hη_pos.ne']) fun ξ ↦ by
          simpa [Finset.prod_apply] using
            ContinuousMap.norm_coe_le_norm (∏ i, uq.toTimeCoeff (ξ.1 i)) t
      rw [← hsu.tsum_sub hsq]
      have htb : ∀ ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
          ‖(∏ i, lpOneFourierCoeff u (ξ.1 i) t) - (∏ i, uq.toTimeCoeff (ξ.1 i) t)‖ ≤
            tail ξ.1 * (|(η : ℝ)| ^ (-s))⁻¹ := fun ξ ↦ by
        by_cases hall : ∀ i : Fin k, |(ξ.1 i : ℝ)| ≤ R
        · have hpeq : (∏ i, uq.toTimeCoeff (ξ.1 i) t) = ∏ i, lpOneFourierCoeff u (ξ.1 i) t :=
            Finset.prod_congr rfl fun i _ ↦ by rw [htrunc (ξ.1 i) (hall i)]
          rw [hpeq, sub_self, norm_zero]
          exact mul_nonneg (by dsimp [tail]; split_ifs <;> positivity) (inv_nonneg.2 hη_pos.le)
        · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
          have hq0 : (∏ i, uq.toTimeCoeff (ξ.1 i) t) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by rw [SmoothSpacetimeFun.toTimeCoeff_apply]; exact hfreq t.1 _ hi₀)
          rw [hq0, sub_zero]
          have hnot : ¬((∑ i, ξ.1 i) = 0 ∨ ∀ i : Fin k, |(ξ.1 i : ℝ)| ≤ R) := by
            rw [ξ.2]; push Not; exact ⟨hη, i₀, hi₀⟩
          dsimp only [tail]; simp only [hnot, ↓reduceIte]
          rw [ξ.2, mul_inv_cancel_right₀ hη_pos.ne']
          simpa [Finset.prod_apply] using
            ContinuousMap.norm_coe_le_norm (∏ i, lpOneFourierCoeff u (ξ.1 i)) t
      have hts : ‖∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
            ((∏ i, lpOneFourierCoeff u (ξ.1 i) t) - (∏ i, uq.toTimeCoeff (ξ.1 i) t))‖ ≤
          (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1) * (|(η : ℝ)| ^ (-s))⁻¹ :=
        (norm_tsum_le_of_le ((htail_sum.subtype _).mul_right _) htb).trans_eq tsum_mul_right
      have hdx : ‖realFourierCoeff (φ.dx 1 t.1) η‖ ≤ Cφ * |(η : ℝ)| ^ (-s) := by
        have h := (ContinuousMap.norm_coe_le_norm
          (((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η) t).trans (hCφ_s η hη)
        simpa [SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dxFun_eval,
          testFunToSmoothSpacetime_dx] using h
      calc _ ≤ ((∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1) * (|(η : ℝ)| ^ (-s))⁻¹) *
              (Cφ * |(η : ℝ)| ^ (-s)) :=
            mul_le_mul hts hdx (norm_nonneg _)
              (mul_nonneg (tsum_nonneg fun _ ↦ by dsimp [tail]; split_ifs <;> positivity)
                (inv_nonneg.2 hη_pos.le))
        _ = Cφ * ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1 := by
            rw [show ((∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1) *
                (|(η : ℝ)| ^ (-s))⁻¹) * (Cφ * |(η : ℝ)| ^ (-s)) =
              Cφ * (∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, tail ξ.1) *
                ((|(η : ℝ)| ^ (-s))⁻¹ * |(η : ℝ)| ^ (-s)) by ring,
              inv_mul_cancel₀ hη_pos.ne', mul_one]
  rw [dotFourierPairing_def, dotFourierPairing_def, ← Complex.sub_re,
    ← (summable_nonZeroProd_pairing habs_u hCφ_s t).tsum_sub
      (summable_nonZeroProd_pairing habs_q hCφ_s t)]
  exact (Complex.abs_re_le_norm _).trans <|
    (norm_tsum_le_of_le (hsig.sigma.mul_left Cφ) hmode).trans_eq (by rw [tsum_mul_left, hfib_eq])

private theorem pair_err_le {s : ℝ} (Eq : SmoothSpacetimeFun) {φ : SmoothPeriodicTimeTestFun 1}
    {Cφ : ℝ} (hCφ_s : ∀ η : ℤ, η ≠ 0 →
      ‖((testFunToSmoothSpacetime φ).dxFun 1).toTimeCoeff η‖ ≤ Cφ * |(η : ℝ)| ^ (-s)) :
    Continuous (fun t : TimeIcc ↦
      dotFourierPairing (fun η ↦ realFourierCoeff (Eq.eval t.1) η)
        (realFourierCoeff (φ.dx 1 t.1))) ∧
    ∀ t : TimeIcc, |dotFourierPairing (fun η ↦ realFourierCoeff (Eq.eval t.1) η)
        (realFourierCoeff (φ.dx 1 t.1))| ≤ Cφ * dotWienerSTNorm (-s) Eq.toTimeCoeff := by
  let ψdx := (testFunToSmoothSpacetime φ).dxFun 1
  have hdom := ((memDotWienerST_def (-s) Eq.toTimeCoeff).1 (Eq.memDotWienerST (-s))).mul_left Cφ
  have hb : ∀ (η : ℤ) (t : TimeIcc),
      ‖if η = 0 then (0 : ℂ) else realFourierCoeff (Eq.eval t.1) η *
          starRingEnd ℂ (realFourierCoeff (φ.dx 1 t.1) η)‖ ≤
        Cφ * (if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ (-s) * ‖Eq.toTimeCoeff η‖) := fun η t ↦ by
    by_cases hη : η = 0
    · simp [hη]
    · simp only [hη, ↓reduceIte, norm_mul, RCLike.norm_conj]
      have hdx : ‖realFourierCoeff (φ.dx 1 t.1) η‖ ≤ Cφ * |(η : ℝ)| ^ (-s) := by
        have h := (ContinuousMap.norm_coe_le_norm (ψdx.toTimeCoeff η) t).trans (hCφ_s η hη)
        simpa [ψdx, SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dxFun_eval,
          testFunToSmoothSpacetime_dx] using h
      have hEq : ‖realFourierCoeff (Eq.eval t.1) η‖ ≤ ‖Eq.toTimeCoeff η‖ := by
        rw [← SmoothSpacetimeFun.toTimeCoeff_apply]
        exact ContinuousMap.norm_coe_le_norm (Eq.toTimeCoeff η) t
      calc _ ≤ ‖Eq.toTimeCoeff η‖ * (Cφ * |(η : ℝ)| ^ (-s)) :=
            mul_le_mul hEq hdx (norm_nonneg _) (norm_nonneg _)
        _ = Cφ * (|(η : ℝ)| ^ (-s) * ‖Eq.toTimeCoeff η‖) := by ring
  refine ⟨?_, fun t ↦ ?_⟩
  · have hfun : (fun t : TimeIcc ↦ dotFourierPairing (fun η ↦ realFourierCoeff (Eq.eval t.1) η)
        (realFourierCoeff (φ.dx 1 t.1))) = fun t ↦ (∑' η : ℤ, if η = 0 then (0 : ℂ) else
        Eq.toTimeCoeff η t * starRingEnd ℂ (ψdx.toTimeCoeff η t)).re := funext fun t ↦ by
      rw [dotFourierPairing_def]; congr 1; refine tsum_congr fun η ↦ ?_
      split_ifs <;> simp [ψdx, SmoothSpacetimeFun.toTimeCoeff_apply,
        SmoothSpacetimeFun.dxFun_eval, testFunToSmoothSpacetime_dx]
    rw [hfun]
    refine Complex.continuous_re.comp (continuous_tsum (fun η ↦ by
      by_cases hη : η = 0
      · simp only [hη, ↓reduceIte]; exact continuous_const
      · simp only [hη, ↓reduceIte]
        exact (Eq.toTimeCoeff η).continuous.mul
          (Complex.conjCLE.continuous.comp (ψdx.toTimeCoeff η).continuous)) hdom fun η t ↦ by
      simpa [ψdx, SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.dxFun_eval,
        testFunToSmoothSpacetime_dx] using hb η t)
  · rw [dotFourierPairing_def]
    have h := norm_tsum_le_of_le hdom (fun η ↦ hb η t)
    rw [tsum_mul_left, ← dotWienerSTNorm_def] at h
    exact (Complex.abs_re_le_norm _).trans h

private theorem limit_isWeakSingularDispersiveSol {k : ℕ} {σ : ℝ} {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s : ℝ}
    (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    {uSeq ESeq : ℕ → SmoothSpacetimeFun} {lam : ℕ → ℝ} {u : C(TimeIcc, Lp ℝ 1 circleMeasure)}
    (hu_tendsto : Tendsto (fun q ↦ smoothToLp (uSeq q) 1) atTop (𝓝 u))
    (hlam_tendsto : Tendsto (fun q ↦ lam q ^ ((3 : ℝ) / 2)) atTop atTop)
    (hrel : ∀ q, IsRelaxedDispersiveSol k σ ℓ (uSeq q) (ESeq q))
    (hsupp0 : ∀ q, (uSeq q).eval 0 = 0)
    (hfreq : ∀ q (t : ℝ) (ξ : ℤ), lam q ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| →
      realFourierCoeff ((uSeq q).eval t) ξ = 0)
    (htrunc : ∀ q (ξ : ℤ), |(ξ : ℝ)| ≤ lam q ^ ((3 : ℝ) / 2) →
      (uSeq q).toTimeCoeff ξ = lpOneFourierCoeff u ξ)
    (hE_small : ∀ q, dotWienerSTNorm (-s) (ESeq q).toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200))
    (habs_q : ∀ q, IsAbsSummableProduct k (-s) (fun _ ↦ (uSeq q).toTimeCoeff))
    (habs_u : IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u)) :
    IsWeakSingularDispersiveSol k σ ℓ (-1) (RealCircleSobolev.const (-1) 0)
      (lpOneCurveToSobolev u) := by
  rw [isWeakSingularDispersiveSol_def]
  have hsc : sobolevFourierCoeff (lpOneCurveToSobolev u) = lpOneFourierCoeff u := by
    ext ξ t; rw [sobolevFourierCoeff_apply, lpOneCurveToSobolev_coeff]
  refine ⟨-s, hsc ▸ habs_u, fun φ ↦ ?_⟩
  have hrhs0 : -fourierPairing (fun ξ ↦ (RealCircleSobolev.const (-1) 0).toCircleSobolev.coeff ξ)
      (realFourierCoeff (φ.eval 0)) = 0 := by rw [fourierPairing_def]; simp
  rw [hrhs0]
  let ψdx := (testFunToSmoothSpacetime φ).dxFun 1
  obtain ⟨Cφ, hCφ_nn, hCφ_pow⟩ := exists_norm_toTimeCoeff_le_pow ψdx ⌈s⌉₊
  have hCφ_s : ∀ η : ℤ, η ≠ 0 → ‖ψdx.toTimeCoeff η‖ ≤ Cφ * |(η : ℝ)| ^ (-s) := fun η hη ↦ by
    have hη1 : (1 : ℝ) ≤ |(η : ℝ)| := by exact_mod_cast Int.one_le_abs hη
    exact (hCφ_pow η hη).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hη1 (by linarith [Nat.le_ceil s])) hCφ_nn)
  let tailU : ℕ → (Fin k → ℤ) → ℝ := fun q ξ ↦
    if (∑ i, ξ i) = 0 ∨ ∀ i : Fin k, |(ξ i : ℝ)| ≤ lam q ^ ((3 : ℝ) / 2) then 0
    else ‖∏ i, lpOneFourierCoeff u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)
  have htail_tendsto : Tendsto (fun q ↦ ∑' ξ : Fin k → ℤ, tailU q ξ) atTop (𝓝 0) := by
    rw [← (tsum_zero : (∑' _ : Fin k → ℤ, (0 : ℝ)) = 0)]
    refine tendsto_tsum_of_dominated_convergence ((isAbsSummableProduct_def k (-s) _).1 habs_u)
      (fun ξ ↦ ?_) (Eventually.of_forall fun q ξ ↦ by
        rw [Real.norm_of_nonneg (by dsimp [tailU]; split_ifs <;> positivity)]
        dsimp [tailU]; by_cases h0 : (∑ i, ξ i) = 0
        · simp [h0]
        · simp only [h0, false_or, ↓reduceIte]; split_ifs
          · positivity
          · exact le_rfl)
    obtain ⟨Q, hQ⟩ := (tendsto_atTop_atTop.1 hlam_tendsto) (∑ i : Fin k, |(ξ i : ℝ)|)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨Q, fun q hq ↦ ?_⟩)
    have hall : ∀ i : Fin k, |(ξ i : ℝ)| ≤ lam q ^ ((3 : ℝ) / 2) := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (hQ q hq)
    simp [tailU, hall]
  let B1 := ∑' ξ : ℤ, ‖((testFunToSmoothSpacetime φ).dtFun).toTimeCoeff ξ‖
  let B2 := ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else
    |ℓ ξ| * ‖(testFunToSmoothSpacetime φ).toTimeCoeff ξ‖
  let errBound : ℕ → ℝ := fun q ↦
    (B1 + B2) * ‖smoothToLp (uSeq q) 1 - u‖ + |σ| * Cφ * (∑' ξ, tailU q ξ) +
    Cφ * (2 : ℝ) ^ (-(q : ℤ) - 200)
  have herr_tendsto : Tendsto errBound atTop (𝓝 0) := by
    have h1 : Tendsto (fun q ↦ (B1 + B2) * ‖smoothToLp (uSeq q) 1 - u‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hu_tendsto).const_mul (B1 + B2)
    have h2 : Tendsto (fun q ↦ |σ| * Cφ * (∑' ξ, tailU q ξ)) atTop (𝓝 0) := by
      simpa using htail_tendsto.const_mul (|σ| * Cφ)
    have h3 : Tendsto (fun q : ℕ ↦ Cφ * (2 : ℝ) ^ (-(q : ℤ) - 200)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun q : ℕ ↦ (Cφ * (2 : ℝ) ^ (-200 : ℤ)) * (1 / 2 : ℝ) ^ q)
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul (Cφ * (2 : ℝ) ^ (-200 : ℤ))
      refine hpow.congr fun q ↦ ?_
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg (2 : ℝ) (q : ℤ), zpow_natCast,
        one_div, inv_pow]; ring
    simpa [errBound] using (h1.add h2).add h3
  have hI_le : ∀ q : ℕ,
      |∫ t in (0 : ℝ)..1,
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          fourierPairing (fun ξ ↦ (lpOneCurveToSobolev u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dt t)) +
          dotFourierPairing (fun ξ ↦ (lpOneCurveToSobolev u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ) +
          σ * dotFourierPairing
            (fun η ↦ nonZeroFourierProdCoeff k
              (fun _ ↦ sobolevFourierCoeff (lpOneCurveToSobolev u)) η ⟨t, ht⟩)
            (realFourierCoeff (φ.dx 1 t))
        else 0| ≤ errBound q := by
    intro q
    let Lq : C(TimeIcc, ℝ) :=
      ⟨fun t ↦ fourierPairing (fun ξ ↦ realFourierCoeff ((uSeq q).eval t.1) ξ)
          (realFourierCoeff (φ.dt t.1)) +
        dotFourierPairing (fun ξ ↦ realFourierCoeff ((uSeq q).eval t.1) ξ)
          (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ) +
        σ * dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ (uSeq q).toTimeCoeff) η t)
          (realFourierCoeff (φ.dx 1 t.1)), by
        have h1c := (continuous_pair_dt φ (smoothToLp (uSeq q) 1)).congr fun t ↦
          congrArg (fun a ↦ fourierPairing a _) (funext fun ξ ↦ by
            rw [lpOneFourierCoeff_smoothToLp, SmoothSpacetimeFun.toTimeCoeff_apply])
        have h2c := (continuous_pair_disp hbound φ (smoothToLp (uSeq q) 1)).congr fun t ↦
          congrArg (fun a ↦ dotFourierPairing a _) (funext fun ξ ↦ by
            rw [lpOneFourierCoeff_smoothToLp, SmoothSpacetimeFun.toTimeCoeff_apply])
        exact (h1c.add h2c).add (continuous_const.mul
          (continuous_nonZeroProd_pairing (habs_q q) hCφ_s))⟩
    let Lu : C(TimeIcc, ℝ) :=
      ⟨fun t ↦ fourierPairing (fun ξ ↦ lpOneFourierCoeff u ξ t) (realFourierCoeff (φ.dt t.1)) +
        dotFourierPairing (fun ξ ↦ lpOneFourierCoeff u ξ t)
          (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ) +
        σ * dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ lpOneFourierCoeff u) η t)
          (realFourierCoeff (φ.dx 1 t.1)),
        ((continuous_pair_dt φ u).add (continuous_pair_disp hbound φ u)).add
          (continuous_const.mul (continuous_nonZeroProd_pairing habs_u hCφ_s))⟩
    let Rq : C(TimeIcc, ℝ) :=
      ⟨fun t ↦ dotFourierPairing (fun η ↦ realFourierCoeff ((ESeq q).eval t.1) η)
          (realFourierCoeff (φ.dx 1 t.1)), (pair_err_le (ESeq q) hCφ_s).1⟩
    have hLqRq : (∫ t in (0 : ℝ)..1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then Lq ⟨t, ht⟩ else 0) =
        ∫ t in (0 : ℝ)..1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then Rq ⟨t, ht⟩ else 0 :=
      relaxedDispersive_weak_identity hodd (hrel q) ⟨lam q ^ ((3 : ℝ) / 2), hfreq q⟩ (hsupp0 q) φ
    have hgoal_eq : (∫ t in (0 : ℝ)..1,
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          fourierPairing (fun ξ ↦ (lpOneCurveToSobolev u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dt t)) +
          dotFourierPairing (fun ξ ↦ (lpOneCurveToSobolev u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
            (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ) +
          σ * dotFourierPairing
            (fun η ↦ nonZeroFourierProdCoeff k
              (fun _ ↦ sobolevFourierCoeff (lpOneCurveToSobolev u)) η ⟨t, ht⟩)
            (realFourierCoeff (φ.dx 1 t))
        else 0) = (∫ t in (0 : ℝ)..1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then (Lu - Lq) ⟨t, ht⟩ else 0) +
        ∫ t in (0 : ℝ)..1, if ht : t ∈ Set.Icc (0 : ℝ) 1 then Rq ⟨t, ht⟩ else 0 := by
      rw [← hLqRq, ← intervalIntegral.integral_add (intervalIntegrable_Icc_if (Lu - Lq))
        (intervalIntegrable_Icc_if Lq)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      split_ifs with ht
      · simp only [Lu, Lq, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
          lpOneCurveToSobolev_coeff, hsc]; ring
      · simp
    rw [hgoal_eq]
    have hdiff_pt : ∀ t : TimeIcc, |(Lu - Lq) t| ≤
        (B1 + B2) * ‖smoothToLp (uSeq q) 1 - u‖ + |σ| * Cφ * (∑' ξ, tailU q ξ) := fun t ↦ by
      let d1 := fourierPairing (fun ξ ↦ lpOneFourierCoeff u ξ t) (realFourierCoeff (φ.dt t.1)) -
        fourierPairing (fun ξ ↦ realFourierCoeff ((uSeq q).eval t.1) ξ)
          (realFourierCoeff (φ.dt t.1))
      let d2 := dotFourierPairing (fun ξ ↦ lpOneFourierCoeff u ξ t)
          (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ) -
        dotFourierPairing (fun ξ ↦ realFourierCoeff ((uSeq q).eval t.1) ξ)
          (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t.1) ξ)
      let d3 := dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ lpOneFourierCoeff u) η t)
          (realFourierCoeff (φ.dx 1 t.1)) -
        dotFourierPairing (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ (uSeq q).toTimeCoeff) η t)
          (realFourierCoeff (φ.dx 1 t.1))
      have h1 : |d1| ≤ B1 * ‖smoothToLp (uSeq q) 1 - u‖ := pair_dt_diff_le φ u (uSeq q) t
      have h2 : |d2| ≤ B2 * ‖smoothToLp (uSeq q) 1 - u‖ := pair_disp_diff_le hbound φ u (uSeq q) t
      have h3 : |σ| * |d3| ≤ |σ| * (Cφ * ∑' ξ, tailU q ξ) := mul_le_mul_of_nonneg_left
        (pair_nonlin_diff_le habs_u (habs_q q) (htrunc q) (hfreq q) hCφ_nn hCφ_s t) (abs_nonneg σ)
      have htri : |d1 + d2 + σ * d3| ≤ |d1| + |d2| + |σ| * |d3| := by
        simpa [abs_mul] using
          (abs_add_le (d1 + d2) (σ * d3)).trans (add_le_add (abs_add_le d1 d2) le_rfl)
      rw [show (Lu - Lq) t = d1 + d2 + σ * d3 by dsimp [Lu, Lq, d1, d2, d3]; ring]; linarith
    have hRq_pt : ∀ t : TimeIcc, |Rq t| ≤ Cφ * (2 : ℝ) ^ (-(q : ℤ) - 200) := fun t ↦
      ((pair_err_le (ESeq q) hCφ_s).2 t).trans (mul_le_mul_of_nonneg_left (hE_small q).le hCφ_nn)
    exact (abs_add_le _ _).trans
      (add_le_add (integral_Icc_if_abs_le hdiff_pt) (integral_Icc_if_abs_le hRq_pt))
  exact abs_eq_zero.1 (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds herr_tendsto (Eventually.of_forall hI_le))
    (abs_nonneg _))

private theorem limit_sobolev_reg {k : ℕ} (hk3 : 3 ≤ k) {σ : ℝ} {ℓ : ℤ → ℝ}
    {uSeq : ℕ → SmoothSpacetimeFun} {lam : ℕ → ℝ} {u : C(TimeIcc, Lp ℝ 1 circleMeasure)}
    (hfc_conv : ∀ ξ : ℤ, Tendsto (fun q ↦ (uSeq q).toTimeCoeff ξ) atTop (𝓝 (lpOneFourierCoeff u ξ)))
    (hfreq_u : ∀ q (t : ℝ) (ξ : ℤ), lam q ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| →
      realFourierCoeff ((uSeq q).eval t) ξ = 0)
    (hfreq_diff : ∀ q (t : ℝ) (ξ : ℤ),
      realFourierCoeff ((uSeq (q + 1)).eval t - (uSeq q).eval t) ξ ≠ 0 →
        |(ξ : ℝ)| < lam (q + 1) ^ ((3 : ℝ) / 2))
    (hmean0 : ∀ q t, realFourierCoeff ((uSeq q).eval t) 0 = 0)
    (h0u : u ⟨0, by norm_num⟩ = 0)
    (hSob_all : ∀ α : ℝ, 0 < α → α < (1 : ℝ) / 2 - 1 / (k : ℝ) →
      ∃ Cα > 0, ∀ q : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotSobolevNorm α (realFourierCoeff ((uSeq (q + 1)).eval t - (uSeq q).eval t)) ≤
          Cα * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)))
    (hweak_u : IsWeakSingularDispersiveSol k σ ℓ (-1) (RealCircleSobolev.const (-1) 0)
      (lpOneCurveToSobolev u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
      (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
      u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
      IsWeakSingularDispersiveSol k σ ℓ ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
        (RealCircleSobolev.const _ 0) u_H := by
  let α : ℝ := (1 : ℝ) / 2 - 1 / (k : ℝ) - ε
  have hthr_pos : (0 : ℝ) < (1 : ℝ) / 2 - 1 / (k : ℝ) := by
    have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3']
  let α' : ℝ := max α (((1 : ℝ) / 2 - 1 / (k : ℝ)) / 2)
  obtain ⟨Cα, hCα_pos, hCα⟩ := hSob_all α'
    (lt_of_lt_of_le (half_pos hthr_pos) (le_max_right _ _))
    (max_lt (by dsimp [α]; linarith) (half_lt_self hthr_pos))
  let uSobSeq : ℕ → C(TimeIcc, CircleSobolev α ℂ) := fun q ↦
    smoothToCircleSobolev α (uSeq q) (hfreq_u q)
  have hSob_diff : ∀ (q : ℕ) (t : TimeIcc), ‖uSobSeq (q + 1) t - uSobSeq q t‖ ≤
      ((2 : ℝ) ^ (max α 0) * Cα) * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := fun q t ↦ by
    have hcoeff_sub : (uSobSeq (q + 1) t - uSobSeq q t).coeff =
        realFourierCoeff ((uSeq (q + 1)).eval t.1 - (uSeq q).eval t.1) := by
      ext ξ; rw [CircleSobolev.coeff_sub, Pi.sub_apply, smoothToCircleSobolev_coeff,
        smoothToCircleSobolev_coeff]
      have hadd : (uSeq (q + 1)).eval t.1 =
          fun x ↦ ((uSeq (q + 1)).eval t.1 - (uSeq q).eval t.1) x + (uSeq q).eval t.1 x :=
        funext fun x ↦ by simp
      have hlin := realFourierCoeff_add
        (((continuous_eval_slice'' (uSeq (q + 1)) t.1).sub
          (continuous_eval_slice'' (uSeq q) t.1)).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((continuous_eval_slice'' (uSeq q) t.1).integrable_of_hasCompactSupport
          (.of_compactSpace _)) ξ
      rw [← hadd] at hlin; exact (eq_sub_of_add_eq hlin.symm).symm
    have h0 : (uSobSeq (q + 1) t - uSobSeq q t).coeff 0 = 0 := by
      rw [CircleSobolev.coeff_sub, Pi.sub_apply, smoothToCircleSobolev_coeff,
        smoothToCircleSobolev_coeff, hmean0 (q + 1), hmean0 q, sub_self]
    have hmem : MemDotSobolev α' (uSobSeq (q + 1) t - uSobSeq q t).coeff := by
      rw [hcoeff_sub, memDotSobolev_def]
      refine summable_of_ne_finset_zero
        (s := Finset.Icc (-(⌈max (lam (q + 1) ^ ((3 : ℝ) / 2)) 0⌉₊ : ℤ))
          (⌈max (lam (q + 1) ^ ((3 : ℝ) / 2)) 0⌉₊ : ℤ)) fun ξ hξ ↦ ?_
      have hzero : realFourierCoeff ((uSeq (q + 1)).eval t.1 - (uSeq q).eval t.1) ξ = 0 := by
        by_contra hne; linarith [hfreq_diff q t.1 ξ hne, lt_abs_of_notMem_Icc_ceil hξ]
      simp [hzero]
    calc ‖uSobSeq (q + 1) t - uSobSeq q t‖
        ≤ (2 : ℝ) ^ (max α 0) * dotSobolevNorm α' (uSobSeq (q + 1) t - uSobSeq q t).coeff :=
          circleSobolev_norm_le_dotSobolevNorm (le_max_left _ _) _ h0 hmem
      _ = (2 : ℝ) ^ (max α 0) *
            dotSobolevNorm α' (realFourierCoeff ((uSeq (q + 1)).eval t.1 - (uSeq q).eval t.1)) :=
          by rw [hcoeff_sub]
      _ ≤ (2 : ℝ) ^ (max α 0) * (Cα * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_left (hCα q t.1 t.2) (Real.rpow_nonneg zero_le_two _)
      _ = ((2 : ℝ) ^ (max α 0) * Cα) * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := by ring
  obtain ⟨U, hU_tendsto⟩ := tendsto_of_geometric_diff
    (mul_nonneg (Real.rpow_nonneg zero_le_two _) hCα_pos.le) hSob_diff
  have hU_coeff : ∀ (t : TimeIcc) (ξ : ℤ), (U t).coeff ξ = lpOneFourierCoeff u ξ t := by
    intro t ξ
    have ht1 : Tendsto (fun q ↦ (uSobSeq q t).coeff ξ) atTop (𝓝 ((U t).coeff ξ)) := by
      have h := ((CircleSobolev.coeffCLM (s := α) (E := ℂ) ξ).continuous.tendsto (U t)).comp
        (tendsto_eval_of_tendsto_continuousMap hU_tendsto t)
      rw [CircleSobolev.coeffCLM_apply] at h
      exact h.congr fun q ↦ CircleSobolev.coeffCLM_apply (s := α) (E := ℂ) ξ _
    have ht2 : Tendsto (fun q ↦ (uSobSeq q t).coeff ξ) atTop (𝓝 (lpOneFourierCoeff u ξ t)) :=
      (tendsto_eval_of_tendsto_continuousMap (hfc_conv ξ) t).congr fun q ↦ by
        rw [smoothToCircleSobolev_coeff, SmoothSpacetimeFun.toTimeCoeff_apply]
    exact tendsto_nhds_unique ht1 ht2
  let u_H : C(TimeIcc, RealCircleSobolev α) :=
    { toFun := fun t ↦
        { toCircleSobolev := U t
          hermitian := fun n ↦ by
            rw [hU_coeff t (-n), hU_coeff t n, lpOneFourierCoeff_apply, lpOneFourierCoeff_apply]
            exact realFourierCoeff_neg (u t : UnitCircle → ℝ) n }
      continuous_toFun := continuous_induced_rng.2 U.continuous }
  refine ⟨u_H, hU_coeff, ?_, isWeakSingularDispersiveSol_of_coeff_eq
    (fun t ξ ↦ by rw [lpOneCurveToSobolev_coeff, ← hU_coeff t ξ]; rfl) hweak_u⟩
  cases hEq : u_H ⟨0, by norm_num⟩ with
  | mk cs herm =>
    have hcs : cs = (RealCircleSobolev.const α 0).toCircleSobolev := by
      apply CircleSobolev.coeff_injective; ext ξ
      have h2 : cs.coeff ξ = (U ⟨0, by norm_num⟩).coeff ξ := by
        simpa [u_H] using
          (congrArg (fun x : RealCircleSobolev α ↦ x.toCircleSobolev.coeff ξ) hEq).symm
      rw [h2, hU_coeff, RealCircleSobolev.const_toCircleSobolev, CircleSobolev.coeff_single,
        Pi.single_apply, lpOneFourierCoeff_apply, h0u,
        realFourierCoeff_congr_ae (Lp.coeFn_zero ℝ 1 circleMeasure) ξ,
        show (0 : UnitCircle → ℝ) = fun _ ↦ (0 : ℝ) from rfl, realFourierCoeff_const]
    cases hC0 : RealCircleSobolev.const α 0 with
    | mk cs0 herm0 => rw [hC0] at hcs; subst hcs; rfl

/-! ### 2. General Dispersive Non-Uniqueness -/

/-- **General dispersive non-uniqueness (`\label{sec:other-dispersive-variants}`,
`gkdv.tex`, L993–1077, L3884–3947):** for any $k \ge 2$, $\sigma \in \{\pm 1\}$, odd real
dispersive symbol $\ell$ with $|\ell(\xi)/\xi| \le C_\ell |\xi|^r$ ($r \ge 0$), and $s > r + 1$,
there exists a nontrivial weak singular solution $u$ with zero initial data (temporally supported
in $[1/4, 3/4]$), belonging to $C_t^0 L_x^{k-\epsilon}$ for all $\epsilon > 0$ (and to
$C_t^0 H_x^{1/2-1/k-\epsilon}$ when $k \ge 3$), such that $\mathbb{P}_{\neq 0}(u^k)$ is
absolutely Fourier summable in $C_t^0 \dot{H}_x^{-s}$. -/
theorem non_uniqueness_dispersive {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s : ℝ} (hr : 0 ≤ r) (hCℓ : 0 ≤ Cℓ)
    (hs : r + 1 < s) (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (3 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularDispersiveSol k σ ℓ ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
            (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularDispersiveSol k σ ℓ (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1k : (0 : ℝ) < 1 - 1 / (k : ℝ) := by rw [sub_pos, div_lt_one hk_pos]; linarith
  let β : ℝ := (1 / 32 : ℝ) * (1 - 1 / (k : ℝ))
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ : β < (1 / 16 : ℝ) * (1 - 1 / (k : ℝ)) := by dsimp [β]; linarith
  obtain ⟨uSeq, ESeq, lam, δ, C, hδ, hC, hq_all, hLp_all, hSob_all⟩ :=
    inductive_proposition_dispersive hk hσ hodd hr hCℓ hs hbound hβ0 hβ
  have hlam_pow : ∀ q, ∃ m : ℕ, lam q = (2 : ℝ) ^ m := fun q ↦ (hq_all q).1.1
  have hlam_ge1 : ∀ q, 1 ≤ lam q := fun q ↦ (hq_all q).1.2.1
  have hlam_inc : ∀ q, lam q < lam (q + 1) := fun q ↦ by
    simpa using (hq_all (q + 1)).1.2.2.1 (q + 1) le_rfl
  have hlam_mono : Monotone lam := monotone_nat_of_le_succ fun q ↦ (hlam_inc q).le
  have hlam_tendsto : Tendsto (fun q ↦ lam q ^ ((3 : ℝ) / 2)) atTop atTop :=
    tendsto_lam_rpow_atTop hlam_pow hlam_inc
  have hsupp_Icc : ∀ (q : ℕ) (t : ℝ), t ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) →
      (uSeq q).eval t = 0 ∧ (ESeq q).eval t = 0 := fun q t ht ↦ by
    refine (hq_all q).2.1.2.2 t fun hmem ↦ ht ?_
    have hsum := (hq_all q).1.2.2.2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℤ) - 100) := zpow_pos zero_lt_two _
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hfreq_diff : ∀ (q' : ℕ) (t : ℝ) (ξ : ℤ),
      realFourierCoeff ((uSeq q').eval t -
        (if q' = 0 then SmoothSpacetimeFun.zero else uSeq (q' - 1)).eval t) ξ ≠ 0 →
      2 * (if q' = 0 then (0 : ℝ) else lam (q' - 1)) ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| ∧
        |(ξ : ℝ)| < lam q' ^ ((3 : ℝ) / 2) := fun q' t ξ hne ↦
    (hq_all q').2.2.1.1 q' le_rfl t ξ hne
  have hfreq_u : ∀ (q : ℕ) (t : ℝ) (ξ : ℤ), lam q ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| →
      realFourierCoeff ((uSeq q).eval t) ξ = 0 := by
    intro q
    induction q with
    | zero =>
      intro t ξ hgt; by_contra hne
      have h := hfreq_diff 0 t ξ (by
        simpa [show ((uSeq 0).eval t - SmoothSpacetimeFun.zero.eval t) = (uSeq 0).eval t from
          funext fun x ↦ by simp [SmoothSpacetimeFun.zero_eval]] using hne)
      linarith [h.2]
    | succ q ih =>
      intro t ξ hgt
      have hprev0 : realFourierCoeff ((uSeq q).eval t) ξ = 0 :=
        ih t ξ ((Real.rpow_lt_rpow (by linarith [hlam_ge1 q]) (hlam_inc q) (by norm_num)).trans hgt)
      have hdiff0 : realFourierCoeff ((uSeq (q + 1)).eval t - (uSeq q).eval t) ξ = 0 := by
        by_contra hne; linarith [(hfreq_diff (q + 1) t ξ (by simpa using hne)).2]
      have hadd : (uSeq (q + 1)).eval t =
          fun x ↦ ((uSeq (q + 1)).eval t - (uSeq q).eval t) x + (uSeq q).eval t x :=
        funext fun x ↦ by simp
      rw [hadd, realFourierCoeff_add
        (((continuous_eval_slice'' (uSeq (q + 1)) t).sub
          (continuous_eval_slice'' (uSeq q) t)).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        ((continuous_eval_slice'' (uSeq q) t).integrable_of_hasCompactSupport
          (.of_compactSpace _)), hdiff0, hprev0, add_zero]
  -- Step 1: Limit `u` in `C(TimeIcc, Lp ℝ 1 circleMeasure)` and frequency truncation identity
  obtain ⟨C1, hC1_pos, hC1⟩ := hLp_all 1 le_rfl (by linarith)
  have hL1_diff : ∀ (q : ℕ) (t : TimeIcc),
      ‖smoothToLp (uSeq (q + 1)) 1 t - smoothToLp (uSeq q) 1 t‖ ≤
        C1 * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := fun q t ↦ by
    rw [norm_smoothToLp_sub, ← ENNReal.ofReal_one]; simpa using hC1 (q + 1) t.1 t.2
  obtain ⟨u, hu_tendsto⟩ := tendsto_of_geometric_diff hC1_pos.le hL1_diff
  have hfc_conv : ∀ ξ : ℤ,
      Tendsto (fun q ↦ (uSeq q).toTimeCoeff ξ) atTop (𝓝 (lpOneFourierCoeff u ξ)) := by
    intro ξ
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu_tendsto ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hu_tendsto
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
    change ‖(uSeq q).toTimeCoeff ξ t - lpOneFourierCoeff u ξ t‖ ≤ _
    rw [← lpOneFourierCoeff_smoothToLp, lpOneFourierCoeff_apply, lpOneFourierCoeff_apply,
      ← lpOneFourierCLM_apply, ← lpOneFourierCLM_apply, ← map_sub, lpOneFourierCLM_apply]
    exact (norm_realFourierCoeff_lp_le (smoothToLp (uSeq q) 1 t - u t) ξ).trans
      (ContinuousMap.norm_coe_le_norm (smoothToLp (uSeq q) 1 - u) t)
  have htrunc_eq : ∀ (q : ℕ) (ξ : ℤ), |(ξ : ℝ)| ≤ lam q ^ ((3 : ℝ) / 2) →
      (uSeq q).toTimeCoeff ξ = lpOneFourierCoeff u ξ := by
    intro q ξ hle
    have hconst : ∀ q' : ℕ, q ≤ q' → (uSeq q').toTimeCoeff ξ = (uSeq q).toTimeCoeff ξ := by
      intro q' hqq'
      induction q', hqq' using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        ext t
        rw [← ih, SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply]
        have hdiff0 : realFourierCoeff ((uSeq (m + 1)).eval t.1 - (uSeq m).eval t.1) ξ = 0 := by
          by_contra hne
          have h := (hfreq_diff (m + 1) t.1 ξ (by simpa using hne)).1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at h
          have hml : lam q ^ ((3 : ℝ) / 2) ≤ lam m ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by linarith [hlam_ge1 q]) (hlam_mono hm) (by norm_num)
          have hpos : (0 : ℝ) < lam m ^ ((3 : ℝ) / 2) :=
            Real.rpow_pos_of_pos (by linarith [hlam_ge1 m]) _
          linarith
        have hadd : (uSeq (m + 1)).eval t.1 =
            fun x ↦ ((uSeq (m + 1)).eval t.1 - (uSeq m).eval t.1) x + (uSeq m).eval t.1 x :=
          funext fun x ↦ by simp
        rw [hadd, realFourierCoeff_add
          (((continuous_eval_slice'' (uSeq (m + 1)) t.1).sub
            (continuous_eval_slice'' (uSeq m) t.1)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((continuous_eval_slice'' (uSeq m) t.1).integrable_of_hasCompactSupport
            (.of_compactSpace _)), hdiff0, zero_add]
    have ht1 : Tendsto (fun q' ↦ (uSeq q').toTimeCoeff ξ) atTop (𝓝 ((uSeq q).toTimeCoeff ξ)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨q, fun q' hq' ↦ (hconst q' hq').symm⟩)
    exact tendsto_nhds_unique ht1 (hfc_conv ξ)
  -- Step 2: Nontriviality & temporal support in `[1/4, 3/4]`
  have hnonz : ∃ t : TimeIcc, u t ≠ 0 := by
    by_contra hall; push Not at hall
    have hu0 : u = 0 := ContinuousMap.ext fun t ↦ hall t
    rw [hu0] at hu_tendsto
    obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.1 hu_tendsto) (δ / 2) (half_pos hδ)
    obtain ⟨t, ht, hlow⟩ := (hq_all Q).2.2.1.2
    have hnorm_Q : ‖smoothToLp (uSeq Q) 1 ⟨t, ht⟩‖ < δ / 2 :=
      (ContinuousMap.norm_coe_le_norm (smoothToLp (uSeq Q) 1) ⟨t, ht⟩).trans_lt
        (by simpa [dist_zero_right] using hQ Q le_rfl)
    rw [norm_smoothToLp_apply] at hnorm_Q
    nlinarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) (-(Q : ℤ))]
  have hsupp_u : ∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0 := fun t ht ↦ by
    have hseq0 : ∀ q : ℕ, smoothToLp (uSeq q) 1 t = 0 := fun q ↦
      smoothToLp_zero_at (uSeq q) 1 t (hsupp_Icc q t.1 ht).1
    exact tendsto_nhds_unique (tendsto_eval_of_tendsto_continuousMap hu_tendsto t)
      (by simp [hseq0])
  -- Step 3: `L^{k - ε}` regularity
  have hreg_Lp : ∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
      let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
        ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
      ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
        ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ) := by
    intro ε hε hε1
    let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
    obtain ⟨Cp, hCp_pos, hCp⟩ := hLp_all ((k : ℝ) - ε) hε1 (by linarith)
    have hdiff : ∀ (q : ℕ) (t : TimeIcc),
        ‖smoothToLp (uSeq (q + 1)) (ENNReal.ofReal ((k : ℝ) - ε)) t -
          smoothToLp (uSeq q) (ENNReal.ofReal ((k : ℝ) - ε)) t‖ ≤
          Cp * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := fun q t ↦ by
      rw [norm_smoothToLp_sub]; simpa using hCp (q + 1) t.1 t.2
    obtain ⟨u_p, hup_tendsto⟩ := tendsto_of_geometric_diff hCp_pos.le hdiff
    exact ⟨u_p, fun t ↦ lp_limit_ae_eq hu_tendsto hup_tendsto t⟩
  -- Step 4: Absolute Fourier summability of `u^k` in `C_t^0 \dot{H}_x^{-s}`
  have habs_u : IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) := by
    rw [isAbsSummableProduct_def]
    refine summable_of_sum_le (c := C) (fun ξ ↦ by split_ifs <;> positivity) fun F ↦ ?_
    let R : ℝ := ∑ ξ ∈ F, ∑ i : Fin k, |(ξ i : ℝ)|
    obtain ⟨q, hq⟩ := (tendsto_atTop_atTop.1 hlam_tendsto) R
    have hterm_eq : ∀ ξ ∈ F,
        (if (∑ i, ξ i) = 0 then (0 : ℝ) else
          ‖∏ i, lpOneFourierCoeff u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) =
        (if (∑ i, ξ i) = 0 then (0 : ℝ) else
          ‖∏ i, (uSeq q).toTimeCoeff (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) := fun ξ hξ ↦ by
      have hprod : (∏ i : Fin k, lpOneFourierCoeff u (ξ i)) =
          ∏ i : Fin k, (uSeq q).toTimeCoeff (ξ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ (htrunc_eq q (ξ i) ?_).symm
        have h1 : |(ξ i : ℝ)| ≤ ∑ j : Fin k, |(ξ j : ℝ)| :=
          Finset.single_le_sum (f := fun j : Fin k ↦ |(ξ j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
        have h2 : ∑ j : Fin k, |(ξ j : ℝ)| ≤ R :=
          Finset.single_le_sum (f := fun η : Fin k → ℤ ↦ ∑ j : Fin k, |(η j : ℝ)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hξ
        exact (h1.trans h2).trans (hq q le_rfl)
      rw [hprod]
    rw [Finset.sum_congr rfl hterm_eq]
    have hq_lt : (∑' ξ : Fin k → ℤ, if (∑ i, ξ i) = 0 then (0 : ℝ) else
        ‖∏ i, (uSeq q).toTimeCoeff (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ (-s)) <
        C - (2 : ℝ) ^ (-(q : ℤ) - 100) := by
      rw [← absSummableProductSum_def]; exact (hq_all q).2.2.2.2.2
    exact (Summable.sum_le_tsum F (fun _ _ ↦ by split_ifs <;> positivity)
      ((isAbsSummableProduct_def k (-s) _).1 (hq_all q).2.2.2.2.1)).trans <|
      hq_lt.le.trans (by linarith [zpow_pos (zero_lt_two : (0 : ℝ) < 2) (-(q : ℤ) - 100)])
  have hweak_u := limit_isWeakSingularDispersiveSol hodd hbound hu_tendsto hlam_tendsto
    (fun q ↦ (hq_all q).2.1.1) (fun q ↦ (hsupp_Icc q 0 (by norm_num)).1) hfreq_u htrunc_eq
    (fun q ↦ (hq_all q).2.2.2.1) (fun q ↦ (hq_all q).2.2.2.2.1) habs_u
  have hreg_Sob : 3 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
        (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
        u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
        IsWeakSingularDispersiveSol k σ ℓ ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
          (RealCircleSobolev.const _ 0) u_H := fun hk3 ε hε ↦
    limit_sobolev_reg hk3 hfc_conv hfreq_u
      (fun q t ξ hne ↦ (hfreq_diff (q + 1) t ξ (by simpa using hne)).2)
      (fun q ↦ (hq_all q).2.1.2.1) (hsupp_u ⟨0, by norm_num⟩ (by norm_num))
      (fun α hα0 hα_lt ↦ by
        obtain ⟨Cα, hCα_pos, hCα⟩ := hSob_all hk3 α hα0 hα_lt
        exact ⟨Cα, hCα_pos, fun q t ht ↦ by simpa using hCα (q + 1) t ht⟩)
      hweak_u hε
  exact ⟨u, hnonz, hsupp_u, hreg_Lp, hreg_Sob, habs_u, hweak_u⟩

/-! ### 3. Main Non-Uniqueness Theorem for Periodic $k$-gKdV -/

/-- **Main Non-Uniqueness Theorem for periodic $k$-gKdV (`\label{thm:main}`,
`gkdv.tex`, L404–416):** for $k \ge 2$, $\sigma \in \{\pm 1\}$, and $s > 3$, there exists a
nontrivial weak singular solution $u$ with zero initial data (temporally supported in $[1/4, 3/4]$),
lying in $\bigcap_{\epsilon > 0} C_t^0 L_x^{k-\epsilon}$ (and in
$\bigcap_{\epsilon > 0} C_t^0 H_x^{\frac{1}{2}-\frac{1}{k}-\epsilon}$ when $k \ge 3$), such that
$\mathbb{P}_{\neq 0}(u^k)$ is absolutely Fourier summable in $C_t^0 \dot{H}_x^{-s}$. -/
theorem non_uniqueness_gkdv {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {s : ℝ} (hs : 3 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (3 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularGKdVSol k σ ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
            (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularGKdVSol k σ (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) := by
  obtain ⟨u, hnz, hsupp, hLp, hSob, habs, hweak⟩ :=
    non_uniqueness_dispersive hk hσ gkdvSymbol_odd (r := 2) (Cℓ := (2 * Real.pi) ^ 3) (s := s)
      (by norm_num) (by positivity) (by linarith) gkdvSymbol_div_bound
  refine ⟨u, hnz, hsupp, hLp, fun hk3 ε hε ↦ ?_, habs,
    (isWeakSingularDispersiveSol_gkdvSymbol_iff _ _ _ _ _).1 hweak⟩
  obtain ⟨u_H, hc, h0, hw⟩ := hSob hk3 ε hε
  exact ⟨u_H, hc, h0, (isWeakSingularDispersiveSol_gkdvSymbol_iff _ _ _ _ _).1 hw⟩

/-- First half of Theorem `\ref{thm:main}` (`k = 2`, periodic KdV, `gkdv.tex`, L405–410). -/
theorem non_uniqueness_gkdv_k2 {σ : ℝ} (hσ : σ ^ 2 = 1) {s : ℝ} (hs : 3 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (2 : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((2 : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((2 : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      IsAbsSummableProduct 2 (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularGKdVSol 2 σ (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) := by
  obtain ⟨u, hnz, hsupp, hLp, _, habs, hweak⟩ := non_uniqueness_gkdv (k := 2) le_rfl hσ hs
  exact ⟨u, hnz, hsupp, by simpa using hLp, habs, hweak⟩

/-- Second half of Theorem `\ref{thm:main}` (`k ≥ 3`, periodic mKdV / gKdV,
`gkdv.tex`, L411–415). -/
theorem non_uniqueness_gkdv_ge3 {k : ℕ} (hk : 3 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {s : ℝ} (hs : 3 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularGKdVSol k σ ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
            (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularGKdVSol k σ (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) := by
  obtain ⟨u, hnz, hsupp, hLp, hSob, habs, hweak⟩ :=
    non_uniqueness_gkdv (k := k) (by omega) hσ hs
  exact ⟨u, hnz, hsupp, hLp, hSob hk, habs, hweak⟩

/-! ### 4. Generalized Benjamin–Ono & Section 6.3 Variants -/

/-- **Non-uniqueness for periodic $k$-gBO (`\label{sec:gBO-variant}`, `gkdv.tex`, L3775–3882):**
specialization of `non_uniqueness_dispersive` to the Benjamin–Ono symbol `gboSymbol` (`r = 1`,
`s > 2`). -/
theorem non_uniqueness_gbo {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {s : ℝ} (hs : 2 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (3 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularDispersiveSol k σ gboSymbol ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
            (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularDispersiveSol k σ gboSymbol (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) :=
  non_uniqueness_dispersive hk hσ gboSymbol_odd (r := 1) (Cℓ := (2 * Real.pi) ^ 2) (s := s)
    (by norm_num) (by positivity) (by linarith) gboSymbol_div_bound

/-- Model odd dispersive symbol of the Molinet–Tanaka class (`gkdv.tex`, L3948–3965):
$\ell_{\alpha}(\xi) = -|\xi|^\alpha \xi$ (in particular $1 \le \alpha \le 2$). -/
def molinetTanakaSymbol (α : ℝ) (ξ : ℤ) : ℝ := -(|(ξ : ℝ)| ^ α * (ξ : ℝ))

theorem molinetTanakaSymbol_apply (α : ℝ) (ξ : ℤ) :
    molinetTanakaSymbol α ξ = -(|(ξ : ℝ)| ^ α * (ξ : ℝ)) := by rfl

theorem molinetTanakaSymbol_odd (α : ℝ) (ξ : ℤ) :
    molinetTanakaSymbol α (-ξ) = -molinetTanakaSymbol α ξ := by
  simp only [molinetTanakaSymbol, Int.cast_neg, abs_neg]; ring

theorem molinetTanakaSymbol_div_bound (α : ℝ) (ξ : ℤ) (hξ : ξ ≠ 0) :
    |molinetTanakaSymbol α ξ / (ξ : ℝ)| ≤ 1 * |(ξ : ℝ)| ^ α := by
  rw [molinetTanakaSymbol, neg_div, abs_neg, mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hξ),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), one_mul]

/-- **Non-uniqueness for Molinet–Tanaka fractional dispersive models (`gkdv.tex`, L3948–3965):**
for $k \ge 2$, $\sigma \in \{\pm 1\}$, $\alpha \ge 0$ (in particular $1 \le \alpha \le 2$),
and $s > \alpha + 1$. -/
theorem non_uniqueness_molinet_tanaka {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {α s : ℝ} (hα : 0 ≤ α) (hs : α + 1 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (3 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularDispersiveSol k σ (molinetTanakaSymbol α) ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
            (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularDispersiveSol k σ (molinetTanakaSymbol α) (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) :=
  non_uniqueness_dispersive hk hσ (molinetTanakaSymbol_odd α) (r := α) (Cℓ := 1) (s := s)
    hα zero_le_one hs (molinetTanakaSymbol_div_bound α)

/-- Odd real Fourier symbol of the mixed constant-coefficient dispersive operator
$c_3 \partial_{xxx} - c_2 \mathcal{H}\partial_{xx} + c_1 \partial_x$ (`gkdv.tex`, L3966–3975). -/
def mixedDispersiveSymbol (c3 c2 c1 : ℝ) (ξ : ℤ) : ℝ :=
  c3 * gkdvSymbol ξ + c2 * gboSymbol ξ + c1 * (2 * Real.pi * (ξ : ℝ))

theorem mixedDispersiveSymbol_apply (c3 c2 c1 : ℝ) (ξ : ℤ) :
    mixedDispersiveSymbol c3 c2 c1 ξ =
      c3 * gkdvSymbol ξ + c2 * gboSymbol ξ + c1 * (2 * Real.pi * (ξ : ℝ)) := by rfl

theorem mixedDispersiveSymbol_odd (c3 c2 c1 : ℝ) (ξ : ℤ) :
    mixedDispersiveSymbol c3 c2 c1 (-ξ) = -mixedDispersiveSymbol c3 c2 c1 ξ := by
  simp only [mixedDispersiveSymbol, gkdvSymbol_odd, gboSymbol_odd, Int.cast_neg]; ring

theorem mixedDispersiveSymbol_div_bound (c3 c2 c1 : ℝ) (ξ : ℤ) (hξ : ξ ≠ 0) :
    |mixedDispersiveSymbol c3 c2 c1 ξ / (ξ : ℝ)| ≤
      (|c3| * (2 * Real.pi) ^ 3 + |c2| * (2 * Real.pi) ^ 2 + |c1| * (2 * Real.pi)) *
        |(ξ : ℝ)| ^ (2 : ℝ) := by
  have hξ1 : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
  have h1 : (1 : ℝ) ≤ |(ξ : ℝ)| ^ (2 : ℝ) := by rw [Real.rpow_two]; exact one_le_pow₀ hξ1
  have h2 : |(ξ : ℝ)| ^ (1 : ℝ) ≤ |(ξ : ℝ)| ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ1 (by norm_num)
  have hsplit : mixedDispersiveSymbol c3 c2 c1 ξ / (ξ : ℝ) =
      c3 * (gkdvSymbol ξ / (ξ : ℝ)) + c2 * (gboSymbol ξ / (ξ : ℝ)) + c1 * (2 * Real.pi) := by
    dsimp [mixedDispersiveSymbol]; field_simp [Int.cast_ne_zero.2 hξ]
  rw [hsplit]
  have htri : |c3 * (gkdvSymbol ξ / (ξ : ℝ)) + c2 * (gboSymbol ξ / (ξ : ℝ)) + c1 * (2 * Real.pi)| ≤
      |c3| * |gkdvSymbol ξ / (ξ : ℝ)| + |c2| * |gboSymbol ξ / (ξ : ℝ)| + |c1| * (2 * Real.pi) := by
    let a := c3 * (gkdvSymbol ξ / (ξ : ℝ))
    let b := c2 * (gboSymbol ξ / (ξ : ℝ))
    let c := c1 * (2 * Real.pi)
    simpa [a, b, c, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
      (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  have hb3 := mul_le_mul_of_nonneg_left (gkdvSymbol_div_bound ξ hξ) (abs_nonneg c3)
  have hb2 := (mul_le_mul_of_nonneg_left (gboSymbol_div_bound ξ hξ) (abs_nonneg c2)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg c2))
  have hb1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |c1| * (2 * Real.pi))
  linarith

/-- **Non-uniqueness for mixed constant-coefficient dispersive equations
(`gkdv.tex`, L3966–3975):** $\partial_t u + (c_3 \partial_{xxx} - c_2 \mathcal{H}\partial_{xx} +
c_1 \partial_x) u + \sigma \partial_x(u^k) = 0$ for $k \ge 2$, $\sigma \in \{\pm 1\}$, $s > 3$. -/
theorem non_uniqueness_mixed_dispersive {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (c3 c2 c1 : ℝ) {s : ℝ} (hs : 3 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (3 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularDispersiveSol k σ (mixedDispersiveSymbol c3 c2 c1)
            ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε) (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularDispersiveSol k σ (mixedDispersiveSymbol c3 c2 c1) (-1)
        (RealCircleSobolev.const (-1) 0) (lpOneCurveToSobolev u) :=
  non_uniqueness_dispersive hk hσ (mixedDispersiveSymbol_odd c3 c2 c1) (r := 2)
    (Cℓ := |c3| * (2 * Real.pi) ^ 3 + |c2| * (2 * Real.pi) ^ 2 + |c1| * (2 * Real.pi))
    (s := s) (by norm_num) (by positivity) (by linarith)
    (mixedDispersiveSymbol_div_bound c3 c2 c1)

/-- Odd real Fourier symbol of the fifth-order dispersive operator $\partial_x^5$:
$\widehat{\partial_x^5 f}(\xi) = i (2\pi \xi)^5 \hat{f}(\xi)$ (`gkdv.tex`, L3976–3979). -/
def fifthOrderKdVSymbol (ξ : ℤ) : ℝ := (2 * Real.pi * (ξ : ℝ)) ^ 5

theorem fifthOrderKdVSymbol_apply (ξ : ℤ) :
    fifthOrderKdVSymbol ξ = (2 * Real.pi * (ξ : ℝ)) ^ 5 := by rfl

theorem fifthOrderKdVSymbol_odd (ξ : ℤ) :
    fifthOrderKdVSymbol (-ξ) = -fifthOrderKdVSymbol ξ := by
  simp only [fifthOrderKdVSymbol, Int.cast_neg]; ring

theorem fifthOrderKdVSymbol_div_bound (ξ : ℤ) (hξ : ξ ≠ 0) :
    |fifthOrderKdVSymbol ξ / (ξ : ℝ)| ≤ (2 * Real.pi) ^ 5 * |(ξ : ℝ)| ^ (4 : ℝ) := by
  have h1 : fifthOrderKdVSymbol ξ / (ξ : ℝ) = (2 * Real.pi) ^ 5 * (ξ : ℝ) ^ 4 := by
    dsimp [fifthOrderKdVSymbol]; field_simp [Int.cast_ne_zero.2 hξ]
  rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 5), abs_pow,
    show |(ξ : ℝ)| ^ (4 : ℝ) = |(ξ : ℝ)| ^ (4 : ℕ) from by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]

/-- **Non-uniqueness for fifth-order generalized KdV (`gkdv.tex`, L3976–3979):**
$\partial_t u + \partial_x^5 u + \sigma \partial_x(u^k) = 0$ for $k \ge 2$, $\sigma \in \{\pm 1\}$,
$s > 5$. -/
theorem non_uniqueness_fifth_order_kdv {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {s : ℝ} (hs : 5 < s) :
    ∃ u : C(TimeIcc, Lp ℝ 1 circleMeasure),
      (∃ t : TimeIcc, u t ≠ 0) ∧
      (∀ t : TimeIcc, t.1 ∉ Set.Icc ((1 : ℝ) / 4) (3 / 4) → u t = 0) ∧
      (∀ ε : ℝ, 0 < ε → (hε1 : 1 ≤ (k : ℝ) - ε) →
        let _ : Fact (1 ≤ ENNReal.ofReal ((k : ℝ) - ε)) :=
          ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1⟩
        ∃ u_p : C(TimeIcc, Lp ℝ (ENNReal.ofReal ((k : ℝ) - ε)) circleMeasure),
          ∀ t : TimeIcc, (u_p t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t : UnitCircle → ℝ)) ∧
      (3 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ u_H : C(TimeIcc, RealCircleSobolev ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)),
          (∀ t ξ, (u_H t).toCircleSobolev.coeff ξ = lpOneFourierCoeff u ξ t) ∧
          u_H ⟨0, by norm_num⟩ = RealCircleSobolev.const _ 0 ∧
          IsWeakSingularDispersiveSol k σ fifthOrderKdVSymbol ((1 : ℝ) / 2 - 1 / (k : ℝ) - ε)
            (RealCircleSobolev.const _ 0) u_H) ∧
      IsAbsSummableProduct k (-s) (fun _ ↦ lpOneFourierCoeff u) ∧
      IsWeakSingularDispersiveSol k σ fifthOrderKdVSymbol (-1) (RealCircleSobolev.const (-1) 0)
        (lpOneCurveToSobolev u) :=
  non_uniqueness_dispersive hk hσ fifthOrderKdVSymbol_odd (r := 4) (Cℓ := (2 * Real.pi) ^ 5)
    (s := s) (by norm_num) (by positivity) (by linarith) fifthOrderKdVSymbol_div_bound

end

end

end Papers.arxiv_2606_06916
