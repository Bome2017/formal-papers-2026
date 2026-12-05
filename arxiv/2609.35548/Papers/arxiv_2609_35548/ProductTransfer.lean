module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Genheng Zhao, "A note on large clusters of
   $E_2$-numbers", arXiv:2609.35548, https://arxiv.org/abs/2609.35548. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35548.OneDimAnsatz
public import Papers.arxiv_2609_35548.SimplexConcentration
public import Papers.arxiv_2609_35548.Variational
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support

import Papers.arxiv_2609_35548.SonoPositivity
import Papers.arxiv_2609_35548.SonoSmoothing

/-!
# Product-Weight Transfer and Scale-Optimized Sono Ratios

This module formalizes Proposition 4.4 (`prop:transfer`, `eq:transfer`) and the asymptotic lower
bound `eq:ratio-main` combined with the optimal scale choice `eq:c-opt` from Section 5.1 of
Genheng Zhao, *A note on large clusters of $E_2$-numbers* (`arXiv:2609.35548`).

Using the exact square completion of Sono's functional $\mathcal{E}_{k,\eta}$ (`lem:square`)
restricted to the good region $\mathcal{G}_m$, together with the fiber cancellation identity
(`fiberB_sub_fiberA_productAnsatz_on_goodRegion`), the change of variables $s = 2 k \xi / \theta$,
the one-dimensional split integral lower bound (`exists_split_integral_profileHA_ge`), simplex
concentration (`lem:concentration`), and smooth interior approximation (`lem:smoothing`), we obtain
smooth compactly supported functions $F \in C_c^\infty(\mathcal{R}_k^\circ)$ satisfying
$$
\frac{\mathcal{E}_{k,\eta}(F)}{(\theta / 2) I_k(F)}
  \ge \left(\frac{\theta}{2 r^2} \mathrm{scaleOptValue}(S) - \varepsilon\right) (\log k)^2
$$
for all sufficiently large $k$. All theorems in this module depend only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_35548.massS_pos_of_isAnsatzFn`: strict positivity
  $S = \int_0^1 f(y)^2\,dy > 0$ for any ansatz profile `f`.
* `Papers.arxiv_2609_35548.productAnsatz_sonoFunctionalE_ge_goodRegion`: lower bound for
  $\mathcal{E}_{k,\eta}(F_{k,A})$ via good-region restriction and change of variables
  $s = 2 k \xi / \theta$.
* `Papers.arxiv_2609_35548.productAnsatz_transfer_ineq`: Proposition 4.4 (`prop:transfer`,
  `eq:transfer`) for the sharply truncated product ansatz $F_{k, c \log k}$.
* `Papers.arxiv_2609_35548.exists_smooth_productTransfer`: Proposition 4.4 (`prop:transfer`,
  `eq:transfer`) for smooth interior approximants $F \in C_c^\infty(\mathcal{R}_k^\circ)$.
* `Papers.arxiv_2609_35548.exists_smooth_transfer_ratio_ge`: asymptotic quadratic scale bound
  (`eq:ratio-main`) for any fixed $c \in (0, 1]$.
* `Papers.arxiv_2609_35548.exists_smooth_transfer_opt_ge`: scale-optimized asymptotic lower
  bound combining `eq:ratio-main` with `eq:c-opt`.

## Source correspondence

* `\label{prop:transfer}`, `\eqref{eq:transfer}`: `massS_pos_of_isAnsatzFn`,
  `productAnsatz_sonoFunctionalE_ge_goodRegion`, `productAnsatz_transfer_ineq`,
  `exists_smooth_productTransfer`.
* Section 5.1, `\eqref{eq:ratio-main}`, `\eqref{eq:c-opt}`: `exists_smooth_transfer_ratio_ge`,
  `exists_smooth_transfer_opt_ge`.
-/

public section

namespace Papers.arxiv_2609_35548

open Filter MeasureTheory Set
open scoped Topology

/-! ### Positivity of $L^2$ mass and good-region lower bound -/

/-- For any valid one-dimensional ansatz profile `f`, its $L^2$ mass `massS f = ∫₀¹ f(y)² dy` is
strictly positive. -/
theorem massS_pos_of_isAnsatzFn {f : ℝ → ℝ} (hf : IsAnsatzFn f) : 0 < massS f := by
  rw [massS_def]
  have hcont : ContinuousOn (fun y ↦ (f y) ^ 2) (Icc 0 1) := hf.contDiffOn.continuousOn.pow 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hcont 1 (right_mem_Icc.mpr zero_le_one)) (1 / 2) (by norm_num)
  let a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha_nn : 0 ≤ a := by linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)]
  have ha_lt : a < 1 := max_lt (by norm_num) (by linarith)
  have hint1 : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume 0 a :=
    (hcont.mono (Icc_subset_Icc le_rfl ha_lt.le)).intervalIntegrable_of_Icc ha_nn
  have hint2 : IntervalIntegrable (fun y ↦ (f y) ^ 2) volume a 1 :=
    (hcont.mono (Icc_subset_Icc ha_nn le_rfl)).intervalIntegrable_of_Icc ha_lt.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1_nn : 0 ≤ ∫ y in (0 : ℝ)..a, (f y) ^ 2 :=
    intervalIntegral.integral_nonneg ha_nn fun _ _ ↦ sq_nonneg _
  have h2_ge : (1 - a) * (1 / 2) ≤ ∫ y in a..1, (f y) ^ 2 := by
    rw [← show (∫ _ in a..1, (1 / 2 : ℝ)) = (1 - a) * (1 / 2) by simp [smul_eq_mul]]
    refine intervalIntegral.integral_mono_on ha_lt.le intervalIntegrable_const hint2 fun y hy ↦ ?_
    have hdist : dist y 1 < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), hy.1]
    have hball := hδ (Icc_subset_Icc ha_nn le_rfl hy) hdist
    rw [Real.dist_eq, hf.eval_one, one_pow] at hball; linarith [(abs_lt.mp hball).1]
  linarith [mul_pos (sub_pos.mpr ha_lt) (by norm_num : (0 : ℝ) < 1 / 2)]

private theorem continuousOn_profileHA_Ici {f : ℝ → ℝ} (hf : IsAnsatzFn f) {A : ℝ}
    (hA : 0 < A) : ContinuousOn (profileHA f A) (Ici (0 : ℝ)) := by
  have hlog : ContinuousOn (logCoordYA A) (Icc 0 (cutoffTA A)) := by
    rw [show logCoordYA A = fun s ↦ Real.log (1 + A * s) / A from funext (logCoordYA_def A)]
    refine ContinuousOn.div_const
      (ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ show 1 + A * s ≠ 0 by nlinarith [hs.1]) A
  have hc1 : ContinuousOn (profileHA f A) (Icc 0 (cutoffTA A)) :=
    (hf.contDiffOn.continuousOn.comp hlog fun _ hs ↦ logCoordYA_mem_Icc hA hs).congr
      fun _ hs ↦ profileHA_of_le hf.eval_one hA hs.2
  have hc2 : ContinuousOn (profileHA f A) (Ici (cutoffTA A)) :=
    continuousOn_const.congr fun _ hs ↦ profileHA_of_ge hs
  have hunion : Icc (0 : ℝ) (cutoffTA A) ∪ Ici (cutoffTA A) = Ici 0 := by
    ext s; simp only [mem_union, mem_Icc, mem_Ici]
    exact ⟨by rintro (h | h); exacts [h.1, (cutoffTA_pos hA).le.trans h],
      fun hs ↦ (le_or_gt s (cutoffTA A)).elim (fun h ↦ Or.inl ⟨hs, h⟩) (fun h ↦ Or.inr h.le)⟩
  rw [← hunion]
  exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Ici

private theorem continuousOn_integral_tailFiber_sub_fiberA_sq {k : ℕ} (m : Fin k)
    {F : (Fin k → ℝ) → ℝ} (hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume) :
    ContinuousOn (fun c ↦ ∫ uHat in SemiprimeSieve.unitCubeHat m,
      (tailFiber m F c uHat - SemiprimeSieve.fiberA m F uHat) ^ 2) (Icc 0 1) := by
  have hcont : ContinuousOn (fun c ↦ (∫ uHat in SemiprimeSieve.unitCubeHat m,
      (tailFiber m F c uHat) ^ 2) - 2 * (∫ uHat in SemiprimeSieve.unitCubeHat m,
        SemiprimeSieve.fiberA m F uHat * tailFiber m F c uHat) +
      SemiprimeSieve.sonoIntegralJ m F) (Icc 0 1) :=
    ((continuousOn_integral_tailFiber_sq m hF).sub (continuousOn_const.mul
      (continuousOn_integral_fiberA_mul_tailFiber m hF))).add continuousOn_const
  refine hcont.congr fun c hc ↦ ?_
  have hT := (memLp_tailFiber m hc hF).integrable_sq
  have hA := (memLp_fiberA m hF).integrable_sq
  have hAT : Integrable (fun uHat ↦ SemiprimeSieve.fiberA m F uHat * tailFiber m F c uHat)
      (volume.restrict (SemiprimeSieve.unitCubeHat m)) := by
    refine (hA.add hT).mono' ((memLp_fiberA m hF).aestronglyMeasurable.mul
      (memLp_tailFiber m hc hF).aestronglyMeasurable) (Eventually.of_forall fun uHat ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|SemiprimeSieve.fiberA m F uHat| - |tailFiber m F c uHat|),
      sq_abs (SemiprimeSieve.fiberA m F uHat), sq_abs (tailFiber m F c uHat)]
  have hexp : (fun uHat ↦ (tailFiber m F c uHat - SemiprimeSieve.fiberA m F uHat) ^ 2) =
      fun uHat ↦ ((tailFiber m F c uHat) ^ 2 -
        2 * (SemiprimeSieve.fiberA m F uHat * tailFiber m F c uHat)) +
        (SemiprimeSieve.fiberA m F uHat) ^ 2 := by ext uHat; ring
  rw [hexp, integral_add (f := fun uHat ↦ (tailFiber m F c uHat) ^ 2 -
      2 * (SemiprimeSieve.fiberA m F uHat * tailFiber m F c uHat))
      (g := fun uHat ↦ (SemiprimeSieve.fiberA m F uHat) ^ 2) (hT.sub (hAT.const_mul 2)) hA,
    integral_sub (f := fun uHat ↦ (tailFiber m F c uHat) ^ 2)
      (g := fun uHat ↦ 2 * (SemiprimeSieve.fiberA m F uHat * tailFiber m F c uHat))
      hT (hAT.const_mul 2),
    integral_const_mul, SemiprimeSieve.sonoIntegralJ_def]

/-- Lower bound for Sono's functional $\mathcal{E}_{k,\eta}(F_{k,A})$ obtained by restricting the
square-completed $L^2$ fiber integrals to the $(k-1)$-dimensional good region $\mathcal{G}_m$ and
substituting $s = 2 k \xi / \theta$. -/
theorem productAnsatz_sonoFunctionalE_ge_goodRegion
    {k : ℕ} (hk : 2 ≤ k) {θ A : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hA : 1 < A) (_hkT : cutoffTA A ≤ (k : ℝ)) {f : ℝ → ℝ} (hf : IsAnsatzFn f) :
    (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * (∑ m : Fin k, goodRegionProdIntegral m f A) *
      ((∫ s in (1 / (k : ℝ))..(k : ℝ),
          (profileHA f A s) ^ 2 / (s * (1 - θ * s / (2 * (k : ℝ))))) +
        Real.log ((2 - θ) / θ)) ≤
      SemiprimeSieve.sonoFunctionalE k θ (θ / (2 * (k : ℝ) ^ 2)) (productAnsatz k f A) := by
  let η : ℝ := θ / (2 * (k : ℝ) ^ 2); let F : (Fin k → ℝ) → ℝ := productAnsatz k f A
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2_gt : (1 : ℝ) < (k : ℝ) ^ 2 := by
    nlinarith [show (2 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk]
  have hθ₂ : θ < 2 := by linarith
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hηθ : η < θ / 2 := by dsimp [η]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hF : MemLp (SemiprimeSieve.extendSimplex F) 2 volume :=
    memLp_extendSimplex_productAnsatz hf hA0
  rw [sonoFunctionalE_eq_square_completion hθ₀ hθ₂ hη₀ hηθ hF]
  have hJ_sum :
      (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * (∑ m : Fin k, goodRegionProdIntegral m f A) *
          Real.log ((2 - θ) / θ) ≤
        (θ ^ 2 / 4) * Real.log ((2 - θ) / θ) * ∑ m : Fin k, SemiprimeSieve.sonoIntegralJ m F := by
    have hsum_le : (1 / (k : ℝ) ^ 2) * (∑ m : Fin k, goodRegionProdIntegral m f A) ≤
        ∑ m : Fin k, SemiprimeSieve.sonoIntegralJ m F := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
      have hmono := setIntegral_mono_set (integrableOn_fiberA_sq m hF)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (goodRegion_subset_unitCubeHat (k := k) (m := m) hA0))
      have hcongr : (∫ uHat in goodRegion m A, (SemiprimeSieve.fiberA m F uHat) ^ 2) =
          (1 / (k : ℝ) ^ 2) * goodRegionProdIntegral m f A := by
        rw [goodRegionProdIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_goodRegion m A) fun uHat hu ↦ ?_
        rw [fiberA_productAnsatz_on_goodRegion m hf hA hu, mul_pow, one_div_pow, Finset.prod_pow]
      exact hcongr ▸ hmono.trans_eq (SemiprimeSieve.sonoIntegralJ_def m F).symm
    have hlog_nn : 0 ≤ Real.log ((2 - θ) / θ) :=
      Real.log_nonneg ((one_le_div hθ₀).mpr (by linarith))
    linarith [mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (by positivity : 0 ≤ θ ^ 2 / 4) hlog_nn)]
  let G : ℝ → ℝ := fun s ↦ (profileHA f A s) ^ 2 / (s * (1 - θ * s / (2 * (k : ℝ))))
  have hden_ξ : ∀ ξ ∈ Icc η (θ / 2), ξ * (1 - ξ) ≠ 0 := fun ξ hξ ↦
    mul_ne_zero (hη₀.trans_le hξ.1).ne' (by linarith [hξ.2] : 1 - ξ ≠ 0)
  have hc_sub : ∀ ξ ∈ Icc η (θ / 2), 2 * ξ / θ ∈ Icc (0 : ℝ) 1 := fun ξ hξ ↦
    ⟨div_nonneg (by linarith [hξ.1]) hθ₀.le, (div_le_one hθ₀).mpr (by linarith [hξ.2])⟩
  have hLHS_int : IntervalIntegrable
      (fun ξ ↦ (profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ))) volume η (θ / 2) := by
    have hH : ContinuousOn (fun ξ ↦ profileHA f A (2 * (k : ℝ) * ξ / θ)) (Icc η (θ / 2)) :=
      (continuousOn_profileHA_Ici hf hA0).comp
        (by fun_prop : ContinuousOn (fun ξ ↦ 2 * (k : ℝ) * ξ / θ) (Icc η (θ / 2)))
        fun ξ hξ ↦ div_nonneg (mul_nonneg (by positivity) (hη₀.trans_le hξ.1).le) hθ₀.le
    exact ((hH.pow 2).div (by fun_prop) hden_ξ).intervalIntegrable_of_Icc hηθ.le
  have h_cov :
      (∫ ξ in η..(θ / 2), (profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ))) =
        ∫ s in (1 / (k : ℝ))..(k : ℝ), G s := by
    have hα_pos : 0 < 2 * (k : ℝ) / θ := by positivity
    have hmul_eq : (fun ξ ↦ (profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ))) =
        fun ξ ↦ (2 * (k : ℝ) / θ) * G ((2 * (k : ℝ) / θ) * ξ) := by
      ext ξ; dsimp only [G]
      rw [show (2 * (k : ℝ) / θ) * ξ = 2 * (k : ℝ) * ξ / θ by ring,
        show 1 - θ * (2 * (k : ℝ) * ξ / θ) / (2 * (k : ℝ)) = 1 - ξ by
          field_simp [hθ₀.ne', hk_pos.ne']]
      field_simp [hθ₀.ne', hk_pos.ne']
    rw [hmul_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left G hα_pos.ne',
      show (2 * (k : ℝ) / θ) * η = 1 / (k : ℝ) by dsimp [η]; field_simp [hθ₀.ne', hk_pos.ne'],
      show (2 * (k : ℝ) / θ) * (θ / 2) = (k : ℝ) by field_simp [hθ₀.ne'],
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
  have hξ_sum :
      (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * (∑ m : Fin k, goodRegionProdIntegral m f A) *
          (∫ s in (1 / (k : ℝ))..(k : ℝ), G s) ≤
        ∑ m : Fin k, ∫ ξ in η..(θ / 2), ((θ / 2 - ξ) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (SemiprimeSieve.fiberB m θ ξ F uHat -
              (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) ^ 2 := by
    rw [← h_cov, show (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) *
        (∑ m : Fin k, goodRegionProdIntegral m f A) *
          (∫ ξ in η..(θ / 2), (profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ))) =
        ∑ m : Fin k, ((θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * goodRegionProdIntegral m f A) *
          ∫ ξ in η..(θ / 2), (profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ)) from by
      simp_rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    let c_m : ℝ := (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * goodRegionProdIntegral m f A
    have htail_int : IntervalIntegrable
        (fun ξ ↦ ((θ / 2) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) ^ 2)
        volume η (θ / 2) :=
      ((continuousOn_const.div (by fun_prop) hden_ξ).mul
        ((continuousOn_integral_tailFiber_sub_fiberA_sq m hF).comp (by fun_prop)
          hc_sub)).intervalIntegrable_of_Icc hηθ.le
    have hRHS_int : IntervalIntegrable
        (fun ξ ↦ ((θ / 2 - ξ) ^ 2 / (ξ * (1 - ξ))) *
          ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (SemiprimeSieve.fiberB m θ ξ F uHat -
              (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) ^ 2)
        volume η (θ / 2) := by
      refine htail_int.congr_uIoo fun ξ hξ ↦ ?_
      rw [uIoo_of_lt hηθ] at hξ
      have hξ_lt : ξ < θ / 2 := hξ.2; have hsub_ne : θ - 2 * ξ ≠ 0 := by linarith
      have hmul : (θ / 2) ^ 2 * ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (tailFiber m F (2 * ξ / θ) uHat - SemiprimeSieve.fiberA m F uHat) ^ 2 =
          (θ / 2 - ξ) ^ 2 * ∫ uHat in SemiprimeSieve.unitCubeHat m,
            (SemiprimeSieve.fiberB m θ ξ F uHat -
              (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun uHat ↦ ?_)
        dsimp only; rw [← mul_pow, ← mul_pow]; congr 1
        rw [mul_sub, mul_sub, mul_fiberB_eq_tailFiber m hθ₀ hξ_lt F uHat, ← mul_assoc,
          show (θ / 2 - ξ) * (θ / (θ - 2 * ξ)) = θ / 2 by field_simp [hsub_ne]]
      dsimp only; rw [div_mul_eq_mul_div, hmul, ← div_mul_eq_mul_div]
    rw [show c_m * ∫ ξ in η..(θ / 2),
          (profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ)) =
        ∫ ξ in η..(θ / 2),
          c_m * ((profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ))) from
      (intervalIntegral.integral_const_mul _ _).symm]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hηθ.le (hLHS_int.const_mul c_m)
      hRHS_int fun ξ hξ ↦ ?_
    have hξ₀ : 0 < ξ := hη₀.trans hξ.1; have hξ₁ : ξ < θ / 2 := hξ.2
    have hsub_ne : θ - 2 * ξ ≠ 0 := by linarith
    have hw_nn : 0 ≤ (θ / 2 - ξ) ^ 2 / (ξ * (1 - ξ)) :=
      div_nonneg (sq_nonneg _) (mul_nonneg hξ₀.le (by linarith))
    have hdiff_mem : MemLp
        (fun uHat ↦ SemiprimeSieve.fiberB m θ ξ F uHat -
          (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat)
        2 (volume.restrict (SemiprimeSieve.unitCubeHat m)) :=
      (memLp_fiberB m hθ₀ hξ₀.le hξ₁ hF).sub ((memLp_fiberA m hF).const_mul _)
    have hmono := setIntegral_mono_set hdiff_mem.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (goodRegion_subset_unitCubeHat (k := k) (m := m) hA0))
    have heval : (∫ uHat in goodRegion m A, (SemiprimeSieve.fiberB m θ ξ F uHat -
          (θ / (θ - 2 * ξ)) * SemiprimeSieve.fiberA m F uHat) ^ 2) =
        (θ / (θ - 2 * ξ)) ^ 2 * ((profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (k : ℝ) ^ 2) *
          goodRegionProdIntegral m f A := by
      rw [goodRegionProdIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_goodRegion m A) fun uHat hu ↦ ?_
      rw [fiberB_sub_fiberA_productAnsatz_on_goodRegion m hf hA hθ₀ hξ₀ hξ₁ hu,
        mul_pow, mul_pow, neg_sq, div_pow, div_pow, Finset.prod_pow]
    have halg : c_m * ((profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (ξ * (1 - ξ))) =
        ((θ / 2 - ξ) ^ 2 / (ξ * (1 - ξ))) * ((θ / (θ - 2 * ξ)) ^ 2 *
          ((profileHA f A (2 * (k : ℝ) * ξ / θ)) ^ 2 / (k : ℝ) ^ 2) *
          goodRegionProdIntegral m f A) := by
      dsimp only [c_m]; field_simp [hsub_ne, hξ₀.ne', (show 1 - ξ ≠ 0 by linarith), hk_pos.ne']
      ring
    rw [halg, ← heval]; exact mul_le_mul_of_nonneg_left hmono hw_nn
  linarith [show (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * (∑ m : Fin k, goodRegionProdIntegral m f A) *
      ((∫ s in (1 / (k : ℝ))..(k : ℝ), G s) + Real.log ((2 - θ) / θ)) =
    (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * (∑ m : Fin k, goodRegionProdIntegral m f A) *
      (∫ s in (1 / (k : ℝ))..(k : ℝ), G s) + (θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) *
      (∑ m : Fin k, goodRegionProdIntegral m f A) * Real.log ((2 - θ) / θ) by ring]

/-! ### Asymptotics of `log (c * log k) / log k` and product-ansatz transfer -/

private theorem tendsto_log_div_id_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (4 / ε ^ 2))] with u hu
  have hu1 : 1 < u := (le_max_left _ _).trans_lt hu; have hu_pos : 0 < u := zero_lt_one.trans hu1
  have hexp_sq : (Real.log u / 2) ^ 2 ≤ u := by
    have hnn : 0 ≤ Real.log u / 2 := div_nonneg (Real.log_nonneg hu1.le) two_pos.le
    calc (Real.log u / 2) ^ 2 ≤ (Real.log u / 2 + 1) ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
      _ ≤ (Real.exp (Real.log u / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (Real.log u / 2)) 2
      _ = Real.exp (Real.log u) := by rw [sq, ← Real.exp_add, add_halves]
      _ = u := Real.exp_log hu_pos
  have hsq_lt : (Real.log u) ^ 2 < (ε * u) ^ 2 := by
    have h4 : 4 < ε ^ 2 * u := by
      linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right _ _).trans_lt hu)]
    nlinarith [show (Real.log u) ^ 2 ≤ 4 * u by linarith]
  have hlt : Real.log u < ε * u := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hε.le hu_pos.le) hsq_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hu1.le) hu_pos.le),
    div_lt_iff₀ hu_pos]
  exact hlt

private theorem tendsto_log_mul_log_add_one_div_log_natCast {c : ℝ} (hc₀ : 0 < c) :
    Tendsto (fun k : ℕ ↦ (Real.log (c * Real.log (k : ℝ)) + 1) / Real.log (k : ℝ))
      atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := tendsto_const_nhds (x := Real.log c + 1) |>.div_atTop hlog_top
  have h2 := tendsto_log_div_id_atTop.comp hlog_top
  refine (by simpa using h1.add h2 :
      Tendsto (fun k : ℕ ↦
        (Real.log c + 1) / Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
        atTop (𝓝 0)).congr' ?_
  filter_upwards [hlog_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  rw [Real.log_mul hc₀.ne' hk.ne']; ring

/-- Proposition 4.4 (`prop:transfer`, `eq:transfer`) for the sharply truncated product ansatz
$F_{k, c \log k}$ before smoothing. -/
theorem productAnsatz_transfer_ineq
    {f : ℝ → ℝ} (hf : IsAnsatzFn f) (hE : dirichletEnergy f < (slopeR f) ^ 2)
    {θ c : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      0 < SemiprimeSieve.sonoIntegralI k (productAnsatz k f (c * Real.log (k : ℝ))) ∧
      (θ * (c * Real.log (k : ℝ)) / (2 * (slopeR f) ^ 2)) *
        (Real.log (k : ℝ) - (c * Real.log (k : ℝ)) * (1 - massS f) -
          C * (Real.log (c * Real.log (k : ℝ)) + 1) - ε * Real.log (k : ℝ)) ≤
        SemiprimeSieve.sonoFunctionalE k θ (θ / (2 * (k : ℝ) ^ 2))
          (productAnsatz k f (c * Real.log (k : ℝ))) /
          ((θ / 2) *
            SemiprimeSieve.sonoIntegralI k (productAnsatz k f (c * Real.log (k : ℝ)))) := by
  obtain ⟨C, hCpos, hsplit⟩ := exists_split_integral_profileHA_ge hf
  refine ⟨C, hCpos, fun {ε} hε ↦ ?_⟩
  let S : ℝ := massS f; let r : ℝ := slopeR f
  have hS_pos : 0 < S := massS_pos_of_isAnsatzFn hf
  have hr_ne : r ≠ 0 := hf.slopeR_ne_zero; have hr2_pos : 0 < r ^ 2 := hf.slopeR_sq_pos
  have h1cS_pos : 0 < 1 - c * (1 - S) := by rcases le_or_gt S 1 with hS1 | hS1 <;> nlinarith
  let M : ℝ := 1 + c * |1 - S|; have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) (ε / M); have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hM_pos)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδM_le : δ * M ≤ ε := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  let x : ℝ := δ / 4; have hx_pos : 0 < x := by positivity
  have hx_lt : x < 1 / 2 := by dsimp [x]; linarith
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA_top : Tendsto (fun k : ℕ ↦ c * Real.log (k : ℝ)) atTop atTop :=
    hlog_top.const_mul_atTop hc₀
  have hevA : ∀ᶠ k : ℕ in atTop, 1 < c * Real.log (k : ℝ) :=
    hA_top.eventually (eventually_gt_atTop 1)
  have hevTk : ∀ᶠ k : ℕ in atTop, cutoffTA (c * Real.log (k : ℝ)) / (k : ℝ) ≤ 1 :=
    (tendsto_cutoffTA_mul_log_div_natCast hc₀ hc₁).eventually (eventually_le_nhds zero_lt_one)
  have hevI : ∀ᶠ k : ℕ in atTop,
      |SemiprimeSieve.sonoIntegralI k (productAnsatz k f (c * Real.log (k : ℝ))) /
          ((gammaA f (c * Real.log (k : ℝ))) ^ k / (k : ℝ) ^ k) - 1| < x :=
    (tendsto_sonoIntegralI_productAnsatz_div hf hE hc₀ hc₁).eventually
      (Metric.ball_mem_nhds 1 hx_pos)
  have hevG := eventually_goodRegionProdIntegral_div_approx hf hE hc₀ hc₁ x hx_pos
  obtain ⟨Cγ, _, hCγ⟩ := exists_abs_gammaA_sub_le hf
  have hevAγ : ∀ᶠ k : ℕ in atTop, Cγ / (c * Real.log (k : ℝ)) < x * r ^ 2 :=
    (tendsto_const_nhds.div_atTop hA_top).eventually (eventually_lt_nhds (mul_pos hx_pos hr2_pos))
  have hev_err : ∀ᶠ k : ℕ in atTop,
      C * ((Real.log (c * Real.log (k : ℝ)) + 1) / Real.log (k : ℝ)) ≤ 1 - c * (1 - S) := by
    have hlim : Tendsto (fun k : ℕ ↦
        C * ((Real.log (c * Real.log (k : ℝ)) + 1) / Real.log (k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := C)).mul (tendsto_log_mul_log_add_one_div_log_natCast hc₀)
    exact hlim.eventually (eventually_le_nhds h1cS_pos)
  filter_upwards [eventually_ge_atTop 2, hevA, hevTk, hevI, hevG, hevAγ, hev_err]
    with k hk hA hTk hIk hGk hAγ herr
  set A : ℝ := c * Real.log (k : ℝ); let η : ℝ := θ / (2 * (k : ℝ) ^ 2)
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < (k : ℝ))
  have hkT : cutoffTA A ≤ (k : ℝ) := (div_le_one hk_pos).mp hTk
  have hγ_pos : 0 < gammaA f A := gammaA_pos hf hA
  have hγk_pos : 0 < (gammaA f A) ^ k / (k : ℝ) ^ k :=
    div_pos (pow_pos hγ_pos k) (pow_pos hk_pos k)
  have hIk_lt : 1 - x < SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) /
      ((gammaA f A) ^ k / (k : ℝ) ^ k) := by linarith [(abs_lt.mp hIk).1]
  have hIk_pos : 0 < SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) :=
    (mul_pos (by linarith) hγk_pos).trans ((lt_div_iff₀ hγk_pos).mp hIk_lt)
  have hIk_upper : SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) ≤
      (1 + x) * ((gammaA f A) ^ k / (k : ℝ) ^ k) := by
    rw [← div_le_iff₀ hγk_pos]; linarith [(abs_lt.mp hIk).2]
  have hGk_lower : (1 - x) * (k : ℝ) * ((gammaA f A) ^ (k - 1) / (k : ℝ) ^ (k - 1)) ≤
      ∑ m : Fin k, goodRegionProdIntegral m f A := by
    have hγkm1_pos : 0 < (gammaA f A) ^ (k - 1) / (k : ℝ) ^ (k - 1) :=
      div_pos (pow_pos hγ_pos _) (pow_pos hk_pos _)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun m _ ↦
      ((lt_div_iff₀ hγkm1_pos).mp (show 1 - x < goodRegionProdIntegral m f A /
        ((gammaA f A) ^ (k - 1) / (k : ℝ) ^ (k - 1)) by linarith [(abs_lt.mp (hGk m)).1])).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith
  have hAγ_upper : A * gammaA f A ≤ (1 + x) * r ^ 2 := by
    have h2 : A * gammaA f A - r ^ 2 ≤ Cγ / A := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp (hCγ A hA)).2 hA0.le
      rw [mul_sub, mul_div_cancel₀ _ hA0.ne'] at this
      exact this.trans_eq (by field_simp [hA0.ne'])
    linarith [hAγ]
  have hinv_γ : (1 - x) * (A / r ^ 2) ≤ 1 / gammaA f A := by
    have hmul : 1 - x ≤ 1 / (1 + x) := by rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
    calc (1 - x) * (A / r ^ 2) ≤ (1 / (1 + x)) * (A / r ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (div_nonneg hA0.le hr2_pos.le)
      _ = A / ((1 + x) * r ^ 2) := by field_simp [hr_ne, (by linarith : 1 + x ≠ 0)]
      _ ≤ A / (A * gammaA f A) := div_le_div_of_nonneg_left hA0.le (mul_pos hA0 hγ_pos) hAγ_upper
      _ = 1 / gammaA f A := by field_simp [hA0.ne', hγ_pos.ne']
  have hpow_k : (1 / (k : ℝ) ^ 2) * ((k : ℝ) * ((gammaA f A) ^ (k - 1) / (k : ℝ) ^ (k - 1))) =
      ((gammaA f A) ^ k / (k : ℝ) ^ k) / gammaA f A := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ']; field_simp [hk_pos.ne', hγ_pos.ne']
  have hpref :
      (1 - δ) * (θ * A / (2 * r ^ 2)) ≤
        ((θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A) /
          ((θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A)) := by
    have h1sub_x : 1 - δ ≤ (1 - x) ^ 2 / (1 + x) := by
      rw [le_div_iff₀ (by linarith), show δ = 4 * x by dsimp [x]; ring]; nlinarith [sq_nonneg x]
    have hnum_ge : (1 - x) * ((gammaA f A) ^ k / (k : ℝ) ^ k / gammaA f A) ≤
        (1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A :=
      (by rw [← hpow_k]; ring : (1 - x) * ((gammaA f A) ^ k / (k : ℝ) ^ k / gammaA f A) =
        (1 / (k : ℝ) ^ 2) * ((1 - x) * (k : ℝ) * ((gammaA f A) ^ (k - 1) / (k : ℝ) ^ (k - 1))))
        ▸ mul_le_mul_of_nonneg_left hGk_lower (by positivity)
    have hnum_nn : 0 ≤ (1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A :=
      (mul_nonneg (by linarith : 0 ≤ 1 - x) (div_nonneg hγk_pos.le hγ_pos.le)).trans hnum_ge
    have hratio_ge : ((1 - x) / (1 + x)) * (1 / gammaA f A) ≤
        ((1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A) /
          SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) := by
      rw [show ((1 - x) / (1 + x)) * (1 / gammaA f A) =
        ((1 - x) * ((gammaA f A) ^ k / (k : ℝ) ^ k / gammaA f A)) /
          ((1 + x) * ((gammaA f A) ^ k / (k : ℝ) ^ k)) by field_simp [hγk_pos.ne', hγ_pos.ne']]
      exact div_le_div₀ hnum_nn hnum_ge hIk_pos hIk_upper
    calc (1 - δ) * (θ * A / (2 * r ^ 2))
        ≤ ((1 - x) ^ 2 / (1 + x)) * (θ * A / (2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_right h1sub_x (by positivity)
      _ = (θ / 2) * (((1 - x) / (1 + x)) * ((1 - x) * (A / r ^ 2))) := by ring
      _ ≤ (θ / 2) * (((1 - x) / (1 + x)) * (1 / gammaA f A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_γ (div_nonneg (by linarith) (by linarith)))
            (by positivity)
      _ ≤ (θ / 2) * (((1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A) /
            SemiprimeSieve.sonoIntegralI k (productAnsatz k f A)) :=
          mul_le_mul_of_nonneg_left hratio_ge (by positivity)
      _ = ((θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A) /
            ((θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A)) := by
          field_simp [hθ₀.ne', hIk_pos.ne']; ring
  let L : ℝ := Real.log (k : ℝ) - A * (1 - S) - C * (Real.log A + 1)
  have hL_nn : 0 ≤ L := by
    have := mul_le_mul_of_nonneg_right herr hlogk_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hlogk_pos.ne'] at this; dsimp [L]; linarith
  have hL_le : L ≤ M * Real.log (k : ℝ) := by
    have hC_nn : 0 ≤ C * (Real.log A + 1) := mul_nonneg hCpos.le (by linarith [Real.log_pos hA])
    have hAS : -A * (1 - S) ≤ c * |1 - S| * Real.log (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs (1 - S)) (mul_nonneg hc₀.le hlogk_pos.le)
      dsimp [A]; linarith
    dsimp [L, M]; linarith
  have hden_pos : 0 < (θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A) :=
    mul_pos (half_pos hθ₀) hIk_pos
  have hdiv_ge :=
    div_le_div_of_nonneg_right (productAnsatz_sonoFunctionalE_ge_goodRegion hk hθ₀ hθ₁ hA hkT hf)
      hden_pos.le
  rw [mul_div_right_comm] at hdiv_ge
  refine ⟨hIk_pos, ?_⟩
  have hδL : δ * L ≤ ε * Real.log (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hL_le hδ_pos.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδM_le hlogk_pos.le)
  have hinner : L - ε * Real.log (k : ℝ) ≤ (1 - δ) * L := by linarith
  calc (θ * A / (2 * r ^ 2)) * (L - ε * Real.log (k : ℝ))
      ≤ (1 - δ) * (θ * A / (2 * r ^ 2)) * L :=
        (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
    _ ≤ (((θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A) /
            ((θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A))) * L :=
        mul_le_mul_of_nonneg_right hpref hL_nn
    _ ≤ (((θ ^ 2 / 4) * (1 / (k : ℝ) ^ 2) * ∑ m : Fin k, goodRegionProdIntegral m f A) /
            ((θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A))) *
          ((∫ s in (1 / (k : ℝ))..(k : ℝ),
              (profileHA f A s) ^ 2 / (s * (1 - θ * s / (2 * (k : ℝ))))) +
            Real.log ((2 - θ) / θ)) :=
        mul_le_mul_of_nonneg_left (hsplit θ ⟨hθ₀, hθ₁⟩ k A hA hkT)
          ((mul_nonneg (by linarith) (by positivity)).trans hpref)
    _ ≤ SemiprimeSieve.sonoFunctionalE k θ η (productAnsatz k f A) /
          ((θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A)) := hdiv_ge

/-! ### Smooth interior transfer and scale-optimized lower bounds -/

/-- **Proposition 4.4** (`prop:transfer`, `eq:transfer`): smooth compactly supported approximants
$F \in C_c^\infty(\mathcal{R}_k^\circ)$ achieve the transfer lower bound
$\frac{\mathcal{E}_{k,\eta}(F)}{(\theta / 2) I_k(F)} \ge
\frac{\theta A}{2 r^2} (\log k - A(1 - S) - C(\log A + 1) - \varepsilon \log k)$
for all sufficiently large $k$. -/
theorem exists_smooth_productTransfer
    {f : ℝ → ℝ} (hf : IsAnsatzFn f) (hE : dirichletEnergy f < (slopeR f) ^ 2)
    {θ c : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      ∃ F : (Fin k → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
          tsupport F ⊆ interior (SemiprimeSieve.simplexRk k) ∧
          (∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0) ∧
          0 < SemiprimeSieve.sonoIntegralI k F ∧
          (θ * (c * Real.log (k : ℝ)) / (2 * (slopeR f) ^ 2)) *
            (Real.log (k : ℝ) - (c * Real.log (k : ℝ)) * (1 - massS f) -
              C * (Real.log (c * Real.log (k : ℝ)) + 1) - ε * Real.log (k : ℝ)) ≤
            SemiprimeSieve.sonoFunctionalE k θ (θ / (2 * (k : ℝ) ^ 2)) F /
              ((θ / 2) * SemiprimeSieve.sonoIntegralI k F) := by
  obtain ⟨C, hCpos, hraw⟩ := productAnsatz_transfer_ineq hf hE hθ₀ hθ₁ hc₀ hc₁
  refine ⟨C, hCpos, fun {ε} hε ↦ ?_⟩
  have hevA : ∀ᶠ k : ℕ in atTop, 1 < c * Real.log (k : ℝ) :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀).eventually
      (eventually_gt_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hevA, hraw (half_pos hε)] with k hk hA ⟨hIk, hratio⟩
  let A : ℝ := c * Real.log (k : ℝ); let η : ℝ := θ / (2 * (k : ℝ) ^ 2)
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hlogk : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < (k : ℝ))
  have hk2 : (1 : ℝ) < (k : ℝ) ^ 2 := by
    nlinarith [show (2 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk]
  have hη₀ : 0 < η := by dsimp [η]; positivity
  have hηθ : η < θ / 2 := by dsimp [η]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  let ρ : ℝ := (θ * A / (2 * (slopeR f) ^ 2)) *
    (Real.log (k : ℝ) - A * (1 - massS f) - C * (Real.log A + 1) - ε * Real.log (k : ℝ))
  have hρ_lt : ρ < SemiprimeSieve.sonoFunctionalE k θ η (productAnsatz k f A) /
      ((θ / 2) * SemiprimeSieve.sonoIntegralI k (productAnsatz k f A)) := by
    have hexcess : 0 < (θ * A / (2 * (slopeR f) ^ 2)) * ((ε / 2) * Real.log (k : ℝ)) := by
      have := hf.slopeR_sq_pos; positivity
    exact (show ρ < (θ * A / (2 * (slopeR f) ^ 2)) *
      (Real.log (k : ℝ) - A * (1 - massS f) - C * (Real.log A + 1) -
        (ε / 2) * Real.log (k : ℝ)) by dsimp only [ρ]; linarith).trans_le hratio
  obtain ⟨G, hG_cd, hG_cs, hG_int, hG_out, hIG_pos, hG_ratio, _⟩ :=
    exists_contDiff_interior_sonoRatio_gt hθ₀ (by linarith) hη₀ hηθ
      (memLp_extendSimplex_productAnsatz hf hA0) hIk hρ_lt
  exact ⟨G, hG_cd, hG_cs, hG_int, hG_out, hIG_pos, hG_ratio.le⟩

/-- Section 5.1 (`eq:ratio-main`): for any fixed $c \in (0, 1]$, smooth interior approximants
satisfy
$\frac{\mathcal{E}_{k,\eta}(F)}{(\theta/2) I_k(F)} \ge
\left(\frac{\theta}{2 r^2} c (1 - c(1 - S)) - \varepsilon\right) (\log k)^2$
for all sufficiently large $k$. -/
theorem exists_smooth_transfer_ratio_ge
    {f : ℝ → ℝ} (hf : IsAnsatzFn f) (hE : dirichletEnergy f < (slopeR f) ^ 2)
    {θ c : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ F : (Fin k → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
          tsupport F ⊆ interior (SemiprimeSieve.simplexRk k) ∧
          (∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0) ∧
          0 < SemiprimeSieve.sonoIntegralI k F ∧
          ((θ / (2 * (slopeR f) ^ 2)) * (c * (1 - c * (1 - massS f))) - ε) *
              (Real.log (k : ℝ)) ^ 2 ≤
            SemiprimeSieve.sonoFunctionalE k θ (θ / (2 * (k : ℝ) ^ 2)) F /
              ((θ / 2) * SemiprimeSieve.sonoIntegralI k F) := by
  obtain ⟨C, _, htr⟩ := exists_smooth_productTransfer hf hE hθ₀ hθ₁ hc₀ hc₁
  let r : ℝ := slopeR f; have hr_ne : r ≠ 0 := hf.slopeR_ne_zero
  let ε₁ : ℝ := ε * r ^ 2 / (θ * c)
  have hε₁_pos : 0 < ε₁ := by have := hf.slopeR_sq_pos; positivity
  have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_err : ∀ᶠ k : ℕ in atTop, (θ * c / (2 * r ^ 2)) * C *
      ((Real.log (c * Real.log (k : ℝ)) + 1) / Real.log (k : ℝ)) ≤ ε / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ (θ * c / (2 * r ^ 2)) * C *
        ((Real.log (c * Real.log (k : ℝ)) + 1) / Real.log (k : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_log_mul_log_add_one_div_log_natCast hc₀)
    exact hlim.eventually (eventually_le_nhds (half_pos hε))
  filter_upwards [hlog_top.eventually (eventually_gt_atTop (0 : ℝ)), htr hε₁_pos, hev_err]
    with k hlogk ⟨F, hF_cd, hF_cs, hF_int, hF_out, hIF_pos, hF_ratio⟩ herr
  refine ⟨F, hF_cd, hF_cs, hF_int, hF_out, hIF_pos, ?_⟩
  have herr_sq :
      (θ * c / (2 * r ^ 2)) * C * (Real.log (c * Real.log (k : ℝ)) + 1) * Real.log (k : ℝ) ≤
        (ε / 2) * (Real.log (k : ℝ)) ^ 2 :=
    le_of_eq_of_le (by field_simp [hlogk.ne'])
      (mul_le_mul_of_nonneg_right herr (sq_nonneg (Real.log (k : ℝ))))
  have hid :
      (θ * (c * Real.log (k : ℝ)) / (2 * r ^ 2)) *
          (Real.log (k : ℝ) - (c * Real.log (k : ℝ)) * (1 - massS f) -
            C * (Real.log (c * Real.log (k : ℝ)) + 1) - ε₁ * Real.log (k : ℝ)) =
        (θ / (2 * r ^ 2)) * (c * (1 - c * (1 - massS f))) * (Real.log (k : ℝ)) ^ 2 -
          (θ * c / (2 * r ^ 2)) * C * (Real.log (c * Real.log (k : ℝ)) + 1) * Real.log (k : ℝ) -
          (ε / 2) * (Real.log (k : ℝ)) ^ 2 := by
    dsimp only [ε₁]; field_simp [hθ₀.ne', hc₀.ne', hr_ne]
  exact (show ((θ / (2 * r ^ 2)) * (c * (1 - c * (1 - massS f))) - ε) * (Real.log (k : ℝ)) ^ 2 ≤
      _ by rw [hid]; linarith).trans hF_ratio

/-- Section 5.1 (`eq:ratio-main` with `eq:c-opt`): optimizing over $c \in (0, 1]$, smooth interior
approximants achieve
$\frac{\mathcal{E}_{k,\eta}(F)}{(\theta/2) I_k(F)} \ge
\left(\frac{\theta}{2 r^2} \mathrm{scaleOptValue}(S) - \varepsilon\right) (\log k)^2$
for all sufficiently large $k$. -/
theorem exists_smooth_transfer_opt_ge
    {f : ℝ → ℝ} (hf : IsAnsatzFn f) (hE : dirichletEnergy f < (slopeR f) ^ 2)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ F : (Fin k → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
          tsupport F ⊆ interior (SemiprimeSieve.simplexRk k) ∧
          (∀ u, u ∉ SemiprimeSieve.simplexRk k → F u = 0) ∧
          0 < SemiprimeSieve.sonoIntegralI k F ∧
          ((θ / (2 * (slopeR f) ^ 2)) * scaleOptValue (massS f) - ε) *
              (Real.log (k : ℝ)) ^ 2 ≤
            SemiprimeSieve.sonoFunctionalE k θ (θ / (2 * (k : ℝ) ^ 2)) F /
              ((θ / 2) * SemiprimeSieve.sonoIntegralI k F) := by
  obtain ⟨c, ⟨hc₀, hc₁⟩, hc_eq⟩ := (isGreatest_scale_quad (massS f)).1
  simpa only [hc_eq] using exists_smooth_transfer_ratio_ge hf hE hθ₀ hθ₁ hc₀ hc₁ hε

end Papers.arxiv_2609_35548
