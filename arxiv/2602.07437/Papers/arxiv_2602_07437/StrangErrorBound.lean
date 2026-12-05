module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmen Scalone, Nicola Guglielmi,
   "Convergence of a Low-Rank Strang Splitting for Stiff Matrix Differential Equations",
   arXiv:2602.07437v1, https://arxiv.org/abs/2602.07437v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07437.StrangFullRank

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full-Rank Strang Splitting: Global Error Bound (`Proposition \ref{spl_err}`)

This module proves second-order convergence of the full-rank Strang splitting (`Proposition
\ref{spl_err}`, Section 3.2.1 of `arXiv:2602.07437`) together with small-step / small-`δ` tube
invariance for `errSp` and `errDelta`.

## Main declarations

- `Papers.arxiv_2602_07437.errSp_bound_of_tube`: explicit `O(τ² (1 + |log τ|))` bound on
  `errSp S phiG τ n` under `γ`-tube invariance along the intermediate nonlinear flows.
- `Papers.arxiv_2602_07437.prop_spl_err`: `Proposition \ref{spl_err}` showing that there exist
  `τ₀ > 0` and `C > 0` (independent of `τ` and `n`) such that for all `0 < τ ≤ τ₀` and
  `S.t₀ + n * τ ≤ S.T`, `‖errSp S phiG τ n‖_F ≤ C * τ ^ 2 * (1 + |Real.log τ|)`.
- `Papers.arxiv_2602_07437.errDelta_bound_of_small_delta`: small-`τ`, small-`δ` `errDelta`
  propagation bound ensuring all intermediate `S_τ^k(X⁰)` and `S_τ^k(Y⁰)` trajectories remain
  inside the `γ`-tube.

## Source correspondence

- `ultima_versione.tex`:
  - Section `\label{conv_theorem}` (L487-489): small step-size `τ₀` tube invariance.
  - `Proposition \ref{spl_err}` (L499-503, proof L505-842): `errSp_bound_of_tube`, `prop_spl_err`.
  - Section `\label{final_proof}` (L938-941): `errDelta_bound_of_small_delta`.
-/

public section

namespace Papers.arxiv_2602_07437

open Filter MeasureTheory Set
open scoped Matrix Topology Papers.arxiv_2602_07437.FrobAnalysis

/-! ### 1. Compact `γ`-Tube `C²` Bounds and Peano Kernel Estimates -/

section TubeSecondDerivAndPeano

open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

private lemma tube_second_deriv_bound_abstract
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (G : ℝ → E → E) (X : ℝ → E) {t₀ T γ B : ℝ} (ht₀T : t₀ < T) (hγ : 0 < γ)
    (hX_cont : ContinuousOn X (Icc t₀ T))
    (hG_C2 : ContDiffOn ℝ 2 (Function.uncurry G)
      {p : ℝ × E | p.1 ∈ Icc t₀ T ∧ ‖p.2 - X p.1‖ ≤ γ})
    (hG_bound : ∀ t ∈ Icc t₀ T, ∀ Z : E, ‖Z - X t‖ ≤ γ → ‖G t Z‖ ≤ B) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ {a b : ℝ}, t₀ ≤ a → a < b → b ≤ T →
        ∀ (X₂ : ℝ → E),
          (∀ t ∈ Icc a b, HasDerivWithinAt X₂ (G t (X₂ t)) (Icc a b) t) →
          (∀ t ∈ Icc a b, ‖X₂ t - X t‖ ≤ 3 * γ / 4) →
          ∃ g₂' g₂'' : ℝ → E,
            (∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ G s (X₂ s)) (g₂' t) (Icc a b) t) ∧
            (∀ t ∈ Icc a b, HasDerivWithinAt g₂' (g₂'' t) (Icc a b) t) ∧
            ContinuousOn g₂'' (Icc a b) ∧
            ∀ t ∈ Icc a b, ‖g₂'' t‖ ≤ M₂ := by
  let tube : Set (ℝ × E) := {p | p.1 ∈ Icc t₀ T ∧ ‖p.2 - X p.1‖ ≤ γ}
  let tubeOpen : Set (ℝ × E) := {p | p.1 ∈ Icc t₀ T ∧ ‖p.2 - X p.1‖ < γ}
  let tube34 : Set (ℝ × E) := {p | p.1 ∈ Icc t₀ T ∧ ‖p.2 - X p.1‖ ≤ 3 * γ / 4}
  have hopen_sub : tubeOpen ⊆ tube := fun _ hp ↦ ⟨hp.1, hp.2.le⟩
  have h34_sub : tube34 ⊆ tubeOpen := fun _ hp ↦ ⟨hp.1, by linarith [hp.2]⟩
  have hUnique : UniqueDiffOn ℝ tubeOpen := by
    intro p hp
    have hε : 0 < (γ - ‖p.2 - X p.1‖) / 2 := by linarith [hp.2]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hX_cont p.1 hp.1) _ hε
    let Q : Set (ℝ × E) :=
      (Icc t₀ T ∩ Metric.ball p.1 δ) ×ˢ Metric.ball p.2 ((γ - ‖p.2 - X p.1‖) / 2)
    have hQ_sub : Q ⊆ tubeOpen := by
      intro q hq
      refine ⟨hq.1.1, ?_⟩
      have hX_dist : ‖X q.1 - X p.1‖ < (γ - ‖p.2 - X p.1‖) / 2 := by
        simpa [dist_eq_norm] using hδ hq.1.1 hq.1.2
      have hq_dist : ‖q.2 - p.2‖ < (γ - ‖p.2 - X p.1‖) / 2 := by
        simpa [dist_eq_norm] using hq.2
      have hsub : q.2 - X q.1 = (q.2 - p.2) + (p.2 - X p.1) + (X p.1 - X q.1) := by abel
      calc ‖q.2 - X q.1‖
          = ‖(q.2 - p.2) + (p.2 - X p.1) + (X p.1 - X q.1)‖ := by rw [hsub]
        _ ≤ ‖(q.2 - p.2) + (p.2 - X p.1)‖ + ‖X p.1 - X q.1‖ := norm_add_le _ _
        _ ≤ (‖q.2 - p.2‖ + ‖p.2 - X p.1‖) + ‖X p.1 - X q.1‖ := by
            gcongr; exact norm_add_le _ _
        _ < (γ - ‖p.2 - X p.1‖) / 2 + ‖p.2 - X p.1‖ + (γ - ‖p.2 - X p.1‖) / 2 := by
            rw [norm_sub_rev (X p.1) (X q.1)]; linarith
        _ = γ := by ring
    have hQ_unique : UniqueDiffOn ℝ Q :=
      ((uniqueDiffOn_Icc ht₀T).inter Metric.isOpen_ball).prod Metric.isOpen_ball.uniqueDiffOn
    exact (hQ_unique.uniqueDiffWithinAt ⟨⟨hp.1, Metric.mem_ball_self hδ_pos⟩,
      Metric.mem_ball_self hε⟩).mono hQ_sub
  have hg_lt : ContDiffOn ℝ 2 (Function.uncurry G) tubeOpen := hG_C2.mono hopen_sub
  let DG := fderivWithin ℝ (Function.uncurry G) tubeOpen
  let D2G := fderivWithin ℝ DG tubeOpen
  have hDG_C1 : ContDiffOn ℝ 1 DG tubeOpen := hg_lt.fderivWithin hUnique (by norm_num)
  have hDG_cont : ContinuousOn DG tubeOpen := hDG_C1.continuousOn
  have hD2G_cont : ContinuousOn D2G tubeOpen := hDG_C1.continuousOn_fderivWithin hUnique le_rfl
  have hK_cpt : IsCompact tube34 := by
    have himg : tube34 = (fun q : ℝ × E ↦ (q.1, X q.1 + q.2)) ''
        (Icc t₀ T ×ˢ Metric.closedBall 0 (3 * γ / 4)) := by
      ext p
      simp only [tube34, mem_ofPred_eq, mem_image, mem_prod, Metric.mem_closedBall,
        dist_zero_right, Prod.exists]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨p.1, p.2 - X p.1, ⟨hp1, hp2⟩, Prod.ext rfl (add_sub_cancel _ _)⟩
      · rintro ⟨t, W, ⟨ht, hW⟩, rfl⟩; exact ⟨ht, by simpa using hW⟩
    rw [himg]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (continuousOn_fst.prodMk
        ((hX_cont.comp continuousOn_fst mapsTo_fst_prod).add continuousOn_snd))
  have hK_ne : tube34.Nonempty :=
    ⟨(t₀, X t₀), left_mem_Icc.mpr ht₀T.le, by simp [show 0 ≤ 3 * γ / 4 by linarith]⟩
  obtain ⟨p₁, _, hp₁⟩ := hK_cpt.exists_isMaxOn hK_ne ((hDG_cont.mono h34_sub).norm)
  obtain ⟨p₂, _, hp₂⟩ := hK_cpt.exists_isMaxOn hK_ne ((hD2G_cont.mono h34_sub).norm)
  let M₁ : ℝ := ‖DG p₁‖
  let M₂op : ℝ := ‖D2G p₂‖
  have hM₁ : 0 ≤ M₁ := norm_nonneg _
  have hM₂op : 0 ≤ M₂op := norm_nonneg _
  let V : ℝ := max 1 B
  refine ⟨M₂op * V ^ 2 + M₁ * (M₁ * V), by positivity, ?_⟩
  intro a b ha _ hb X₂ hX₂_deriv hX₂_tube
  have hX₂_cont : ContinuousOn X₂ (Icc a b) := fun t ht ↦ (hX₂_deriv t ht).continuousWithinAt
  let γC : ℝ → ℝ × E := fun t ↦ (t, X₂ t)
  have hγ_maps : MapsTo γC (Icc a b) tube34 := fun t ht ↦
    ⟨⟨ha.trans ht.1, ht.2.trans hb⟩, hX₂_tube t ht⟩
  have hγ_open : MapsTo γC (Icc a b) tubeOpen := fun t ht ↦ h34_sub (hγ_maps ht)
  have hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γC (1, G t (X₂ t)) (Icc a b) t := fun t ht ↦
    (hasDerivWithinAt_id t (Icc a b)).prodMk (hX₂_deriv t ht)
  let g₂' : ℝ → E := fun t ↦ DG (γC t) (1, G t (X₂ t))
  let g₂'' : ℝ → E := fun t ↦
    D2G (γC t) (1, G t (X₂ t)) (1, G t (X₂ t)) + DG (γC t) (0, g₂' t)
  have hg₂'_deriv :
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ G s (X₂ s)) (g₂' t) (Icc a b) t := fun t ht ↦
    (hg_lt.differentiableOn (by norm_num) (γC t)
      (hγ_open ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hγ_deriv t ht) hγ_open
  have hg₂''_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt g₂' (g₂'' t) (Icc a b) t := fun t ht ↦
    ((hDG_C1.differentiableOn (by simp) (γC t)
      (hγ_open ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hγ_deriv t ht)
        hγ_open).clm_apply
      ((hasDerivWithinAt_const t (Icc a b) (1 : ℝ)).prodMk (hg₂'_deriv t ht))
  have hg₂''_cont : ContinuousOn g₂'' (Icc a b) := by
    have hγc : ContinuousOn γC (Icc a b) := continuousOn_id.prodMk hX₂_cont
    have hDGc := hDG_cont.comp hγc hγ_open
    have hD2Gc := hD2G_cont.comp hγc hγ_open
    have hvc : ContinuousOn (fun t ↦ ((1 : ℝ), G t (X₂ t))) (Icc a b) :=
      continuousOn_const.prodMk (hg_lt.continuousOn.comp hγc hγ_open)
    exact ((hD2Gc.clm_apply hvc).clm_apply hvc).add
      (hDGc.clm_apply (continuousOn_const.prodMk (hDGc.clm_apply hvc)))
  refine ⟨g₂', g₂'', hg₂'_deriv, hg₂''_deriv, hg₂''_cont, fun t ht ↦ ?_⟩
  have hpt : γC t ∈ tube34 := hγ_maps ht
  have hG_le : ‖G t (X₂ t)‖ ≤ B :=
    hG_bound t ⟨ha.trans ht.1, ht.2.trans hb⟩ (X₂ t) (by linarith [hX₂_tube t ht])
  have hv_le : ‖((1 : ℝ), G t (X₂ t))‖ ≤ V := by
    rw [Prod.norm_def, norm_one]
    exact max_le (le_max_left 1 B) (hG_le.trans (le_max_right 1 B))
  have hDG_le : ‖DG (γC t)‖ ≤ M₁ := hp₁ hpt
  have hD2G_le : ‖D2G (γC t)‖ ≤ M₂op := hp₂ hpt
  have hg₂'_le : ‖g₂' t‖ ≤ M₁ * V :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hDG_le hv_le (norm_nonneg _) hM₁)
  have h0_le : ‖((0 : ℝ), g₂' t)‖ ≤ M₁ * V := by
    simpa [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using hg₂'_le
  calc ‖g₂'' t‖
      ≤ ‖D2G (γC t) (1, G t (X₂ t)) (1, G t (X₂ t))‖ + ‖DG (γC t) (0, g₂' t)‖ := norm_add_le _ _
    _ ≤ ‖D2G (γC t) (1, G t (X₂ t))‖ * ‖((1 : ℝ), G t (X₂ t))‖ +
          ‖DG (γC t)‖ * ‖((0 : ℝ), g₂' t)‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (‖D2G (γC t)‖ * ‖((1 : ℝ), G t (X₂ t))‖) * ‖((1 : ℝ), G t (X₂ t))‖ + M₁ * (M₁ * V) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          (mul_le_mul hDG_le h0_le (norm_nonneg _) hM₁)
    _ ≤ (M₂op * V) * V + M₁ * (M₁ * V) := by gcongr
    _ = M₂op * V ^ 2 + M₁ * (M₁ * V) := by ring

private lemma tube_second_deriv_bound {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ {a b : ℝ}, S.t₀ ≤ a → a < b → b ≤ S.T →
        ∀ {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ},
          (∀ t ∈ Icc a b, HasDerivWithinAt X₂ (S.G t (X₂ t)) (Icc a b) t) →
          (∀ t ∈ Icc a b, Matrix.matrixFrobNorm (X₂ t - S.X t) ≤ 3 * A1.γ / 4) →
          ∃ g₂' g₂'' : ℝ → Matrix (Fin m) (Fin m) ℂ,
            (∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ S.G s (X₂ s)) (g₂' t) (Icc a b) t) ∧
            (∀ t ∈ Icc a b, HasDerivWithinAt g₂' (g₂'' t) (Icc a b) t) ∧
            ContinuousOn g₂'' (Icc a b) ∧
            ∀ t ∈ Icc a b, Matrix.matrixFrobNorm (g₂'' t) ≤ M₂ := by
  have hX_cont : ContinuousOn S.X (Icc S.t₀ S.T) :=
    fun t ht ↦ (S.hX_sol.2.2 t ht).continuousWithinAt
  have hG_C2 : ContDiffOn ℝ 2 (Function.uncurry S.G)
      {p : ℝ × Matrix (Fin m) (Fin m) ℂ | p.1 ∈ Icc S.t₀ S.T ∧ ‖p.2 - S.X p.1‖ ≤ A1.γ} := by
    simpa only [← Matrix.matrixFrobNorm_eq_frobenius_norm] using A1.gSmooth
  have hG_bound : ∀ t ∈ Icc S.t₀ S.T, ∀ Z : Matrix (Fin m) (Fin m) ℂ,
      ‖Z - S.X t‖ ≤ A1.γ → ‖S.G t Z‖ ≤ A1.B := fun t ht Z hZ ↦ by
    simp only [← Matrix.matrixFrobNorm_eq_frobenius_norm] at hZ ⊢
    exact A1.gBound t ht Z hZ
  obtain ⟨M₂, hM₂, hspec⟩ := tube_second_deriv_bound_abstract S.G S.X S.ht₀T A1.hγ_pos
    hX_cont hG_C2 hG_bound
  refine ⟨M₂, hM₂, fun ha hab hb X₂ hX₂_deriv hX₂_tube ↦ ?_⟩
  obtain ⟨g₂', g₂'', h1, h2, h3, h4⟩ := hspec ha hab hb X₂ hX₂_deriv
    (fun t ht ↦ by simpa only [← Matrix.matrixFrobNorm_eq_frobenius_norm] using hX₂_tube t ht)
  exact ⟨g₂', g₂'', h1, h2, continuous_frob_to_pi.comp_continuousOn h3, fun t ht ↦ by
    simpa only [Matrix.matrixFrobNorm_eq_frobenius_norm] using h4 t ht⟩

private lemma integral_peano_kernel_le {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ s in (0 : ℝ)..(τ / 2), s ^ 2 / 2) + (∫ s in (τ / 2)..τ, (τ - s) ^ 2 / 2) = τ ^ 3 / 24 := by
  have h1 : (∫ s in (0 : ℝ)..(τ / 2), s ^ 2 / 2) = (τ / 2) ^ 3 / 6 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) (τ / 2), HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (s ^ 2 / 2) s :=
      fun s _ ↦ by simpa using ((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun s : ℝ ↦ s ^ 2 / 2)).continuousOn.intervalIntegrable_of_Icc
        (by linarith))
    rw [hint]; ring
  have h2 : (∫ s in (τ / 2)..τ, (τ - s) ^ 2 / 2) = (τ / 2) ^ 3 / 6 := by
    have hd : ∀ s ∈ uIcc (τ / 2) τ,
        HasDerivAt (fun x : ℝ ↦ -(τ - x) ^ 3 / 6) ((τ - s) ^ 2 / 2) s := fun s _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ τ - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub τ
      exact ((hsub.pow 3).neg.div_const 6).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop :
        Continuous (fun s : ℝ ↦ (τ - s) ^ 2 / 2)).continuousOn.intervalIntegrable_of_Icc
        (by linarith))
    rw [hint]; ring
  rw [h1, h2]; ring

private lemma peano_kernel_integral_bound {τ M : ℝ} (hτ : 0 ≤ τ)
    {u : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hu : ∀ s ∈ Icc 0 τ, Matrix.matrixFrobNorm (u s) ≤ M) :
    Matrix.matrixFrobNorm
        ((∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • u s) +
          (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • u s)) ≤
      M * τ ^ 3 / 24 := by
  have hpart : ∀ {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ), ContinuousOn w (Icc a b) →
      (∀ s ∈ Icc a b, 0 ≤ w s) → Icc a b ⊆ Icc 0 τ →
      Matrix.matrixFrobNorm (∫ s in a..b, w s • u s) ≤ ∫ s in a..b, M * w s := by
    intro a b hab w hw hwnn hsub
    refine matrixFrobNorm_integral_le hab (fun s hs ↦ ?_)
      ((continuousOn_const.mul hw).intervalIntegrable_of_Icc hab)
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have hsc := hwnn s hs'
    calc Matrix.matrixFrobNorm (w s • u s)
        = w s * Matrix.matrixFrobNorm (u s) := by
          simp only [Matrix.matrixFrobNorm_eq_frobenius_norm, norm_smul, Real.norm_of_nonneg hsc]
      _ ≤ w s * M := mul_le_mul_of_nonneg_left (hu s (hsub hs')) hsc
      _ = M * w s := mul_comm _ _
  have hb1 := hpart (by linarith : (0 : ℝ) ≤ τ / 2) (fun s ↦ s ^ 2 / 2)
    (by fun_prop : Continuous (fun s : ℝ ↦ s ^ 2 / 2)).continuousOn
    (fun s _ ↦ by positivity) (Icc_subset_Icc_right (by linarith))
  have hb2 := hpart (by linarith : τ / 2 ≤ τ) (fun s ↦ (τ - s) ^ 2 / 2)
    (by fun_prop : Continuous (fun s : ℝ ↦ (τ - s) ^ 2 / 2)).continuousOn
    (fun s _ ↦ by positivity) (Icc_subset_Icc_left (by linarith))
  calc Matrix.matrixFrobNorm _
      ≤ Matrix.matrixFrobNorm (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • u s) +
          Matrix.matrixFrobNorm (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • u s) :=
        Matrix.matrixFrobNorm_add_le _ _
    _ ≤ (∫ s in (0 : ℝ)..(τ / 2), M * (s ^ 2 / 2)) +
          (∫ s in (τ / 2)..τ, M * ((τ - s) ^ 2 / 2)) := add_le_add hb1 hb2
    _ = M * ((∫ s in (0 : ℝ)..(τ / 2), s ^ 2 / 2) + (∫ s in (τ / 2)..τ, (τ - s) ^ 2 / 2)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    _ = M * τ ^ 3 / 24 := by rw [integral_peano_kernel_le hτ]; ring

end TubeSecondDerivAndPeano

/-! ### 2. Local Error Decomposition, Peano Splitting, and Global Recursion -/

section LocalAndGlobalError

open scoped Matrix.Norms.Frobenius

variable {m r : ℕ}

private lemma continuousOn_sylvesterOp (A : Matrix (Fin m) (Fin m) ℂ)
    {u : ℝ → Matrix (Fin m) (Fin m) ℂ} {s : Set ℝ} (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ sylvesterOp A (u t)) s :=
  ((sylvesterCLM A).continuous.comp_continuousOn hu).congr fun _ _ ↦ (sylvesterCLM_apply _ _).symm

private lemma hasDerivWithinAt_sylvesterOp (A : Matrix (Fin m) (Fin m) ℂ)
    {u : ℝ → Matrix (Fin m) (Fin m) ℂ} {u' : Matrix (Fin m) (Fin m) ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun x ↦ sylvesterOp A (u x)) (sylvesterOp A u') s t :=
  (((sylvesterCLM A).hasFDerivAt.comp_hasDerivWithinAt t hu).congr
    (fun _ _ ↦ (sylvesterCLM_apply _ _).symm) (sylvesterCLM_apply _ _).symm).congr_deriv
    (sylvesterCLM_apply _ _)

private lemma peano_integrable {τ : ℝ} (hτ : 0 ≤ τ) {u : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hu : ContinuousOn u (Icc 0 τ)) :
    IntervalIntegrable (fun s ↦ (s ^ 2 / 2) • u s) volume 0 (τ / 2) ∧
    IntervalIntegrable (fun s ↦ ((τ - s) ^ 2 / 2) • u s) volume (τ / 2) τ :=
  ⟨frob_intervalIntegrable_of_continuousOn (by linarith)
    (((by fun_prop : Continuous (fun s : ℝ ↦ s ^ 2 / 2)).continuousOn.smul hu).mono
      (Icc_subset_Icc_right (by linarith))),
   frob_intervalIntegrable_of_continuousOn (by linarith)
    (((by fun_prop : Continuous (fun s : ℝ ↦ (τ - s) ^ 2 / 2)).continuousOn.smul hu).mono
      (Icc_subset_Icc_left (by linarith)))⟩

private lemma hasDerivWithinAt_shift_left {f f' : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {tk a b : ℝ} {t : Set ℝ} (hf : ∀ u ∈ t, HasDerivWithinAt f (f' u) t u)
    (hsub : MapsTo (fun s : ℝ ↦ tk + s) (Icc a b) t) :
    ∀ s ∈ Icc a b, HasDerivWithinAt (fun s ↦ f (tk + s)) (f' (tk + s)) (Icc a b) s :=
  fun s hs ↦ by
    have hadd : HasDerivWithinAt (fun u ↦ tk + u) 1 (Icc a b) s := by
      simpa using ((hasDerivAt_id s).const_add tk).hasDerivWithinAt
    have hc := (hf (tk + s) (hsub hs)).scomp s hadd hsub
    rw [one_smul] at hc
    exact hc

private lemma continuousOn_exact_g {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ContinuousOn S.X (Icc S.t₀ S.T) ∧
    ContinuousOn (fun t ↦ S.G t (S.X t)) (Icc S.t₀ S.T) := by
  have hX : ContinuousOn S.X (Icc S.t₀ S.T) := fun t ht ↦ (S.hX_sol.2.2 t ht).continuousWithinAt
  have h := A1.gSmooth.continuousOn.comp (continuousOn_id.prodMk hX) fun t ht ↦
    ⟨ht, by simp [A1.hγ_pos.le]⟩
  exact ⟨hX, continuous_frob_to_pi.comp_continuousOn h⟩

private lemma continuousOn_g_comp {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {a b : ℝ} (ha : S.t₀ ≤ a) (hb : b ≤ S.T) {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX₂_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc a b) s)
    (hX₂_tube : ∀ s ∈ Icc a b, Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ) :
    ContinuousOn X₂ (Icc a b) ∧ ContinuousOn (fun s ↦ S.G s (X₂ s)) (Icc a b) := by
  have hX₂ : ContinuousOn X₂ (Icc a b) := fun s hs ↦ (hX₂_deriv s hs).continuousWithinAt
  have h := A1.gSmooth.continuousOn.comp (continuousOn_id.prodMk hX₂) fun s hs ↦
    ⟨⟨ha.trans hs.1, hs.2.trans hb⟩, hX₂_tube s hs⟩
  exact ⟨hX₂, continuous_frob_to_pi.comp_continuousOn h⟩

private lemma locErr_decomposition_bound {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {M_AX M_g2 M₂ : ℝ}
    (hM_AX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {g' g'' : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hg' : ∀ t ∈ Icc S.t₀ S.T,
      HasDerivWithinAt (fun s ↦ S.G s (S.X s)) (g' t) (Icc S.t₀ S.T) t)
    (hg'' : ∀ t ∈ Icc S.t₀ S.T, HasDerivWithinAt g' (g'' t) (Icc S.t₀ S.T) t)
    (hg''_cont : ContinuousOn g'' (Icc S.t₀ S.T))
    (hM_g2 : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (g'' t) ≤ M_g2)
    (hM₂_tube : ∀ {a b : ℝ}, S.t₀ ≤ a → a < b → b ≤ S.T →
      ∀ {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ},
        (∀ t ∈ Icc a b, HasDerivWithinAt X₂ (S.G t (X₂ t)) (Icc a b) t) →
        (∀ t ∈ Icc a b, Matrix.matrixFrobNorm (X₂ t - S.X t) ≤ 3 * A1.γ / 4) →
        ∃ g₂' g₂'' : ℝ → Matrix (Fin m) (Fin m) ℂ,
          (∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ S.G s (X₂ s)) (g₂' t) (Icc a b) t) ∧
          (∀ t ∈ Icc a b, HasDerivWithinAt g₂' (g₂'' t) (Icc a b) t) ∧
          ContinuousOn g₂'' (Icc a b) ∧
          ∀ t ∈ Icc a b, Matrix.matrixFrobNorm (g₂'' t) ≤ M₂)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    {tk τ : ℝ} (hτ : 0 < τ) (htk0 : S.t₀ ≤ tk) (htkT : tk + τ ≤ S.T)
    {X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hX₂_init : X₂ tk = phiA S.A (τ / 2) (S.X tk))
    (hX₂_end : X₂ (tk + τ) = phiG tk τ (phiA S.A (τ / 2) (S.X tk)))
    (hX₂_deriv : ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s)
    (hX₂_tube : ∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4) :
    let Eω := Real.exp (max A1.ω 0 * (S.T - S.t₀))
    let Cmid := Eω * A1.Ccomp / 2 + A1.L * ((M_AX + 2 * A1.B) + Eω * M_AX) / 2
    let C3 := Eω * A1.L * Cmid / 2 + Eω * M_g2 / 24 + Eω * M₂ / 24
    let peanoB :=
      (∫ s in (0 : ℝ)..(τ / 2),
        (s ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A ((-2 : ℝ) • g' (tk + s)))) +
      (∫ s in (τ / 2)..τ,
        ((τ - s) ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A ((-2 : ℝ) • g' (tk + s))))
    let peanoC :=
      (∫ s in (0 : ℝ)..(τ / 2),
        (s ^ 2 / 2) • phiA S.A (τ - s)
          (sylvesterOp S.A (sylvesterOp S.A (S.G (tk + s) (S.X (tk + s)))))) +
      (∫ s in (τ / 2)..τ,
        ((τ - s) ^ 2 / 2) • phiA S.A (τ - s)
          (sylvesterOp S.A (sylvesterOp S.A (S.G (tk + s) (S.X (tk + s))))))
    ∃ R_rem : Matrix (Fin m) (Fin m) ℂ,
      S.X (tk + τ) - strangStepAt S.A phiG tk τ (S.X tk) = peanoB + peanoC + R_rem ∧
      Matrix.matrixFrobNorm R_rem ≤ C3 * τ ^ 3 := by
  intro Eω Cmid C3 peanoB peanoC
  have hsub_S : MapsTo (fun s : ℝ ↦ tk + s) (Icc 0 τ) (Icc S.t₀ S.T) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ⟨_, hg_cont⟩ := continuousOn_exact_g A1
  have hX_voc := variation_of_constants_matrixOdeSol S.hX_sol (le_add_of_nonneg_right hτ.le)
    htk0 htkT (hg_cont.mono (Icc_subset_Icc htk0 htkT))
  simp only [add_sub_cancel_left] at hX_voc
  have hX₂_tube_γ : ∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ A1.γ :=
    fun s hs ↦ by linarith [hX₂_tube s hs, A1.hγ_pos]
  have hX₂_ftc : phiG tk τ (phiA S.A (τ / 2) (S.X tk)) =
      phiA S.A (τ / 2) (S.X tk) + ∫ s in (0 : ℝ)..τ, S.G (tk + s) (X₂ (tk + s)) := by
    have h := nonlinearFlow_integral_shift_eq A1 hτ.le htk0 htkT hX₂_deriv hX₂_tube_γ
    rwa [hX₂_end, hX₂_init] at h
  have hS_split : strangStepAt S.A phiG tk τ (S.X tk) =
      phiA S.A τ (S.X tk) +
        phiA S.A (τ / 2) (∫ s in (0 : ℝ)..τ, S.G (tk + s) (X₂ (tk + s))) := by
    rw [strangStepAt_def, hX₂_ftc, phiA_add_mat, phiA_phiA, add_halves]
  let gk : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ S.G (tk + s) (S.X (tk + s))
  let gk' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ g' (tk + s)
  let gk'' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ g'' (tk + s)
  have hshift_cont : Continuous (fun s : ℝ ↦ tk + s) := by fun_prop
  have hgk_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt gk (gk' s) (Icc 0 τ) s :=
    hasDerivWithinAt_shift_left hg' hsub_S
  have hgk'_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt gk' (gk'' s) (Icc 0 τ) s :=
    hasDerivWithinAt_shift_left hg'' hsub_S
  have hgk''_cont : ContinuousOn gk'' (Icc 0 τ) := hg''_cont.comp hshift_cont.continuousOn hsub_S
  have hgk_cont : ContinuousOn gk (Icc 0 τ) := hg_cont.comp hshift_cont.continuousOn hsub_S
  have hgk'_cont : ContinuousOn gk' (Icc 0 τ) := fun s hs ↦ (hgk'_deriv s hs).continuousWithinAt
  let fk : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ phiA S.A (τ - s) (gk s)
  let fk' : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun s ↦ phiA S.A (τ - s) (gk' s - sylvesterOp S.A (gk s))
  let fk''_A : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ phiA S.A (τ - s) (gk'' s)
  let fk''_B : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun s ↦ phiA S.A (τ - s) (sylvesterOp S.A ((-2 : ℝ) • gk' s))
  let fk''_C : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun s ↦ phiA S.A (τ - s) (sylvesterOp S.A (sylvesterOp S.A (gk s)))
  let fk'' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ fk''_A s + fk''_B s + fk''_C s
  have hfk_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt fk (fk' s) (Icc 0 τ) s := fun s hs ↦ by
    have hu : HasDerivWithinAt (fun u ↦ τ - u) (-1) (Icc 0 τ) s := by
      simpa using ((hasDerivAt_id s).const_sub τ).hasDerivWithinAt
    refine (hasDerivWithinAt_phiA_comp S.A hu (hgk_deriv s hs)).congr_deriv ?_
    simp only [fk', neg_one_smul]; abel_nf
  have hfk'_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt fk' (fk'' s) (Icc 0 τ) s := fun s hs ↦ by
    have hu : HasDerivWithinAt (fun u ↦ τ - u) (-1) (Icc 0 τ) s := by
      simpa using ((hasDerivAt_id s).const_sub τ).hasDerivWithinAt
    have hinner : HasDerivWithinAt (fun u ↦ gk' u - sylvesterOp S.A (gk u))
        (gk'' s - sylvesterOp S.A (gk' s)) (Icc 0 τ) s :=
      (hgk'_deriv s hs).sub (hasDerivWithinAt_sylvesterOp S.A (hgk_deriv s hs))
    refine (hasDerivWithinAt_phiA_comp S.A hu hinner).congr_deriv ?_
    simp only [fk'', fk''_A, fk''_B, fk''_C, ← phiA_add_mat]
    congr 1
    have hsm : sylvesterOp S.A ((-2 : ℝ) • gk' s) = (-2 : ℝ) • sylvesterOp S.A (gk' s) := by
      rw [← sylvesterCLM_apply, (sylvesterCLM S.A).map_smul, sylvesterCLM_apply]
    have hsub : sylvesterOp S.A (gk' s - sylvesterOp S.A (gk s)) =
        sylvesterOp S.A (gk' s) - sylvesterOp S.A (sylvesterOp S.A (gk s)) := by
      rw [← sylvesterCLM_apply, (sylvesterCLM S.A).map_sub,
        sylvesterCLM_apply, sylvesterCLM_apply]
    rw [hsm, hsub]
    module
  have hfk''_A_cont : ContinuousOn fk''_A (Icc 0 τ) :=
    continuousOn_phiA_sub_comp S.A τ hgk''_cont
  have hfk''_B_cont : ContinuousOn fk''_B (Icc 0 τ) :=
    continuousOn_phiA_sub_comp S.A τ
      (continuousOn_sylvesterOp S.A ((continuousOn_const (c := (-2 : ℝ))).smul hgk'_cont))
  have hfk''_C_cont : ContinuousOn fk''_C (Icc 0 τ) :=
    continuousOn_phiA_sub_comp S.A τ
      (continuousOn_sylvesterOp S.A (continuousOn_sylvesterOp S.A hgk_cont))
  have hfk''_cont : ContinuousOn fk'' (Icc 0 τ) :=
    (hfk''_A_cont.add hfk''_B_cont).add hfk''_C_cont
  have hpeano_f := peano_midpoint_quadrature hτ.le hfk_deriv hfk'_deriv hfk''_cont
  obtain ⟨g₂', g₂'', hg₂', hg₂'', hg₂''_cont, hg₂''_bound⟩ :=
    hM₂_tube htk0 (lt_add_of_pos_right tk hτ) htkT hX₂_deriv hX₂_tube
  let g2 : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ S.G (tk + s) (X₂ (tk + s))
  let g2' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ g₂' (tk + s)
  let g2'' : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ g₂'' (tk + s)
  have hsub_tk : MapsTo (fun s : ℝ ↦ tk + s) (Icc 0 τ) (Icc tk (tk + τ)) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg2_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt g2 (g2' s) (Icc 0 τ) s :=
    hasDerivWithinAt_shift_left hg₂' hsub_tk
  have hg2'_deriv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt g2' (g2'' s) (Icc 0 τ) s :=
    hasDerivWithinAt_shift_left hg₂'' hsub_tk
  have hg2''_cont : ContinuousOn g2'' (Icc 0 τ) :=
    hg₂''_cont.comp hshift_cont.continuousOn hsub_tk
  have hpeano_g2 := peano_midpoint_quadrature hτ.le hg2_deriv hg2'_deriv hg2''_cont
  obtain ⟨hA1, hAr2⟩ := peano_integrable hτ.le hfk''_A_cont
  obtain ⟨hB1, hBr2⟩ := peano_integrable hτ.le hfk''_B_cont
  obtain ⟨hC1, hCr2⟩ := peano_integrable hτ.le hfk''_C_cont
  let peanoA :=
    (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • fk''_A s) +
    (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • fk''_A s)
  let peanoG2 :=
    (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • g2'' s) +
    (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • g2'' s)
  let midTerm := τ • phiA S.A (τ / 2)
    (S.G (tk + τ / 2) (S.X (tk + τ / 2)) - S.G (tk + τ / 2) (X₂ (tk + τ / 2)))
  let R_rem := midTerm + peanoA - phiA S.A (τ / 2) peanoG2
  refine ⟨R_rem, ?_, ?_⟩
  · have hsplit_int : ∀ {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}, ContinuousOn w (Icc a b) →
        Icc a b ⊆ Icc 0 τ →
        IntervalIntegrable (fun s ↦ w s • fk''_A s) volume a b →
        IntervalIntegrable (fun s ↦ w s • fk''_B s) volume a b →
        IntervalIntegrable (fun s ↦ w s • fk''_C s) volume a b →
        (∫ s in a..b, w s • fk'' s) = (∫ s in a..b, w s • fk''_A s) +
          (∫ s in a..b, w s • fk''_B s) + (∫ s in a..b, w s • fk''_C s) := by
      intro a b hab w hw hsub h1 h2 h3
      have h12 : IntervalIntegrable (fun s ↦ w s • (fk''_A s + fk''_B s)) volume a b :=
        frob_intervalIntegrable_of_continuousOn hab
          (hw.smul ((hfk''_A_cont.add hfk''_B_cont).mono hsub))
      rw [show (fun s ↦ w s • fk'' s) = fun s ↦ w s • (fk''_A s + fk''_B s) + w s • fk''_C s by
            ext s; simp only [fk'', smul_add],
        frob_integral_add h12 h3,
        show (fun s ↦ w s • (fk''_A s + fk''_B s)) = fun s ↦ w s • fk''_A s + w s • fk''_B s by
          ext s; simp only [smul_add],
        frob_integral_add h1 h2]
    have hsplit1 := hsplit_int (by linarith)
      (by fun_prop : Continuous (fun s : ℝ ↦ s ^ 2 / 2)).continuousOn
      (Icc_subset_Icc_right (by linarith)) hA1 hB1 hC1
    have hsplit2 := hsplit_int (by linarith)
      (by fun_prop : Continuous (fun s : ℝ ↦ (τ - s) ^ 2 / 2)).continuousOn
      (Icc_subset_Icc_left (by linarith)) hAr2 hBr2 hCr2
    have hphi_mid : phiA S.A (τ / 2)
        ((τ • g2 (τ / 2) + ∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • g2'' s) +
          ∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • g2'' s) =
        τ • phiA S.A (τ / 2) (g2 (τ / 2)) + phiA S.A (τ / 2) peanoG2 := by
      rw [add_assoc, phiA_add_mat, phiA_smul_real]
    have hfk_mid : fk (τ / 2) = phiA S.A (τ / 2) (S.G (tk + τ / 2) (S.X (tk + τ / 2))) := by
      simp only [fk, gk]; congr 1; ring
    have hmid_diff : τ • fk (τ / 2) - τ • phiA S.A (τ / 2) (g2 (τ / 2)) = midTerm := by
      rw [hfk_mid, ← smul_sub, ← phiA_sub_mat]
    rw [hX_voc, hS_split, hpeano_f, hpeano_g2, hsplit1, hsplit2, hphi_mid]
    calc _
        = (peanoB + peanoC) +
            ((τ • fk (τ / 2) - τ • phiA S.A (τ / 2) (g2 (τ / 2))) +
              peanoA - phiA S.A (τ / 2) peanoG2) := by
          simp only [peanoB, peanoC, peanoA, fk''_B, fk''_C, gk]; abel
      _ = peanoB + peanoC + R_rem := by rw [hmid_diff]
  · have hτ_le_horizon : τ ≤ S.T - S.t₀ := by linarith
    have hEω_half : ∀ u ∈ Icc 0 τ, Real.exp (A1.ω * u) ≤ Eω := fun u hu ↦
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1).trans
        (mul_le_mul_of_nonneg_left (hu.2.trans hτ_le_horizon) (le_max_right _ _)))
    have hEω_pos : 0 < Eω := Real.exp_pos _
    have hMAX_nn : 0 ≤ M_AX :=
      (Matrix.matrixFrobNorm_nonneg _).trans (hM_AX S.t₀ (left_mem_Icc.mpr S.ht₀T.le))
    have hmid_diff_le : Matrix.matrixFrobNorm (S.X (tk + τ / 2) - X₂ (tk + τ / 2)) ≤
        Cmid * (τ / 2) * τ := by
      have hX_half := variation_of_constants_matrixOdeSol S.hX_sol
        (by linarith : tk ≤ tk + τ / 2) htk0 (by linarith)
        (hg_cont.mono (Icc_subset_Icc htk0 (by linarith)))
      simp only [add_sub_cancel_left] at hX_half
      have hX₂_half : X₂ (tk + τ / 2) =
          phiA S.A (τ / 2) (S.X tk) + ∫ s in (0 : ℝ)..(τ / 2), S.G (tk + s) (X₂ (tk + s)) := by
        have hsub_h : Icc tk (tk + τ / 2) ⊆ Icc tk (tk + τ) := Icc_subset_Icc_right (by linarith)
        have h := nonlinearFlow_integral_shift_eq A1 (by linarith : (0 : ℝ) ≤ τ / 2) htk0
          (by linarith) (fun u hu ↦ (hX₂_deriv u (hsub_h hu)).mono hsub_h)
          (fun u hu ↦ hX₂_tube_γ u (hsub_h hu))
        rwa [hX₂_init] at h
      obtain ⟨_, hG₂_cont⟩ := continuousOn_g_comp A1 htk0 htkT hX₂_deriv hX₂_tube_γ
      have hsub_eq : S.X (tk + τ / 2) - X₂ (tk + τ / 2) =
          ∫ s in (0 : ℝ)..(τ / 2),
            (phiA S.A (τ / 2 - s) (gk s) - S.G (tk + s) (X₂ (tk + s))) := by
        have hint1 := frob_intervalIntegrable_of_continuousOn (by linarith : (0 : ℝ) ≤ τ / 2)
          (continuousOn_phiA_sub_comp S.A (τ / 2)
            (hgk_cont.mono (Icc_subset_Icc_right (by linarith : τ / 2 ≤ τ))))
        have hint2 : IntervalIntegrable (fun s ↦ S.G (tk + s) (X₂ (tk + s))) volume 0 (τ / 2) :=
          frob_intervalIntegrable_of_continuousOn (by linarith : (0 : ℝ) ≤ τ / 2)
            (hG₂_cont.comp hshift_cont.continuousOn
              fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        rw [hX_half, hX₂_half, add_sub_add_left_eq_sub]
        exact (frob_integral_sub hint1 hint2).symm
      rw [hsub_eq]
      refine (matrixFrobNorm_integral_le_const (C := Cmid * τ) (by linarith : (0 : ℝ) ≤ τ / 2)
        fun s hs ↦ ?_).trans_eq (by ring)
      have hs_icc : s ∈ Icc 0 τ := ⟨hs.1, by linarith [hs.2]⟩
      have hpiece1 : Matrix.matrixFrobNorm (phiA S.A (τ / 2 - s) (gk s) - gk s) ≤
          Eω * A1.Ccomp / 2 * τ := by
        have h1 := phiA_sub_self_le A1 (by linarith [hs.2] : 0 ≤ τ / 2 - s) (gk s)
        have hexp : Real.exp (max A1.ω 0 * (τ / 2 - s)) ≤ Eω := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [hs.1, hs.2, hτ_le_horizon]) (le_max_right _ _))
        have hcomp := A1.compatibility (tk + s) (hsub_S hs_icc)
        refine h1.trans ?_
        calc (τ / 2 - s) * Real.exp (max A1.ω 0 * (τ / 2 - s)) *
              Matrix.matrixFrobNorm (sylvesterOp S.A (gk s))
            ≤ (τ / 2) * Eω * A1.Ccomp := by
              have htau : τ / 2 - s ≤ τ / 2 := by linarith [hs.1]
              have hts : 0 ≤ τ / 2 - s := by linarith [hs.2]
              have hnn := Matrix.matrixFrobNorm_nonneg (sylvesterOp S.A (gk s))
              gcongr
          _ = Eω * A1.Ccomp / 2 * τ := by ring
      have hpiece2 : Matrix.matrixFrobNorm (gk s - S.G (tk + s) (X₂ (tk + s))) ≤
          A1.L * ((M_AX + 2 * A1.B) + Eω * M_AX) / 2 * τ := by
        have hLip := A1.gLipschitz (tk + s) (hsub_S hs_icc) (S.X (tk + s)) (X₂ (tk + s))
          (by simp [A1.hγ_pos.le]) (hX₂_tube_γ (tk + s) (hsub_tk hs_icc))
        have hSX_move : Matrix.matrixFrobNorm (S.X (tk + s) - S.X tk) ≤ (M_AX + A1.B) * s := by
          simpa only [add_sub_cancel_left] using exact_sol_diff_le A1 hM_AX
            (by linarith [hs.1] : tk ≤ tk + s) htk0 (by linarith [hs.2])
        have hX₂_move : Matrix.matrixFrobNorm (X₂ (tk + s) - X₂ tk) ≤ A1.B * s := by
          have hsub_s : Icc tk (tk + s) ⊆ Icc tk (tk + τ) :=
            Icc_subset_Icc_right (by linarith [hs.2])
          have hftc_s := nonlinearFlow_integral_eq A1 (by linarith [hs.1] : tk ≤ tk + s) htk0
            (by linarith [hs.2]) (fun u hu ↦ (hX₂_deriv u (hsub_s hu)).mono hsub_s)
            (fun u hu ↦ hX₂_tube_γ u (hsub_s hu))
          rw [hftc_s, add_sub_cancel_left]
          simpa only [add_sub_cancel_left] using
            matrixFrobNorm_integral_le_const (by linarith [hs.1] : tk ≤ tk + s) fun u hu ↦
              A1.gBound u ⟨htk0.trans hu.1, (hu.2.trans (by linarith [hs.2])).trans htkT⟩ (X₂ u)
                (hX₂_tube_γ u (hsub_s hu))
        have hinit_move : Matrix.matrixFrobNorm (X₂ tk - S.X tk) ≤ (τ / 2) * Eω * M_AX := by
          rw [hX₂_init]
          have h1 := phiA_sub_self_le A1 (by linarith : 0 ≤ τ / 2) (S.X tk)
          have hexp : Real.exp (max A1.ω 0 * (τ / 2)) ≤ Eω := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith [hτ_le_horizon]) (le_max_right _ _))
          have hax := hM_AX tk ⟨htk0, by linarith⟩
          have hnn := Matrix.matrixFrobNorm_nonneg (sylvesterOp S.A (S.X tk))
          exact h1.trans (by gcongr)
        have htri : Matrix.matrixFrobNorm (S.X (tk + s) - X₂ (tk + s)) ≤
            Matrix.matrixFrobNorm (S.X (tk + s) - S.X tk) +
            Matrix.matrixFrobNorm (X₂ tk - S.X tk) +
            Matrix.matrixFrobNorm (X₂ (tk + s) - X₂ tk) := by
          simp only [Matrix.matrixFrobNorm_eq_frobenius_norm]
          rw [show S.X (tk + s) - X₂ (tk + s) =
            (S.X (tk + s) - S.X tk) - (X₂ tk - S.X tk) - (X₂ (tk + s) - X₂ tk) by abel]
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        have hstate_diff : Matrix.matrixFrobNorm (S.X (tk + s) - X₂ (tk + s)) ≤
            ((M_AX + 2 * A1.B) + Eω * M_AX) * (τ / 2) :=
          calc Matrix.matrixFrobNorm (S.X (tk + s) - X₂ (tk + s))
              ≤ (M_AX + A1.B) * s + (τ / 2) * Eω * M_AX + A1.B * s :=
                htri.trans (add_le_add (add_le_add hSX_move hinit_move) hX₂_move)
            _ ≤ (M_AX + 2 * A1.B) * (τ / 2) + (τ / 2) * Eω * M_AX := by
                nlinarith [hs.2, hMAX_nn, A1.hB_nonneg]
            _ = ((M_AX + 2 * A1.B) + Eω * M_AX) * (τ / 2) := by ring
        exact (hLip.trans (mul_le_mul_of_nonneg_left hstate_diff A1.hL_nonneg)).trans_eq (by ring)
      have hsum_split : phiA S.A (τ / 2 - s) (gk s) - S.G (tk + s) (X₂ (tk + s)) =
          (phiA S.A (τ / 2 - s) (gk s) - gk s) + (gk s - S.G (tk + s) (X₂ (tk + s))) := by abel
      calc Matrix.matrixFrobNorm (phiA S.A (τ / 2 - s) (gk s) - S.G (tk + s) (X₂ (tk + s)))
          ≤ Matrix.matrixFrobNorm (phiA S.A (τ / 2 - s) (gk s) - gk s) +
              Matrix.matrixFrobNorm (gk s - S.G (tk + s) (X₂ (tk + s))) := by
            rw [hsum_split]; exact Matrix.matrixFrobNorm_add_le _ _
        _ ≤ Cmid * τ := (add_le_add hpiece1 hpiece2).trans_eq (by simp only [Cmid]; ring)
    have hmidTerm_le : Matrix.matrixFrobNorm midTerm ≤ (Eω * A1.L * Cmid / 2) * τ ^ 3 := by
      have hstab := A1.stabilityBound_nonneg (by linarith : 0 ≤ τ / 2)
        (S.G (tk + τ / 2) (S.X (tk + τ / 2)) - S.G (tk + τ / 2) (X₂ (tk + τ / 2)))
      have hE : Real.exp (A1.ω * (τ / 2)) ≤ Eω := hEω_half (τ / 2) ⟨by linarith, by linarith⟩
      have hLip := A1.gLipschitz (tk + τ / 2) ⟨by linarith, by linarith⟩
        (S.X (tk + τ / 2)) (X₂ (tk + τ / 2)) (by simp [A1.hγ_pos.le])
        (hX₂_tube_γ (tk + τ / 2) ⟨by linarith, by linarith⟩)
      calc Matrix.matrixFrobNorm midTerm
          = τ * Matrix.matrixFrobNorm (phiA S.A (τ / 2)
              (S.G (tk + τ / 2) (S.X (tk + τ / 2)) - S.G (tk + τ / 2) (X₂ (tk + τ / 2)))) := by
            simp only [midTerm, Matrix.matrixFrobNorm_eq_frobenius_norm, norm_smul,
              Real.norm_of_nonneg hτ.le]
        _ ≤ τ * (Eω * Matrix.matrixFrobNorm
              (S.G (tk + τ / 2) (S.X (tk + τ / 2)) - S.G (tk + τ / 2) (X₂ (tk + τ / 2)))) := by
            gcongr
            exact hstab.trans (mul_le_mul_of_nonneg_right hE (Matrix.matrixFrobNorm_nonneg _))
        _ ≤ τ * (Eω * (A1.L * Matrix.matrixFrobNorm (S.X (tk + τ / 2) - X₂ (tk + τ / 2)))) := by
            gcongr
        _ ≤ τ * (Eω * (A1.L * (Cmid * (τ / 2) * τ))) := by gcongr; exact A1.hL_nonneg
        _ = (Eω * A1.L * Cmid / 2) * τ ^ 3 := by ring
    have hpeanoA_le : Matrix.matrixFrobNorm peanoA ≤ (Eω * M_g2 / 24) * τ ^ 3 := by
      have hbd : ∀ s ∈ Icc 0 τ, Matrix.matrixFrobNorm (fk''_A s) ≤ Eω * M_g2 := fun s hs ↦ by
        have hst := A1.stabilityBound_nonneg (by linarith [hs.2] : 0 ≤ τ - s) (gk'' s)
        have hex := hEω_half (τ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        exact hst.trans (mul_le_mul hex (hM_g2 (tk + s) (hsub_S hs))
          (Matrix.matrixFrobNorm_nonneg _) hEω_pos.le)
      exact (peano_kernel_integral_bound hτ.le hbd).trans_eq (by ring)
    have hpeanoG2_le : Matrix.matrixFrobNorm (phiA S.A (τ / 2) peanoG2) ≤
        (Eω * M₂ / 24) * τ ^ 3 := by
      have hpe := peano_kernel_integral_bound hτ.le (fun s hs ↦ hg₂''_bound (tk + s) (hsub_tk hs))
      have hst := A1.stabilityBound_nonneg (by linarith : 0 ≤ τ / 2) peanoG2
      have hex := hEω_half (τ / 2) ⟨by linarith, by linarith⟩
      exact (hst.trans (mul_le_mul_of_nonneg_right hex (Matrix.matrixFrobNorm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left hpe hEω_pos.le).trans_eq (by ring))
    have hR_tri : Matrix.matrixFrobNorm R_rem ≤ Matrix.matrixFrobNorm midTerm +
        Matrix.matrixFrobNorm peanoA + Matrix.matrixFrobNorm (phiA S.A (τ / 2) peanoG2) := by
      simp only [R_rem, Matrix.matrixFrobNorm_eq_frobenius_norm]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact hR_tri.trans ((add_le_add (add_le_add hmidTerm_le hpeanoA_le) hpeanoG2_le).trans_eq
      (by simp only [C3]; ring))

private lemma propagated_parabolic_peano_bound {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {M_Z : ℝ} (hM_Z : 0 ≤ M_Z) {Z : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (hj_le : ((j + 1 : ℕ) : ℝ) * τ ≤ S.T - S.t₀)
    (hZ_cont : ContinuousOn Z (Icc 0 τ))
    (hZ_bound : ∀ s ∈ Icc 0 τ, Matrix.matrixFrobNorm (Z s) ≤ M_Z) :
    let Eω := Real.exp (max A1.ω 0 * (S.T - S.t₀))
    let term := phiA S.A ((j : ℝ) * τ) (
      (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z s))) +
      (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z s))))
    (j = 0 → Matrix.matrixFrobNorm term ≤ (A1.Cs * Eω * M_Z / 4) * τ ^ 2) ∧
    (0 < j → Matrix.matrixFrobNorm term ≤ (A1.Cs * Eω * M_Z / 24) * τ ^ 2 / (j : ℝ)) := by
  intro Eω term
  have hEω_pos : 0 < Eω := Real.exp_pos _
  have hcont : ContinuousOn (fun s ↦ phiA S.A (τ - s) (sylvesterOp S.A (Z s))) (Icc 0 τ) :=
    continuousOn_phiA_sub_comp S.A τ (continuousOn_sylvesterOp S.A hZ_cont)
  obtain ⟨hint1, hint2⟩ := peano_integrable hτ.le hcont
  have hterm_eq : term =
      (∫ s in (0 : ℝ)..(τ / 2),
        (s ^ 2 / 2) • phiA S.A ((j : ℝ) * τ + (τ - s)) (sylvesterOp S.A (Z s))) +
      (∫ s in (τ / 2)..τ,
        ((τ - s) ^ 2 / 2) • phiA S.A ((j : ℝ) * τ + (τ - s)) (sylvesterOp S.A (Z s))) := by
    simp only [term, phiA_add_mat]
    rw [← phiA_intervalIntegral_comm S.A ((j : ℝ) * τ) 0 (τ / 2) _ hint1,
      ← phiA_intervalIntegral_comm S.A ((j : ℝ) * τ) (τ / 2) τ _ hint2]
    congr 1
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [phiA_smul_real, phiA_phiA]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [phiA_smul_real, phiA_phiA]
  have hE_le : ∀ {s : ℝ}, s ∈ Icc 0 τ → Real.exp (A1.ω * ((j : ℝ) * τ + (τ - s))) ≤ Eω := by
    intro s hs
    refine Real.exp_le_exp.mpr ?_
    have ht_le : (j : ℝ) * τ + (τ - s) ≤ S.T - S.t₀ := by
      have : ((j + 1 : ℕ) : ℝ) * τ = (j : ℝ) * τ + τ := by push_cast; ring
      linarith [hs.1]
    have ht_nn : 0 ≤ (j : ℝ) * τ + (τ - s) := by
      have : 0 ≤ (j : ℝ) * τ := by positivity
      linarith [hs.2]
    calc A1.ω * ((j : ℝ) * τ + (τ - s))
        ≤ max A1.ω 0 * ((j : ℝ) * τ + (τ - s)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ht_nn
      _ ≤ max A1.ω 0 * (S.T - S.t₀) := mul_le_mul_of_nonneg_left ht_le (le_max_right _ _)
  constructor
  · rintro rfl
    have hpt : ∀ {s w : ℝ}, s ∈ Ico 0 τ → 0 ≤ w → w / (τ - s) ≤ τ / 4 →
        Matrix.matrixFrobNorm
            (w • phiA S.A ((0 : ℕ) * τ + (τ - s)) (sylvesterOp S.A (Z s))) ≤
          A1.Cs * Eω * M_Z * (τ / 4) := by
      intro s w hs hw hdiv
      have hts_pos : 0 < τ - s := sub_pos.mpr hs.2
      have hex := hE_le ⟨hs.1, hs.2.le⟩
      simp only [Nat.cast_zero, zero_mul, zero_add] at hex ⊢
      have hcs := div_nonneg A1.hCs_pos.le hts_pos.le
      have hsm_le := (A1.parabolicSmoothing (τ - s) hts_pos (Z s)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hex hcs) (hZ_bound s ⟨hs.1, hs.2.le⟩)
          (Matrix.matrixFrobNorm_nonneg _) (mul_nonneg hcs hEω_pos.le))
      calc Matrix.matrixFrobNorm (w • phiA S.A (τ - s) (sylvesterOp S.A (Z s)))
          = w * Matrix.matrixFrobNorm (phiA S.A (τ - s) (sylvesterOp S.A (Z s))) := by
            simp only [Matrix.matrixFrobNorm_eq_frobenius_norm, norm_smul, Real.norm_of_nonneg hw]
        _ ≤ w * ((A1.Cs / (τ - s)) * Eω * M_Z) := mul_le_mul_of_nonneg_left hsm_le hw
        _ = A1.Cs * Eω * M_Z * (w / (τ - s)) := by ring
        _ ≤ A1.Cs * Eω * M_Z * (τ / 4) :=
            mul_le_mul_of_nonneg_left hdiv (mul_nonneg (mul_nonneg A1.hCs_pos.le hEω_pos.le) hM_Z)
    have h1 : Matrix.matrixFrobNorm (∫ s in (0 : ℝ)..(τ / 2),
        (s ^ 2 / 2) • phiA S.A ((0 : ℕ) * τ + (τ - s)) (sylvesterOp S.A (Z s))) ≤
        (A1.Cs * Eω * M_Z * (τ / 4)) * (τ / 2 - 0) := by
      refine matrixFrobNorm_integral_le_const (by linarith) fun s hs ↦
        hpt ⟨hs.1, by linarith [hs.2]⟩ (by positivity) ?_
      rw [div_le_iff₀ (by linarith [hs.2] : 0 < τ - s)]
      have hs_sq : s ^ 2 ≤ (τ / 2) ^ 2 := by have := hs.1; nlinarith [hs.2]
      calc s ^ 2 / 2 ≤ (τ / 4) * (τ / 2) := by linarith
        _ ≤ (τ / 4) * (τ - s) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by linarith)
    have h2 : Matrix.matrixFrobNorm (∫ s in (τ / 2)..τ,
        ((τ - s) ^ 2 / 2) • phiA S.A ((0 : ℕ) * τ + (τ - s)) (sylvesterOp S.A (Z s))) ≤
        (A1.Cs * Eω * M_Z * (τ / 4)) * (τ - τ / 2) := by
      refine matrixFrobNorm_integral_le_const (by linarith) fun s hs ↦ ?_
      rcases hs.2.eq_or_lt with rfl | hlt
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          zero_smul, Matrix.matrixFrobNorm_zero]
        have := A1.hCs_pos.le; positivity
      · refine hpt ⟨by linarith [hs.1], hlt⟩ (by positivity) ?_
        rw [show ((τ - s) ^ 2 / 2) / (τ - s) = (τ - s) / 2 by field_simp [(sub_pos.mpr hlt).ne']]
        linarith [hs.1]
    rw [hterm_eq]
    exact (Matrix.matrixFrobNorm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  · intro hj_pos
    have hjτ_pos : 0 < (j : ℝ) * τ := by positivity
    have hcoeff : ∀ s ∈ Icc 0 τ,
        Matrix.matrixFrobNorm (phiA S.A ((j : ℝ) * τ + (τ - s)) (sylvesterOp S.A (Z s))) ≤
          (A1.Cs / ((j : ℝ) * τ)) * Eω * M_Z := fun s hs ↦ by
      have ht_pos : 0 < (j : ℝ) * τ + (τ - s) := by linarith [hs.2]
      have hsm := A1.parabolicSmoothing ((j : ℝ) * τ + (τ - s)) ht_pos (Z s)
      have hex := hE_le hs
      have hmz := hZ_bound s hs
      have hdiv : A1.Cs / ((j : ℝ) * τ + (τ - s)) ≤ A1.Cs / ((j : ℝ) * τ) :=
        div_le_div_of_nonneg_left A1.hCs_pos.le hjτ_pos (by linarith [hs.2])
      calc Matrix.matrixFrobNorm _
          ≤ (A1.Cs / ((j : ℝ) * τ + (τ - s))) *
              Real.exp (A1.ω * ((j : ℝ) * τ + (τ - s))) * Matrix.matrixFrobNorm (Z s) := hsm
        _ ≤ (A1.Cs / ((j : ℝ) * τ)) * Eω * M_Z := by
            have := div_nonneg A1.hCs_pos.le hjτ_pos.le
            have := hEω_pos.le
            have := Matrix.matrixFrobNorm_nonneg (Z s)
            gcongr
    rw [hterm_eq]
    exact (peano_kernel_integral_bound hτ.le hcoeff).trans_eq
      (by field_simp [hτ.ne', hjτ_pos.ne'])

private lemma propagated_peano_sum_bound {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {M_Z : ℝ} (hM_Z : 0 ≤ M_Z) {τ : ℝ} (hτ : 0 < τ)
    {n : ℕ} (hn_pos : 0 < n) (hnτ_le : (n : ℝ) * τ ≤ S.T - S.t₀)
    (Z : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hZ_cont : ∀ k < n, ContinuousOn (Z k) (Icc 0 τ))
    (hZ_bound : ∀ k < n, ∀ s ∈ Icc 0 τ, Matrix.matrixFrobNorm (Z k s) ≤ M_Z) :
    let D := S.T - S.t₀
    let Eω := Real.exp (max A1.ω 0 * D)
    let K_log := 1 + max (Real.log D) 0
    let term : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k ↦
      (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z k s))) +
      (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z k s)))
    Matrix.matrixFrobNorm
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k)) ≤
      (A1.Cs * Eω * M_Z / 4 + A1.Cs * Eω * M_Z / 24 * K_log) * τ ^ 2 * (1 + |Real.log τ|) := by
  intro D Eω K_log term
  have hD_pos : 0 < D := sub_pos.mpr S.ht₀T
  have hEω_pos : 0 < Eω := Real.exp_pos _
  have hlog_ge : 1 ≤ 1 + |Real.log τ| := by linarith [abs_nonneg (Real.log τ)]
  have hbound : ∀ k ∈ Finset.range n,
      (n - 1 - k = 0 →
        Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k)) ≤
          (A1.Cs * Eω * M_Z / 4) * τ ^ 2) ∧
      (0 < n - 1 - k →
        Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k)) ≤
          (A1.Cs * Eω * M_Z / 24) * τ ^ 2 / ((n - 1 - k : ℕ) : ℝ)) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hj_le : ((n - 1 - k + 1 : ℕ) : ℝ) * τ ≤ D :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 - k + 1 ≤ n)) hτ.le).trans
        hnτ_le
    exact propagated_parabolic_peano_bound A1 hM_Z hτ (n - 1 - k) hj_le (hZ_cont k hk_lt)
      (hZ_bound k hk_lt)
  have hharm_bound : (∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((n - 1 - k : ℕ) : ℝ)) ≤
      K_log * (1 + |Real.log τ|) := by
    have heq_ico : (∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((n - 1 - k : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_bij' (fun k _ ↦ n - 1 - k) (fun j _ ↦ n - 1 - j)
        (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · have := Finset.mem_range.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_range.mp hk; omega
      · have := Finset.mem_Ico.mp hj; omega
    rw [heq_ico]
    exact (harmonic_sum_le_one_add_log hn_pos).trans
      (one_add_log_le_of_mul_le hn_pos hτ hD_pos hnτ_le)
  have hsum_split : (∑ k ∈ Finset.range n,
      Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k))) =
      (∑ k ∈ Finset.range (n - 1),
        Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k))) +
      Matrix.matrixFrobNorm
        (phiA S.A (((n - 1 - (n - 1) : ℕ) : ℝ) * τ) (term (n - 1))) := by
    nth_rw 1 [← Nat.sub_add_cancel hn_pos]; exact Finset.sum_range_succ _ _
  have hlast : Matrix.matrixFrobNorm
      (phiA S.A (((n - 1 - (n - 1) : ℕ) : ℝ) * τ) (term (n - 1))) ≤
      (A1.Cs * Eω * M_Z / 4) * τ ^ 2 * (1 + |Real.log τ|) :=
    ((hbound (n - 1) (Finset.mem_range.mpr (Nat.sub_lt hn_pos Nat.zero_lt_one))).1
      (by omega)).trans (le_mul_of_one_le_right
        (by have := A1.hCs_pos.le; positivity) hlog_ge)
  have hhead : ∑ k ∈ Finset.range (n - 1),
      Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k)) ≤
      (A1.Cs * Eω * M_Z / 24 * K_log) * τ ^ 2 * (1 + |Real.log τ|) := by
    have h1 : ∑ k ∈ Finset.range (n - 1),
        Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k)) ≤
        (A1.Cs * Eω * M_Z / 24 * τ ^ 2) *
          ∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((n - 1 - k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < n - 1 := Finset.mem_range.mp hk
      exact ((hbound k (Finset.mem_range.mpr (by omega))).2 (by omega)).trans_eq (by ring)
    exact (h1.trans (mul_le_mul_of_nonneg_left hharm_bound
      (by have := A1.hCs_pos.le; positivity))).trans_eq (by ring)
  calc Matrix.matrixFrobNorm
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k))
      ≤ ∑ k ∈ Finset.range n,
          Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (term k)) :=
        matrixFrobNorm_sum_le _ _
    _ = _ := hsum_split
    _ ≤ (A1.Cs * Eω * M_Z / 24 * K_log) * τ ^ 2 * (1 + |Real.log τ|) +
          (A1.Cs * Eω * M_Z / 4) * τ ^ 2 * (1 + |Real.log τ|) := add_le_add hhead hlast
    _ = (A1.Cs * Eω * M_Z / 4 + A1.Cs * Eω * M_Z / 24 * K_log) *
          τ ^ 2 * (1 + |Real.log τ|) := by ring

private lemma errSp_bound_of_tube_constants {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ∃ C_D1 C_D2 : ℝ, 0 ≤ C_D1 ∧ 0 < C_D2 ∧
      ∀ {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ},
        ∀ {τ : ℝ}, 0 < τ → ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        (∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
          let tk := S.t₀ + (k : ℝ) * τ
          let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0)
          X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
          (∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
          (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4)) →
        (∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
          let tk := S.t₀ + (k : ℝ) * τ
          let Wk := phiA S.A (τ / 2) (S.X tk)
          X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
          (∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
          (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4)) →
        Matrix.matrixFrobNorm (errSp S phiG τ n) ≤
          C_D1 * τ * (∑ k ∈ Finset.range n, Matrix.matrixFrobNorm (errSp S phiG τ k)) +
            C_D2 * τ ^ 2 * (1 + |Real.log τ|) := by
  obtain ⟨M_AX, hMAX_nn, hMAX⟩ := matrixFrobNorm_sylvester_exact_bound (S := S)
  obtain ⟨M_g1, M_g2, hMg1_nn, hMg2_nn, g', g'', hg', hg'', hg''_cont, hMg1, hMg2⟩ :=
    exact_nonlinearity_second_deriv_bound A1
  obtain ⟨M₂, hM₂_nn, hM₂_tube⟩ := tube_second_deriv_bound A1
  let D := S.T - S.t₀
  have hD_pos : 0 < D := sub_pos.mpr S.ht₀T
  let Eω := Real.exp (max A1.ω 0 * D)
  have hEω_pos : 0 < Eω := Real.exp_pos _
  let ELω := Real.exp (max (A1.L + A1.ω) 0 * D)
  have hELω_pos : 0 < ELω := Real.exp_pos _
  let C_D1 : ℝ := A1.L * ELω
  let Cmid : ℝ := Eω * A1.Ccomp / 2 + A1.L * ((M_AX + 2 * A1.B) + Eω * M_AX) / 2
  let C3 : ℝ := Eω * A1.L * Cmid / 2 + Eω * M_g2 / 24 + Eω * M₂ / 24
  let C_rem : ℝ := D * Eω * C3
  let K_log : ℝ := 1 + max (Real.log D) 0
  let C_smooth : ℝ :=
    (A1.Cs * Eω * (2 * M_g1) / 4 + A1.Cs * Eω * A1.Ccomp / 4) +
    (A1.Cs * Eω * (2 * M_g1) / 24 + A1.Cs * Eω * A1.Ccomp / 24) * K_log
  let C_D2 : ℝ := C_rem + C_smooth + 1
  have hCmid_nn : 0 ≤ Cmid := by
    have := A1.hCcomp_pos.le; have := A1.hB_nonneg; have := A1.hL_nonneg; positivity
  have hC3_nn : 0 ≤ C3 := by have := A1.hL_nonneg; positivity
  have hCrem_nn : 0 ≤ C_rem := mul_nonneg (mul_nonneg hD_pos.le hEω_pos.le) hC3_nn
  have hC_D2_pos : 0 < C_D2 := by
    have hK : 0 ≤ K_log := by linarith [le_max_right (Real.log D) 0]
    have := A1.hCs_pos.le; have := A1.hCcomp_pos.le; positivity
  refine ⟨C_D1, C_D2, mul_nonneg A1.hL_nonneg hELω_pos.le, hC_D2_pos, ?_⟩
  intro phiG τ hτ n hn hTubeX hTubeEx
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [errSp_def, Nat.cast_zero, zero_mul, add_zero, strangIterate_zero, S.hX_sol.1,
      sub_self, Matrix.matrixFrobNorm_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      zero_add]
    have hlog : 0 ≤ 1 + |Real.log τ| := by linarith [abs_nonneg (Real.log τ)]
    positivity
  have hnτ_le : (n : ℝ) * τ ≤ D := by linarith
  have hτ_le_D : τ ≤ D := by
    have : (1 : ℝ) * τ ≤ (n : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn_pos) hτ.le
    linarith
  have ⟨_, hg_cont⟩ := continuousOn_exact_g A1
  let tk : ℕ → ℝ := fun k ↦ S.t₀ + (k : ℝ) * τ
  let H_term : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k ↦
    strangStepAt S.A phiG (tk k) τ (S.X (tk k)) -
      strangStepAt S.A phiG (tk k) τ (strangIterate S.A phiG S.t₀ τ k S.X0) -
      phiA S.A τ (errSp S phiG τ k)
  let locErr : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k ↦
    S.X (tk k + τ) - strangStepAt S.A phiG (tk k) τ (S.X (tk k))
  have htelescope : ∀ m_idx ≤ n,
      errSp S phiG τ m_idx =
        (∑ k ∈ Finset.range m_idx, phiA S.A (((m_idx - 1 - k : ℕ) : ℝ) * τ) (H_term k)) +
        (∑ k ∈ Finset.range m_idx, phiA S.A (((m_idx - 1 - k : ℕ) : ℝ) * τ) (locErr k)) := by
    intro m_idx hm_le
    induction m_idx with
    | zero => simp [errSp_def, S.hX_sol.1]
    | succ m_p ih =>
      have ih_p := ih (Nat.le_of_succ_le hm_le)
      have hstep_eq : errSp S phiG τ (m_p + 1) =
          phiA S.A τ (errSp S phiG τ m_p) + H_term m_p + locErr m_p := by
        have htime : S.t₀ + ((m_p + 1 : ℕ) : ℝ) * τ = tk m_p + τ := by
          simp only [tk]; push_cast; ring
        rw [errSp_def, strangIterate_succ, htime]
        simp only [H_term, locErr, tk, errSp_def]; abel
      have hmap_sum : ∀ (u : ℕ → Matrix (Fin m) (Fin m) ℂ) (s : Finset ℕ),
          (∀ k ∈ s, k < m_p) →
          phiA S.A τ (∑ k ∈ s, phiA S.A (((m_p - 1 - k : ℕ) : ℝ) * τ) (u k)) =
          ∑ k ∈ s, phiA S.A (((m_p + 1 - 1 - k : ℕ) : ℝ) * τ) (u k) := by
        intro u s hs
        induction s using Finset.induction with
        | empty => simp
        | insert a s' ha ihs =>
          rw [Finset.sum_insert ha, phiA_add_mat,
            ihs (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)), Finset.sum_insert ha]
          congr 1; rw [phiA_phiA]; congr 1
          have ha_lt : a < m_p := hs a (Finset.mem_insert_self a s')
          have : 1 + (m_p - 1 - a) = m_p + 1 - 1 - a := by omega
          rw [← this]; push_cast; ring
      have hs1 := hmap_sum H_term (Finset.range m_p) (fun _ hk ↦ Finset.mem_range.mp hk)
      have hs2 := hmap_sum locErr (Finset.range m_p) (fun _ hk ↦ Finset.mem_range.mp hk)
      rw [hstep_eq, ih_p, phiA_add_mat]
      rw [Finset.sum_range_succ (fun k ↦ phiA S.A (((m_p + 1 - 1 - k : ℕ) : ℝ) * τ) (H_term k)),
        Finset.sum_range_succ (fun k ↦ phiA S.A (((m_p + 1 - 1 - k : ℕ) : ℝ) * τ) (locErr k))]
      have hlast : (m_p + 1 - 1 - m_p : ℕ) = 0 := by omega
      simp only [hlast, Nat.cast_zero, zero_mul, phiA_zero_time, ← hs1, ← hs2]; abel
  have htk_bounds : ∀ k < n, S.t₀ ≤ tk k ∧ tk k + τ ≤ S.T := fun k hk ↦ by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le), ?_⟩
    have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ (n : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
    have : tk k + τ = S.t₀ + ((k + 1 : ℕ) : ℝ) * τ := by simp only [tk]; push_cast; ring
    linarith
  have hD1_le : Matrix.matrixFrobNorm
      (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (H_term k)) ≤
      C_D1 * τ * (∑ k ∈ Finset.range n, Matrix.matrixFrobNorm (errSp S phiG τ k)) := by
    have hterm_le : ∀ k ∈ Finset.range n,
        Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (H_term k)) ≤
          C_D1 * τ * Matrix.matrixFrobNorm (errSp S phiG τ k) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      obtain ⟨htk0, htkT⟩ := htk_bounds k hk_lt
      rcases hTubeEx k hk_lt with ⟨X₂e, hXe_init, hXe_end, hXe_deriv, hXe_tube⟩
      rcases hTubeX k hk_lt with ⟨X₂x, hXx_init, hXx_end, hXx_deriv, hXx_tube⟩
      have hXe_γ : ∀ s ∈ Icc (tk k) (tk k + τ), Matrix.matrixFrobNorm (X₂e s - S.X s) ≤ A1.γ :=
        fun s hs ↦ by linarith [hXe_tube s hs, A1.hγ_pos]
      have hXx_γ : ∀ s ∈ Icc (tk k) (tk k + τ), Matrix.matrixFrobNorm (X₂x s - S.X s) ≤ A1.γ :=
        fun s hs ↦ by linarith [hXx_tube s hs, A1.hγ_pos]
      obtain ⟨hXe_cont, hGe_cont⟩ := continuousOn_g_comp A1 htk0 htkT hXe_deriv hXe_γ
      obtain ⟨hXx_cont, hGx_cont⟩ := continuousOn_g_comp A1 htk0 htkT hXx_deriv hXx_γ
      have hftc_e := nonlinearFlow_integral_eq A1 (le_add_of_nonneg_right hτ.le) htk0 htkT
        hXe_deriv hXe_γ
      have hftc_x := nonlinearFlow_integral_eq A1 (le_add_of_nonneg_right hτ.le) htk0 htkT
        hXx_deriv hXx_γ
      rw [hXe_end, hXe_init] at hftc_e
      rw [hXx_end, hXx_init] at hftc_x
      have hH_eq : H_term k = phiA S.A (τ / 2)
          (∫ s in (tk k)..(tk k + τ), (S.G s (X₂e s) - S.G s (X₂x s))) := by
        have hint_diff : (∫ s in (tk k)..(tk k + τ), (S.G s (X₂e s) - S.G s (X₂x s))) =
            (∫ s in (tk k)..(tk k + τ), S.G s (X₂e s)) -
              ∫ s in (tk k)..(tk k + τ), S.G s (X₂x s) :=
          frob_integral_sub
            (frob_intervalIntegrable_of_continuousOn (le_add_of_nonneg_right hτ.le) hGe_cont)
            (frob_intervalIntegrable_of_continuousOn (le_add_of_nonneg_right hτ.le) hGx_cont)
        have hftc_e' : phiG (tk k) τ (phiA S.A (τ / 2) (S.X (tk k))) =
            phiA S.A (τ / 2) (S.X (tk k)) + ∫ s in (tk k)..(tk k + τ), S.G s (X₂e s) := hftc_e
        have hftc_x' : phiG (tk k) τ
            (phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0)) =
            phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0) +
              ∫ s in (tk k)..(tk k + τ), S.G s (X₂x s) := hftc_x
        have herr : errSp S phiG τ k =
            S.X (tk k) - strangIterate S.A phiG S.t₀ τ k S.X0 := rfl
        rw [hint_diff]
        simp only [H_term, strangStepAt_def, hftc_e', hftc_x', phiA_add_mat, phiA_phiA,
          add_halves, phiA_sub_mat, herr]
        abel
      have hGron := nonlinearFlow_lipschitz_of_tube A1 (le_add_of_nonneg_right hτ.le) htk0 htkT
        hXe_cont hXe_deriv hXe_γ hXx_cont hXx_deriv hXx_γ
      have hphi_comb : phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (H_term k) =
          phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2)
            (∫ s in (tk k)..(tk k + τ), (S.G s (X₂e s) - S.G s (X₂x s))) := by
        rw [hH_eq, phiA_phiA]
      rw [hphi_comb]
      have hstab1 := A1.stabilityBound_nonneg
        (by positivity : 0 ≤ ((n - 1 - k : ℕ) : ℝ) * τ + τ / 2)
        (∫ s in (tk k)..(tk k + τ), (S.G s (X₂e s) - S.G s (X₂x s)))
      have hint_le : Matrix.matrixFrobNorm
          (∫ s in (tk k)..(tk k + τ), (S.G s (X₂e s) - S.G s (X₂x s))) ≤
          (A1.L * Real.exp (A1.L * τ) * Real.exp (A1.ω * (τ / 2)) *
            Matrix.matrixFrobNorm (errSp S phiG τ k)) * τ := by
        have := matrixFrobNorm_integral_le_const (le_add_of_nonneg_right hτ.le)
          (f := fun s ↦ S.G s (X₂e s) - S.G s (X₂x s)) fun s hs ↦ by
          have hLip := A1.gLipschitz s ⟨htk0.trans hs.1, hs.2.trans htkT⟩ (X₂e s) (X₂x s)
            (hXe_γ s hs) (hXx_γ s hs)
          have hgr := hGron s hs
          have hLexp : Real.exp (A1.L * (s - tk k)) ≤ Real.exp (A1.L * τ) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) A1.hL_nonneg)
          have hinit_exp : Matrix.matrixFrobNorm (X₂e (tk k) - X₂x (tk k)) ≤
              Real.exp (A1.ω * (τ / 2)) * Matrix.matrixFrobNorm (errSp S phiG τ k) := by
            rw [hXe_init, hXx_init, ← phiA_sub_mat]
            exact A1.stabilityBound_nonneg (by linarith) _
          calc Matrix.matrixFrobNorm (S.G s (X₂e s) - S.G s (X₂x s))
              ≤ A1.L * Matrix.matrixFrobNorm (X₂e s - X₂x s) := hLip
            _ ≤ A1.L * (Real.exp (A1.L * (s - tk k)) *
                  Matrix.matrixFrobNorm (X₂e (tk k) - X₂x (tk k))) :=
                mul_le_mul_of_nonneg_left hgr A1.hL_nonneg
            _ ≤ A1.L * (Real.exp (A1.L * τ) *
                  (Real.exp (A1.ω * (τ / 2)) * Matrix.matrixFrobNorm (errSp S phiG τ k))) := by
                have := A1.hL_nonneg
                have := (Real.exp_pos (A1.L * τ)).le
                have := Matrix.matrixFrobNorm_nonneg (X₂e (tk k) - X₂x (tk k))
                gcongr
            _ = A1.L * Real.exp (A1.L * τ) * Real.exp (A1.ω * (τ / 2)) *
                  Matrix.matrixFrobNorm (errSp S phiG τ k) := by ring
        simpa only [add_sub_cancel_left] using this
      have hexp_tot : Real.exp (A1.ω * (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2)) *
          (Real.exp (A1.L * τ) * Real.exp (A1.ω * (τ / 2))) ≤ ELω := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hnk : ((n - 1 - k : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n - 1 - k + 1 = n - k)
        have harg_eq : A1.ω * (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2) +
            (A1.L * τ + A1.ω * (τ / 2)) =
            A1.L * τ + A1.ω * (((n - k : ℕ) : ℝ) * τ) := by
          calc A1.ω * (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2) + (A1.L * τ + A1.ω * (τ / 2))
              = A1.L * τ + A1.ω * ((((n - 1 - k : ℕ) : ℝ) + 1) * τ) := by ring
            _ = A1.L * τ + A1.ω * (((n - k : ℕ) : ℝ) * τ) := by rw [hnk]
        rw [harg_eq]
        by_cases hω : 0 ≤ A1.ω
        · have hsub_t2 : ((n - k : ℕ) : ℝ) * τ ≤ D :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hτ.le).trans hnτ_le
          calc A1.L * τ + A1.ω * (((n - k : ℕ) : ℝ) * τ)
              ≤ A1.L * D + A1.ω * D := add_le_add
                (mul_le_mul_of_nonneg_left hτ_le_D A1.hL_nonneg)
                (mul_le_mul_of_nonneg_left hsub_t2 hω)
            _ = (A1.L + A1.ω) * D := by ring
            _ ≤ max (A1.L + A1.ω) 0 * D := mul_le_mul_of_nonneg_right (le_max_left _ _) hD_pos.le
        · push Not at hω
          have h1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk_lt
          have hω_neg := mul_le_mul_of_nonpos_left (le_mul_of_one_le_left hτ.le h1) hω.le
          calc A1.L * τ + A1.ω * (((n - k : ℕ) : ℝ) * τ)
              ≤ A1.L * τ + A1.ω * τ := add_le_add le_rfl hω_neg
            _ = (A1.L + A1.ω) * τ := by ring
            _ ≤ max (A1.L + A1.ω) 0 * τ := mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le
            _ ≤ max (A1.L + A1.ω) 0 * D := mul_le_mul_of_nonneg_left hτ_le_D (le_max_right _ _)
      calc Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2)
            (∫ s in (tk k)..(tk k + τ), (S.G s (X₂e s) - S.G s (X₂x s))))
          ≤ Real.exp (A1.ω * (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2)) *
              ((A1.L * Real.exp (A1.L * τ) * Real.exp (A1.ω * (τ / 2)) *
                Matrix.matrixFrobNorm (errSp S phiG τ k)) * τ) :=
            hstab1.trans (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le)
        _ = (Real.exp (A1.ω * (((n - 1 - k : ℕ) : ℝ) * τ + τ / 2)) *
              (Real.exp (A1.L * τ) * Real.exp (A1.ω * (τ / 2)))) *
              (A1.L * τ * Matrix.matrixFrobNorm (errSp S phiG τ k)) := by ring
        _ ≤ ELω * (A1.L * τ * Matrix.matrixFrobNorm (errSp S phiG τ k)) := by
            gcongr
            exact mul_nonneg (mul_nonneg A1.hL_nonneg hτ.le) (Matrix.matrixFrobNorm_nonneg _)
        _ = C_D1 * τ * Matrix.matrixFrobNorm (errSp S phiG τ k) := by simp only [C_D1]; ring
    calc Matrix.matrixFrobNorm
          (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (H_term k))
        ≤ ∑ k ∈ Finset.range n,
            Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (H_term k)) :=
          matrixFrobNorm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, C_D1 * τ * Matrix.matrixFrobNorm (errSp S phiG τ k) :=
          Finset.sum_le_sum hterm_le
      _ = C_D1 * τ * (∑ k ∈ Finset.range n, Matrix.matrixFrobNorm (errSp S phiG τ k)) :=
          (Finset.mul_sum _ _ _).symm
  have hD2_le : Matrix.matrixFrobNorm
      (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (locErr k)) ≤
      C_D2 * τ ^ 2 * (1 + |Real.log τ|) := by
    let Z_B : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ := fun k s ↦ (-2 : ℝ) • g' (tk k + s)
    let Z_C : ℕ → ℝ → Matrix (Fin m) (Fin m) ℂ :=
      fun k s ↦ sylvesterOp S.A (S.G (tk k + s) (S.X (tk k + s)))
    let B_loc : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k ↦
      (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z_B k s))) +
      (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z_B k s)))
    let C_loc : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k ↦
      (∫ s in (0 : ℝ)..(τ / 2), (s ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z_C k s))) +
      (∫ s in (τ / 2)..τ, ((τ - s) ^ 2 / 2) • phiA S.A (τ - s) (sylvesterOp S.A (Z_C k s)))
    let R_loc : ℕ → Matrix (Fin m) (Fin m) ℂ := fun k ↦ locErr k - (B_loc k + C_loc k)
    have hsub_k : ∀ k < n, MapsTo (fun s : ℝ ↦ tk k + s) (Icc 0 τ) (Icc S.t₀ S.T) :=
      fun k hk s hs ↦ by
        obtain ⟨htk0, htkT⟩ := htk_bounds k hk; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hR_le : ∀ k ∈ Finset.range n,
        Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (R_loc k)) ≤
          Eω * C3 * τ ^ 3 := fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      obtain ⟨htk0, htkT⟩ := htk_bounds k hk_lt
      rcases hTubeEx k hk_lt with ⟨X₂e, hXe_init, hXe_end, hXe_deriv, hXe_tube⟩
      obtain ⟨R_rem, hloc_eq, hR_rem_le⟩ :=
        locErr_decomposition_bound A1 hMAX hg' hg'' hg''_cont hMg2 hM₂_tube
          hτ htk0 htkT hXe_init hXe_end hXe_deriv hXe_tube
      have hReq : R_loc k = R_rem := by
        simp only [R_loc, locErr, hloc_eq, B_loc, C_loc, Z_B, Z_C]; abel
      rw [hReq]
      have hstab := A1.stabilityBound_nonneg (by positivity : 0 ≤ ((n - 1 - k : ℕ) : ℝ) * τ) R_rem
      have hexp : Real.exp (A1.ω * (((n - 1 - k : ℕ) : ℝ) * τ)) ≤ Eω := by
        refine Real.exp_le_exp.mpr ?_
        have hle : ((n - 1 - k : ℕ) : ℝ) * τ ≤ D :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - 1 - k ≤ n))
            hτ.le).trans hnτ_le
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hle (le_max_right _ _))
      exact (hstab.trans (mul_le_mul_of_nonneg_right hexp
        (Matrix.matrixFrobNorm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left hR_rem_le hEω_pos.le).trans_eq (by ring))
    have hsum_R : Matrix.matrixFrobNorm
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (R_loc k)) ≤
        C_rem * τ ^ 2 * (1 + |Real.log τ|) := by
      have hlog_ge : 1 ≤ 1 + |Real.log τ| := by linarith [abs_nonneg (Real.log τ)]
      calc Matrix.matrixFrobNorm _
          ≤ ∑ k ∈ Finset.range n,
              Matrix.matrixFrobNorm (phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (R_loc k)) :=
            matrixFrobNorm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range n, Eω * C3 * τ ^ 3 := Finset.sum_le_sum hR_le
        _ = ((n : ℝ) * τ) * Eω * C3 * τ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ D * Eω * C3 * τ ^ 2 := by gcongr
        _ ≤ C_rem * τ ^ 2 * (1 + |Real.log τ|) :=
            le_mul_of_one_le_right (mul_nonneg hCrem_nn (sq_nonneg τ)) hlog_ge
    have hsum_B := propagated_peano_sum_bound A1 (M_Z := 2 * M_g1) (by positivity) hτ hn_pos
      hnτ_le Z_B
      (fun k hk ↦ (continuousOn_const (c := (-2 : ℝ))).smul
        ((show ContinuousOn g' (Icc S.t₀ S.T) from
            fun t ht ↦ (hg'' t ht).continuousWithinAt).comp
          (by fun_prop : Continuous (fun s : ℝ ↦ tk k + s)).continuousOn (hsub_k k hk)))
      (fun k hk s hs ↦ by
        rw [Matrix.matrixFrobNorm_eq_frobenius_norm, norm_smul, Real.norm_eq_abs,
          show |(-2 : ℝ)| = 2 by norm_num]
        have h2 := hMg1 (tk k + s) (hsub_k k hk hs)
        rw [Matrix.matrixFrobNorm_eq_frobenius_norm] at h2
        exact mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))
    have hsum_C := propagated_peano_sum_bound A1 (M_Z := A1.Ccomp) A1.hCcomp_pos.le hτ hn_pos
      hnτ_le Z_C
      (fun k hk ↦ continuousOn_sylvesterOp S.A
        (hg_cont.comp (by fun_prop : Continuous (fun s : ℝ ↦ tk k + s)).continuousOn
          (hsub_k k hk)))
      (fun k hk s hs ↦ A1.compatibility (tk k + s) (hsub_k k hk hs))
    have hdecomp_sum :
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (locErr k)) =
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (B_loc k)) +
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (C_loc k)) +
        (∑ k ∈ Finset.range n, phiA S.A (((n - 1 - k : ℕ) : ℝ) * τ) (R_loc k)) := by
      simp_rw [← Finset.sum_add_distrib, ← phiA_add_mat]
      exact Finset.sum_congr rfl fun k _ ↦ by congr 1; simp only [R_loc]; abel
    rw [hdecomp_sum]
    have hle_c : (A1.Cs * Eω * (2 * M_g1) / 4 + A1.Cs * Eω * (2 * M_g1) / 24 * K_log) +
        (A1.Cs * Eω * A1.Ccomp / 4 + A1.Cs * Eω * A1.Ccomp / 24 * K_log) + C_rem ≤ C_D2 := by
      simp only [C_D2, C_smooth]; linarith
    have hlog_nn : 0 ≤ τ ^ 2 * (1 + |Real.log τ|) :=
      mul_nonneg (sq_nonneg τ) (by linarith [abs_nonneg (Real.log τ)])
    refine ((Matrix.matrixFrobNorm_add_le _ _).trans
      (add_le_add (Matrix.matrixFrobNorm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hsum_B hsum_C) hsum_R).trans ?_)
    calc _ = ((A1.Cs * Eω * (2 * M_g1) / 4 + A1.Cs * Eω * (2 * M_g1) / 24 * K_log) +
            (A1.Cs * Eω * A1.Ccomp / 4 + A1.Cs * Eω * A1.Ccomp / 24 * K_log) + C_rem) *
            (τ ^ 2 * (1 + |Real.log τ|)) := by ring
      _ ≤ C_D2 * (τ ^ 2 * (1 + |Real.log τ|)) := mul_le_mul_of_nonneg_right hle_c hlog_nn
      _ = C_D2 * τ ^ 2 * (1 + |Real.log τ|) := by ring
  rw [htelescope n le_rfl]
  exact (Matrix.matrixFrobNorm_add_le _ _).trans (add_le_add hD1_le hD2_le)

end LocalAndGlobalError

/-! ### 3. Public `Proposition \ref{spl_err}` and Tube-Contained Convergence Theorems -/

section PublicErrorBounds

variable {m r : ℕ}

/-- Explicit `O(τ² (1 + |log τ|))` global error bound for `errSp` whenever all intermediate
nonlinear flow trajectories along both `S_τ^k(X⁰)` and `S.X(t_k)` remain inside the `(3γ/4)`-tube
around `S.X`. -/
theorem errSp_bound_of_tube {S : StandingHypotheses m r} (A1 : Assumption1 S) :
    ∃ C > 0, ∀ {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ},
      ∀ {τ : ℝ}, 0 < τ → ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
      (∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
        let tk := S.t₀ + (k : ℝ) * τ
        let Wk := phiA S.A (τ / 2) (strangIterate S.A phiG S.t₀ τ k S.X0)
        X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
        (open scoped Matrix.Norms.Frobenius in
          ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
        (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4)) →
      (∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
        let tk := S.t₀ + (k : ℝ) * τ
        let Wk := phiA S.A (τ / 2) (S.X tk)
        X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
        (open scoped Matrix.Norms.Frobenius in
          ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
        (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4)) →
      Matrix.matrixFrobNorm (errSp S phiG τ n) ≤ C * τ ^ 2 * (1 + |Real.log τ|) := by
  obtain ⟨C_D1, C_D2, hC_D1_nn, hC_D2_pos, hrec⟩ := errSp_bound_of_tube_constants A1
  let C : ℝ := C_D2 * Real.exp (C_D1 * (S.T - S.t₀))
  refine ⟨C, mul_pos hC_D2_pos (Real.exp_pos _), fun {phiG} {τ} hτ {n} hn hTubeX hTubeEx ↦ ?_⟩
  let u : ℕ → ℝ := fun j ↦ Matrix.matrixFrobNorm (errSp S phiG τ j)
  let B : ℝ := C_D2 * τ ^ 2 * (1 + |Real.log τ|)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ 1 + |Real.log τ| := by linarith [abs_nonneg (Real.log τ)]
    positivity
  have hgron := discrete_sum_gronwall hC_D1_nn hτ.le hB_nn
    (fun j _ ↦ Matrix.matrixFrobNorm_nonneg _)
    (fun j hj ↦ by
      have hj_le : S.t₀ + (j : ℝ) * τ ≤ S.T := by
        have : (j : ℝ) * τ ≤ (n : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hτ.le
        linarith
      exact hrec hτ hj_le (fun k hk ↦ hTubeX k (hk.trans_le hj))
        (fun k hk ↦ hTubeEx k (hk.trans_le hj)))
  have hexp : Real.exp (C_D1 * ((n : ℝ) * τ)) ≤ Real.exp (C_D1 * (S.T - S.t₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hC_D1_nn)
  calc u n ≤ B * Real.exp (C_D1 * ((n : ℝ) * τ)) := hgron
    _ ≤ B * Real.exp (C_D1 * (S.T - S.t₀)) := mul_le_mul_of_nonneg_left hexp hB_nn
    _ = C * τ ^ 2 * (1 + |Real.log τ|) := by simp only [C, B]; ring

private lemma two_mul_tau_bound_of_le_one {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    τ ^ 2 * (1 + |Real.log τ|) ≤ 2 * τ := by
  have habs : |Real.log τ| = Real.log (1 / τ) := by
    rw [abs_of_nonpos (Real.log_nonpos hτ.le hτ1), Real.log_div one_ne_zero hτ.ne',
      Real.log_one, zero_sub]
  have h1 : 1 + |Real.log τ| ≤ 1 / τ := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / τ)]
  calc τ ^ 2 * (1 + |Real.log τ|)
      ≤ τ ^ 2 * (1 / τ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg τ)
    _ = τ := by field_simp [hτ.ne']
    _ ≤ 2 * τ := by linarith

private lemma exists_small_step_for_tube {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {M_AX C : ℝ} (hMAX_nn : 0 ≤ M_AX) (hC_pos : 0 < C) :
    ∃ τ₀ > 0, τ₀ ≤ 1 ∧
      (∀ τ ∈ Ioc 0 τ₀, C * τ ^ 2 * (1 + |Real.log τ|) ≤ A1.γ / 8) ∧
      (∀ τ ∈ Ioc 0 τ₀, (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX ≤ A1.γ / 8) ∧
      (∀ τ ∈ Ioc 0 τ₀, Real.exp (max A1.ω 0 * (τ / 2)) ≤ 3 / 2) ∧
      (∀ τ ∈ Ioc 0 τ₀, τ * (M_AX + 2 * A1.B) < A1.γ / 4) := by
  let E1 := Real.exp (max A1.ω 0 * (1 / 2))
  have hE1_pos : 0 < E1 := Real.exp_pos _
  let τ₁ := min 1 (A1.γ / (16 * C))
  let τ₂ := A1.γ / (4 * E1 * (M_AX + 1))
  let τ₃ := if max A1.ω 0 = 0 then 1 else Real.log (3 / 2) / max A1.ω 0
  let τ₄ := A1.γ / (8 * (M_AX + 2 * A1.B + 1))
  have hγ_pos := A1.hγ_pos
  have hB_nn := A1.hB_nonneg
  have hτ₁ : 0 < τ₁ := lt_min one_pos (div_pos hγ_pos (by positivity))
  have hτ₂ : 0 < τ₂ := div_pos hγ_pos (by positivity)
  have hτ₃ : 0 < τ₃ := by
    by_cases hω : max A1.ω 0 = 0
    · simp [τ₃, hω]
    · have hω_pos : 0 < max A1.ω 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hω)
      simp only [τ₃, hω, ↓reduceIte]; exact div_pos (Real.log_pos (by norm_num)) hω_pos
  have hτ₄ : 0 < τ₄ := div_pos hγ_pos (by linarith)
  let τ₀ := min (min τ₁ τ₂) (min τ₃ τ₄)
  have hτ₀_le1 : τ₀ ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨τ₀, lt_min (lt_min hτ₁ hτ₂) (lt_min hτ₃ hτ₄), hτ₀_le1,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hτ_le_C : τ ≤ A1.γ / (16 * C) :=
      hτ.2.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    calc C * τ ^ 2 * (1 + |Real.log τ|)
        = C * (τ ^ 2 * (1 + |Real.log τ|)) := mul_assoc _ _ _
      _ ≤ C * (2 * τ) := mul_le_mul_of_nonneg_left
          (two_mul_tau_bound_of_le_one hτ.1 (hτ.2.trans hτ₀_le1)) hC_pos.le
      _ ≤ C * (2 * (A1.γ / (16 * C))) := by gcongr
      _ = A1.γ / 8 := by field_simp [hC_pos.ne']; ring
  · have hτ1 : τ ≤ 1 := hτ.2.trans hτ₀_le1
    have hexp : Real.exp (max A1.ω 0 * (τ / 2)) ≤ E1 :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
    have hτ_le2 : τ ≤ τ₂ := hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX
        ≤ (τ₂ / 2) * E1 * (M_AX + 1) := by gcongr; linarith
      _ = A1.γ / 8 := by simp only [τ₂]; field_simp [hE1_pos.ne']; ring
  · have hτ_le3 : τ ≤ τ₃ := hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    by_cases hω : max A1.ω 0 = 0
    · simp only [hω, zero_mul, Real.exp_zero]; norm_num
    · have hω_pos : 0 < max A1.ω 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hω)
      simp only [τ₃, hω, ↓reduceIte] at hτ_le3
      have harg : max A1.ω 0 * (τ / 2) ≤ Real.log (3 / 2) := by
        have hle : max A1.ω 0 * τ ≤ Real.log (3 / 2) := (le_div_iff₀' hω_pos).mp hτ_le3
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)]
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by norm_num))
  · have hτ_le4 : τ ≤ τ₄ := hτ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hne : M_AX + 2 * A1.B + 1 ≠ 0 := by linarith
    calc τ * (M_AX + 2 * A1.B)
        < τ * (M_AX + 2 * A1.B + 1) := by nlinarith [hτ.1]
      _ ≤ τ₄ * (M_AX + 2 * A1.B + 1) := mul_le_mul_of_nonneg_right hτ_le4 (by linarith)
      _ = A1.γ / 8 := by simp only [τ₄]; field_simp [hne]
      _ < A1.γ / 4 := by linarith

private lemma tube_containment_of_ball {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG)
    {M_AX : ℝ}
    (hMAX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {tk τ : ℝ} (hτ : 0 < τ) (htk0 : S.t₀ ≤ tk) (htkT : tk + τ ≤ S.T)
    (hAXτ : (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX ≤ A1.γ / 8)
    (hExpτ : Real.exp (max A1.ω 0 * (τ / 2)) ≤ 3 / 2)
    (hStepτ : τ * (M_AX + 2 * A1.B) < A1.γ / 4)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Matrix.matrixFrobNorm (Z - S.X tk) ≤ A1.γ / 4) :
    ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let W := phiA S.A (τ / 2) Z
      X₂ tk = W ∧ X₂ (tk + τ) = phiG tk τ W ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4) := by
  let W := phiA S.A (τ / 2) Z
  rcases hphiG tk τ hτ.le W with ⟨X₂, hX₂_init, hX₂_end, hX₂_cont, hX₂_deriv⟩
  have hInit : Matrix.matrixFrobNorm (W - S.X tk) ≤ A1.γ / 2 := by
    have hsplit : W - S.X tk =
        phiA S.A (τ / 2) (Z - S.X tk) + (phiA S.A (τ / 2) (S.X tk) - S.X tk) := by
      simp only [W, phiA_sub_mat]; abel
    have h1 : Matrix.matrixFrobNorm (phiA S.A (τ / 2) (Z - S.X tk)) ≤ 3 * A1.γ / 8 := by
      have hst := A1.stabilityBound_nonneg (by linarith : 0 ≤ τ / 2) (Z - S.X tk)
      have hexp1 : Real.exp (A1.ω * (τ / 2)) ≤ Real.exp (max A1.ω 0 * (τ / 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      calc Matrix.matrixFrobNorm (phiA S.A (τ / 2) (Z - S.X tk))
          ≤ Real.exp (max A1.ω 0 * (τ / 2)) * Matrix.matrixFrobNorm (Z - S.X tk) :=
            hst.trans (mul_le_mul_of_nonneg_right hexp1 (Matrix.matrixFrobNorm_nonneg _))
        _ ≤ (3 / 2) * (A1.γ / 4) :=
            mul_le_mul hExpτ hZ (Matrix.matrixFrobNorm_nonneg _) (by norm_num)
        _ = 3 * A1.γ / 8 := by ring
    have h2 : Matrix.matrixFrobNorm (phiA S.A (τ / 2) (S.X tk) - S.X tk) ≤ A1.γ / 8 := by
      have hphi := phiA_sub_self_le A1 (by linarith : 0 ≤ τ / 2) (S.X tk)
      exact (hphi.trans (mul_le_mul_of_nonneg_left (hMAX tk ⟨htk0, by linarith⟩)
        (by positivity))).trans hAXτ
    rw [hsplit]
    exact (Matrix.matrixFrobNorm_add_le _ _).trans (by linarith)
  exact ⟨X₂, hX₂_init, hX₂_end, hX₂_cont, hX₂_deriv,
    nonlinearFlow_tube_exit_containment A1 hMAX hτ htk0 htkT hX₂_init hX₂_deriv hInit hStepτ⟩

private lemma tube_step_of_ball {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG) {M_AX : ℝ}
    (hMAX : ∀ t ∈ Icc S.t₀ S.T, Matrix.matrixFrobNorm (sylvesterOp S.A (S.X t)) ≤ M_AX)
    {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : S.t₀ + (n : ℝ) * τ ≤ S.T)
    (hAXτ : (τ / 2) * Real.exp (max A1.ω 0 * (τ / 2)) * M_AX ≤ A1.γ / 8)
    (hExpτ : Real.exp (max A1.ω 0 * (τ / 2)) ≤ 3 / 2)
    (hStepτ : τ * (M_AX + 2 * A1.B) < A1.γ / 4)
    {Z : ℕ → Matrix (Fin m) (Fin m) ℂ}
    (hZ : ∀ k < n, Matrix.matrixFrobNorm (Z k - S.X (S.t₀ + (k : ℝ) * τ)) ≤ A1.γ / 4) :
    ∀ k < n, ∃ X₂ : ℝ → Matrix (Fin m) (Fin m) ℂ,
      let tk := S.t₀ + (k : ℝ) * τ
      let Wk := phiA S.A (τ / 2) (Z k)
      X₂ tk = Wk ∧ X₂ (tk + τ) = phiG tk τ Wk ∧
      (open scoped Matrix.Norms.Frobenius in ContinuousOn X₂ (Icc tk (tk + τ))) ∧
      (open scoped Matrix.Norms.Frobenius in
        ∀ s ∈ Icc tk (tk + τ), HasDerivWithinAt X₂ (S.G s (X₂ s)) (Icc tk (tk + τ)) s) ∧
      (∀ s ∈ Icc tk (tk + τ), Matrix.matrixFrobNorm (X₂ s - S.X s) ≤ 3 * A1.γ / 4) := by
  intro k hk
  let tk := S.t₀ + (k : ℝ) * τ
  have htk0 : S.t₀ ≤ tk := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have htkT : tk + τ ≤ S.T := by
    have hk1 : ((k + 1 : ℕ) : ℝ) * τ ≤ (n : ℝ) * τ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
    have : tk + τ = S.t₀ + ((k + 1 : ℕ) : ℝ) * τ := by simp only [tk]; push_cast; ring
    linarith
  exact tube_containment_of_ball A1 hphiG hMAX hτ htk0 htkT hAXτ hExpτ hStepτ (hZ k hk)

/-- Under `Assumption1`, there exist a step-size threshold `τ₀ > 0` and a constant `C > 0`
(independent of `τ` and `n`) such that for all `τ ∈ (0, τ₀]` and `n` with `S.t₀ + n * τ ≤ S.T`,
`‖X(t₀ + nτ) - S_τ^n(X⁰)‖_F ≤ C τ² (1 + |log τ|)`. -/
theorem prop_spl_err {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG) :
    ∃ τ₀ > 0, ∃ C > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ → ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
      Matrix.matrixFrobNorm (errSp S phiG τ n) ≤ C * τ ^ 2 * (1 + |Real.log τ|) := by
  obtain ⟨C, hC_pos, hTubeBound⟩ := errSp_bound_of_tube A1
  obtain ⟨M_AX, hMAX_nn, hMAX⟩ := matrixFrobNorm_sylvester_exact_bound (S := S)
  obtain ⟨τ₀, hτ₀_pos, _, hCτ, hAXτ, hExpτ, hStepτ⟩ :=
    exists_small_step_for_tube A1 hMAX_nn hC_pos
  refine ⟨τ₀, hτ₀_pos, C, hC_pos, fun {τ} hτ {n} hn ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hTubeX_full := tube_step_of_ball A1 hphiG hMAX hτ.1 hn (hAXτ τ hτ) (hExpτ τ hτ)
      (hStepτ τ hτ) (Z := fun k ↦ strangIterate S.A phiG S.t₀ τ k S.X0) fun k hk ↦ by
        have hk_le : S.t₀ + (k : ℝ) * τ ≤ S.T := by
          have : (k : ℝ) * τ ≤ (n : ℝ) * τ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hτ.1.le
          linarith
        have hrev : Matrix.matrixFrobNorm
            (strangIterate S.A phiG S.t₀ τ k S.X0 - S.X (S.t₀ + (k : ℝ) * τ)) =
            Matrix.matrixFrobNorm (errSp S phiG τ k) := by
          rw [← neg_sub (S.X _) _, Matrix.matrixFrobNorm_neg]; rfl
        rw [hrev]
        exact ((ih k hk hk_le).trans (hCτ τ hτ)).trans (by linarith [A1.hγ_pos])
    have hTubeEx_full := tube_step_of_ball A1 hphiG hMAX hτ.1 hn (hAXτ τ hτ) (hExpτ τ hτ)
      (hStepτ τ hτ) (Z := fun k ↦ S.X (S.t₀ + (k : ℝ) * τ)) fun k _ ↦ by
        simp; linarith [A1.hγ_pos]
    exact hTubeBound hτ.1 hn
      (fun k hk ↦ let ⟨X₂, h1, h2, _, h3, h4⟩ := hTubeX_full k hk; ⟨X₂, h1, h2, h3, h4⟩)
      (fun k hk ↦ let ⟨X₂, h1, h2, _, h3, h4⟩ := hTubeEx_full k hk; ⟨X₂, h1, h2, h3, h4⟩)

/-- Small-`τ`, small-`δ` tube-contained `E^n_δ` propagation bound: when
`S.delta ≤ γ / (8 exp(max(L + ω, 0)(T - t₀)))` and `0 < τ ≤ τ₀`, both `S_τ^k(X⁰)` and
`S_τ^k(Y⁰)` stay inside the `γ`-tube on `[t₀, T]` and `‖E^n_δ‖_F ≤ exp((L + ω) n τ) δ`. -/
theorem errDelta_bound_of_small_delta {S : StandingHypotheses m r} (A1 : Assumption1 S)
    {phiG : ℝ → ℝ → Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hphiG : IsNonlinearFlow S.G phiG) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
      S.delta ≤ A1.γ / (8 * Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀))) →
      ∀ {n : ℕ}, S.t₀ + (n : ℝ) * τ ≤ S.T →
        Matrix.matrixFrobNorm (errDelta S phiG τ n) ≤
          Real.exp ((A1.L + A1.ω) * ((n : ℝ) * τ)) * S.delta := by
  obtain ⟨τ₀_sp, hτ₀_sp, C_sp, hC_sp_pos, hspl⟩ := prop_spl_err A1 hphiG
  obtain ⟨M_AX, hMAX_nn, hMAX⟩ := matrixFrobNorm_sylvester_exact_bound (S := S)
  obtain ⟨τ₀_tube, hτ₀_tube, _, hCτ, hAXτ, hExpτ, hStepτ⟩ :=
    exists_small_step_for_tube A1 hMAX_nn hC_sp_pos
  refine ⟨min τ₀_sp τ₀_tube, lt_min hτ₀_sp hτ₀_tube, fun {τ} hτ hδ {n} hn ↦ ?_⟩
  have hτ_sp : τ ∈ Ioc 0 τ₀_sp := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hτ_tube : τ ∈ Ioc 0 τ₀_tube := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simpa [errDelta_def] using S.hdelta
    have hk_le : ∀ k < n, S.t₀ + (k : ℝ) * τ ≤ S.T := fun k hk ↦ by
      have : (k : ℝ) * τ ≤ (n : ℝ) * τ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hτ.1.le
      linarith
    have hTubeX_full := tube_step_of_ball A1 hphiG hMAX hτ.1 hn (hAXτ τ hτ_tube)
      (hExpτ τ hτ_tube) (hStepτ τ hτ_tube)
      (Z := fun k ↦ strangIterate S.A phiG S.t₀ τ k S.X0) fun k hk ↦ by
        have hrev : Matrix.matrixFrobNorm
            (strangIterate S.A phiG S.t₀ τ k S.X0 - S.X (S.t₀ + (k : ℝ) * τ)) =
            Matrix.matrixFrobNorm (errSp S phiG τ k) := by
          rw [← neg_sub (S.X _) _, Matrix.matrixFrobNorm_neg]; rfl
        rw [hrev]
        exact ((hspl hτ_sp (hk_le k hk)).trans (hCτ τ hτ_tube)).trans (by linarith [A1.hγ_pos])
    have hTubeY_full := tube_step_of_ball A1 hphiG hMAX hτ.1 hn (hAXτ τ hτ_tube)
      (hExpτ τ hτ_tube) (hStepτ τ hτ_tube)
      (Z := fun k ↦ strangIterate S.A phiG S.t₀ τ k S.Y0) fun k hk ↦ by
        have hEk : Matrix.matrixFrobNorm (errSp S phiG τ k) ≤ A1.γ / 8 :=
          (hspl hτ_sp (hk_le k hk)).trans (hCτ τ hτ_tube)
        have hDk : Matrix.matrixFrobNorm (errDelta S phiG τ k) ≤ A1.γ / 8 := by
          have hexp : Real.exp ((A1.L + A1.ω) * ((k : ℝ) * τ)) ≤
              Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) := by
            refine Real.exp_le_exp.mpr ?_
            have hkT := hk_le k hk
            exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (Nat.cast_nonneg _) hτ.1.le)).trans
              (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
          have hpos : 0 < Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) := Real.exp_pos _
          calc Matrix.matrixFrobNorm (errDelta S phiG τ k)
              ≤ Real.exp ((A1.L + A1.ω) * ((k : ℝ) * τ)) * S.delta := ih k hk (hk_le k hk)
            _ ≤ Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) * S.delta :=
                mul_le_mul_of_nonneg_right hexp S.hdelta_nonneg
            _ ≤ Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)) *
                  (A1.γ / (8 * Real.exp (max (A1.L + A1.ω) 0 * (S.T - S.t₀)))) :=
                mul_le_mul_of_nonneg_left hδ hpos.le
            _ = A1.γ / 8 := by field_simp [hpos.ne']
        have hsplit : strangIterate S.A phiG S.t₀ τ k S.Y0 - S.X (S.t₀ + (k : ℝ) * τ) =
            (-errDelta S phiG τ k) + (-errSp S phiG τ k) := by
          simp only [errDelta_def, errSp_def]; abel
        rw [hsplit]
        exact (Matrix.matrixFrobNorm_add_le _ _).trans
          (by rw [Matrix.matrixFrobNorm_neg, Matrix.matrixFrobNorm_neg]; linarith)
    exact errDelta_bound_of_tube A1 hphiG hτ.1.le hn
      (fun k hk ↦ let ⟨X₂, h1, h2, h3, h4, h5⟩ := hTubeX_full k hk
        ⟨X₂, h1, h2, h3, h4, fun s hs ↦ (h5 s hs).trans (by linarith [A1.hγ_pos])⟩)
      (fun k hk ↦ let ⟨X₂, h1, h2, h3, h4, h5⟩ := hTubeY_full k hk
        ⟨X₂, h1, h2, h3, h4, fun s hs ↦ (h5 s hs).trans (by linarith [A1.hγ_pos])⟩)

end PublicErrorBounds

end Papers.arxiv_2602_07437
