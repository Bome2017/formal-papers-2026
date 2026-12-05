module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauFrequencyPhaseDiagram

/-!
# Stuart-Landau Frequency Crossings: Section 4.1.3 Invariant Tori, Hopf & Saddle-Node

Formalizes Section 4.1.3 (`Invariant tori`) of Abdullah Ahmed, Maria Cameron, Antonio Palacios,
Hengyuan Qi, and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks*
(`arXiv:2602.12434v1`, 2026-02-12) under standard Lean axioms.

## Main declarations

* `stuartLandauFreq_blueRegion_trapping`: unique source equilibrium and positively invariant
  trapping disk `euclideanDisk (1 + 1 / μ̃)` in the large-detuning region.
* `stuartLandauFreq_hopf_crossing`: transverse Hopf crossing across `σ₀ = √(2 - μ̃^2/4)` for
  `0 < μ̃ < 4√2 / 3`, yielding a smooth branch of equilibria switching from LAS to unstable.
* `stuartLandauFreq_saddleNode_crossing`: saddle-node crossing across the fold curve for
  `4√2 / 3 < μ̃`.

## Source correspondence & errata

- `main.tex`: Section 4.1.3 (`\subsubsection{Invariant tori}`,
  lines 630--658, Figs. `fig:system2_quiver` and `fig:system2_inv_tori`).
- `Source discrepancies`: None.
-/

public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

private lemma sq_four_sqrt_two_div_three : (4 * Real.sqrt 2 / 3) ^ 2 = (32 : ℝ) / 9 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sq_tip_mu : (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) ^ 2 = (27 : ℝ) / 8 := by
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

private lemma tip_lt_four_sqrt_two_div_three :
    3 * Real.sqrt 3 / (2 * Real.sqrt 2) < 4 * Real.sqrt 2 / 3 :=
  (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
    rw [sq_tip_mu, sq_four_sqrt_two_div_three]; norm_num

private lemma isLyapunovStable_translate_iff (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) :
    IsLyapunovStable (fun w ↦ f (p₀ + w)) 0 ↔ IsLyapunovStable f p₀ := by
  constructor <;> rintro ⟨hf0, hstab⟩ <;> refine ⟨by simpa using hf0, fun ε hε ↦ ?_⟩ <;>
    obtain ⟨δ, hδ, hδs⟩ := hstab ε hε <;> refine ⟨δ, hδ, fun T hT z hz hz0 t ht ↦ ?_⟩
  · let y : ℝ → ℝ × ℝ := fun s ↦ z s - p₀
    have hy : IsLocalForwardODESol (fun w ↦ f (p₀ + w)) univ (y 0) T y :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa [y, add_sub_cancel] using (hz.hasDerivWithinAt hs).sub_const p₀⟩
    simpa [y] using hδs T hT y hy (by simpa [y] using hz0) t ht
  · let x : ℝ → ℝ × ℝ := fun s ↦ p₀ + z s
    have hx : IsLocalForwardODESol f univ (x 0) T x :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa [x] using (hz.hasDerivWithinAt hs).const_add p₀⟩
    simpa [x] using hδs T hT x hx (by simpa [x] using hz0) t ht

private lemma isLocallyAsymptoticallyStable_translate_iff (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) :
    IsLocallyAsymptoticallyStable (fun w ↦ f (p₀ + w)) 0 ↔ IsLocallyAsymptoticallyStable f p₀ := by
  constructor <;> rintro ⟨hstab, δ, hδ, hattr⟩
  · refine ⟨(isLyapunovStable_translate_iff f p₀).mp hstab, δ, hδ, fun x hx hx0 ↦ ?_⟩
    let y : ℝ → ℝ × ℝ := fun s ↦ x s - p₀
    have hy : IsGlobalForwardODESol (fun w ↦ f (p₀ + w)) univ (y 0) y :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa [y, add_sub_cancel] using (hx.hasDerivWithinAt hs).sub_const p₀⟩
    simpa [y, add_sub_cancel] using (hattr y hy (by simpa [y] using hx0)).const_add p₀
  · refine ⟨(isLyapunovStable_translate_iff f p₀).mpr hstab, δ, hδ, fun y hy hy0 ↦ ?_⟩
    let x : ℝ → ℝ × ℝ := fun s ↦ p₀ + y s
    have hx : IsGlobalForwardODESol f univ (x 0) x :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa [x] using (hy.hasDerivWithinAt hs).const_add p₀⟩
    simpa [x] using (hattr x hx (by simpa [x] using hy0)).sub_const p₀

private lemma blueRegion_source_tuple {muTilde sigmaTilde : ℝ} (p₀ : ℝ × ℝ)
    (hp₀ : stuartLandauFreqPlanarField muTilde sigmaTilde p₀ = 0)
    (hhalf : p₀.1 ^ 2 + p₀.2 ^ 2 < 1 / 2)
    (hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).det)
    (hmu : 0 < muTilde) :
    p₀.1 ^ 2 + p₀.2 ^ 2 < 1 / 2 ∧
      0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).det ∧
      0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).trace ∧
      ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p₀ ∧
      ∃ δ > (0 : ℝ), ∀ x : ℝ → ℝ × ℝ,
        IsGlobalForwardODESol (stuartLandauFreqPlanarField muTilde sigmaTilde) univ (x 0) x →
        x 0 ≠ p₀ → ‖x 0 - p₀‖ < δ →
          (∃ t > (0 : ℝ), δ ≤ ‖x t - p₀‖) ∧ ¬ Tendsto x atTop (𝓝 p₀) := by
  have htr : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).trace := by
    rw [stuartLandauFreqJacobian_trace]; exact mul_pos (by linarith) (by linarith)
  exact ⟨hhalf, hdet, htr, not_isLyapunovStable_stuartLandauFreq_of_source hp₀ htr hdet,
    exists_exit_ball_of_hasFDerivAt_source hp₀
      (hasFDerivAt_stuartLandauFreqPlanarField muTilde sigmaTilde p₀) htr hdet⟩

/-- **Blue-region source repulsion and invariant disk trapping**. -/
theorem stuartLandauFreq_blueRegion_trapping {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hblue : (muTilde ≤ 4 * Real.sqrt 2 / 3 ∧ 1 < muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2) ∨
      (4 * Real.sqrt 2 / 3 < muTilde ∧ ∃ x₂ ∈ Ioo (3 / 4 : ℝ) 1,
        stuartLandauFreqCritMu x₂ = muTilde ∧ stuartLandauFreqCritSigma x₂ < |sigmaTilde|)) :
    (∃! p₀ : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p₀ = 0) ∧
      (∀ p₀ : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p₀ = 0 →
        p₀.1 ^ 2 + p₀.2 ^ 2 < 1 / 2 ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).det ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).trace ∧
        ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p₀ ∧
        ∃ δ > (0 : ℝ), ∀ x : ℝ → ℝ × ℝ,
          IsGlobalForwardODESol (stuartLandauFreqPlanarField muTilde sigmaTilde) univ (x 0) x →
          x 0 ≠ p₀ → ‖x 0 - p₀‖ < δ →
            (∃ t > (0 : ℝ), δ ≤ ‖x t - p₀‖) ∧ ¬ Tendsto x atTop (𝓝 p₀)) ∧
      IsPositivelyInvariant (stuartLandauFreqPlanarField muTilde sigmaTilde)
        (euclideanDisk (1 + 1 / muTilde)) := by
  have htrap : IsPositivelyInvariant (stuartLandauFreqPlanarField muTilde sigmaTilde)
      (euclideanDisk (1 + 1 / muTilde)) := by
    refine euclideanDisk_isPositivelyInvariant_of_dot_nonpos (by positivity) fun p hp ↦ ?_
    rw [show p.1 * (stuartLandauFreqPlanarField muTilde sigmaTilde p).1 +
        p.2 * (stuartLandauFreqPlanarField muTilde sigmaTilde p).2 =
        muTilde * (1 - (p.1 ^ 2 + p.2 ^ 2)) * (p.1 ^ 2 + p.2 ^ 2) - p.1 by
      rw [stuartLandauFreqPlanarField_def]; ring]
    have hR1 : (1 : ℝ) ≤ 1 + 1 / muTilde := by linarith [div_pos one_pos hmu]
    have hr2 : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith
    have hp1 : -p.1 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg (p.1 + 1), sq_nonneg p.2]
    have hR2 : 1 + 2 / muTilde ≤ (1 + 1 / muTilde) ^ 2 := by
      nlinarith [sq_nonneg (1 / muTilde),
        show (1 + 1 / muTilde) ^ 2 = 1 + 2 / muTilde + (1 / muTilde) ^ 2 by ring]
    have h12 : 1 / muTilde ≤ 2 / muTilde := div_le_div_of_nonneg_right (by norm_num) hmu.le
    have hmul : 1 ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) := by
      calc (1 : ℝ) = muTilde * (1 / muTilde) := by field_simp [hmu.ne']
        _ ≤ muTilde * (p.1 ^ 2 + p.2 ^ 2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hmu.le
    nlinarith [le_mul_of_one_le_left (by positivity) hmul]
  by_cases htip : muTilde ≤ 3 * Real.sqrt 3 / (2 * Real.sqrt 2)
  · obtain ⟨hanti, hex, hprop⟩ := stuartLandauFreq_unique_eq_of_le_critMu hmu htip sigmaTilde
    have hell_gt := hblue.elim And.right fun ⟨hgt4, _⟩ ↦
      absurd (htip.trans_lt tip_lt_four_sqrt_two_div_three) (not_lt.mpr hgt4.le)
    refine ⟨hex, fun p₀ hp₀ ↦ ?_, htrap⟩
    have hx_pos := (stuartLandauFreqJacobian_det_on_eq_critCubic hp₀).1
    have hg_eq := (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hx_pos).mp
      ((stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p₀).mp hp₀).1
    have hhalf : p₀.1 ^ 2 + p₀.2 ^ 2 < 1 / 2 := by
      rw [← hanti.lt_iff_gt (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0) hx_pos, hg_eq,
        stuartLandauFreqEllipseSigmaSq_apply]; linarith
    have hdet := (hprop p₀ hp₀).1.mpr fun ⟨hm, hs⟩ ↦ by
      have := (hprop p₀ hp₀).2.1 ⟨hm, hs⟩; linarith
    exact blueRegion_source_tuple p₀ hp₀ hhalf hdet hmu
  · have hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde := not_le.mp htip
    obtain ⟨x₁, x₂, hx₁0, hx₁23, hx₂23, hx₂1, hx₁_eq, hx₂_eq, _⟩ :=
      stuartLandauFreqCritCubic_two_roots_of_gt_critMu hgt
    obtain ⟨hanti1, hmono12, hanti2, hg12, _⟩ :=
      stuartLandauFreqGtTip_branch_mono hgt ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq
    have hmu_x₂ := (stuartLandauFreqCritMu_eq_iff_critCubic hmu (by linarith) hx₂1).mpr hx₂_eq
    have hg2_sig := stuartLandauFreqCritSigma_sq_eq_ellipseSigmaSq ⟨by linarith, hx₂1⟩ hmu_x₂
    have hgx₂_cmp := stuartLandauFreqEllipseSigmaSq_x₂_vs_half ⟨hx₂23, hx₂1⟩ hmu_x₂
    have hcmp2 := stuartLandauFreqCritCubic_root_two_comparisons hmu ⟨hx₂23, hx₂1⟩ hx₂_eq
    have hcmp1 := (stuartLandauFreqCritCubic_root_one_comparisons hmu ⟨hx₁0, hx₁23⟩ hx₁_eq).2
    have hgt2 : stuartLandauFreqEllipseSigmaSq muTilde x₂ < sigmaTilde ^ 2 := by
      rcases hblue with ⟨hle4, hell⟩ | ⟨_, y₂, hy₂, hy₂_mu, hsig_gt⟩
      · have hle_half := stuartLandauFreqEllipseSigmaSq_x₂_le_half_of_le_four
          hmu ⟨hx₂23, hx₂1⟩ hx₂_eq hle4
        linarith
      · have hy₂_eq : y₂ = x₂ := stuartLandauFreqCritMu_strictMonoOn.injOn
          ⟨by linarith [hy₂.1], hy₂.2⟩ ⟨hx₂23.le, hx₂1⟩ (hy₂_mu.trans hmu_x₂.symm)
        rw [← hg2_sig, ← sq_abs sigmaTilde]
        exact (sq_lt_sq₀ (by rw [stuartLandauFreqCritSigma_def]; positivity)
          (abs_nonneg _)).mpr (hy₂_eq ▸ hsig_gt)
    have hbr := stuartLandauFreqEllipseSigmaSq_unique_on_branches (sigmaTilde ^ 2) hmu hx₁0
      (hx₁23.trans hx₂23) hanti1 hmono12 hanti2
    have hlt1 := stuartLandauFreqCritCubic_mul_sq_lt_outside_roots hgt ⟨hx₁0, hx₁23⟩
      ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq
    obtain ⟨r₁, hr₁, hr₁_u⟩ := hbr.1.1 (hg12.trans hgt2)
    obtain ⟨hp_eq, hp_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
      ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hr₁.1.1).mpr hr₁.2)
    have huniq : ∀ q : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde q = 0 →
        q = stuartLandauFreqEqParam muTilde sigmaTilde r₁ := fun q hq ↦ by
      obtain ⟨hq_root, hq_param⟩ :=
        (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde q).mp hq
      set r := q.1 ^ 2 + q.2 ^ 2
      have hgr := (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
        (witchRoot_pos hq_root)).mp hq_root
      rcases lt_trichotomy r x₁ with hlt | rfl | hgt_x1
      · rw [hq_param, hr₁_u r ⟨⟨witchRoot_pos hq_root, hlt⟩, hgr⟩]
      · linarith
      · rcases lt_trichotomy r x₂ with hlt_x2 | rfl | hgt_x2
        · exact absurd hgr (hbr.2.1.2 (Or.inr hgt2.le) r ⟨hgt_x1, hlt_x2⟩)
        · linarith
        · exact absurd hgr (hbr.2.2.2 hgt2 r hgt_x2.le)
    refine ⟨⟨_, hp_eq, huniq⟩, fun p₀ hp₀ ↦ ?_, htrap⟩
    have hpeq := huniq p₀ hp₀
    have hr₁_half : p₀.1 ^ 2 + p₀.2 ^ 2 < 1 / 2 := by
      rw [hpeq, hp_norm]
      rcases lt_or_ge muTilde 2 with hmu2 | hmu2
      · have h12 := hcmp1.2.2.mpr hmu2
        have hg_half : stuartLandauFreqEllipseSigmaSq muTilde (1 / 2) < sigmaTilde ^ 2 := by
          rw [stuartLandauFreqEllipseSigmaSq_apply]
          exact hblue.elim (fun ⟨_, h⟩ ↦ by linarith) (fun ⟨hgt4, _⟩ ↦ by
            linarith [(hgx₂_cmp.2.2.mpr (hcmp2.1.mpr hgt4)).trans hgt2])
        rw [← hr₁.2] at hg_half
        exact (hanti1.lt_iff_gt ⟨by norm_num, h12.le⟩ (Ioo_subset_Ioc_self hr₁.1)).mp hg_half
      · exact hr₁.1.2.trans_le (hmu2.eq_or_lt.elim (fun h ↦ (hcmp1.2.1.mpr h.symm).le)
          (fun h ↦ (hcmp1.1.mpr h).le))
    have hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₀.1 p₀.2).det := by
      rw [(stuartLandauFreqJacobian_det_on_eq_critCubic hp₀).2, hpeq, hp_norm]
      exact div_pos (sub_pos.mpr (hlt1.1 r₁ hr₁.1)) hr₁.1.1
    exact blueRegion_source_tuple p₀ hp₀ hr₁_half hdet hmu

private lemma hopf_local_branch {muTilde : ℝ} (hmu_pos : 0 < muTilde)
    (hmu_lt : muTilde < 4 * Real.sqrt 2 / 3) :
    let σ₀ : ℝ := Real.sqrt (2 - muTilde ^ 2 / 4)
    ∃ (δ₀ : ℝ) (xB : ℝ → ℝ), 0 < δ₀ ∧ xB σ₀ = 1 / 2 ∧ ContinuousAt xB σ₀ ∧
      HasDerivAt xB (-σ₀ / (2 - muTilde ^ 2 / 2)) σ₀ ∧
      ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀), xB s ∈ Icc (19 / 40 : ℝ) (21 / 40) ∧
        xB s * (muTilde ^ 2 * (1 - xB s) ^ 2 + s ^ 2) = 1 := by
  classical
  intro σ₀
  have hmu_sq : muTilde ^ 2 < 32 / 9 :=
    sq_four_sqrt_two_div_three ▸ (sq_lt_sq₀ hmu_pos.le (by positivity)).mpr hmu_lt
  have hσ₀_sq : σ₀ ^ 2 = 2 - muTilde ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hσ₀_gt1 : 1 < σ₀ :=
    (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp (by rw [hσ₀_sq]; linarith)
  let Q : ℝ → ℝ := fun x ↦ 2 + muTilde ^ 2 * x * (x - 3 / 2)
  let F : ℝ → ℝ → ℝ := fun s x ↦ x * (muTilde ^ 2 * (1 - x) ^ 2 + s ^ 2) - 1
  have hF_id : ∀ s x : ℝ, F s x = (x - 1 / 2) * Q x + x * (s ^ 2 - σ₀ ^ 2) := fun s x ↦ by
    dsimp [F, Q]; rw [hσ₀_sq]; ring
  have hQ_low : ∀ x ∈ Icc (19 / 40 : ℝ) (21 / 40), 13 / 150 < Q x := fun x hx ↦ by
    have hmul : x * (3 / 2 - x) ≤ (21 / 40 : ℝ) * (41 / 40) :=
      mul_le_mul hx.2 (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
    have : muTilde ^ 2 * (x * (3 / 2 - x)) < (32 / 9) * ((21 / 40 : ℝ) * (41 / 40)) := by
      nlinarith [sq_nonneg muTilde]
    dsimp [Q]
    linarith [show 2 + muTilde ^ 2 * x * (x - 3 / 2) = 2 - muTilde ^ 2 * (x * (3 / 2 - x)) by ring]
  obtain ⟨δ₀, hδ₀_pos, hs_diff'⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun s : ℝ ↦ s ^ 2 - σ₀ ^ 2) σ₀) (1 / 1000) (by norm_num)
  have hs_diff : ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀), |s ^ 2 - σ₀ ^ 2| < 1 / 1000 := fun s hs ↦ by
    simpa only [Real.dist_eq, sub_self, sub_zero] using
      hs_diff' (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hF_mono : ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀),
      StrictMonoOn (F s) (Icc (19 / 40 : ℝ) (21 / 40)) := fun s hs ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (show Continuous (F s) by dsimp [F]; fun_prop).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hderiv : HasDerivAt (F s) (muTilde ^ 2 * (1 - x) * (1 - 3 * x) + s ^ 2) x :=
      (((hasDerivAt_id x).mul (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow
        2).const_mul (muTilde ^ 2)).add_const (s ^ 2))).sub_const 1).congr_deriv (by simp; ring)
    rw [hderiv.deriv]
    have hmul : (1 - x) * (3 * x - 1) ≤ (21 / 40 : ℝ) * (23 / 40) :=
      mul_le_mul (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num)
    have hs_b := (abs_lt.mp (hs_diff s hs)).1
    have hsub : muTilde ^ 2 * ((1 - x) * (3 * x - 1) + 1 / 4) <
        (32 / 9) * ((21 / 40 : ℝ) * (23 / 40) + 1 / 4) := by nlinarith [sq_nonneg muTilde]
    linarith [hσ₀_sq, show muTilde ^ 2 * (1 - x) * (1 - 3 * x) + s ^ 2 =
      (2 - muTilde ^ 2 * ((1 - x) * (3 * x - 1) + 1 / 4)) + (s ^ 2 - σ₀ ^ 2) by rw [hσ₀_sq]; ring]
  have hex_x : ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀),
      ∃ x ∈ Icc (19 / 40 : ℝ) (21 / 40), F s x = 0 := fun s hs ↦ by
    have hsd := abs_lt.mp (hs_diff s hs)
    have hfa : F s (19 / 40) < 0 := by
      rw [hF_id]; nlinarith [hQ_low (19 / 40) ⟨le_rfl, by norm_num⟩]
    have hfb : 0 < F s (21 / 40) := by
      rw [hF_id]; nlinarith [hQ_low (21 / 40) ⟨by norm_num, le_rfl⟩]
    exact intermediate_value_Icc (by norm_num)
      (show Continuous (F s) by dsimp [F]; fun_prop).continuousOn ⟨hfa.le, hfb.le⟩
  let xB : ℝ → ℝ := fun s ↦
    if h : s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀) then Classical.choose (hex_x s h) else 1 / 2
  have hxB_spec : ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀),
      xB s ∈ Icc (19 / 40 : ℝ) (21 / 40) ∧ F s (xB s) = 0 := fun s hs ↦ by
    dsimp only [xB]; split_ifs; exact Classical.choose_spec (hex_x s hs)
  have hσ₀_in : σ₀ ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀) := ⟨by linarith, by linarith⟩
  have hxB_at : xB σ₀ = 1 / 2 :=
    (hF_mono σ₀ hσ₀_in).injOn (hxB_spec σ₀ hσ₀_in).1 ⟨by norm_num, by norm_num⟩
      ((hxB_spec σ₀ hσ₀_in).2.trans (by dsimp [F]; rw [hσ₀_sq]; ring))
  have hxB_cont : ContinuousAt xB σ₀ := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (g := fun s : ℝ ↦ (150 / 13 : ℝ) * |s ^ 2 - σ₀ ^ 2|)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [Ioo_mem_nhds hσ₀_in.1 hσ₀_in.2] with s hs
      have hsp := hxB_spec s hs
      have hQ : 13 / 150 < Q (xB s) := hQ_low (xB s) hsp.1
      have hFeq : (xB s - 1 / 2) * Q (xB s) = -xB s * (s ^ 2 - σ₀ ^ 2) := by
        linarith [hsp.2, hF_id s (xB s)]
      have hdiv : xB s - 1 / 2 = -(xB s * (s ^ 2 - σ₀ ^ 2)) / Q (xB s) := by
        field_simp [(by linarith : 0 < Q (xB s)).ne']; linarith
      have hxabs : |xB s| = xB s := abs_of_pos (by linarith [hsp.1.1])
      have hQabs : |Q (xB s)| = Q (xB s) := abs_of_pos (by linarith [hQ])
      rw [hxB_at, Real.norm_eq_abs, hdiv, abs_div, abs_neg, abs_mul, hxabs, hQabs,
        div_le_iff₀ (by linarith [hQ])]
      have hx_le1 : xB s ≤ 1 := by linarith [hsp.1.2]
      nlinarith [abs_nonneg (s ^ 2 - σ₀ ^ 2), hQ]
    · have hcont : Continuous (fun s : ℝ ↦ (150 / 13 : ℝ) * |s ^ 2 - σ₀ ^ 2|) := by fun_prop
      simpa using (hcont.continuousAt (x := σ₀)).tendsto
  have hxB_deriv : HasDerivAt xB (-σ₀ / (2 - muTilde ^ 2 / 2)) σ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_eq : slope xB σ₀ =ᶠ[𝓝[≠] σ₀] fun s ↦ -(xB s * (s + σ₀)) / Q (xB s) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hσ₀_in.1 hσ₀_in.2),
        self_mem_nhdsWithin] with s hs hsne
      have hsp := hxB_spec s hs
      have hQ_ne : Q (xB s) ≠ 0 := (by linarith [hQ_low (xB s) hsp.1] : 0 < Q (xB s)).ne'
      have hFeq : (xB s - 1 / 2) * Q (xB s) = -xB s * ((s - σ₀) * (s + σ₀)) := by
        linarith [hsp.2, hF_id s (xB s), show s ^ 2 - σ₀ ^ 2 = (s - σ₀) * (s + σ₀) by ring]
      rw [slope_def_field, hxB_at]; field_simp [sub_ne_zero.mpr hsne, hQ_ne]; linarith
    have hlim : Tendsto (fun s ↦ -(xB s * (s + σ₀)) / Q (xB s)) (𝓝[≠] σ₀)
        (𝓝 (-(1 / 2 * (σ₀ + σ₀)) / Q (1 / 2))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : ContinuousAt (fun s ↦ -(xB s * (s + σ₀)) / Q (xB s)) σ₀ :=
        ((hxB_cont.mul (continuousAt_id.add continuousAt_const)).neg).div
          ((by dsimp [Q]; fun_prop : Continuous Q).continuousAt.comp hxB_cont)
          (by rw [hxB_at]; dsimp [Q]; linarith)
      simpa only [hxB_at] using hc.tendsto
    refine (hlim.congr' hslope_eq.symm).trans_eq ?_; congr 1; dsimp [Q]; ring
  exact ⟨δ₀, xB, hδ₀_pos, hxB_at, hxB_cont, hxB_deriv, fun s hs ↦
    ⟨(hxB_spec s hs).1, sub_eq_zero.mp (hxB_spec s hs).2⟩⟩

/-- **Section 4.1.3 Hopf crossing (`0 < μ̃ < 4√2 / 3`)** across `σ₀ = √(2 - μ̃^2/4)`. -/
theorem stuartLandauFreq_hopf_crossing {muTilde : ℝ} (hmu_pos : 0 < muTilde)
    (hmu_lt : muTilde < 4 * Real.sqrt 2 / 3) :
    let σ₀ : ℝ := Real.sqrt (2 - muTilde ^ 2 / 4)
    1 < σ₀ ∧ stuartLandauFreqTraceEllipse muTilde σ₀ ∧
      ∃ (δ : ℝ) (p : ℝ → ℝ × ℝ), 0 < δ ∧
        p σ₀ = stuartLandauFreqEqParam muTilde σ₀ (1 / 2) ∧
        (∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ), stuartLandauFreqPlanarField muTilde s (p s) = 0) ∧
        ContinuousAt p σ₀ ∧
        let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
          fun s ↦ stuartLandauFreqJacobian muTilde s (p s).1 (p s).2
        (M σ₀).trace = 0 ∧ 0 < (M σ₀).det ∧ (M σ₀).det = 2 - muTilde ^ 2 / 2 ∧
        (∀ μ : ℂ, ((M σ₀).map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = ⟨0, Real.sqrt (M σ₀).det⟩ ∨ μ = ⟨0, -Real.sqrt (M σ₀).det⟩) ∧
        let d : ℝ := 4 * muTilde * σ₀ / (2 - muTilde ^ 2 / 2)
        0 < d ∧ HasDerivAt (fun s ↦ (M s).trace) d σ₀ ∧
        (∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ), (M s).trace ^ 2 < 4 * (M s).det ∧
          let ω : ℝ := Real.sqrt ((M s).det - (M s).trace ^ 2 / 4)
          0 < ω ∧ ∀ μ : ℂ, ((M s).map Complex.ofReal).charpoly.eval μ = 0 ↔
            μ = ⟨(M s).trace / 2, ω⟩ ∨ μ = ⟨(M s).trace / 2, -ω⟩) ∧
        (∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ) \ {σ₀}, 0 < (s - σ₀) * d * (M s).trace) ∧
        (∀ s ∈ Ioo (σ₀ - δ) σ₀,
          IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde s) (p s)) ∧
        (∀ s ∈ Ioo σ₀ (σ₀ + δ),
          ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde s) (p s)) := by
  classical
  intro σ₀
  have hmu_sq : muTilde ^ 2 < 32 / 9 :=
    sq_four_sqrt_two_div_three ▸ (sq_lt_sq₀ hmu_pos.le (by positivity)).mpr hmu_lt
  have hσ₀_sq : σ₀ ^ 2 = 2 - muTilde ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hσ₀_gt1 : 1 < σ₀ :=
    (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp (by rw [hσ₀_sq]; linarith)
  have hD₀_pos : 0 < 2 - muTilde ^ 2 / 2 := by linarith
  obtain ⟨δ₀, xB, hδ₀_pos, hxB_at, hxB_cont, hxB_deriv, hxB_spec⟩ :=
    hopf_local_branch hmu_pos hmu_lt
  have hσ₀_in : σ₀ ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀) := ⟨by linarith, by linarith⟩
  let p : ℝ → ℝ × ℝ := fun s ↦ stuartLandauFreqEqParam muTilde s (xB s)
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ stuartLandauFreqJacobian muTilde s (p s).1 (p s).2
  have hp_eq : ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀), stuartLandauFreqPlanarField muTilde s (p s) = 0 ∧
      (p s).1 ^ 2 + (p s).2 ^ 2 = xB s := fun s hs ↦
    stuartLandauFreqEqParam_is_eq_of_ellipse (hxB_spec s hs).2
  have hp_cont : ContinuousAt p σ₀ := by
    have hden_ne : muTilde ^ 2 * (1 - xB σ₀) ^ 2 + σ₀ ^ 2 ≠ 0 := by rw [hxB_at, hσ₀_sq]; linarith
    have hden_cont : ContinuousAt (fun s ↦ muTilde ^ 2 * (1 - xB s) ^ 2 + s ^ 2) σ₀ :=
      (continuousAt_const.mul ((continuousAt_const.sub hxB_cont).pow 2)).add (continuousAt_id.pow 2)
    exact ((continuousAt_const.mul (continuousAt_const.sub hxB_cont)).div hden_cont
      hden_ne).prodMk (continuousAt_id.neg.div hden_cont hden_ne)
  have hM_cont : ContinuousAt M σ₀ := continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
    have h1 := continuousAt_fst.comp hp_cont; have h2 := continuousAt_snd.comp hp_cont
    dsimp only [M]; simp_rw [stuartLandauFreqJacobian_def]; dsimp only [Matrix.of_apply]
    split_ifs <;> fun_prop
  let d : ℝ := 4 * muTilde * σ₀ / (2 - muTilde ^ 2 / 2)
  have hd_pos : 0 < d := by positivity
  have htr_eq : ∀ s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀),
      (M s).trace = 2 * muTilde * (1 - 2 * xB s) := fun s hs ↦ by
    dsimp [M]; rw [stuartLandauFreqJacobian_trace, (hp_eq s hs).2]
  have htr_deriv : HasDerivAt (fun s ↦ (M s).trace) d σ₀ :=
    (((hasDerivAt_const σ₀ (1 : ℝ)).sub (hxB_deriv.const_mul 2)).const_mul
      (2 * muTilde)).congr_deriv (by dsimp [d]; ring) |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hσ₀_in.1 hσ₀_in.2) fun s hs ↦ htr_eq s hs)
  have hM_tr0 : (M σ₀).trace = 0 := by rw [htr_eq σ₀ hσ₀_in, hxB_at]; ring
  have hM_det0 : (M σ₀).det = 2 - muTilde ^ 2 / 2 := by
    dsimp [M]; rw [stuartLandauFreqJacobian_det_on_eq (hp_eq σ₀ hσ₀_in).1, (hp_eq σ₀ hσ₀_in).2,
      hxB_at]; ring
  have hpure := charpoly_finTwo_purelyImaginary_of_trace_zero hM_tr0 (hM_det0 ▸ hD₀_pos)
  obtain ⟨δ₁, hδ₁, _, _, _, hspec, hsign⟩ := planar_hopf_eigenvalue_crossing hM_tr0
    (hM_det0 ▸ hD₀_pos) hM_cont htr_deriv hd_pos.ne'
  let f_shift : ℝ → ℝ × ℝ → ℝ × ℝ := fun s w ↦
    if s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀) then stuartLandauFreqPlanarField muTilde s (p s + w) else 0
  let M_shift : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    if s ∈ Ioo (σ₀ - δ₀) (σ₀ + δ₀) then M s else 0
  have hM_shift_at : M_shift σ₀ = M σ₀ := ite_eq_left_iff.mpr fun hn ↦ absurd hσ₀_in hn
  have hf_shift_0 : ∀ s, f_shift s 0 = 0 := fun s ↦ by
    dsimp [f_shift]; split_ifs with hs; exacts [by rw [add_zero]; exact (hp_eq s hs).1, rfl]
  have hf_shift_c1 : ∀ s, ContDiffAt ℝ 1 (f_shift s) 0 := fun s ↦ by
    dsimp [f_shift]; split_ifs
    · exact ((contDiff_stuartLandauFreqPlanarField muTilde s).of_le le_top).contDiffAt.comp 0
        (contDiff_const.add contDiff_id).contDiffAt
    · exact contDiffAt_const
  have hf_shift_deriv : ∀ s, HasFDerivAt (f_shift s) (prodMatrixCLM (M_shift s)) 0 := fun s ↦ by
    dsimp [f_shift, M_shift]; split_ifs
    · have hg := hasFDerivAt_stuartLandauFreqPlanarField muTilde s (p s + 0)
      exact (hg.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ)).const_add (p s))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [M, prodMatrixCLM_apply])
    · rw [show prodMatrixCLM (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 from
        ContinuousLinearMap.ext fun _ ↦ by simp]; exact hasFDerivAt_const 0 0
  have hev_eq : M_shift =ᶠ[𝓝 σ₀] M := Filter.eventually_of_mem
    (Ioo_mem_nhds hσ₀_in.1 hσ₀_in.2) fun s hs ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hs hn
  obtain ⟨δ₂, hδ₂, hsw⟩ := planar_hopf_stability_switch hf_shift_0 hf_shift_c1 hf_shift_deriv
    (hM_shift_at ▸ hM_tr0) (hM_shift_at ▸ hM_det0 ▸ hD₀_pos) (hM_cont.congr hev_eq.symm)
    (htr_deriv.congr_of_eventuallyEq (hev_eq.mono fun s hs ↦ congrArg Matrix.trace hs)) hd_pos.ne'
  let δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hδ₀_pos (lt_min hδ₁ hδ₂)
  have hδ0 : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hfeq : ∀ s ∈ Ioo (σ₀ - δ) (σ₀ + δ),
      f_shift s = fun w ↦ stuartLandauFreqPlanarField muTilde s (p s + w) := fun s hs ↦
    funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by linarith [hs.1], by linarith [hs.2]⟩ hn
  refine ⟨hσ₀_gt1, by rw [stuartLandauFreqTraceEllipse_iff, hσ₀_sq]; ring, δ, p, hδ,
    by dsimp [p]; rw [hxB_at], fun s hs ↦ (hp_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1,
    hp_cont, hM_tr0, hM_det0 ▸ hD₀_pos, hM_det0, hpure.2, hd_pos, htr_deriv,
    fun s hs ↦ hspec s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun s ⟨hs, hsne⟩ ↦ hsign s ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hsne⟩,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hs_in : s ∈ Ioo (σ₀ - δ) (σ₀ + δ) := ⟨hs.1, by linarith [hs.2, hδ]⟩
    simpa [hfeq s hs_in, isLocallyAsymptoticallyStable_translate_iff] using
      (hsw s ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩).1
        (mul_neg_of_neg_of_pos (sub_neg.mpr hs.2) hd_pos)
  · have hs_in : s ∈ Ioo (σ₀ - δ) (σ₀ + δ) := ⟨by linarith [hs.1, hδ], hs.2⟩
    simpa [hfeq s hs_in, isLyapunovStable_translate_iff] using
      (hsw s ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩).2
        (mul_pos (sub_pos.mpr hs.1) hd_pos)

/-- **Section 4.1.3 saddle-node crossing (`μ̃ > 4√2 / 3`)**. -/
theorem stuartLandauFreq_saddleNode_crossing {muTilde : ℝ}
    (hmu_gt : 4 * Real.sqrt 2 / 3 < muTilde) :
    ∃ x₂ ∈ Ioo (3 / 4 : ℝ) 1, stuartLandauFreqCritMu x₂ = muTilde ∧
      let σ₀ : ℝ := stuartLandauFreqCritSigma x₂
      1 < σ₀ ∧
      (let p₀ := stuartLandauFreqEqParam muTilde σ₀ x₂
       stuartLandauFreqPlanarField muTilde σ₀ p₀ = 0 ∧ p₀.1 ^ 2 + p₀.2 ^ 2 = x₂ ∧
         (stuartLandauFreqJacobian muTilde σ₀ p₀.1 p₀.2).det = 0 ∧
         (stuartLandauFreqJacobian muTilde σ₀ p₀.1 p₀.2).trace < 0) ∧
      (∀ sigmaTilde : ℝ, |sigmaTilde| < σ₀ →
        ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
          x₂ < p.1 ^ 2 + p.2 ^ 2 ∧
          0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ∧
          (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ∧
          IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p) ∧
      (∀ sigmaTilde : ℝ, σ₀ < |sigmaTilde| →
        ∀ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 →
          ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p) := by
  have hgt_tip : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde :=
    tip_lt_four_sqrt_two_div_three.trans hmu_gt
  have hmu_pos : 0 < muTilde := lt_trans (by positivity) hgt_tip
  obtain ⟨x₁, x₂, hx₁0, hx₁23, hx₂23, hx₂1, hx₁_eq, hx₂_eq, _⟩ :=
    stuartLandauFreqCritCubic_two_roots_of_gt_critMu hgt_tip
  have hx₂_gt34 : 3 / 4 < x₂ :=
    (stuartLandauFreqCritCubic_root_two_comparisons hmu_pos ⟨hx₂23, hx₂1⟩ hx₂_eq).1.mpr hmu_gt
  have hmu_x₂ := (stuartLandauFreqCritMu_eq_iff_critCubic hmu_pos (by linarith) hx₂1).mpr hx₂_eq
  have hg2_sig := stuartLandauFreqCritSigma_sq_eq_ellipseSigmaSq ⟨by linarith, hx₂1⟩ hmu_x₂
  have hσ₀_gt1 : 1 < stuartLandauFreqCritSigma x₂ := by
    rw [stuartLandauFreqCritSigma_def]; refine Real.lt_sqrt_of_sq_lt ?_
    rw [one_pow, lt_div_iff₀ (by positivity : 0 < 2 * x₂ ^ 2)]
    nlinarith [show 3 * x₂ - 1 - 2 * x₂ ^ 2 = (2 * x₂ - 1) * (1 - x₂) by ring]
  have hcr := stuartLandauFreqCritCurve_eq_det_zero_trace (x := x₂) ⟨by linarith, hx₂1⟩ (Or.inl rfl)
  rw [hmu_x₂] at hcr
  refine ⟨x₂, ⟨hx₂_gt34, hx₂1⟩, hmu_x₂, hσ₀_gt1,
    ⟨hcr.2.1, hcr.2.2.1, hcr.2.2.2.2.2.1, hcr.2.2.2.2.2.2.mpr (by linarith)⟩, fun σ hσ ↦ ?_,
    fun σ hσ p hp ↦ (stuartLandauFreq_blueRegion_trapping hmu_pos
      (Or.inr ⟨hmu_gt, x₂, ⟨hx₂_gt34, hx₂1⟩, hmu_x₂, hσ⟩)).2.1 p hp |>.2.2.2.1⟩
  have hlt2 : σ ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂ := by
    rw [← hg2_sig, ← sq_abs σ]
    exact (sq_lt_sq₀ (abs_nonneg σ) (zero_lt_one.trans hσ₀_gt1).le).mpr hσ
  exact stuartLandauFreqLargeBranch_las_of_lt_g_x2
    hgt_tip ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq hlt2

end Papers.arxiv_2602_12434

end
