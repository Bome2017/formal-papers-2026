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

public import Papers.arxiv_2602_12434.PitchforkJumpAndSingularity

/-!
# Complete Sink Classification, Regime Analysis, and Source Discrepancies for Pitchfork Networks

Continuation of `Papers.arxiv_2602_12434.PitchforkJumpAndSingularity` completing the global
sink and equilibrium-stability classification of `pitchforkTwoCellField` for all `μ > 0`,
`lam > 0`, verifying the five parameter regimes of Appendix A, and formalizing sharp repaired
statements and concrete witnesses for three statement discrepancies in `arXiv:2602.12434v1`.

## Main declarations

* **Odd symmetry & critical saddle-node instability**: `pitchforkTwoCellField_neg`,
  `isLyapunovStable_pitchforkTwoCellField_neg_iff`,
  `isLocallyAsymptoticallyStable_pitchforkTwoCellField_neg_iff`,
  `not_isLyapunovStable_pitchforkTwoCellField_critical_saddleNode`.
* **Complete sink classification (`μ > 0`, `lam > 0`)**:
  `pitchforkTwoCell_sinks_of_sum_nonpos`, `pitchforkTwoCell_sinks_of_lt_critical`,
  `pitchforkTwoCell_sinks_of_offCritical_single`, `pitchforkTwoCell_sinks_of_critical`,
  `pitchforkTwoCell_sinks_of_gt_critical`, `pitchforkTwoCell_four_sinks_of_gt_critical`,
  `pitchforkTwoCell_equilibrium_stability_of_mu_pos`, `pitchforkTwoCell_sink_dichotomy`.
* **Appendix A regime corollaries**: `pitchforkTwoCell_regime_eps_zero`,
  `pitchforkCritical_eps_between_unique`, `pitchforkTwoCell_regime_eps_between`,
  `pitchforkTwoCell_regime_eps_eq_lam`, `pitchforkTwoCell_regime_eps_gt_lam`,
  `pitchforkTwoCell_regime_eps_neg`.
* **Source discrepancies (`arXiv:2602.12434v1`)**:
  `pitchforkTwoCell_line305_witness_eps_between`,
  `pitchforkTwoCell_line324_witness_eps_gt_lam`,
  `pitchforkTwoCell_line305_witness_eps_zero`,
  `pitchforkTwoCell_line305_witness_eps_neg`,
  `pitchforkPosCubic_eval_neg_of_root`, `pitchforkLine1306_largest_root_pos_las`,
  `pitchforkLine1306_typo_witness`, `pitchforkCubicPoly_caption_case_a`,
  `pitchforkCubicPoly_caption_case_b`, `pitchforkCubicPoly_caption_case_c`.

## Source correspondence & errata

- `main.tex`: Section 3.3 (`\label{sec:system1_jump}`, lines 305
  and 324) and Appendix A (`\label{AppA}`, lines 1261--1319).
- `Figures/TikzFigures/cubic_poly.tex`: line 74 caption.
- Source discrepancies verified with compiling counterexamples (`arXiv:2602.12434v1`):
  1. `main.tex:305,324`: four sinks exist precisely when `0 < μ + ε` and
     `3 √3 lam μ^{1/2} < 2 (μ + ε)^{3/2}`, not solely for `0 < ε < lam` and `0 < μ < μ₁*(ε)`;
     four sinks also occur for `0 < ε < lam` with `μ > μ₂*(ε)`, for `ε = lam` with `μ ≠ lam / 2`,
     for all `μ > 0` when `ε > lam` (directly refuting line 324), for `ε = 0` with
     `μ > (3√3/2) lam`, and for `ε < 0` with `μ > μ*(ε)`.
  2. `main.tex:1306`: in the three-root regime, `p₊(-φ₃) = -2 lam √μ < 0` for any root `φ₃` of
     `p₊`, so `(√μ, -φ₃)` is not an equilibrium; the fourth sink at `x = √μ` is `(√μ, +φ₃)`.
  3. `Figures/TikzFigures/cubic_poly.tex:74`: at `(λ, ε, μ) = (1, 4/5, 3/2)` (case `(c)`),
     `μ₂*(ε) < μ` rather than `μ < μ₂*(ε)`, and `p₊, p₋` each have three roots.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Odd Symmetry and Critical Saddle-Node Instability -/

section SymmetryAndSaddleNode

private def pitchforkNegEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) (-ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (fun _ ↦ neg_neg _) (fun _ ↦ neg_neg _)

@[simp]
private lemma pitchforkNegEquiv_apply (p : ℝ × ℝ) : pitchforkNegEquiv p = -p := rfl

@[simp]
private lemma pitchforkNegEquiv_symm_apply (p : ℝ × ℝ) : pitchforkNegEquiv.symm p = -p := rfl

/-- Odd inversion symmetry of `pitchforkTwoCellField`: `pitchforkTwoCellField μ ε lam (-p) =
-pitchforkTwoCellField μ ε lam p`. -/
theorem pitchforkTwoCellField_neg (μ ε lam : ℝ) (p : ℝ × ℝ) :
    pitchforkTwoCellField μ ε lam (-p) = -pitchforkTwoCellField μ ε lam p := by
  rcases p with ⟨x, y⟩
  change pitchforkTwoCellField μ ε lam (-x, -y) = -pitchforkTwoCellField μ ε lam (x, y)
  simp only [pitchforkTwoCellField_apply, Prod.neg_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Odd symmetry `(x, y) ↔ (-x, -y)` preserves Lyapunov stability of `pitchforkTwoCellField`. -/
theorem isLyapunovStable_pitchforkTwoCellField_neg_iff (μ ε lam x y : ℝ) :
    IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-x, -y) ↔
      IsLyapunovStable (pitchforkTwoCellField μ ε lam) (x, y) := by
  have hconj := isLyapunovStable_conj_iff pitchforkNegEquiv (pitchforkTwoCellField μ ε lam) (x, y)
  have hfun : (fun q ↦ pitchforkNegEquiv (pitchforkTwoCellField μ ε lam
      (pitchforkNegEquiv.symm q))) = pitchforkTwoCellField μ ε lam := by
    ext1 q
    simp only [pitchforkNegEquiv_symm_apply, pitchforkNegEquiv_apply, pitchforkTwoCellField_neg,
      neg_neg]
  rw [hfun] at hconj
  simpa using hconj

/-- Odd symmetry `(x, y) ↔ (-x, -y)` preserves local asymptotic stability of
`pitchforkTwoCellField`. -/
theorem isLocallyAsymptoticallyStable_pitchforkTwoCellField_neg_iff (μ ε lam x y : ℝ) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (-x, -y) ↔
      IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (x, y) := by
  have hconj := isLocallyAsymptoticallyStable_conj_iff pitchforkNegEquiv
    (pitchforkTwoCellField μ ε lam) (x, y)
  have hfun : (fun q ↦ pitchforkNegEquiv (pitchforkTwoCellField μ ε lam
      (pitchforkNegEquiv.symm q))) = pitchforkTwoCellField μ ε lam := by
    ext1 q
    simp only [pitchforkNegEquiv_symm_apply, pitchforkNegEquiv_apply, pitchforkTwoCellField_neg,
      neg_neg]
  rw [hfun] at hconj
  simpa using hconj

private lemma pitchforkPosCubic_factor_of_critical {μ ε lam : ℝ} (hsum : 0 < μ + ε)
    (hcrit : pitchforkCriticalEq μ ε lam) (y : ℝ) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    (pitchforkPosCubic μ ε lam).eval y = -(y - ymax) ^ 2 * (y + 2 * ymax) := by
  intro ymax
  have htwo := (pitchforkPosCubic_two_roots_of_critical hsum hcrit).2.1 ymax
  have hymax_eval : (pitchforkPosCubic μ ε lam).eval ymax = 0 := htwo.mpr (Or.inr rfl)
  rw [pitchforkPosCubic_eval] at hymax_eval ⊢
  have hy_sq : ymax ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
  have hlam_eq : lam * Real.sqrt μ = 2 * ymax ^ 3 := by
    rw [show μ + ε = 3 * ymax ^ 2 by linarith] at hymax_eval
    linarith
  rw [hlam_eq, show μ + ε = 3 * ymax ^ 2 by linarith]
  ring

private lemma fst_eq_sqrt_of_isGlobalForwardODESol {μ ε lam y₀ : ℝ} (hμ : 0 < μ)
    {z : ℝ → ℝ × ℝ} (hz : IsGlobalForwardODESol (pitchforkTwoCellField μ ε lam) univ
      (Real.sqrt μ, y₀) z) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 = Real.sqrt μ := by
  have h1 := fst_eq_pitchforkCellOneSol_of_isGlobalForwardODESol hz ht
  have hconst_sol : IsGlobalForwardODESol (pitchforkCellOneField μ) univ (Real.sqrt μ)
      (fun _ : ℝ ↦ Real.sqrt μ) := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
    have hzero : (0 : ℝ) = pitchforkCellOneField μ (Real.sqrt μ) := by
      rw [pitchforkCellOneField_apply, show μ * Real.sqrt μ - Real.sqrt μ ^ 3 =
        Real.sqrt μ * (μ - Real.sqrt μ ^ 2) by ring, Real.sq_sqrt hμ.le, sub_self, mul_zero]
    exact hzero ▸ hasDerivWithinAt_const s (Ici 0) (Real.sqrt μ)
  have h2 := eq_pitchforkCellOneSol_of_isGlobalForwardODESol hconst_sol ht
  exact h1.trans h2.symm

/-- On the saddle-node critical curve (`0 < μ`, `0 < μ + ε`, `pitchforkCriticalEq μ ε lam`), both
coalescent equilibria `(±√μ, ±√((μ + ε) / 3))` fail Lyapunov stability. -/
theorem not_isLyapunovStable_pitchforkTwoCellField_critical_saddleNode {μ ε lam : ℝ}
    (hμ : 0 < μ) (hsum : 0 < μ + ε) (hcrit : pitchforkCriticalEq μ ε lam) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, ymax) ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -ymax) := by
  intro ymax
  suffices hpos : ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, ymax) from
    ⟨hpos, fun hneg ↦ hpos ((isLyapunovStable_pitchforkTwoCellField_neg_iff
      μ ε lam (Real.sqrt μ) ymax).mp hneg)⟩
  intro hstab
  have hy_pos : 0 < ymax := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ, hδ, hglobal⟩ := hstab.norm_lt_of_global hy_pos
  let η : ℝ := min (δ / 2) (ymax / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hy_pos)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη_le_half : η ≤ ymax / 2 := min_le_right _ _
  let y₀ : ℝ := ymax - η
  have hy₀_lt : y₀ < ymax := by linarith
  have hy₀_pos : 0 < y₀ := by linarith
  obtain ⟨z, hz_sol, _, _⟩ :=
    existsUnique_globalForwardODESol_pitchforkTwoCellField μ ε lam (Real.sqrt μ) y₀
  have hinit_norm : ‖z 0 - (Real.sqrt μ, ymax)‖ < δ := by
    rw [hz_sol.apply_zero, show (Real.sqrt μ, y₀) - (Real.sqrt μ, ymax) = (0, -η) by
      ext <;> simp [y₀], Prod.norm_def]
    simp only [norm_zero, norm_neg, Real.norm_eq_abs, abs_of_pos hη_pos, max_eq_right hη_pos.le]
    exact hη_lt_δ
  have hbound : ∀ t : ℝ, 0 ≤ t → 0 < (z t).2 ∧ (z t).2 < 2 * ymax := fun t ht ↦ by
    have h2 : |(z t).2 - ymax| < ymax :=
      (le_max_right _ _).trans_lt (hglobal z (by rw [hz_sol.apply_zero]; exact hz_sol)
        hinit_norm t ht)
    rw [abs_sub_lt_iff] at h2
    exact ⟨by linarith, by linarith⟩
  let y : ℝ → ℝ := fun t ↦ (z t).2
  have hy_cont : ContinuousOn y (Ici 0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).continuous.comp_continuousOn hz_sol.continuousOn
  have hy_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt y (-(y t - ymax) ^ 2 * (y t + 2 * ymax)) t := fun t ht ↦ by
    have hfst := fst_eq_sqrt_of_isGlobalForwardODESol hμ hz_sol ht.le
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hz_sol.hasDerivAt ht)).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_snd', pitchforkTwoCellField_def, hfst]
    rw [show (μ + ε) * y t - y t ^ 3 - lam * Real.sqrt μ =
      (pitchforkPosCubic μ ε lam).eval (y t) from (pitchforkPosCubic_eval μ ε lam (y t)).symm]
    exact pitchforkPosCubic_factor_of_critical hsum hcrit (y t)
  have hy_le : ∀ t : ℝ, 0 ≤ t → y t ≤ y₀ := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [y, hz_sol.apply_zero]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ -(y s - ymax) ^ 2 *
        (y s + 2 * ymax)) ht_pos (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1)
      have hc0 := (hbound c hc.1.le).1
      have hnonpos : -(y c - ymax) ^ 2 * (y c + 2 * ymax) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
      rw [sub_zero] at hslope
      have hy0_eq : y 0 = y₀ := by simp [y, hz_sol.apply_zero]
      have hle0 : y t - y₀ ≤ 0 := by
        rw [← hy0_eq]; linarith [(div_le_iff₀ ht_pos).mp (hslope ▸ hnonpos)]
      linarith
  let m : ℝ := η ^ 2 * (2 * ymax); have hm_pos : 0 < m := by positivity
  let T : ℝ := ymax / m + 1; have hT_pos : 0 < T := by positivity
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (fun s ↦ -(y s - ymax) ^ 2 *
      (y s + 2 * ymax)) hT_pos (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1)
  have hcm := hbound c hc.1.le; have hcle := hy_le c hc.1.le
  have hsq_ge : η ^ 2 ≤ (y c - ymax) ^ 2 := by
    have hsq := pow_le_pow_left₀ hη_pos.le (show η ≤ ymax - y c by dsimp [y₀] at hcle; linarith) 2
    linarith [show (ymax - y c) ^ 2 = (y c - ymax) ^ 2 by ring]
  have hprod_ge : m ≤ (y c - ymax) ^ 2 * (y c + 2 * ymax) := by
    have h1 : m ≤ η ^ 2 * (y c + 2 * ymax) := by dsimp [m]; nlinarith [sq_pos_of_pos hη_pos, hcm.1]
    exact h1.trans (mul_le_mul_of_nonneg_right hsq_ge (by linarith [hcm.1]))
  rw [sub_zero] at hslope
  have hderiv_le : (y T - y 0) / T ≤ -m := by linarith
  have hy0_eq : y 0 = y₀ := by simp [y, hz_sol.apply_zero]
  have hmul_le : y T - y₀ ≤ -T * m := by
    rw [← hy0_eq]; linarith [(div_le_iff₀ hT_pos).mp hderiv_le]
  have hTm : T * m = ymax + m := by dsimp [T]; field_simp [hm_pos.ne']
  have hyT_gt : 0 < y T := (hbound T hT_pos.le).1
  dsimp [y₀] at hmul_le; linarith

end SymmetryAndSaddleNode

/-! ### 2. Complete Sink Classification and Exact Equilibrium Stability (`μ > 0`, `lam > 0`) -/

section SinkClassification

private lemma pitchforkTwoCell_las_cases {μ ε lam : ℝ} (hμ : 0 < μ) {p : ℝ × ℝ}
    (hp : IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) :
    (p.1 = Real.sqrt μ ∧ (pitchforkPosCubic μ ε lam).eval p.2 = 0) ∨
    (p.1 = -Real.sqrt μ ∧ (pitchforkPosCubic μ ε lam).eval (-p.2) = 0) := by
  rcases p with ⟨x, y⟩
  have heq : pitchforkTwoCellField μ ε lam (x, y) = 0 := hp.apply_eq_zero
  rw [pitchforkTwoCellField_eq_zero_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨_, (⟨rfl, hy⟩ | ⟨rfl, hy⟩)⟩
  · exact absurd hp.isLyapunovStable
      (not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y)
  · exact Or.inl ⟨rfl, hy⟩
  · right; refine ⟨rfl, ?_⟩
    have hneg := pitchforkNegCubic_eval_neg μ ε lam (-y)
    rw [neg_neg] at hneg
    linarith

private lemma pitchforkTwoCell_las_pos_root {μ ε lam y : ℝ} (hμ : 0 < μ)
    (hy : (pitchforkPosCubic μ ε lam).eval y = 0) (heig : μ + ε - 3 * y ^ 2 < 0) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, y) :=
  isLocallyAsymptoticallyStable_pitchforkTwoCellField_nonzero_of_eig_neg hμ
    ((pitchforkTwoCellField_eq_zero_iff μ ε lam (Real.sqrt μ) y).mpr
      (Or.inr ⟨hμ, Or.inl ⟨rfl, hy⟩⟩))
    (Real.sqrt_pos.mpr hμ).ne' heig

private lemma pitchforkTwoCell_las_neg_root {μ ε lam y : ℝ} (hμ : 0 < μ)
    (hy : (pitchforkPosCubic μ ε lam).eval y = 0) (heig : μ + ε - 3 * y ^ 2 < 0) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -y) :=
  (isLocallyAsymptoticallyStable_pitchforkTwoCellField_neg_iff μ ε lam (Real.sqrt μ) y).mpr
    (pitchforkTwoCell_las_pos_root hμ hy heig)

private lemma pitchforkTwoCell_saddle_pair {μ ε lam y : ℝ} (hμ : 0 < μ)
    (hy : (pitchforkPosCubic μ ε lam).eval y = 0) (heig : 0 < μ + ε - 3 * y ^ 2) :
    pitchforkTwoCellField μ ε lam (Real.sqrt μ, y) = 0 ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, y) ∧
    pitchforkTwoCellField μ ε lam (-Real.sqrt μ, -y) = 0 ∧
    ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -y) := by
  have heq_pos : pitchforkTwoCellField μ ε lam (Real.sqrt μ, y) = 0 :=
    (pitchforkTwoCellField_eq_zero_iff μ ε lam (Real.sqrt μ) y).mpr
      (Or.inr ⟨hμ, Or.inl ⟨rfl, hy⟩⟩)
  have heq_neg : pitchforkTwoCellField μ ε lam (-Real.sqrt μ, -y) = 0 := by
    change pitchforkTwoCellField μ ε lam (-(Real.sqrt μ, y)) = 0
    rw [pitchforkTwoCellField_neg, heq_pos, neg_zero]
  have huns_pos : ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, y) :=
    not_isLyapunovStable_pitchforkTwoCellField_nonzero_of_eig_pos hμ heq_pos
      (Real.sqrt_pos.mpr hμ).ne' heig
  have huns_neg : ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -y) :=
    fun h ↦ huns_pos ((isLyapunovStable_pitchforkTwoCellField_neg_iff
      μ ε lam (Real.sqrt μ) y).mp h)
  exact ⟨heq_pos, huns_pos, heq_neg, huns_neg⟩

private lemma pitchforkPosCubic_roots_neg_equiv (μ ε lam y₁ : ℝ)
    (hpos : ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁) :
    ∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = -y₁ := by
  intro y
  have h := pitchforkNegCubic_eval_neg μ ε lam (-y)
  rw [neg_neg] at h
  rw [show (pitchforkNegCubic μ ε lam).eval y = -(pitchforkPosCubic μ ε lam).eval (-y) from h,
    neg_eq_zero, hpos (-y)]
  exact ⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩

private lemma pair_ne_neg_pair {μ : ℝ} (hμ : 0 < μ) (y₁ y₂ : ℝ) :
    (Real.sqrt μ, y₁) ≠ (-Real.sqrt μ, y₂) := by
  intro h
  have h1 : Real.sqrt μ = -Real.sqrt μ := congrArg Prod.fst h
  linarith [Real.sqrt_pos.mpr hμ]

private lemma single_sink_las_iff {μ ε lam y₁ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁)
    (heig : μ + ε - 3 * y₁ ^ 2 < 0) (p : ℝ × ℝ) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
      p = (Real.sqrt μ, y₁) ∨ p = (-Real.sqrt μ, -y₁) := by
  constructor
  · intro hp
    rcases pitchforkTwoCell_las_cases hμ hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; ext <;> [exact h1; exact (hpos p.2).mp h2]
    · right; ext <;> [exact h1; linarith [(hpos (-p.2)).mp h2]]
  · rintro (rfl | rfl)
    · exact pitchforkTwoCell_las_pos_root hμ ((hpos y₁).mpr rfl) heig
    · exact pitchforkTwoCell_las_neg_root hμ ((hpos y₁).mpr rfl) heig

/-- Complete equilibrium and sink classification for `0 < μ`, `0 < lam`, and `μ + ε ≤ 0`: there
are exactly three equilibria `(0, 0)` (unstable) and `(±√μ, ±y₁)` (two distinct sinks). -/
theorem pitchforkTwoCell_sinks_of_sum_nonpos {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : μ + ε ≤ 0) :
    ∃ y₁ : ℝ, y₁ < 0 ∧
      (∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁) ∧
      (∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = -y₁) ∧
      (Real.sqrt μ, y₁) ≠ (-Real.sqrt μ, -y₁) ∧
      (∀ x y : ℝ, pitchforkTwoCellField μ ε lam (x, y) = 0 ↔
        (x = 0 ∧ y = 0) ∨ (x = Real.sqrt μ ∧ y = y₁) ∨ (x = -Real.sqrt μ ∧ y = -y₁)) ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, 0) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p = (Real.sqrt μ, y₁) ∨ p = (-Real.sqrt μ, -y₁) := by
  obtain ⟨y₁, ⟨hy₁, hall⟩, huniq⟩ := pitchforkPosCubic_unique_root_of_sum_nonpos hμ hlam hsum
  have hpos_iff : ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ :=
    fun y ↦ ⟨fun hy ↦ huniq y ⟨hy, hall⟩, fun h ↦ h ▸ hy₁⟩
  have hneg_iff := pitchforkPosCubic_roots_neg_equiv μ ε lam y₁ hpos_iff
  obtain ⟨hy₁_lt, heig⟩ := hall y₁ hy₁
  refine ⟨y₁, hy₁_lt, hpos_iff, hneg_iff, pair_ne_neg_pair hμ y₁ (-y₁), fun x y ↦ ?_,
    not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam 0,
    single_sink_las_iff hμ hpos_iff heig⟩
  rw [pitchforkTwoCellField_eq_zero_iff, pitchforkZeroCubic_eval_eq_zero_of_nonpos hsum,
    hpos_iff, hneg_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨_, h'⟩ ↦ Or.inr h',
    fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨hμ, h'⟩⟩

/-- Complete equilibrium and sink classification for `0 < μ`, `0 < lam`, `0 < μ + ε`, and `2 (μ +
ε)^{3/2} < 3 √3 lam μ^{1/2}`: `p₊` has unique root `y₁ < -√(μ + ε) < -√((μ + ε)/3)`, `p₋` has
unique root `-y₁`, every `x = 0` equilibrium is unstable, and `(±√μ, ±y₁)` are the exact two
sinks. -/
theorem pitchforkTwoCell_sinks_of_lt_critical {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε)
    (hlt : 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) :
    ∃ y₁ : ℝ, y₁ < -Real.sqrt ((μ + ε) / 3) ∧ y₁ < -Real.sqrt (μ + ε) ∧
      (∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁) ∧
      (∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = -y₁) ∧
      (Real.sqrt μ, y₁) ≠ (-Real.sqrt μ, -y₁) ∧
      (∀ x y : ℝ, pitchforkTwoCellField μ ε lam (x, y) = 0 ↔
        (x = 0 ∧ (y = 0 ∨ y = Real.sqrt (μ + ε) ∨ y = -Real.sqrt (μ + ε))) ∨
        (x = Real.sqrt μ ∧ y = y₁) ∨ (x = -Real.sqrt μ ∧ y = -y₁)) ∧
      (∀ y : ℝ, ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, y)) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p = (Real.sqrt μ, y₁) ∨ p = (-Real.sqrt μ, -y₁) := by
  obtain ⟨y₁, ⟨hy₁, hall⟩, huniq⟩ := pitchforkPosCubic_unique_root_of_lt_critical hμ hlam hsum hlt
  obtain ⟨y₀, ⟨hy₀, hy₀_lt, _⟩, _⟩ := pitchforkPosCubic_unique_sink_lt_neg_sqrt hμ hlam hsum hlt
  have hy_eq : y₀ = y₁ := huniq y₀ ⟨hy₀, hall⟩
  have hpos_iff : ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ :=
    fun y ↦ ⟨fun hy ↦ huniq y ⟨hy, hall⟩, fun h ↦ h ▸ hy₁⟩
  have hneg_iff := pitchforkPosCubic_roots_neg_equiv μ ε lam y₁ hpos_iff
  obtain ⟨hy₁_lt, heig⟩ := hall y₁ hy₁
  refine ⟨y₁, hy₁_lt, hy_eq ▸ hy₀_lt, hpos_iff, hneg_iff, pair_ne_neg_pair hμ y₁ (-y₁),
    fun x y ↦ ?_, fun y ↦ not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y,
    single_sink_las_iff hμ hpos_iff heig⟩
  rw [pitchforkTwoCellField_eq_zero_iff, pitchforkZeroCubic_eval_eq_zero_of_pos hsum,
    hpos_iff, hneg_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨_, h'⟩ ↦ Or.inr h',
    fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨hμ, h'⟩⟩

/-- Combined off-critical single-sink-per-branch classification for `0 < μ`, `0 < lam`: whenever
`μ + ε ≤ 0` or `0 < μ + ε ∧ 2 (μ + ε)^{3/2} < 3 √3 lam μ^{1/2}`, `p₊` has unique root `y₁` (`<
0` if `μ + ε ≤ 0`, `< -√((μ + ε)/3)` if `0 < μ + ε`), `p₋` has unique root `-y₁`, every `x =
0` equilibrium fails Lyapunov stability, and `pitchforkTwoCellField μ ε lam` has exact two
distinct sinks `(√μ, y₁)` and `(-√μ, -y₁)`. -/
theorem pitchforkTwoCell_sinks_of_offCritical_single {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hreg : μ + ε ≤ 0 ∨
      (0 < μ + ε ∧ 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ))) :
    ∃ y₁ : ℝ,
      (∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁) ∧
      (∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = -y₁) ∧
      (μ + ε ≤ 0 → y₁ < 0) ∧
      (0 < μ + ε → y₁ < -Real.sqrt ((μ + ε) / 3)) ∧
      (Real.sqrt μ, y₁) ≠ (-Real.sqrt μ, -y₁) ∧
      (∀ y : ℝ, ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, y)) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p = (Real.sqrt μ, y₁) ∨ p = (-Real.sqrt μ, -y₁) := by
  rcases hreg with hsum | ⟨hsum, hlt⟩
  · obtain ⟨y₁, hy₁_lt, hpos_iff, hneg_iff, hne, _, _, hlas⟩ :=
      pitchforkTwoCell_sinks_of_sum_nonpos hμ hlam hsum
    exact ⟨y₁, hpos_iff, hneg_iff, fun _ ↦ hy₁_lt, fun hpos ↦ absurd hpos (not_lt.mpr hsum), hne,
      fun y ↦ not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y, hlas⟩
  · obtain ⟨y₁, hy₁_lt, _, hpos_iff, hneg_iff, hne, _, hzero, hlas⟩ :=
      pitchforkTwoCell_sinks_of_lt_critical hμ hlam hsum hlt
    exact ⟨y₁, hpos_iff, hneg_iff, fun hle ↦ absurd hsum (not_lt.mpr hle), fun _ ↦ hy₁_lt, hne,
      hzero, hlas⟩

/-- On the saddle-node critical curve (`0 < μ`, `0 < μ + ε`, `pitchforkCriticalEq μ ε lam`),
`pitchforkTwoCellField μ ε lam` has exact two distinct sinks `(±√μ, ∓2 √((μ + ε)/3))`, while
`(±√μ, ±√((μ + ε)/3))` and every `(0, y)` fail Lyapunov stability. -/
theorem pitchforkTwoCell_sinks_of_critical {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hcrit : pitchforkCriticalEq μ ε lam) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    -2 * ymax < ymax ∧ (Real.sqrt μ, -2 * ymax) ≠ (-Real.sqrt μ, 2 * ymax) ∧
      (∀ x y : ℝ, pitchforkTwoCellField μ ε lam (x, y) = 0 ↔
        (x = 0 ∧ (y = 0 ∨ y = Real.sqrt (μ + ε) ∨ y = -Real.sqrt (μ + ε))) ∨
        (x = Real.sqrt μ ∧ (y = -2 * ymax ∨ y = ymax)) ∨
        (x = -Real.sqrt μ ∧ (y = -ymax ∨ y = 2 * ymax))) ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, ymax) = 0 ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, ymax) ∧
      pitchforkTwoCellField μ ε lam (-Real.sqrt μ, -ymax) = 0 ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -ymax) ∧
      (∀ y : ℝ, ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, y)) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p = (Real.sqrt μ, -2 * ymax) ∨ p = (-Real.sqrt μ, 2 * ymax) := by
  intro ymax
  obtain ⟨hlt_y, hroots, heig_sink, _⟩ := pitchforkPosCubic_two_roots_of_critical hsum hcrit
  have hneg_roots := (pitchforkNegCubic_two_roots_of_critical hsum hcrit).2.1
  obtain ⟨hsn_pos, hsn_neg⟩ :=
    not_isLyapunovStable_pitchforkTwoCellField_critical_saddleNode hμ hsum hcrit
  have heq_pos_sn : pitchforkTwoCellField μ ε lam (Real.sqrt μ, ymax) = 0 :=
    (pitchforkTwoCellField_eq_zero_iff μ ε lam (Real.sqrt μ) ymax).mpr
      (Or.inr ⟨hμ, Or.inl ⟨rfl, (hroots ymax).mpr (Or.inr rfl)⟩⟩)
  have heq_neg_sn : pitchforkTwoCellField μ ε lam (-Real.sqrt μ, -ymax) = 0 := by
    change pitchforkTwoCellField μ ε lam (-(Real.sqrt μ, ymax)) = 0
    rw [pitchforkTwoCellField_neg, heq_pos_sn, neg_zero]
  refine ⟨hlt_y, pair_ne_neg_pair hμ (-2 * ymax) (2 * ymax), fun x y ↦ ?_,
    heq_pos_sn, hsn_pos, heq_neg_sn, hsn_neg,
    fun y ↦ not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y, fun p ↦ ?_⟩
  · rw [pitchforkTwoCellField_eq_zero_iff, pitchforkZeroCubic_eval_eq_zero_of_pos hsum,
      hroots, hneg_roots]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨_, h'⟩ ↦ Or.inr h',
      fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨hμ, h'⟩⟩
  · constructor
    · intro hp
      rcases pitchforkTwoCell_las_cases hμ hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (hroots p.2).mp h2 with hy | hy
        · left; ext <;> [exact h1; exact hy]
        · exact absurd ((show p = (Real.sqrt μ, ymax) by ext <;> [exact h1; exact hy]) ▸
            hp.isLyapunovStable) hsn_pos
      · rcases (hroots (-p.2)).mp h2 with hy | hy
        · right; ext <;> [exact h1; linarith]
        · exact absurd ((show p = (-Real.sqrt μ, -ymax) by ext <;> [exact h1; linarith]) ▸
            hp.isLyapunovStable) hsn_neg
    · rintro (rfl | rfl)
      · exact pitchforkTwoCell_las_pos_root hμ ((hroots (-2 * ymax)).mpr (Or.inl rfl)) heig_sink
      · rw [show (-Real.sqrt μ, 2 * ymax) = (-Real.sqrt μ, -(-2 * ymax)) by ext <;> ring]
        exact pitchforkTwoCell_las_neg_root hμ ((hroots (-2 * ymax)).mpr (Or.inl rfl)) heig_sink

/-- Complete sink and stability classification in the three-roots-per-branch regime (`0 < μ`, `0 <
lam`, `0 < μ + ε`, `3 √3 lam μ^{1/2} < 2 (μ + ε)^{3/2}`): with `y₁ < -√((μ + ε)/3) < 0 < y₂ <
√((μ + ε)/3) < y₃` roots of `p₊`, the four distinct points `(√μ, y₁)`, `(√μ, y₃)`, `(-√μ,
-y₁)`, `(-√μ, -y₃)` are equilibria and are all locally asymptotically stable; `(√μ, y₂)` and
`(-√μ, -y₂)` are saddles (`¬ IsLyapunovStable`); every `(0, y)` fails Lyapunov stability; and
`IsLocallyAsymptoticallyStable` holds iff `p` is one of those four sinks. -/
theorem pitchforkTwoCell_sinks_of_gt_critical {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε)
    (hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) :
    let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
    ∃ y₁ y₂ y₃ : ℝ,
      y₁ < -ymax ∧ 0 < y₂ ∧ y₂ < ymax ∧ ymax < y₃ ∧
      (∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ ∨ y = y₂ ∨ y = y₃) ∧
      (∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = -y₁ ∨ y = -y₂ ∨ y = -y₃) ∧
      List.Nodup [(Real.sqrt μ, y₁), (Real.sqrt μ, y₃),
        (-Real.sqrt μ, -y₁), (-Real.sqrt μ, -y₃)] ∧
      (∀ p ∈ [(Real.sqrt μ, y₁), (Real.sqrt μ, y₃),
          (-Real.sqrt μ, -y₁), (-Real.sqrt μ, -y₃)],
        pitchforkTwoCellField μ ε lam p = 0 ∧
          IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, y₂) = 0 ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, y₂) ∧
      pitchforkTwoCellField μ ε lam (-Real.sqrt μ, -y₂) = 0 ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -y₂) ∧
      (∀ y : ℝ, ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, y)) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p = (Real.sqrt μ, y₁) ∨ p = (Real.sqrt μ, y₃) ∨
          p = (-Real.sqrt μ, -y₁) ∨ p = (-Real.sqrt μ, -y₃) := by
  intro ymax
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂0, hy₂, hy₃, hpos_iff, heig₁, heig₂, heig₃⟩ :=
    pitchforkPosCubic_three_roots_of_gt_critical hμ hlam hsum hgt
  have hneg_iff : ∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔
      y = -y₁ ∨ y = -y₂ ∨ y = -y₃ := by
    intro y
    have h := pitchforkNegCubic_eval_neg μ ε lam (-y)
    rw [neg_neg] at h
    rw [show (pitchforkNegCubic μ ε lam).eval y = -(pitchforkPosCubic μ ε lam).eval (-y) from h,
      neg_eq_zero, hpos_iff (-y)]
    exact ⟨fun h' ↦ h'.elim (fun a ↦ Or.inl (by linarith))
        (fun h'' ↦ h''.elim (fun a ↦ Or.inr (Or.inl (by linarith)))
          (fun a ↦ Or.inr (Or.inr (by linarith)))),
      fun h' ↦ h'.elim (fun a ↦ Or.inl (by linarith))
        (fun h'' ↦ h''.elim (fun a ↦ Or.inr (Or.inl (by linarith)))
          (fun a ↦ Or.inr (Or.inr (by linarith))))⟩
  have hy_pos : 0 < ymax := Real.sqrt_pos.mpr (by positivity)
  have hy₁_lt_y₃ : y₁ < y₃ := by linarith
  have hnodup : List.Nodup [(Real.sqrt μ, y₁), (Real.sqrt μ, y₃),
      (-Real.sqrt μ, -y₁), (-Real.sqrt μ, -y₃)] := by
    have h13 : y₁ ≠ y₃ := hy₁_lt_y₃.ne
    have h13n : -y₁ ≠ -y₃ := fun h ↦ hy₁_lt_y₃.ne (by linarith)
    have hsqrt_ne : Real.sqrt μ ≠ -Real.sqrt μ := by linarith [Real.sqrt_pos.mpr hμ]
    simp [h13, h13n, hsqrt_ne]
  obtain ⟨hsad_eq_p, hsad_uns_p, hsad_eq_n, hsad_uns_n⟩ :=
    pitchforkTwoCell_saddle_pair hμ ((hpos_iff y₂).mpr (Or.inr (Or.inl rfl))) heig₂
  have hlas1 := pitchforkTwoCell_las_pos_root hμ ((hpos_iff y₁).mpr (Or.inl rfl)) heig₁
  have hlas3 := pitchforkTwoCell_las_pos_root hμ ((hpos_iff y₃).mpr (Or.inr (Or.inr rfl))) heig₃
  have hlas1n := pitchforkTwoCell_las_neg_root hμ ((hpos_iff y₁).mpr (Or.inl rfl)) heig₁
  have hlas3n := pitchforkTwoCell_las_neg_root hμ ((hpos_iff y₃).mpr (Or.inr (Or.inr rfl))) heig₃
  have hmem_las : ∀ p ∈ [(Real.sqrt μ, y₁), (Real.sqrt μ, y₃),
      (-Real.sqrt μ, -y₁), (-Real.sqrt μ, -y₃)],
      pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hlas1.apply_eq_zero, hlas1⟩
    · exact ⟨hlas3.apply_eq_zero, hlas3⟩
    · exact ⟨hlas1n.apply_eq_zero, hlas1n⟩
    · exact ⟨hlas3n.apply_eq_zero, hlas3n⟩
  refine ⟨y₁, y₂, y₃, hy₁, hy₂0, hy₂, hy₃, hpos_iff, hneg_iff, hnodup, hmem_las,
    hsad_eq_p, hsad_uns_p, hsad_eq_n, hsad_uns_n,
    fun y ↦ not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y, fun p ↦ ?_⟩
  constructor
  · intro hp
    rcases pitchforkTwoCell_las_cases hμ hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases (hpos_iff p.2).mp h2 with hy | hy | hy
      · left; ext <;> [exact h1; exact hy]
      · exact absurd ((show p = (Real.sqrt μ, y₂) by ext <;> [exact h1; exact hy]) ▸
          hp.isLyapunovStable) hsad_uns_p
      · right; left; ext <;> [exact h1; exact hy]
    · rcases (hpos_iff (-p.2)).mp h2 with hy | hy | hy
      · right; right; left; ext <;> [exact h1; linarith]
      · exact absurd ((show p = (-Real.sqrt μ, -y₂) by ext <;> [exact h1; linarith]) ▸
          hp.isLyapunovStable) hsad_uns_n
      · right; right; right; ext <;> [exact h1; linarith]
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- Clean 4-sink witness extraction in the three-roots-per-branch regime. -/
theorem pitchforkTwoCell_four_sinks_of_gt_critical {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε)
    (hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) :
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  obtain ⟨y₁, _, y₃, _, _, _, _, _, _, hnodup, hmem, _, _, _, _, _, hiff⟩ :=
    pitchforkTwoCell_sinks_of_gt_critical hμ hlam hsum hgt
  refine ⟨(Real.sqrt μ, y₁), (Real.sqrt μ, y₃), (-Real.sqrt μ, -y₁), (-Real.sqrt μ, -y₃),
    hnodup, hmem, fun p ↦ ?_⟩
  rw [hiff]; simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- For ALL `μ > 0`, `lam > 0`, and `ε : ℝ`, every equilibrium of `pitchforkTwoCellField μ ε lam`
is strictly either locally asymptotically stable or Lyapunov unstable. -/
theorem pitchforkTwoCell_equilibrium_stability_of_mu_pos {μ ε lam : ℝ} (hμ : 0 < μ)
    (hlam : 0 < lam) {p : ℝ × ℝ} (hp : pitchforkTwoCellField μ ε lam p = 0) :
    IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ∨
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) p := by
  rcases p with ⟨x, y⟩
  rw [pitchforkTwoCellField_eq_zero_iff] at hp
  rcases hp with ⟨rfl, _⟩ | ⟨_, hxy⟩
  · exact Or.inr (not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y)
  · rcases le_or_gt (μ + ε) 0 with hsum | hsum
    · obtain ⟨y₁, _, hpos, hneg, _, _, _, hiff⟩ :=
        pitchforkTwoCell_sinks_of_sum_nonpos hμ hlam hsum
      rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · rw [(hpos y).mp hy]; exact Or.inl ((hiff _).mpr (Or.inl rfl))
      · rw [(hneg y).mp hy]; exact Or.inl ((hiff _).mpr (Or.inr rfl))
    · rcases lt_trichotomy (2 * (μ + ε) ^ (3 / 2 : ℝ))
          (3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) with hlt | heq | hgt
      · obtain ⟨y₁, _, _, hpos, hneg, _, _, _, hiff⟩ :=
          pitchforkTwoCell_sinks_of_lt_critical hμ hlam hsum hlt
        rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
        · rw [(hpos y).mp hy]; exact Or.inl ((hiff _).mpr (Or.inl rfl))
        · rw [(hneg y).mp hy]; exact Or.inl ((hiff _).mpr (Or.inr rfl))
      · have hcrit : pitchforkCriticalEq μ ε lam := pitchforkCriticalEq_iff.mpr heq
        obtain ⟨_, _, _, _, hsn_p, _, hsn_n, _, hiff⟩ :=
          pitchforkTwoCell_sinks_of_critical hμ hsum hcrit
        have hpos := (pitchforkPosCubic_two_roots_of_critical hsum hcrit).2.1 y
        have hneg := (pitchforkNegCubic_two_roots_of_critical hsum hcrit).2.1 y
        rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
        · rcases hpos.mp hy with rfl | rfl
          · exact Or.inl ((hiff _).mpr (Or.inl rfl))
          · exact Or.inr hsn_p
        · rcases hneg.mp hy with rfl | rfl
          · exact Or.inr hsn_n
          · exact Or.inl ((hiff _).mpr (Or.inr rfl))
      · obtain ⟨y₁, y₂, y₃, _, _, _, _, hpos, hneg, _, _, _, hsad_p, _, hsad_n, _, hiff⟩ :=
          pitchforkTwoCell_sinks_of_gt_critical hμ hlam hsum hgt
        rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
        · rcases (hpos y).mp hy with rfl | rfl | rfl
          · exact Or.inl ((hiff _).mpr (Or.inl rfl))
          · exact Or.inr hsad_p
          · exact Or.inl ((hiff _).mpr (Or.inr (Or.inl rfl)))
        · rcases (hneg y).mp hy with rfl | rfl | rfl
          · exact Or.inl ((hiff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr hsad_n
          · exact Or.inl ((hiff _).mpr (Or.inr (Or.inr (Or.inr rfl))))

/-- Unified sink-count and equilibrium-stability dichotomy for ALL `μ > 0`, `lam > 0`, `ε : ℝ`:
every equilibrium is either locally asymptotically stable or Lyapunov unstable; there are
**exact two** distinct sinks when `μ + ε ≤ 0` or `2 (μ + ε)^{3/2} ≤ 3 √3 lam μ^{1/2}`, and
**exact four** distinct sinks when `0 < μ + ε` and `3 √3 lam μ^{1/2} < 2 (μ + ε)^{3/2}`. -/
theorem pitchforkTwoCell_sink_dichotomy {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (∀ y : ℝ, ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (0, y)) ∧
    (∀ p : ℝ × ℝ, pitchforkTwoCellField μ ε lam p = 0 →
      IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ∨
        ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) p) ∧
    ((μ + ε ≤ 0 ∨
        (0 < μ + ε ∧ 2 * (μ + ε) ^ (3 / 2 : ℝ) ≤ 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ))) →
      ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
          p = p₁ ∨ p = p₂) ∧
    ((0 < μ + ε ∧ 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) →
      ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
        (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
          IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
          p ∈ [p₁, p₂, p₃, p₄]) := by
  refine ⟨fun y ↦ not_isLyapunovStable_pitchforkTwoCellField_of_x_zero_pos hμ ε lam y,
    fun _ hp ↦ pitchforkTwoCell_equilibrium_stability_of_mu_pos hμ hlam hp,
    fun htwo ↦ ?_, fun hfour ↦ pitchforkTwoCell_four_sinks_of_gt_critical hμ hlam hfour.1 hfour.2⟩
  rcases htwo with hsum | ⟨hsum, hle⟩
  · obtain ⟨y₁, _, _, _, hne, _, _, hiff⟩ := pitchforkTwoCell_sinks_of_sum_nonpos hμ hlam hsum
    exact ⟨(Real.sqrt μ, y₁), (-Real.sqrt μ, -y₁), hne, hiff⟩
  · rcases hle.eq_or_lt with heq | hlt
    · obtain ⟨_, hne, _, _, _, _, _, _, hiff⟩ :=
        pitchforkTwoCell_sinks_of_critical hμ hsum (pitchforkCriticalEq_iff.mpr heq)
      exact ⟨_, _, hne, hiff⟩
    · obtain ⟨y₁, _, _, _, _, hne, _, _, hiff⟩ :=
        pitchforkTwoCell_sinks_of_lt_critical hμ hlam hsum hlt
      exact ⟨(Real.sqrt μ, y₁), (-Real.sqrt μ, -y₁), hne, hiff⟩

end SinkClassification

/-! ### 3. Appendix A Regime Corollaries (`main.tex:1261--1319`) -/

section AppendixARegimes

private lemma rpow_three_halves_lt_iff_of_eps_zero {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (2 * (μ + 0) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) ↔
      μ < (3 * Real.sqrt 3 / 2) * lam) ∧
    (3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + 0) ^ (3 / 2 : ℝ) ↔
      (3 * Real.sqrt 3 / 2) * lam < μ) := by
  have h1 : 4 * (μ + 0) ^ 3 - 27 * lam ^ 2 * μ = μ * (4 * μ ^ 2 - 27 * lam ^ 2) := by ring
  have hM : (3 * Real.sqrt 3 / 2 * lam) ^ 2 = 27 / 4 * lam ^ 2 := by
    calc (3 * Real.sqrt 3 / 2 * lam) ^ 2 = 9 / 4 * (Real.sqrt 3 ^ 2) * lam ^ 2 := by ring
      _ = 27 / 4 * lam ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hfact : 4 * μ ^ 2 - 27 * lam ^ 2 =
      4 * (μ - (3 * Real.sqrt 3 / 2) * lam) * (μ + (3 * Real.sqrt 3 / 2) * lam) := by
    rw [show 4 * (μ - (3 * Real.sqrt 3 / 2) * lam) * (μ + (3 * Real.sqrt 3 / 2) * lam) =
      4 * (μ ^ 2 - (3 * Real.sqrt 3 / 2 * lam) ^ 2) by ring, hM]; ring
  have hsum_pos : 0 < 4 * μ * (μ + (3 * Real.sqrt 3 / 2) * lam) := by positivity
  rw [pitchforkCritical_lt_iff hμ.le (by linarith) hlam.le,
    pitchforkCritical_gt_iff hμ.le (by linarith) hlam.le,
    ← sub_neg (a := 4 * (μ + 0) ^ 3), ← sub_pos (a := 4 * (μ + 0) ^ 3), h1, hfact,
    show μ * (4 * (μ - (3 * Real.sqrt 3 / 2) * lam) * (μ + (3 * Real.sqrt 3 / 2) * lam)) =
      (4 * μ * (μ + (3 * Real.sqrt 3 / 2) * lam)) * (μ - (3 * Real.sqrt 3 / 2) * lam) by ring]
  exact ⟨⟨fun h ↦ by linarith [neg_of_mul_neg_right h hsum_pos.le],
      fun h ↦ mul_neg_of_pos_of_neg hsum_pos (by linarith)⟩,
    ⟨fun h ↦ by linarith [pos_of_mul_pos_right h hsum_pos.le],
      fun h ↦ mul_pos hsum_pos (by linarith)⟩⟩

/-- Parameter regime `ε = 0`: for `μ > 0`, `lam > 0`, `pitchforkTwoCellField μ 0 lam` has exact
two sinks when `μ ≤ (3√3 / 2) lam` and exact four sinks (plus two saddles) when `(3√3 / 2) lam
< μ`. -/
theorem pitchforkTwoCell_regime_eps_zero {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (μ < (3 * Real.sqrt 3 / 2) * lam →
      ∃ y₁ : ℝ, y₁ < -Real.sqrt (μ / 3) ∧
        (∀ y : ℝ, (pitchforkPosCubic μ 0 lam).eval y = 0 ↔ y = y₁) ∧
        (Real.sqrt μ, y₁) ≠ (-Real.sqrt μ, -y₁) ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ 0 lam) p ↔
          p = (Real.sqrt μ, y₁) ∨ p = (-Real.sqrt μ, -y₁)) ∧
    (μ = (3 * Real.sqrt 3 / 2) * lam →
      let ymax : ℝ := Real.sqrt (μ / 3);
      (Real.sqrt μ, -2 * ymax) ≠ (-Real.sqrt μ, 2 * ymax) ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ 0 lam) (Real.sqrt μ, ymax) ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ 0 lam) (-Real.sqrt μ, -ymax) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ 0 lam) p ↔
        p = (Real.sqrt μ, -2 * ymax) ∨ p = (-Real.sqrt μ, 2 * ymax)) ∧
    ((3 * Real.sqrt 3 / 2) * lam < μ →
      ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
        (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ 0 lam p = 0 ∧
          IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ 0 lam) p) ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ 0 lam) p ↔
          p ∈ [p₁, p₂, p₃, p₄]) := by
  have hiff := rpow_three_halves_lt_iff_of_eps_zero hμ hlam
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨y₁, hy₁_lt, _, hpos_iff, _, hne, _, _, hiff_las⟩ :=
      pitchforkTwoCell_sinks_of_lt_critical hμ hlam (by linarith) (hiff.1.mpr hlt)
    rw [add_zero] at hy₁_lt; exact ⟨y₁, hy₁_lt, hpos_iff, hne, hiff_las⟩
  · have hcrit : pitchforkCriticalEq μ 0 lam :=
      (pitchforkCritical_eps_eq_zero_iff hμ.le hlam).mpr (Or.inr heq)
    obtain ⟨_, hne, _, _, hsn_p, _, hsn_n, _, hiff_las⟩ :=
      pitchforkTwoCell_sinks_of_critical hμ (by linarith) hcrit
    rw [add_zero] at hsn_p hsn_n hiff_las hne; exact ⟨hne, hsn_p, hsn_n, hiff_las⟩
  · exact pitchforkTwoCell_four_sinks_of_gt_critical hμ hlam (by linarith) (hiff.2.mpr hgt)

/-- Uniqueness and region inequalities for the two positive critical roots `μ₁*(ε) < lam / 2 <
μ₂*(ε)` when `0 < ε < lam`. -/
theorem pitchforkCritical_eps_between_unique {ε lam μ₁ μ₂ : ℝ} (hε0 : 0 < ε) (hεlam : ε < lam)
    (hμ₁_nn : 0 ≤ μ₁) (hμ₁_lt : μ₁ < lam / 2) (hμ₂_gt : lam / 2 < μ₂)
    (hcrit₁ : pitchforkCriticalEq μ₁ ε lam) (hcrit₂ : pitchforkCriticalEq μ₂ ε lam) :
    (0 < μ₁ ∧ μ₂ < (3 * Real.sqrt 3 / 2) * lam) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ < μ₁ →
      3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) ∧
    (∀ μ : ℝ, μ₁ < μ → μ < μ₂ →
      2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) ∧
    (∀ μ : ℝ, μ₂ < μ →
      3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ lam / 2 →
      3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) → μ < μ₁) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) →
      μ₁ < μ ∧ μ < μ₂) ∧
    (∀ μ : ℝ, lam / 2 ≤ μ →
      3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) → μ₂ < μ) := by
  obtain ⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_gt, hr₂_lt, _, _, hleft, hmid, hright⟩ :=
    pitchforkCritical_eps_between_exists_two hε0 hεlam
  have h1 : μ₁ = r₁ := by
    rcases lt_trichotomy μ₁ r₁ with hlt | rfl | hgt
    · exact absurd (pitchforkCriticalEq_iff.mp hcrit₁) (hleft μ₁ hμ₁_nn hlt).ne'
    · rfl
    · exact absurd (pitchforkCriticalEq_iff.mp hcrit₁) (hmid μ₁ hgt (hμ₁_lt.trans hr₂_gt)).ne
  have h2 : μ₂ = r₂ := by
    rcases lt_trichotomy μ₂ r₂ with hlt | rfl | hgt
    · exact absurd (pitchforkCriticalEq_iff.mp hcrit₂) (hmid μ₂ (hr₁_lt.trans hμ₂_gt) hlt).ne
    · rfl
    · exact absurd (pitchforkCriticalEq_iff.mp hcrit₂) (hright μ₂ hgt).ne'
  subst h1; subst h2
  refine ⟨⟨hr₁_pos, hr₂_lt⟩, hleft, hmid, hright, ?_, ?_, ?_⟩
  · intro μ _ hμ_half hgt; by_contra hge
    rcases (not_lt.mp hge).eq_or_lt with rfl | hlt
    · exact hgt.ne' (pitchforkCriticalEq_iff.mp (by assumption))
    · linarith [hmid μ hlt (hμ_half.trans_lt hr₂_gt)]
  · intro μ hμ hlt
    refine ⟨?_, ?_⟩
    · by_contra hle; rcases (not_lt.mp hle).eq_or_lt with rfl | hlt'
      · exact hlt.ne (pitchforkCriticalEq_iff.mp (by assumption))
      · linarith [hleft μ hμ hlt']
    · by_contra hge; rcases (not_lt.mp hge).eq_or_lt with rfl | hgt'
      · exact hlt.ne (pitchforkCriticalEq_iff.mp (by assumption))
      · linarith [hright μ hgt']
  · intro μ hμ_half hgt; by_contra hle
    rcases (not_lt.mp hle).eq_or_lt with rfl | hlt'
    · exact hgt.ne' (pitchforkCriticalEq_iff.mp (by assumption))
    · linarith [hmid μ (hr₁_lt.trans_le hμ_half) hlt']

/-- Parameter regime `0 < ε < lam`: there exist critical roots `0 < μ₁ < lam / 2 < μ₂ < (3√3 / 2)
lam` such that four sinks occur on `(0, μ₁) ∪ (μ₂, ∞)`, two sinks occur on `(μ₁, μ₂)`, and two
sinks plus two saddle-nodes occur at `μ = μ₁` and `μ = μ₂`. -/
theorem pitchforkTwoCell_regime_eps_between {ε lam : ℝ} (hε0 : 0 < ε) (hεlam : ε < lam) :
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < lam / 2 ∧ lam / 2 < μ₂ ∧ μ₂ < (3 * Real.sqrt 3 / 2) * lam ∧
      pitchforkCriticalEq μ₁ ε lam ∧ pitchforkCriticalEq μ₂ ε lam ∧
      (∀ μ : ℝ, 0 < μ → μ < μ₁ →
        ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
          (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
            IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
          ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
            p ∈ [p₁, p₂, p₃, p₄]) ∧
      (∀ μ : ℝ, μ₁ < μ → μ < μ₂ →
        ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
          ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
            p = p₁ ∨ p = p₂) ∧
      (∀ μ : ℝ, (μ = μ₁ ∨ μ = μ₂) →
        let ymax : ℝ := Real.sqrt ((μ + ε) / 3);
        (Real.sqrt μ, -2 * ymax) ≠ (-Real.sqrt μ, 2 * ymax) ∧
        ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, ymax) ∧
        ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (-Real.sqrt μ, -ymax) ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
          p = (Real.sqrt μ, -2 * ymax) ∨ p = (-Real.sqrt μ, 2 * ymax)) ∧
      (∀ μ : ℝ, μ₂ < μ →
        ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
          (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
            IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
          ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
            p ∈ [p₁, p₂, p₃, p₄]) := by
  have hlam : 0 < lam := hε0.trans hεlam
  obtain ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt, hμ₂_lt, hcrit₁, hcrit₂, hleft, hmid, hright⟩ :=
    pitchforkCritical_eps_between_exists_two hε0 hεlam
  refine ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt, hμ₂_lt, hcrit₁, hcrit₂,
    fun μ hμ hlt ↦ pitchforkTwoCell_four_sinks_of_gt_critical hμ hlam (by linarith)
      (hleft μ hμ.le hlt),
    fun μ h1 h2 ↦ ?_, fun μ hcrit_eq ↦ ?_,
    fun μ hgt ↦ pitchforkTwoCell_four_sinks_of_gt_critical
      (hμ₁_pos.trans (hμ₁_lt.trans (hμ₂_gt.trans hgt))) hlam (by linarith) (hright μ hgt)⟩
  · have hμ : 0 < μ := hμ₁_pos.trans h1
    obtain ⟨y₁, _, _, _, _, hne, _, _, hiff⟩ :=
      pitchforkTwoCell_sinks_of_lt_critical hμ hlam (by linarith) (hmid μ h1 h2)
    exact ⟨(Real.sqrt μ, y₁), (-Real.sqrt μ, -y₁), hne, hiff⟩
  · have hμ : 0 < μ := hcrit_eq.elim (fun h ↦ h ▸ hμ₁_pos) (fun h ↦ h ▸ (hμ₁_pos.trans
      (hμ₁_lt.trans hμ₂_gt)))
    have hc : pitchforkCriticalEq μ ε lam := hcrit_eq.elim (fun h ↦ h ▸ hcrit₁) (fun h ↦ h ▸ hcrit₂)
    obtain ⟨_, hne, _, _, hsn_p, _, hsn_n, _, hiff⟩ :=
      pitchforkTwoCell_sinks_of_critical hμ (by linarith) hc
    exact ⟨hne, hsn_p, hsn_n, hiff⟩

/-- Case `ε = lam` (`lam > 0`): exact four sinks for every `μ > 0` with `μ ≠ lam / 2`, and exact
two sinks plus two saddle-nodes at the tangency point `μ = lam / 2`. -/
theorem pitchforkTwoCell_regime_eps_eq_lam {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    (μ ≠ lam / 2 →
      ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
        (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ lam lam p = 0 ∧
          IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ lam lam) p) ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ lam lam) p ↔
          p ∈ [p₁, p₂, p₃, p₄]) ∧
    (μ = lam / 2 →
      let ymax : ℝ := Real.sqrt ((μ + lam) / 3);
      (Real.sqrt μ, -2 * ymax) ≠ (-Real.sqrt μ, 2 * ymax) ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ lam lam) (Real.sqrt μ, ymax) ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ lam lam) (-Real.sqrt μ, -ymax) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ lam lam) p ↔
        p = (Real.sqrt μ, -2 * ymax) ∨ p = (-Real.sqrt μ, 2 * ymax)) := by
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · exact pitchforkTwoCell_four_sinks_of_gt_critical hμ hlam (by linarith)
      (pitchforkCritical_lt_of_lam_lt_eps hμ.le hlam le_rfl (fun _ ↦ hne))
  · have hcrit : pitchforkCriticalEq μ lam lam :=
      (pitchforkCritical_eps_eq_lam_iff hμ.le hlam).mpr heq
    obtain ⟨_, hne, _, _, hsn_p, _, hsn_n, _, hiff⟩ :=
      pitchforkTwoCell_sinks_of_critical hμ (by linarith) hcrit
    exact ⟨hne, hsn_p, hsn_n, hiff⟩

/-- Parameter regime `ε > lam`: for EVERY `μ > 0`, `pitchforkTwoCellField μ ε lam` has exact four
distinct sinks (and two saddles), never two sinks. -/
theorem pitchforkTwoCell_regime_eps_gt_lam {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hgt : lam < ε) :
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p ∈ [p₁, p₂, p₃, p₄] :=
  pitchforkTwoCell_four_sinks_of_gt_critical hμ hlam (by linarith)
    (pitchforkCritical_lt_of_lam_lt_eps hμ.le hlam hgt.le (fun heq ↦ absurd heq hgt.ne'))

/-- Parameter regime `ε < 0`: there exists a unique critical parameter `μstar > -ε` such that
exact two sinks exist for `0 < μ < μstar`, two sinks plus two saddle-nodes exist at `μ =
μstar`, and exact four sinks exist for `μstar < μ`. -/
theorem pitchforkTwoCell_regime_eps_neg {ε lam : ℝ} (hε : ε < 0) (hlam : 0 < lam) :
    ∃! μstar : ℝ, -ε < μstar ∧ pitchforkCriticalEq μstar ε lam ∧
      (∀ μ : ℝ, 0 < μ → μ < μstar →
        ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
          ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
            p = p₁ ∨ p = p₂) ∧
      (let ymax : ℝ := Real.sqrt ((μstar + ε) / 3);
        (Real.sqrt μstar, -2 * ymax) ≠ (-Real.sqrt μstar, 2 * ymax) ∧
        ¬ IsLyapunovStable (pitchforkTwoCellField μstar ε lam) (Real.sqrt μstar, ymax) ∧
        ¬ IsLyapunovStable (pitchforkTwoCellField μstar ε lam) (-Real.sqrt μstar, -ymax) ∧
        ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μstar ε lam) p ↔
          p = (Real.sqrt μstar, -2 * ymax) ∨ p = (-Real.sqrt μstar, 2 * ymax)) ∧
      (∀ μ : ℝ, μstar < μ →
        ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
          (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
            IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
          ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
            p ∈ [p₁, p₂, p₃, p₄]) := by
  obtain ⟨μstar, ⟨hgt_negε, hcrit, hlt_crit, hgt_crit⟩, huniq⟩ :=
    pitchforkCritical_eps_neg_existsUnique hε hlam
  have hμstar_pos : 0 < μstar := by linarith
  obtain ⟨_, hne_c, _, _, hsn_p, _, hsn_n, _, hiff_c⟩ :=
    pitchforkTwoCell_sinks_of_critical hμstar_pos (by linarith) hcrit
  refine ⟨μstar, ⟨hgt_negε, hcrit, fun μ hμ hlt ↦ ?_, ⟨hne_c, hsn_p, hsn_n, hiff_c⟩,
    fun μ hgt ↦ pitchforkTwoCell_four_sinks_of_gt_critical (hμstar_pos.trans hgt) hlam
      (by linarith) (hgt_crit μ hgt)⟩, fun μ' ⟨hgt', hcrit', _⟩ ↦ ?_⟩
  · rcases le_or_gt (μ + ε) 0 with hsum | hsum
    · obtain ⟨y₁, _, _, _, hne, _, _, hiff⟩ := pitchforkTwoCell_sinks_of_sum_nonpos hμ hlam hsum
      exact ⟨(Real.sqrt μ, y₁), (-Real.sqrt μ, -y₁), hne, hiff⟩
    · obtain ⟨y₁, _, _, _, _, hne, _, _, hiff⟩ :=
        pitchforkTwoCell_sinks_of_lt_critical hμ hlam hsum (hlt_crit μ (by linarith) hlt)
      exact ⟨(Real.sqrt μ, y₁), (-Real.sqrt μ, -y₁), hne, hiff⟩
  · rcases lt_trichotomy μ' μstar with hlt | rfl | hgt
    · exact absurd (pitchforkCriticalEq_iff.mp hcrit') (hlt_crit μ' hgt'.le hlt).ne
    · rfl
    · exact absurd (pitchforkCriticalEq_iff.mp hcrit') (hgt_crit μ' hgt).ne'

end AppendixARegimes

/-! ### 4. Source Discrepancy Counterexamples (`arXiv:2602.12434v1`) -/

section SourceErrata

private lemma four_sinks_of_numeric_gt {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε) (hnum : 27 * lam ^ 2 * μ < 4 * (μ + ε) ^ 3) :
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p ∈ [p₁, p₂, p₃, p₄] :=
  pitchforkTwoCell_four_sinks_of_gt_critical hμ hlam hsum
    ((pitchforkCritical_gt_iff hμ.le hsum.le hlam.le).mpr hnum)

/-- Concrete parameter witness (`0 < ε < lam`, `μ > μ₂*(ε)`): at `(μ, ε, lam) = (3, 1/2, 1)`, we
have `0 < ε < lam`, `μ₂*(1/2) < 3`, and `pitchforkTwoCellField 3 (1/2) 1` still has exact four
distinct sinks. -/
theorem pitchforkTwoCell_line305_witness_eps_between :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < μ₂ ∧ μ₂ < 3 ∧
      pitchforkCriticalEq μ₁ (1 / 2) 1 ∧ pitchforkCriticalEq μ₂ (1 / 2) 1) ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField 3 (1 / 2) 1 p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField 3 (1 / 2) 1) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField 3 (1 / 2) 1) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  obtain ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt, _, hcrit₁, hcrit₂, _, _, _⟩ :=
    pitchforkCritical_eps_between_exists_two (ε := 1 / 2) (lam := 1) (by norm_num) (by norm_num)
  have huniq := pitchforkCritical_eps_between_unique (ε := 1 / 2) (lam := 1)
    (by norm_num) (by norm_num) hμ₁_pos.le hμ₁_lt hμ₂_gt hcrit₁ hcrit₂
  have hgt : 3 * Real.sqrt 3 * (1 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) <
      2 * ((3 : ℝ) + 1 / 2) ^ (3 / 2 : ℝ) :=
    (pitchforkCritical_gt_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨by norm_num, by norm_num, ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt,
      huniq.2.2.2.2.2.2 3 (by norm_num) hgt, hcrit₁, hcrit₂⟩,
    four_sinks_of_numeric_gt (μ := 3) (ε := 1 / 2) (lam := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete parameter witness (`ε > lam`): at `(μ, ε, lam) = (1, 2, 1)`, we have `lam < ε` and `0
< μ`, yet `pitchforkTwoCellField 1 2 1` has exact four distinct sinks. -/
theorem pitchforkTwoCell_line324_witness_eps_gt_lam :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField 1 2 1 p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField 1 2 1) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField 1 2 1) p ↔
        p ∈ [p₁, p₂, p₃, p₄] :=
  ⟨by norm_num, by norm_num, four_sinks_of_numeric_gt (μ := 1) (ε := 2) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete parameter witness (`ε = 0`, `μ > 3√3 / 2`): at `(μ, ε, lam) = (3, 0, 1)`, we have
`(3√3 / 2) * 1 < 3` and `pitchforkTwoCellField 3 0 1` has exact four distinct sinks. -/
theorem pitchforkTwoCell_line305_witness_eps_zero :
    (3 * Real.sqrt 3 / 2) * (1 : ℝ) < 3 ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField 3 0 1 p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField 3 0 1) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField 3 0 1) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  have hlt : (3 * Real.sqrt 3 / 2) * (1 : ℝ) < 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [mul_one, show (3 * Real.sqrt 3 / 2) ^ 2 = 9 / 4 * (Real.sqrt 3 ^ 2) by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨hlt, four_sinks_of_numeric_gt (μ := 3) (ε := 0) (lam := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete parameter witness (`ε < 0`, `μ > μ*(ε)`): at `(μ, ε, lam) = (5, -1, 1)`, we have `ε <
0`, `μ*(-1) < 5`, and `pitchforkTwoCellField 5 (-1) 1` has exact four distinct sinks. -/
theorem pitchforkTwoCell_line305_witness_eps_neg :
    (-1 : ℝ) < 0 ∧
    (∃ μstar : ℝ, 1 < μstar ∧ μstar < 5 ∧ pitchforkCriticalEq μstar (-1) 1) ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField 5 (-1) 1 p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField 5 (-1) 1) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField 5 (-1) 1) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  obtain ⟨μstar, ⟨hgt_one, hcrit, hlt_crit, _⟩, _⟩ :=
    pitchforkCritical_eps_neg_existsUnique (ε := -1) (lam := 1) (by norm_num) (by norm_num)
  have hμstar_lt_5 : μstar < 5 := by
    by_contra hge
    rcases (not_lt.mp hge).eq_or_lt with rfl | hlt
    · have hsq := (pitchforkCriticalEq_sq_iff (by norm_num) (by norm_num) (by norm_num)).mp hcrit
      norm_num at hsq
    · have hlt' := (pitchforkCritical_lt_iff (by norm_num) (by norm_num) (by norm_num)).mp
        (hlt_crit 5 (by norm_num) hlt)
      norm_num at hlt'
  exact ⟨by norm_num, ⟨μstar, by linarith, hμstar_lt_5, hcrit⟩,
    four_sinks_of_numeric_gt (μ := 5) (ε := -1) (lam := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Asymmetry at `x = √μ`: for `0 < μ`, `0 < lam`, and any root `φ₃` of `p₊`, `(pitchforkPosCubic
μ ε lam).eval (-φ₃) = -2 * lam * √μ < 0`; hence `(√μ, -φ₃)` is never an equilibrium (and fails
Lyapunov stability), whereas `(√μ, φ₃)` is an equilibrium (and is locally asymptotically
stable whenever `μ + ε - 3 * φ₃ ^ 2 < 0`). -/
theorem pitchforkPosCubic_eval_neg_of_root {μ ε lam φ₃ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hroot : (pitchforkPosCubic μ ε lam).eval φ₃ = 0) :
    (pitchforkPosCubic μ ε lam).eval (-φ₃) = -2 * lam * Real.sqrt μ ∧
      (pitchforkPosCubic μ ε lam).eval (-φ₃) < 0 ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, -φ₃) ≠ 0 ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, -φ₃) ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, φ₃) = 0 ∧
      (μ + ε - 3 * φ₃ ^ 2 < 0 →
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, φ₃)) := by
  have heval_eq : (pitchforkPosCubic μ ε lam).eval (-φ₃) = -2 * lam * Real.sqrt μ := by
    rw [pitchforkPosCubic_eval] at hroot ⊢; linear_combination -hroot
  have hneg : (pitchforkPosCubic μ ε lam).eval (-φ₃) < 0 := by
    rw [heval_eq]; linarith [mul_pos hlam (Real.sqrt_pos.mpr hμ)]
  have hne_eq : pitchforkTwoCellField μ ε lam (Real.sqrt μ, -φ₃) ≠ 0 := by
    intro h0; rw [pitchforkTwoCellField_eq_zero_iff] at h0
    rcases h0 with ⟨hx, _⟩ | ⟨_, (⟨_, hy⟩ | ⟨hx, _⟩)⟩
    · exact (Real.sqrt_pos.mpr hμ).ne' hx
    · exact hneg.ne hy
    · linarith [Real.sqrt_pos.mpr hμ]
  exact ⟨heval_eq, hneg, hne_eq, fun h ↦ hne_eq h.apply_eq_zero,
    (pitchforkTwoCellField_eq_zero_iff μ ε lam (Real.sqrt μ) φ₃).mpr
      (Or.inr ⟨hμ, Or.inl ⟨rfl, hroot⟩⟩),
    fun heig ↦ pitchforkTwoCell_las_pos_root hμ hroot heig⟩

/-- In the three-root regime (`0 < μ`, `0 < lam`, `0 < μ + ε`, `3 √3 lam μ^{1/2} < 2 (μ +
ε)^{3/2}`), the positive root `φ₃ > √((μ + ε)/3)` of `p₊` makes `(√μ, φ₃)` locally
asymptotically stable while `(√μ, -φ₃)` is not even an equilibrium. -/
theorem pitchforkLine1306_largest_root_pos_las {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε)
    (hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) :
    ∃ φ₃ : ℝ, Real.sqrt ((μ + ε) / 3) < φ₃ ∧
      (pitchforkPosCubic μ ε lam).eval φ₃ = 0 ∧
      (pitchforkPosCubic μ ε lam).eval (-φ₃) = -2 * lam * Real.sqrt μ ∧
      (pitchforkPosCubic μ ε lam).eval (-φ₃) < 0 ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, -φ₃) ≠ 0 ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, φ₃) = 0 ∧
      IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, φ₃) := by
  obtain ⟨_, _, φ₃, _, _, _, hgt_ymax, hpos_iff, _, _, heig₃⟩ :=
    pitchforkPosCubic_three_roots_of_gt_critical hμ hlam hsum hgt
  have hroot : (pitchforkPosCubic μ ε lam).eval φ₃ = 0 := (hpos_iff φ₃).mpr (Or.inr (Or.inr rfl))
  obtain ⟨heval, hneg, hne, _, heq, hlas⟩ := pitchforkPosCubic_eval_neg_of_root hμ hlam hroot
  exact ⟨φ₃, hgt_ymax, hroot, heval, hneg, hne, heq, hlas heig₃⟩

/-- Concrete rational witness in the `0 < ε < lam`, `0 < μ < μ₁*(ε)` subcase: at `(μ, ε, lam) =
(1/16, 5/6, 1)` with `φ₃ = 3/4`, `(√μ, 3/4) = (1/4, 3/4)` is a sink while `(√μ, -3/4) = (1/4,
-3/4)` is not an equilibrium (`p₊(-3/4) = -1/2 < 0`). -/
theorem pitchforkLine1306_typo_witness :
    let μ : ℝ := 1 / 16; let ε : ℝ := 5 / 6; let lam : ℝ := 1; let φ₃ : ℝ := 3 / 4
    0 < μ ∧ 0 < ε ∧ ε < lam ∧
      (∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < lam / 2 ∧ lam / 2 < μ₂ ∧ μ < μ₁ ∧
        pitchforkCriticalEq μ₁ ε lam ∧ pitchforkCriticalEq μ₂ ε lam) ∧
      (pitchforkPosCubic μ ε lam).eval φ₃ = 0 ∧
      (pitchforkPosCubic μ ε lam).eval (-φ₃) = -2 * lam * Real.sqrt μ ∧
      (pitchforkPosCubic μ ε lam).eval (-φ₃) < 0 ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, -φ₃) ≠ 0 ∧
      ¬ IsLyapunovStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, -φ₃) ∧
      pitchforkTwoCellField μ ε lam (Real.sqrt μ, φ₃) = 0 ∧
      IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) (Real.sqrt μ, φ₃) := by
  intro μ ε lam φ₃
  have hsqrt_eq : Real.sqrt μ = 1 / 4 := by
    rw [show μ = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hroot : (pitchforkPosCubic μ ε lam).eval φ₃ = 0 := by
    rw [pitchforkPosCubic_eval, hsqrt_eq]; dsimp [μ, ε, lam, φ₃]; norm_num
  have hheig : μ + ε - 3 * φ₃ ^ 2 < 0 := by dsimp [μ, ε, φ₃]; norm_num
  obtain ⟨heval, hneg, hne, huns, heq, hlas⟩ :=
    pitchforkPosCubic_eval_neg_of_root (μ := μ) (ε := ε) (lam := lam) (φ₃ := φ₃)
      (by norm_num) (by norm_num) hroot
  obtain ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt, _, hcrit₁, hcrit₂, _, _, _⟩ :=
    pitchforkCritical_eps_between_exists_two (ε := ε) (lam := lam) (by norm_num) (by norm_num)
  have huniq := pitchforkCritical_eps_between_unique (ε := ε) (lam := lam)
    (by norm_num) (by norm_num) hμ₁_pos.le hμ₁_lt hμ₂_gt hcrit₁ hcrit₂
  have hgt_crit : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) :=
    (pitchforkCritical_gt_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by dsimp [μ, ε, lam]; norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt,
      huniq.2.2.2.2.1 μ (by norm_num) (by dsimp [μ, lam]; norm_num) hgt_crit, hcrit₁, hcrit₂⟩,
    hroot, heval, hneg, hne, huns, heq, hlas hheig⟩

private lemma three_roots_pos_neg_of_numeric {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε) (hnum : 27 * lam ^ 2 * μ < 4 * (μ + ε) ^ 3) :
    (∃ y₁ y₂ y₃ : ℝ, y₁ < y₂ ∧ y₂ < y₃ ∧
      ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ ∨ y = y₂ ∨ y = y₃) ∧
    (∃ z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧
      ∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = z₁ ∨ y = z₂ ∨ y = z₃) ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  have hgt := (pitchforkCritical_gt_iff hμ.le hsum.le hlam.le).mpr hnum
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂0, hy₂, hy₃, hpos_iff, _, _, _⟩ :=
    pitchforkPosCubic_three_roots_of_gt_critical hμ hlam hsum hgt
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂1, hz₂0, hz₃, hneg_iff, _, _, _⟩ :=
    pitchforkNegCubic_three_roots_of_gt_critical hμ hlam hsum hgt
  have hy_pos : 0 < Real.sqrt ((μ + ε) / 3) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨⟨y₁, y₂, y₃, by linarith, by linarith, hpos_iff⟩,
    ⟨z₁, z₂, z₃, hz₁.trans hz₂1, by linarith, hneg_iff⟩,
    four_sinks_of_numeric_gt hμ hlam hsum hnum⟩

/-- Concrete root-and-sink benchmark (a) at `(μ, ε, lam) = (1/100, 4/5, 1)`: `μ < μ₁*(ε)`, `p₊`
and `p₋` each have three distinct real roots, and `pitchforkTwoCellField` has four distinct
sinks. -/
theorem pitchforkCubicPoly_caption_case_a :
    let μ : ℝ := 1 / 100; let ε : ℝ := 4 / 5; let lam : ℝ := 1
    (∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < lam / 2 ∧ lam / 2 < μ₂ ∧
      pitchforkCriticalEq μ₁ ε lam ∧ pitchforkCriticalEq μ₂ ε lam) ∧
    (∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → μ₁ < lam / 2 → lam / 2 < μ₂ →
      pitchforkCriticalEq μ₁ ε lam → pitchforkCriticalEq μ₂ ε lam → μ < μ₁) ∧
    (∃ y₁ y₂ y₃ : ℝ, y₁ < y₂ ∧ y₂ < y₃ ∧
      ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ ∨ y = y₂ ∨ y = y₃) ∧
    (∃ z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧
      ∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = z₁ ∨ y = z₂ ∨ y = z₃) ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  intro μ ε lam
  obtain ⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_gt, _, hc₁, hc₂, _, _, _⟩ :=
    pitchforkCritical_eps_between_exists_two (ε := ε) (lam := lam) (by norm_num) (by norm_num)
  have hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) :=
    (pitchforkCritical_gt_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by dsimp [μ, ε, lam]; norm_num)
  obtain ⟨hp, hn, hs⟩ := three_roots_pos_neg_of_numeric (μ := μ) (ε := ε) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num) (by dsimp [μ, ε, lam]; norm_num)
  exact ⟨⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_gt, hc₁, hc₂⟩, fun μ₁ μ₂ h1 h1' h2' hc₁' hc₂' ↦
    (pitchforkCritical_eps_between_unique (ε := ε) (lam := lam) (by norm_num) (by norm_num)
      h1 h1' h2' hc₁' hc₂').2.2.2.2.1 μ (by norm_num) (by dsimp [μ, lam]; norm_num) hgt,
    hp, hn, hs⟩

/-- Concrete root-and-sink benchmark (b) at `(μ, ε, lam) = (1/2, 4/5, 1)`: `μ₁*(ε) < μ < μ₂*(ε)`,
`p₊` and `p₋` each have a unique real root, and `pitchforkTwoCellField` has two distinct
sinks. -/
theorem pitchforkCubicPoly_caption_case_b :
    let μ : ℝ := 1 / 2; let ε : ℝ := 4 / 5; let lam : ℝ := 1
    (∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → μ₁ < lam / 2 → lam / 2 < μ₂ →
      pitchforkCriticalEq μ₁ ε lam → pitchforkCriticalEq μ₂ ε lam → μ₁ < μ ∧ μ < μ₂) ∧
    (∃! y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0) ∧
    (∃! y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0) ∧
    ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p = p₁ ∨ p = p₂ := by
  intro μ ε lam
  have hlt : 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) :=
    (pitchforkCritical_lt_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by dsimp [μ, ε, lam]; norm_num)
  obtain ⟨y₁, _, _, hpos_iff, hneg_iff, hne, _, _, hiff_las⟩ :=
    pitchforkTwoCell_sinks_of_lt_critical (μ := μ) (ε := ε) (lam := lam)
      (by norm_num) (by norm_num) (by norm_num) hlt
  exact ⟨fun μ₁ μ₂ h1 h1' h2' hc₁ hc₂ ↦
      (pitchforkCritical_eps_between_unique (ε := ε) (lam := lam) (by norm_num) (by norm_num)
        h1 h1' h2' hc₁ hc₂).2.2.2.2.2.1 μ (by norm_num) hlt,
    ⟨y₁, (hpos_iff y₁).mpr rfl, fun y hy ↦ (hpos_iff y).mp hy⟩,
    ⟨-y₁, (hneg_iff (-y₁)).mpr rfl, fun y hy ↦ (hneg_iff y).mp hy⟩,
    ⟨(Real.sqrt μ, y₁), (-Real.sqrt μ, -y₁), hne, hiff_las⟩⟩

/-- Concrete super-critical root-and-sink benchmark (c) at `(μ, ε, lam) = (3/2, 4/5, 1)`: `μ₂*(ε)
< μ`, `p₊` and `p₋` each have three distinct real roots, and `pitchforkTwoCellField` has four
distinct sinks. -/
theorem pitchforkCubicPoly_caption_case_c :
    let μ : ℝ := 3 / 2; let ε : ℝ := 4 / 5; let lam : ℝ := 1
    (∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → μ₁ < lam / 2 → lam / 2 < μ₂ →
      pitchforkCriticalEq μ₁ ε lam → pitchforkCriticalEq μ₂ ε lam →
      μ₂ < μ ∧ ¬ μ < μ₂) ∧
    (∃ y₁ y₂ y₃ : ℝ, y₁ < y₂ ∧ y₂ < y₃ ∧
      ∀ y : ℝ, (pitchforkPosCubic μ ε lam).eval y = 0 ↔ y = y₁ ∨ y = y₂ ∨ y = y₃) ∧
    (∃ z₁ z₂ z₃ : ℝ, z₁ < z₂ ∧ z₂ < z₃ ∧
      ∀ y : ℝ, (pitchforkNegCubic μ ε lam).eval y = 0 ↔ y = z₁ ∨ y = z₂ ∨ y = z₃) ∧
    ∃ p₁ p₂ p₃ p₄ : ℝ × ℝ, List.Nodup [p₁, p₂, p₃, p₄] ∧
      (∀ p ∈ [p₁, p₂, p₃, p₄], pitchforkTwoCellField μ ε lam p = 0 ∧
        IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p) ∧
      ∀ p : ℝ × ℝ, IsLocallyAsymptoticallyStable (pitchforkTwoCellField μ ε lam) p ↔
        p ∈ [p₁, p₂, p₃, p₄] := by
  intro μ ε lam
  have hgt : 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) :=
    (pitchforkCritical_gt_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      (by dsimp [μ, ε, lam]; norm_num)
  obtain ⟨hp, hn, hs⟩ := three_roots_pos_neg_of_numeric (μ := μ) (ε := ε) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num) (by dsimp [μ, ε, lam]; norm_num)
  refine ⟨fun μ₁ μ₂ h1 h1' h2' hc₁ hc₂ ↦ ?_, hp, hn, hs⟩
  have hlt := (pitchforkCritical_eps_between_unique (ε := ε) (lam := lam)
    (by norm_num) (by norm_num) h1 h1' h2' hc₁ hc₂).2.2.2.2.2.2 μ (by dsimp [μ, lam]; norm_num) hgt
  exact ⟨hlt, not_lt.mpr hlt.le⟩

end SourceErrata

end Papers.arxiv_2602_12434
