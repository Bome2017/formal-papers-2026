module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.OneStepConvergence

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact-Set $C^r(K)$ Defect Bounds and Convergence of First-Order One-Step Methods

Quantitative compact-set $C^r(K)$ global error bounds from local one-step defects, $C^r(K)$
convergence of first-order non-autonomous one-step integrators (both local implicit formulations
and global step-size formulations), and parameter-augmented one-step error and convergence bounds
for parametric time-dependent forced Hamiltonian systems.

## Main declarations

- **Quantitative defect error bound**: `crCompDiffConst_mul_left`,
  `crNormOn_oneStep_error_of_defect`.
- **First-order one-step $C^r(K)$ convergence**: `crNormOn_oneStep_convergence_local`,
  `crNormOn_oneStep_convergence`.
- **Parametric augmented one-step iteration and error bounds**: `augOneStep`, `augOneStep_def`,
  `augOneStep_fst`, `augOneStep_snd`, `oneStepIter_augOneStep_snd`,
  `crNormOn_paramHam_oneStep_error_of_defect`, `crNormOn_paramHam_oneStep_convergence_local`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{thm:Convergence of first-order one-step methods}` (`main.tex` lines 397–566):
  `crNormOn_oneStep_error_of_defect`, `crNormOn_oneStep_convergence_local`,
  `crNormOn_oneStep_convergence`.
- `\label{sec:Parametric time-dependent forced Hamiltonian systems}` (`main.tex` lines 615–646,
  augmented non-parametric system and augmented one-step scheme): `augOneStep`,
  `oneStepIter_augOneStep_snd`, `crNormOn_paramHam_oneStep_error_of_defect`,
  `crNormOn_paramHam_oneStep_convergence_local`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

/-! ### 1. Quantitative Compact-Set $C^r(K)$ Error Bound from One-Step Defects -/

section DefectErrorBound

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

private lemma iteratedFDeriv_id_of_two_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) (x : E) :
    iteratedFDeriv ℝ m (id : E → E) x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    show (fun y : E ↦ fderiv ℝ (id : E → E) y) = fun _ ↦ ContinuousLinearMap.id ℝ E from
      funext fun _ ↦ fderiv_fun_id,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero]

/-- Positive homogeneity of `crCompDiffConst r Bg B₁ B₂` in the outer derivative bound `Bg`. -/
theorem crCompDiffConst_mul_left (r : ℕ) {C h : ℝ} (_hC : 0 ≤ C) (hh : 0 ≤ h) (B₁ B₂ : ℝ) :
    crCompDiffConst r (C * h) B₁ B₂ = crCompDiffConst r C B₁ B₂ * h := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [crCompDiffConst_succ, ih]
    rw [max_mul_of_nonneg _ _ hh]
    congr 1
    ring

private lemma segment_mem_cthickening_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {y₁ y₂ : E} {ρ : ℝ} (hy₂ : y₂ ∈ S) (hdist : ‖y₁ - y₂‖ ≤ ρ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) • y₂ + θ • y₁ ∈ Metric.cthickening ρ S := by
  have hd : dist ((1 - θ) • y₂ + θ • y₁) y₂ ≤ ρ := by
    rw [dist_eq_norm, show (1 - θ) • y₂ + θ • y₁ - y₂ = θ • (y₁ - y₂) by module,
      norm_smul, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hdist
  refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hy₂).trans ?_)
  simpa [edist_dist] using ENNReal.ofReal_le_ofReal hd

private lemma mem_cthickening_of_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {y₁ y₂ : E} {ρ : ℝ} (hy₂ : y₂ ∈ S) (hdist : ‖y₁ - y₂‖ ≤ ρ) :
    y₁ ∈ Metric.cthickening ρ S := by
  have hmem := segment_mem_cthickening_of_norm_sub_le hy₂ hdist
    (Set.right_mem_Icc.mpr zero_le_one)
  rwa [sub_self, zero_smul, zero_add, one_smul] at hmem

private lemma crNormOn_shortTime_rem_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {S : Set E} (hS : IsCompact S) {C_F : ℝ} (hCF_pos : 0 < C_F)
    (hCF : ∀ h, 0 ≤ h → h ≤ T → ∀ t ∈ Set.Icc 0 (T - h), ∀ x ∈ S,
      ‖odeTimeFlow T g (t + h) t x - x‖ ≤ C_F * h ∧
      ‖fderiv ℝ (odeTimeFlow T g (t + h) t) x - ContinuousLinearMap.id ℝ E‖ ≤ C_F * h ∧
      (∀ m, 2 ≤ m → m ≤ r + 1 →
        ‖iteratedFDeriv ℝ m (odeTimeFlow T g (t + h) t) x‖ ≤ C_F * h))
    {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) {t : ℝ} (ht : t ∈ Set.Icc 0 (T - h)) :
    crNormOn (r + 1) S (fun x ↦ odeTimeFlow T g (t + h) t x - x) ≤ C_F * h := by
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2]⟩
  have hth_Icc : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfl_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (odeTimeFlow T g (t + h) t) :=
    contDiff_odeTimeFlow hg ht_Icc hth_Icc
  have hrem_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun x ↦ odeTimeFlow T g (t + h) t x - x) :=
    hfl_smooth.sub contDiff_id
  rw [crNormOn_le_iff hS (fun m hm ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
    (Set.subset_univ S) hrem_smooth.contDiffOn hm) (mul_nonneg hCF_pos.le hh0)]
  intro m hm x hx
  obtain ⟨h0, h1, h2⟩ := hCF h hh0 hhT t ht x hx
  cases m with
  | zero =>
    rwa [norm_iteratedFDeriv_zero]
  | succ j =>
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_one,
        show (fun y ↦ odeTimeFlow T g (t + h) t y - y) = odeTimeFlow T g (t + h) t - id from rfl,
        fderiv_sub (hfl_smooth.differentiable (by simp) x) differentiableAt_id, fderiv_id]
      exact h1
    | succ q =>
      rw [show (fun y ↦ odeTimeFlow T g (t + h) t y - y) = odeTimeFlow T g (t + h) t - id from rfl,
        iteratedFDeriv_sub_apply
          ((hfl_smooth.of_le (Nat.cast_le.mpr hm)).contDiffAt) contDiff_id.contDiffAt,
        iteratedFDeriv_id_of_two_le (by omega) x, sub_zero]
      exact h2 (q + 2) (by omega) hm

private lemma crNormOn_oneStep_error_of_defect_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E}
    (hg : IsRegularGlobalOde r T g) {K : Set E} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    let K_T : Set E := (fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)
    let K_bar : Set E := Metric.cthickening ρ K_T
    ∃ (C_err δ_max : ℝ),
      IsCompact K_bar ∧ K ⊆ K_bar ∧ 0 < C_err ∧ 0 < δ_max ∧
      (∀ t ∈ Set.Icc 0 T, Set.MapsTo (odeTimeFlow T g t 0) K K_bar) ∧
      ∀ {U' : Set E}, IsOpen U' → K_bar ⊆ U' →
      ∀ (F_hat : ℝ → ℝ → E → E) (Δt δ : ℝ),
        0 < Δt → Δt ≤ T → 0 ≤ δ → δ ≤ δ_max →
        (∀ t ∈ Set.Icc 0 (T - Δt), ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U') →
        (∀ t ∈ Set.Icc 0 (T - Δt),
          crNormOn r K_bar (fun x ↦ F_hat (t + Δt) t x - odeTimeFlow T g (t + Δt) t x) ≤
            δ * Δt) →
        ∀ k : ℕ, (k : ℝ) * Δt ≤ T →
          Set.MapsTo (oneStepIter F_hat Δt k) K K_bar ∧
          (∃ W_k : Set E, IsOpen W_k ∧ K ⊆ W_k ∧
            ContDiffOn ℝ (r : ℕ∞) (oneStepIter F_hat Δt k) W_k) ∧
          crNormOn r K
            (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x) ≤
            C_err * δ := by
  intro K_T K_bar
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hg.1.le
  have hKT_cont : ContinuousOn (fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1)
      (K ×ˢ Set.Icc 0 T) :=
    (continuousOn_odeTimeFlow_joint hg).comp
      (continuous_snd.prodMk ((continuous_const (y := (0 : ℝ))).prodMk continuous_fst)).continuousOn
      fun p hp ↦ ⟨hp.2, h0_mem, trivial⟩
  have hK_T : IsCompact K_T := (hK.prod isCompact_Icc).image_of_continuousOn hKT_cont
  have hK_bar : IsCompact K_bar := hK_T.cthickening
  have hKT_sub : K_T ⊆ K_bar :=
    (Metric.self_subset_thickening hρ K_T).trans (Metric.thickening_subset_cthickening ρ K_T)
  have hK_sub_KT : K ⊆ K_T := fun x hx ↦
    ⟨(x, 0), ⟨hx, h0_mem⟩, odeTimeFlow_self T g h0_mem x⟩
  have hK_sub_Kbar : K ⊆ K_bar := hK_sub_KT.trans hKT_sub
  have hflow_maps : ∀ t ∈ Set.Icc 0 T, Set.MapsTo (odeTimeFlow T g t 0) K K_bar :=
    fun t ht x hx ↦ hKT_sub ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  obtain ⟨B_F, hBF_pos, hBF⟩ := exists_crNormOn_odeTimeFlow_le hg hK
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_shortTime_iteratedFDeriv_odeTimeFlow_le hg hK_bar
  let B₁ : ℝ := B_F + ρ
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; positivity
  let L_star : ℝ := crCompDiffConst r C_F B₁ B_F + 1
  have hL_pos : 0 < L_star := by
    have := crCompDiffConst_nonneg r hCF_pos.le hB₁_pos.le hBF_pos.le
    dsimp only [L_star]; linarith
  let C_star : ℝ := crCompConst r B₁
  have hCstar_pos : 0 < C_star := crCompConst_pos r B₁
  let C_err : ℝ := ((Real.exp (L_star * T) - 1) / L_star) * C_star
  have hCerr_pos : 0 < C_err := by
    have hexp : 1 < Real.exp (L_star * T) := Real.one_lt_exp_iff.mpr (mul_pos hL_pos hg.1)
    have hsub : 0 < Real.exp (L_star * T) - 1 := sub_pos.mpr hexp
    dsimp only [C_err]; positivity
  let δ_max : ℝ := ρ / C_err
  have hδmax_pos : 0 < δ_max := div_pos hρ hCerr_pos
  refine ⟨C_err, δ_max, hK_bar, hK_sub_Kbar, hCerr_pos, hδmax_pos, hflow_maps,
    fun {U'} hU' hKbar_U' F_hat Δt δ hΔt0 hΔtT hδ0 hδmax hF_smooth hF_def ↦ ?_⟩
  let Φ : ℕ → E → E := oneStepIter F_hat Δt
  let F_ex : ℕ → E → E := fun j ↦ odeTimeFlow T g ((j : ℝ) * Δt) 0
  let u : ℕ → ℝ := fun j ↦ crNormOn r K (fun x ↦ Φ j x - F_ex j x)
  have hu0 : u 0 = 0 := by
    have heq : (fun x ↦ Φ 0 x - F_ex 0 x) = (0 : E → E) := funext fun x ↦ by
      simp [Φ, F_ex, odeTimeFlow_self T g h0_mem x]
    dsimp only [u]; rw [heq, crNormOn_zero]
  have hCerr_δ : C_err * δ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hδmax hCerr_pos.le).trans_eq (mul_div_cancel₀ ρ hCerr_pos.ne')
  have hind : ∀ k : ℕ, (k : ℝ) * Δt ≤ T →
      (∃ W_k : Set E, IsOpen W_k ∧ K ⊆ W_k ∧ ContDiffOn ℝ (r : ℕ∞) (Φ k) W_k) ∧
      (∀ j < k, u (j + 1) ≤ (1 + L_star * Δt) * u j + (C_star * δ) * Δt) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⟨Set.univ, isOpen_univ, Set.subset_univ K, contDiffOn_id⟩,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1T
      have hjT : (j : ℝ) * Δt ≤ T := by
        have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        nlinarith
      obtain ⟨⟨W_j, hW_j, hKW_j, hΦ_j⟩, hrec_j⟩ := ih hjT
      have huj_bound : u j ≤ C_err * δ := by
        have hgr := discrete_gronwall_zero_le hL_pos hΔt0.le
          (mul_nonneg hCstar_pos.le hδ0) hu0 hjT hrec_j
        simpa only [C_err, mul_assoc] using hgr
      have huj_ρ : u j ≤ ρ := huj_bound.trans hCerr_δ
      let t_j : ℝ := (j : ℝ) * Δt
      have htj1_eq : ((j + 1 : ℕ) : ℝ) * Δt = t_j + Δt := by
        dsimp only [t_j]; push_cast; ring
      have htj_sub : t_j ∈ Set.Icc 0 (T - Δt) :=
        ⟨mul_nonneg (Nat.cast_nonneg j) hΔt0.le, by linarith [htj1_eq]⟩
      have htj_Icc : t_j ∈ Set.Icc 0 T := ⟨htj_sub.1, hjT⟩
      have htj1_Icc : t_j + Δt ∈ Set.Icc 0 T :=
        ⟨by linarith [htj_sub.1, hΔt0], by linarith [htj_sub.2]⟩
      have hFex_j_smooth : ContDiff ℝ (r : ℕ∞) (F_ex j) :=
        (contDiff_odeTimeFlow hg h0_mem htj_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hseg_j : ∀ x ∈ K, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          (1 - θ) • F_ex j x + θ • Φ j x ∈ K_bar := fun x hx θ hθ ↦ by
        have hpt := norm_iteratedFDeriv_le_crNormOn hK hW_j hKW_j
          (hΦ_j.sub hFex_j_smooth.contDiffOn) (Nat.zero_le r) hx
        rw [norm_iteratedFDeriv_zero] at hpt
        have hy₂_KT : F_ex j x ∈ K_T := ⟨(x, t_j), ⟨hx, htj_Icc⟩, rfl⟩
        exact segment_mem_cthickening_of_norm_sub_le hy₂_KT (hpt.trans huj_ρ) hθ
      have hmap_j : Set.MapsTo (Φ j) K K_bar := fun x hx ↦ by
        have h1 := hseg_j x hx 1 (Set.right_mem_Icc.mpr zero_le_one)
        rwa [sub_self, zero_smul, zero_add, one_smul] at h1
      let W_next : Set E := W_j ∩ (Φ j) ⁻¹' U'
      have hW_next : IsOpen W_next := hΦ_j.continuousOn.isOpen_inter_preimage hW_j hU'
      have hKW_next : K ⊆ W_next := fun x hx ↦ ⟨hKW_j hx, hKbar_U' (hmap_j hx)⟩
      have hFhat_step : ContDiffOn ℝ (r : ℕ∞) (F_hat (t_j + Δt) t_j) U' := hF_smooth t_j htj_sub
      have hΦ_next : ContDiffOn ℝ (r : ℕ∞) (Φ (j + 1)) W_next := by
        rw [show Φ (j + 1) = F_hat (t_j + Δt) t_j ∘ Φ j from funext fun x ↦ by
          simp only [Φ, oneStepIter_succ, htj1_eq]; rfl]
        exact hFhat_step.comp (hΦ_j.mono Set.inter_subset_left) fun _ hy ↦ hy.2
      refine ⟨⟨W_next, hW_next, hKW_next, hΦ_next⟩, fun i hi ↦ ?_⟩
      by_cases hlt : i < j
      · exact hrec_j i hlt
      · have hi_eq : i = j := by omega
        rw [hi_eq]
        have hBF_j : crNormOn r K (F_ex j) ≤ B_F :=
          (crNormOn_mono_order (Nat.le_succ r) K (F_ex j)).trans (hBF 0 h0_mem t_j htj_Icc)
        have hB1_j : crNormOn r K (Φ j) ≤ B₁ := by
          have hadd := crNormOn_add_le hK hW_j hKW_j hFex_j_smooth.contDiffOn
            (hΦ_j.sub hFex_j_smooth.contDiffOn)
          rw [show (fun x ↦ F_ex j x + (Φ j x - F_ex j x)) = Φ j from funext fun _ ↦ by abel]
            at hadd
          dsimp only [B₁]; linarith
        let R_j : E → E := fun y ↦ odeTimeFlow T g (t_j + Δt) t_j y - y
        have hRj_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) R_j :=
          (contDiff_odeTimeFlow hg htj_Icc htj1_Icc).sub contDiff_id
        have hRj_bound : crNormOn (r + 1) K_bar R_j ≤ C_F * Δt :=
          crNormOn_shortTime_rem_le hg hK_bar hCF_pos hCF hΔt0.le hΔtT htj_sub
        have hterm_R : crNormOn r K (fun x ↦ R_j (Φ j x) - R_j (F_ex j x)) ≤
            (L_star * Δt) * u j := by
          have hcs := crNormOn_comp_sub_le hK hW_j hKW_j hK_bar hU' hKbar_U' hseg_j
            hΦ_j hFex_j_smooth.contDiffOn hRj_smooth.contDiffOn
            (mul_nonneg hCF_pos.le hΔt0.le) hRj_bound hB₁_pos.le hB1_j hBF_pos.le hBF_j
          rw [crCompDiffConst_mul_left r hCF_pos.le hΔt0.le] at hcs
          have hL_le : crCompDiffConst r C_F B₁ B_F ≤ L_star := by dsimp only [L_star]; linarith
          exact hcs.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hL_le hΔt0.le) (crNormOn_nonneg r K _))
        let D_j : E → E := fun y ↦ F_hat (t_j + Δt) t_j y - odeTimeFlow T g (t_j + Δt) t_j y
        have hDj_smooth : ContDiffOn ℝ (r : ℕ∞) D_j U' :=
          hFhat_step.sub ((contDiff_odeTimeFlow hg htj_Icc htj1_Icc).of_le
            (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn
        have hterm_D : crNormOn r K (D_j ∘ Φ j) ≤ (C_star * δ) * Δt := by
          have hcl := crNormOn_comp_le hK hW_j hKW_j hK_bar hU' hKbar_U' hΦ_j hDj_smooth
            hmap_j hB₁_pos.le hB1_j
          exact hcl.trans ((mul_le_mul_of_nonneg_left (hF_def t_j htj_sub) hCstar_pos.le).trans_eq
            (by dsimp only [C_star]; ring))
        have hΦj_Wnext : ContDiffOn ℝ (r : ℕ∞) (Φ j) W_next := hΦ_j.mono Set.inter_subset_left
        have hRj_r : ContDiff ℝ (r : ℕ∞) R_j := hRj_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ r))
        have ht1_sm : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ Φ j x - F_ex j x) W_next :=
          hΦj_Wnext.sub hFex_j_smooth.contDiffOn
        have ht2_sm : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ R_j (Φ j x) - R_j (F_ex j x)) W_next :=
          (hRj_r.comp_contDiffOn hΦj_Wnext).sub
            (hRj_r.comp hFex_j_smooth).contDiffOn
        have ht3_sm : ContDiffOn ℝ (r : ℕ∞) (D_j ∘ Φ j) W_next :=
          hDj_smooth.comp hΦj_Wnext fun _ hy ↦ hy.2
        have hdecomp : (fun x ↦ Φ (j + 1) x - F_ex (j + 1) x) =
            fun x ↦ ((Φ j x - F_ex j x) + (R_j (Φ j x) - R_j (F_ex j x))) + (D_j ∘ Φ j) x := by
          ext x
          have hcomp_ex : F_ex (j + 1) x = odeTimeFlow T g (t_j + Δt) t_j (F_ex j x) := by
            dsimp only [F_ex]
            rw [htj1_eq, ← odeTimeFlow_comp hg h0_mem htj_Icc htj1_Icc x]
          have hΦ_succ : Φ (j + 1) x = F_hat (t_j + Δt) t_j (Φ j x) := by
            simp only [Φ, oneStepIter_succ, htj1_eq]; rfl
          rw [hΦ_succ, hcomp_ex]
          dsimp only [R_j, D_j, Function.comp_apply]
          abel
        have hadd1 := crNormOn_add_le hK hW_next hKW_next (ht1_sm.add ht2_sm) ht3_sm
        have hadd2 := crNormOn_add_le hK hW_next hKW_next ht1_sm ht2_sm
        have hsum_le : crNormOn r K
            (fun x ↦ ((Φ j x - F_ex j x) + (R_j (Φ j x) - R_j (F_ex j x))) + (D_j ∘ Φ j) x) ≤
            (u j + (L_star * Δt) * u j) + (C_star * δ) * Δt :=
          hadd1.trans (add_le_add (hadd2.trans (add_le_add_right hterm_R (u j))) hterm_D)
        have hrhs : (u j + (L_star * Δt) * u j) + (C_star * δ) * Δt =
            (1 + L_star * Δt) * u j + (C_star * δ) * Δt := by ring
        dsimp only [u]
        rw [hdecomp]
        exact hsum_le.trans_eq hrhs
  intro k hkT
  obtain ⟨⟨W_k, hW_k, hKW_k, hΦ_k⟩, hrec_k⟩ := hind k hkT
  have huk_bound : u k ≤ C_err * δ := by
    have hgr := discrete_gronwall_zero_le hL_pos hΔt0.le
      (mul_nonneg hCstar_pos.le hδ0) hu0 hkT hrec_k
    simpa only [C_err, mul_assoc] using hgr
  have huk_ρ : u k ≤ ρ := huk_bound.trans hCerr_δ
  have htk_Icc : (k : ℝ) * Δt ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg k) hΔt0.le, hkT⟩
  have hFex_k_smooth : ContDiff ℝ (r : ℕ∞) (F_ex k) :=
    (contDiff_odeTimeFlow hg h0_mem htk_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hmap_k : Set.MapsTo (Φ k) K K_bar := fun x hx ↦ by
    have hpt := norm_iteratedFDeriv_le_crNormOn hK hW_k hKW_k
      (hΦ_k.sub hFex_k_smooth.contDiffOn) (Nat.zero_le r) hx
    rw [norm_iteratedFDeriv_zero] at hpt
    have hy₂_KT : F_ex k x ∈ K_T := ⟨(x, (k : ℝ) * Δt), ⟨hx, htk_Icc⟩, rfl⟩
    exact mem_cthickening_of_norm_sub_le hy₂_KT (hpt.trans huk_ρ)
  exact ⟨hmap_k, ⟨W_k, hW_k, hKW_k, hΦ_k⟩, huk_bound⟩

/-- Quantitative compact-set $C^r(K)$ global error bound for `oneStepIter` against `odeTimeFlow`
from local $C^r$ one-step defects: there exist `K_bar`, `U_bar`, `C_err > 0`, and `δ_max > 0`
depending only on `(r, T, g, K)` such that any $C^r$ one-step method `F_hat` with defect
`crNormOn r K_bar (F_hat (t + Δt) t - odeTimeFlow T g (t + Δt) t) ≤ δ * Δt` (`0 ≤ δ ≤ δ_max`)
maps `K` into `K_bar` and satisfies a global `C_err * δ` error bound in `crNormOn r K`. -/
theorem crNormOn_oneStep_error_of_defect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {K : Set E} (hK : IsCompact K) :
    ∃ (K_bar U_bar : Set E) (C_err δ_max : ℝ),
      IsCompact K_bar ∧ IsOpen U_bar ∧ K ⊆ K_bar ∧ K_bar ⊆ U_bar ∧
      0 < C_err ∧ 0 < δ_max ∧
      (∀ t ∈ Set.Icc 0 T, Set.MapsTo (odeTimeFlow T g t 0) K K_bar) ∧
      ∀ (F_hat : ℝ → ℝ → E → E) (Δt δ : ℝ),
        0 < Δt → Δt ≤ T → 0 ≤ δ → δ ≤ δ_max →
        (∀ t ∈ Set.Icc 0 (T - Δt), ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U_bar) →
        (∀ t ∈ Set.Icc 0 (T - Δt),
          crNormOn r K_bar (fun x ↦ F_hat (t + Δt) t x - odeTimeFlow T g (t + Δt) t x) ≤
            δ * Δt) →
        ∀ k : ℕ, (k : ℝ) * Δt ≤ T →
          Set.MapsTo (oneStepIter F_hat Δt k) K K_bar ∧
          (∃ W_k : Set E, IsOpen W_k ∧ K ⊆ W_k ∧
            ContDiffOn ℝ (r : ℕ∞) (oneStepIter F_hat Δt k) W_k) ∧
          crNormOn r K
            (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x) ≤
            C_err * δ := by
  let K_T : Set E := (fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)
  let K_bar : Set E := Metric.cthickening 1 K_T
  let U_bar : Set E := Metric.thickening 2 K_T
  obtain ⟨C_err, δ_max, hK_bar, hK_sub, hCerr, hδmax, hflow_maps, hmain⟩ :=
    crNormOn_oneStep_error_of_defect_aux hg hK zero_lt_one
  have hU_bar : IsOpen U_bar := Metric.isOpen_thickening
  have hKbar_Ubar : K_bar ⊆ U_bar :=
    Metric.cthickening_subset_thickening (δ₁ := ⟨1, zero_le_one⟩) one_lt_two K_T
  exact ⟨K_bar, U_bar, C_err, δ_max, hK_bar, hU_bar, hK_sub, hKbar_Ubar, hCerr, hδmax,
    hflow_maps, fun F_hat Δt δ hΔt0 hΔtT hδ0 hδmax' hsm hdef ↦
      hmain hU_bar hKbar_Ubar F_hat Δt δ hΔt0 hΔtT hδ0 hδmax' hsm hdef⟩

end DefectErrorBound

/-! ### 2. $C^r(K)$ Convergence of First-Order One-Step Methods -/

section FirstOrderConvergence

private lemma mul_le_of_le_floor_div {T Δt : ℝ} (hT : 0 < T) (hΔt : 0 < Δt) {k : ℕ}
    (hk : k ≤ ⌊T / Δt⌋₊) : (k : ℝ) * Δt ≤ T := by
  have hk_le : (k : ℝ) ≤ T / Δt :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hT.le hΔt.le))
  exact (le_div_iff₀ hΔt).mp hk_le

private lemma c0_oneStep_error_of_stab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} (hr : 0 < r) {T : ℝ} {g : E × ℝ → E}
    (hg : IsRegularGlobalOde r T g) {K U' : Set E} {ρ : ℝ}
    (hU' : IsOpen U') {F_hat : ℝ → ℝ → E → E} {Δt M_S L_S : ℝ}
    (hΔt0 : 0 < Δt) (hM_pos : 0 < M_S) (hL_pos : 0 < L_S)
    (hKbar_U' : Metric.cthickening ρ
      ((fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)) ⊆ U')
    (hC0_ρ : (((Real.exp (L_S * T) - 1) / L_S) * M_S) * Δt ≤ ρ)
    (hSmooth : ∀ t ∈ Set.Icc 0 (T - Δt), ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U')
    (hCons0 : ∀ t ∈ Set.Icc 0 (T - Δt), ∀ y ∈ Metric.cthickening ρ
      ((fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)),
      ‖F_hat (t + Δt) t y - odeTimeFlow T g (t + Δt) t y‖ ≤ M_S * Δt ^ 2)
    (hStab : ∀ t ∈ Set.Icc 0 (T - Δt), ∀ y ∈ Metric.cthickening ρ
      ((fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)),
      ‖fderiv ℝ (F_hat (t + Δt) t) y‖ ≤ 1 + L_S * Δt)
    {k : ℕ} (hkT : (k : ℝ) * Δt ≤ T) {x : E} (hx : x ∈ K) :
    ‖oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x‖ ≤
      (((Real.exp (L_S * T) - 1) / L_S) * M_S) * Δt := by
  let K_T : Set E := (fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)
  let K_bar : Set E := Metric.cthickening ρ K_T
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hg.1.le
  let u : ℕ → ℝ := fun j ↦ ‖oneStepIter F_hat Δt j x - odeTimeFlow T g ((j : ℝ) * Δt) 0 x‖
  have hu0 : u 0 = 0 := by simp [u, odeTimeFlow_self T g h0_mem x]
  have hrec : ∀ m : ℕ, (m : ℝ) * Δt ≤ T →
      ∀ j < m, u (j + 1) ≤ (1 + L_S * Δt) * u j + (M_S * Δt) * Δt := by
    intro m
    induction m with
    | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ j ih =>
      intro hj1T i hi
      have hjT : (j : ℝ) * Δt ≤ T := by
        have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        nlinarith
      have hrec_j := ih hjT
      by_cases hlt : i < j
      · exact hrec_j i hlt
      · have hi_eq : i = j := by omega
        rw [hi_eq]
        have huj_bound : u j ≤ (((Real.exp (L_S * T) - 1) / L_S) * M_S) * Δt := by
          have hgr := discrete_gronwall_zero_le hL_pos hΔt0.le
            (mul_nonneg hM_pos.le hΔt0.le) hu0 hjT hrec_j
          simpa only [mul_assoc] using hgr
        have huj_ρ : u j ≤ ρ := huj_bound.trans hC0_ρ
        let t_j : ℝ := (j : ℝ) * Δt
        have htj1_eq : ((j + 1 : ℕ) : ℝ) * Δt = t_j + Δt := by
          dsimp only [t_j]; push_cast; ring
        have htj_sub : t_j ∈ Set.Icc 0 (T - Δt) :=
          ⟨mul_nonneg (Nat.cast_nonneg j) hΔt0.le, by linarith [htj1_eq]⟩
        have htj_Icc : t_j ∈ Set.Icc 0 T := ⟨htj_sub.1, hjT⟩
        have htj1_Icc : t_j + Δt ∈ Set.Icc 0 T :=
          ⟨by linarith [htj_sub.1, hΔt0], by linarith [htj_sub.2]⟩
        let y₁ : E := oneStepIter F_hat Δt j x
        let y₂ : E := odeTimeFlow T g t_j 0 x
        have hy₂_KT : y₂ ∈ K_T := ⟨(x, t_j), ⟨hx, htj_Icc⟩, rfl⟩
        have hseg_sub : segment ℝ y₂ y₁ ⊆ K_bar := by
          rintro z ⟨a, b, ha, hb, hab, rfl⟩
          have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]
          exact segment_mem_cthickening_of_norm_sub_le hy₂_KT huj_ρ hb_Icc
        have hy₂_Kbar : y₂ ∈ K_bar := hseg_sub (left_mem_segment ℝ y₂ y₁)
        have hdiff_seg : ∀ z ∈ segment ℝ y₂ y₁,
            DifferentiableAt ℝ (F_hat (t_j + Δt) t_j) z := fun z hz ↦
          ((hSmooth t_j htj_sub).contDiffAt
            (hU'.mem_nhds (hKbar_U' (hseg_sub hz)))).differentiableAt
            (Nat.cast_ne_zero.mpr hr.ne')
        have hmvt : ‖F_hat (t_j + Δt) t_j y₁ - F_hat (t_j + Δt) t_j y₂‖ ≤
            (1 + L_S * Δt) * ‖y₁ - y₂‖ := by
          simpa only [norm_sub_rev y₂ y₁] using
            (convex_segment (𝕜 := ℝ) y₂ y₁).norm_image_sub_le_of_norm_fderiv_le
              hdiff_seg (fun z hz ↦ hStab t_j htj_sub z (hseg_sub hz))
              (left_mem_segment ℝ y₂ y₁) (right_mem_segment ℝ y₂ y₁)
        have hcons_y₂ : ‖F_hat (t_j + Δt) t_j y₂ - odeTimeFlow T g (t_j + Δt) t_j y₂‖ ≤
            (M_S * Δt) * Δt := by
          simpa [sq, mul_assoc] using hCons0 t_j htj_sub y₂ hy₂_Kbar
        have hcomp_ex : odeTimeFlow T g (((j + 1 : ℕ) : ℝ) * Δt) 0 x =
            odeTimeFlow T g (t_j + Δt) t_j y₂ := by
          rw [htj1_eq, ← odeTimeFlow_comp hg h0_mem htj_Icc htj1_Icc x]
        dsimp only [u]
        rw [oneStepIter_succ, hcomp_ex]
        have htj1_fun : F_hat (((j + 1 : ℕ) : ℝ) * Δt) ((j : ℝ) * Δt) y₁ =
            F_hat (t_j + Δt) t_j y₁ := by rw [htj1_eq]
        rw [htj1_fun, show F_hat (t_j + Δt) t_j y₁ - odeTimeFlow T g (t_j + Δt) t_j y₂ =
          (F_hat (t_j + Δt) t_j y₁ - F_hat (t_j + Δt) t_j y₂) +
            (F_hat (t_j + Δt) t_j y₂ - odeTimeFlow T g (t_j + Δt) t_j y₂) by abel]
        exact (norm_add_le _ _).trans (add_le_add hmvt hcons_y₂)
  have hgr := discrete_gronwall_zero_le hL_pos hΔt0.le
    (mul_nonneg hM_pos.le hΔt0.le) hu0 hkT (hrec k hkT)
  simpa only [u, mul_assoc] using hgr

/-- Local-step $C^r(K)$ convergence of first-order one-step methods (applicable to implicit
integrators defined on open neighborhoods of compact sets for small step sizes): local
$O(\Delta t^2)$ consistency in $C^r$ and $1 + L_S \Delta t$ Jacobian stability imply $O(\Delta t)$
global convergence in $C^r(K)$ uniformly over `0 ≤ k ≤ ⌊T / Δt⌋₊`. -/
theorem crNormOn_oneStep_convergence_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {F_hat : ℝ → ℝ → E → E}
    (hMethod : ∀ S : Set E, IsCompact S →
      ∃ (U_S : Set E) (δ_S M_S L_S : ℝ),
        IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧
        ∀ Δt ∈ Set.Ioo 0 (min δ_S T), ∀ t ∈ Set.Icc 0 (T - Δt),
          ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U_S ∧
          crNormOn r S (fun x ↦ F_hat (t + Δt) t x - odeTimeFlow T g (t + Δt) t x) ≤
            M_S * Δt ^ 2 ∧
          (∀ x ∈ S, ‖fderiv ℝ (F_hat (t + Δt) t) x‖ ≤ 1 + L_S * Δt))
    {K : Set E} (hK : IsCompact K) :
    ∃ (C_K Δt_K : ℝ), 0 < C_K ∧ 0 < Δt_K ∧
      ∀ Δt ∈ Set.Ioo 0 (min Δt_K T), ∀ k ≤ ⌊T / Δt⌋₊,
        crNormOn r K
          (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x) ≤
          C_K * Δt := by
  obtain ⟨C_err, δ_max, hK_bar, _, hCerr_pos, hδmax_pos, _, hdef_bound⟩ :=
    crNormOn_oneStep_error_of_defect_aux hg hK zero_lt_one
  let K_T : Set E := (fun p : E × ℝ ↦ odeTimeFlow T g p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)
  let K_bar : Set E := Metric.cthickening 1 K_T
  obtain ⟨U_S, δ_S, M_S, L_S, hU_S, hKbar_US, hδS_pos, hMS_pos, hLS_pos, hS_spec⟩ :=
    hMethod K_bar hK_bar
  let C_0 : ℝ := ((Real.exp (L_S * T) - 1) / L_S) * M_S
  have hC0_pos : 0 < C_0 := by
    have hexp : 1 < Real.exp (L_S * T) := Real.one_lt_exp_iff.mpr (mul_pos hLS_pos hg.1)
    have hsub : 0 < Real.exp (L_S * T) - 1 := sub_pos.mpr hexp
    dsimp only [C_0]; positivity
  let C_K : ℝ := max C_0 (C_err * M_S)
  have hCK_pos : 0 < C_K := lt_of_lt_of_le hC0_pos (le_max_left _ _)
  let Δt_K : ℝ := min δ_S (min (1 / C_0) (δ_max / M_S))
  have hΔtK_pos : 0 < Δt_K := lt_min hδS_pos (lt_min (div_pos zero_lt_one hC0_pos)
    (div_pos hδmax_pos hMS_pos))
  refine ⟨C_K, Δt_K, hCK_pos, hΔtK_pos, fun Δt hΔt k hk ↦ ?_⟩
  have hΔt0 : 0 < Δt := hΔt.1
  have hΔtT : Δt ≤ T := hΔt.2.le.trans (min_le_right _ _)
  have hΔt_K : Δt < Δt_K := hΔt.2.trans_le (min_le_left _ _)
  have hΔt_S : Δt ∈ Set.Ioo 0 (min δ_S T) :=
    ⟨hΔt0, lt_min (hΔt_K.trans_le (min_le_left _ _)) (hΔt.2.trans_le (min_le_right _ _))⟩
  have hkT : (k : ℝ) * Δt ≤ T := mul_le_of_le_floor_div hg.1 hΔt0 hk
  have hδ_le : M_S * Δt ≤ δ_max := by
    have hlt : Δt < δ_max / M_S :=
      hΔt_K.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact ((lt_div_iff₀ hMS_pos).mp hlt).le
  have hC0_le1 : C_0 * Δt ≤ 1 := by
    have hlt : Δt < 1 / C_0 :=
      hΔt_K.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]
    exact ((lt_div_iff₀ hC0_pos).mp hlt).le
  obtain ⟨_, ⟨W_k, hW_k, hKW_k, hΦ_k⟩, herr⟩ := hdef_bound hU_S hKbar_US F_hat Δt (M_S * Δt)
    hΔt0 hΔtT (mul_nonneg hMS_pos.le hΔt0.le) hδ_le
    (fun t ht ↦ (hS_spec Δt hΔt_S t ht).1)
    (fun t ht ↦ by simpa [sq, mul_assoc] using (hS_spec Δt hΔt_S t ht).2.1)
    k hkT
  have hCerr_eq : C_err * (M_S * Δt) = (C_err * M_S) * Δt := by ring
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact (herr.trans_eq hCerr_eq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔt0.le)
  · have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hg.1.le
    have htk_Icc : (k : ℝ) * Δt ∈ Set.Icc 0 T := ⟨by positivity, hkT⟩
    have hdiff_smooth : ContDiffOn ℝ (r : ℕ∞)
        (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x) W_k :=
      hΦ_k.sub ((contDiff_odeTimeFlow hg h0_mem htk_Icc).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn
    rw [crNormOn_le_iff hK (fun l hl ↦ contOn_norm_iteratedFDeriv_open hW_k hKW_k hdiff_smooth hl)
      (mul_nonneg hCK_pos.le hΔt0.le)]
    intro l hl x hx
    cases l with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hc0 := c0_oneStep_error_of_stab hr_pos hg hU_S hΔt0 hMS_pos hLS_pos hKbar_US hC0_le1
        (fun t ht ↦ (hS_spec Δt hΔt_S t ht).1)
        (fun t ht y hy ↦ by
          have h0_sm : ContDiffOn ℝ (r : ℕ∞)
              (fun z ↦ F_hat (t + Δt) t z - odeTimeFlow T g (t + Δt) t z) U_S :=
            (hS_spec Δt hΔt_S t ht).1.sub
              ((contDiff_odeTimeFlow hg ⟨ht.1, by linarith [ht.2]⟩
                ⟨by linarith [ht.1], by linarith [ht.2]⟩).of_le
                (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn
          have hpt := norm_iteratedFDeriv_le_crNormOn hK_bar hU_S hKbar_US h0_sm (Nat.zero_le r) hy
          rw [norm_iteratedFDeriv_zero] at hpt
          exact hpt.trans (hS_spec Δt hΔt_S t ht).2.1)
        (fun t ht ↦ (hS_spec Δt hΔt_S t ht).2.2) hkT hx
      exact hc0.trans (mul_le_mul_of_nonneg_right (le_max_left C_0 _) hΔt0.le)
    | succ m =>
      have hpt := norm_iteratedFDeriv_le_crNormOn hK hW_k hKW_k hdiff_smooth hl hx
      exact ((hpt.trans herr).trans_eq hCerr_eq).trans
        (mul_le_mul_of_nonneg_right (le_max_right C_0 _) hΔt0.le)

/-- Global $C^r(K)$ convergence of first-order non-autonomous one-step methods over all step sizes
`Δt ∈ (0, T]` and step counts `0 ≤ k ≤ ⌊T / Δt⌋₊` under compact-set first-order $C^r$ consistency
and Jacobian stability. -/
theorem crNormOn_oneStep_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {F_hat : ℝ → ℝ → E → E}
    (hSmooth : ∀ Δt ∈ Set.Ioc 0 T, ∀ t ∈ Set.Icc 0 (T - Δt),
      ContDiff ℝ (r : ℕ∞) (F_hat (t + Δt) t))
    (hCons : ∀ S : Set E, IsCompact S → ∃ M_S > 0,
      ∀ Δt ∈ Set.Ioc 0 T, ∀ t ∈ Set.Icc 0 (T - Δt), ∀ l ≤ r, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ l (F_hat (t + Δt) t) x -
          iteratedFDeriv ℝ l (odeTimeFlow T g (t + Δt) t) x‖ ≤ M_S * Δt ^ 2)
    (hStab : ∀ S : Set E, IsCompact S → ∃ L_S > 0,
      ∀ Δt ∈ Set.Ioc 0 T, ∀ t ∈ Set.Icc 0 (T - Δt), ∀ x ∈ S,
        ‖fderiv ℝ (F_hat (t + Δt) t) x‖ ≤ 1 + L_S * Δt)
    {K : Set E} (hK : IsCompact K) :
    ∃ C_K > 0, ∀ Δt ∈ Set.Ioc 0 T, ∀ k ≤ ⌊T / Δt⌋₊,
      crNormOn r K
        (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x) ≤
        C_K * Δt := by
  have hCons_cr : ∀ S : Set E, IsCompact S → ∃ M_S > 0,
      ∀ Δt ∈ Set.Ioc 0 T, ∀ t ∈ Set.Icc 0 (T - Δt),
        crNormOn r S (fun x ↦ F_hat (t + Δt) t x - odeTimeFlow T g (t + Δt) t x) ≤
          M_S * Δt ^ 2 := fun S hS ↦ by
    obtain ⟨M_S, hMS_pos, hMS⟩ := hCons S hS
    refine ⟨M_S, hMS_pos, fun Δt hΔt t ht ↦ ?_⟩
    have hfl_sm : ContDiff ℝ (r : ℕ∞) (odeTimeFlow T g (t + Δt) t) :=
      (contDiff_odeTimeFlow hg ⟨ht.1, by linarith [ht.2, hΔt.1]⟩
        ⟨by linarith [ht.1, hΔt.1], by linarith [ht.2]⟩).of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hdiff_sm : ContDiff ℝ (r : ℕ∞)
        (fun x ↦ F_hat (t + Δt) t x - odeTimeFlow T g (t + Δt) t x) :=
      (hSmooth Δt hΔt t ht).sub hfl_sm
    rw [crNormOn_le_iff hS (fun l hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
      (Set.subset_univ S) hdiff_sm.contDiffOn hl) (by positivity)]
    intro l hl x hx
    change ‖iteratedFDeriv ℝ l (F_hat (t + Δt) t - odeTimeFlow T g (t + Δt) t) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hSmooth Δt hΔt t ht).of_le (Nat.cast_le.mpr hl)).contDiffAt
      (hfl_sm.of_le (Nat.cast_le.mpr hl)).contDiffAt]
    exact hMS Δt hΔt t ht l hl x hx
  obtain ⟨C_small, Δt_K, hCsmall_pos, hΔtK_pos, hsmall⟩ :=
    crNormOn_oneStep_convergence_local hg (F_hat := F_hat)
      (fun S hS ↦ by
        obtain ⟨M_S, hMS_pos, hMS⟩ := hCons_cr S hS
        obtain ⟨L_S, hLS_pos, hLS⟩ := hStab S hS
        refine ⟨Set.univ, T, M_S, L_S, isOpen_univ, Set.subset_univ S, hg.1, hMS_pos, hLS_pos,
          fun Δt hΔt t ht ↦ ?_⟩
        have hΔt_Ioc : Δt ∈ Set.Ioc 0 T := ⟨hΔt.1, (hΔt.2.trans_le (min_le_left _ _)).le⟩
        exact ⟨(hSmooth Δt hΔt_Ioc t ht).contDiffOn, hMS Δt hΔt_Ioc t ht, hLS Δt hΔt_Ioc t ht⟩)
      hK
  let Δt_0 : ℝ := min (Δt_K / 2) (T / 2)
  have hΔt0_pos : 0 < Δt_0 := lt_min (half_pos hΔtK_pos) (half_pos hg.1)
  have hΔt0_lt_min : Δt_0 < min Δt_K T :=
    lt_min ((min_le_left _ _).trans_lt (half_lt_self hΔtK_pos))
      ((min_le_right _ _).trans_lt (half_lt_self hg.1))
  have hstep_unif : ∀ j : ℕ, ∃ (S_j : Set E) (A_j : ℝ),
      IsCompact S_j ∧ 0 < A_j ∧ ∀ Δt ∈ Set.Ioc 0 T, (j : ℝ) * Δt ≤ T →
        Set.MapsTo (oneStepIter F_hat Δt j) K S_j ∧
        ContDiff ℝ (r : ℕ∞) (oneStepIter F_hat Δt j) ∧
        crNormOn r K (oneStepIter F_hat Δt j) ≤ A_j := by
    intro j
    induction j with
    | zero =>
      refine ⟨K, crNormOn r K (id : E → E) + 1, hK,
        by linarith [crNormOn_nonneg r K (id : E → E)], fun Δt _ _ ↦
          ⟨Set.mapsTo_id K, contDiff_id, ?_⟩⟩
      rw [show oneStepIter F_hat Δt 0 = (id : E → E) from funext fun _ ↦ rfl]
      linarith
    | succ j ih =>
      obtain ⟨S_j, A_j, hS_j, hA_j_pos, hj_spec⟩ := ih
      let Tube_j : Set E := (fun p : ℝ × ℝ × E ↦ odeTimeFlow T g p.1 p.2.1 p.2.2) ''
        (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ S_j))
      have hTube_j : IsCompact Tube_j :=
        (isCompact_Icc.prod (isCompact_Icc.prod hS_j)).image_of_continuousOn
          ((continuousOn_odeTimeFlow_joint hg).mono
            (Set.prod_mono_right (Set.prod_mono_right (Set.subset_univ S_j))))
      obtain ⟨M_j, hMj_pos, hMj⟩ := hCons_cr S_j hS_j
      obtain ⟨B_fl_j, hBfl_pos, hBfl_j⟩ := exists_crNormOn_odeTimeFlow_le hg hS_j
      let S_next : Set E := Metric.cthickening (M_j * T ^ 2) Tube_j
      let A_next : ℝ := crCompConst r A_j * (B_fl_j + M_j * T ^ 2) + 1
      have hAnext_pos : 0 < A_next := by
        have := crCompConst_pos r A_j
        dsimp only [A_next]; positivity
      refine ⟨S_next, A_next, hTube_j.cthickening, hAnext_pos, fun Δt hΔt hj1T ↦ ?_⟩
      have hjT : (j : ℝ) * Δt ≤ T := by
        have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
        nlinarith [hΔt.1]
      obtain ⟨hmap_j, hsm_j, hnorm_j⟩ := hj_spec Δt hΔt hjT
      let t_j : ℝ := (j : ℝ) * Δt
      have htj1_eq : ((j + 1 : ℕ) : ℝ) * Δt = t_j + Δt := by dsimp only [t_j]; push_cast; ring
      have htj_sub : t_j ∈ Set.Icc 0 (T - Δt) :=
        ⟨mul_nonneg (Nat.cast_nonneg j) hΔt.1.le, by linarith [htj1_eq]⟩
      have htj_Icc : t_j ∈ Set.Icc 0 T := ⟨htj_sub.1, hjT⟩
      have htj1_Icc : t_j + Δt ∈ Set.Icc 0 T :=
        ⟨by linarith [htj_sub.1, hΔt.1], by linarith [htj_sub.2]⟩
      have hFhat_sm : ContDiff ℝ (r : ℕ∞) (F_hat (t_j + Δt) t_j) := hSmooth Δt hΔt t_j htj_sub
      have hfl_sm : ContDiff ℝ (r : ℕ∞) (odeTimeFlow T g (t_j + Δt) t_j) :=
        (contDiff_odeTimeFlow hg htj_Icc htj1_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r))
      have hiter_eq : oneStepIter F_hat Δt (j + 1) =
          F_hat (t_j + Δt) t_j ∘ oneStepIter F_hat Δt j :=
        funext fun x ↦ by simp only [oneStepIter_succ, htj1_eq]; rfl
      have hMj_T2 : M_j * Δt ^ 2 ≤ M_j * T ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔt.1.le hΔt.2 2) hMj_pos.le
      refine ⟨fun x hx ↦ ?_, hiter_eq ▸ hFhat_sm.comp hsm_j, ?_⟩
      · rw [hiter_eq, Function.comp_apply]
        let y : E := oneStepIter F_hat Δt j x
        have hy : y ∈ S_j := hmap_j hx
        have hw : odeTimeFlow T g (t_j + Δt) t_j y ∈ Tube_j :=
          ⟨(t_j + Δt, t_j, y), ⟨htj1_Icc, htj_Icc, hy⟩, rfl⟩
        have h0_pt := norm_iteratedFDeriv_le_crNormOn_of_contDiff hS_j (hFhat_sm.sub hfl_sm)
          (Nat.zero_le r) hy
        rw [norm_iteratedFDeriv_zero] at h0_pt
        have hdist : ‖F_hat (t_j + Δt) t_j y - odeTimeFlow T g (t_j + Δt) t_j y‖ ≤ M_j * T ^ 2 :=
          (h0_pt.trans (hMj Δt hΔt t_j htj_sub)).trans hMj_T2
        exact mem_cthickening_of_norm_sub_le hw hdist
      · rw [hiter_eq]
        have hFhat_bound : crNormOn r S_j (F_hat (t_j + Δt) t_j) ≤ B_fl_j + M_j * T ^ 2 := by
          have hadd := crNormOn_add_le_of_contDiff hS_j hfl_sm (hFhat_sm.sub hfl_sm)
          rw [show (fun y ↦ odeTimeFlow T g (t_j + Δt) t_j y +
            (F_hat (t_j + Δt) t_j y - odeTimeFlow T g (t_j + Δt) t_j y)) = F_hat (t_j + Δt) t_j
            from funext fun _ ↦ by abel] at hadd
          have hfl_le : crNormOn r S_j (odeTimeFlow T g (t_j + Δt) t_j) ≤ B_fl_j :=
            (crNormOn_mono_order (Nat.le_succ r) S_j _).trans (hBfl_j t_j htj_Icc _ htj1_Icc)
          have hdef_le := (hMj Δt hΔt t_j htj_sub).trans hMj_T2
          linarith
        have hcomp := crNormOn_comp_le_of_contDiff hK hS_j hsm_j hFhat_sm hmap_j hA_j_pos.le hnorm_j
        have hle := hcomp.trans (mul_le_mul_of_nonneg_left hFhat_bound (crCompConst_pos r A_j).le)
        dsimp only [A_next]; linarith
  choose S_seq A_seq hS_seq hA_pos hA_spec using hstep_unif
  let N_max : ℕ := ⌊T / Δt_0⌋₊
  let A_max : ℝ := (Finset.range (N_max + 1)).sup' ⟨0, by simp⟩ A_seq
  have hAmax_pos : 0 < A_max :=
    (hA_pos 0).trans_le (Finset.le_sup' A_seq (Finset.mem_range.mpr (Nat.succ_pos N_max)))
  obtain ⟨B_F, hBF_pos, hBF⟩ := exists_crNormOn_odeTimeFlow_le hg hK
  let C_large : ℝ := (A_max + B_F) / Δt_0
  have hClarge_pos : 0 < C_large := div_pos (add_pos hAmax_pos hBF_pos) hΔt0_pos
  refine ⟨max C_small C_large, lt_of_lt_of_le hCsmall_pos (le_max_left _ _), fun Δt hΔt k hk ↦ ?_⟩
  by_cases hlt : Δt < Δt_0
  · exact (hsmall Δt ⟨hΔt.1, hlt.trans hΔt0_lt_min⟩ k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔt.1.le)
  · push Not at hlt
    have hk_Nmax : k ≤ N_max :=
      hk.trans (Nat.floor_mono (div_le_div_of_nonneg_left hg.1.le hΔt0_pos hlt))
    have hkT : (k : ℝ) * Δt ≤ T := mul_le_of_le_floor_div hg.1 hΔt.1 hk
    obtain ⟨_, hsm_k, hnorm_k⟩ := hA_spec k Δt hΔt hkT
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hg.1.le
    have htk_Icc : (k : ℝ) * Δt ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg k) hΔt.1.le, hkT⟩
    have hfl_k_sm : ContDiff ℝ (r : ℕ∞) (odeTimeFlow T g ((k : ℝ) * Δt) 0) :=
      (contDiff_odeTimeFlow hg h0_mem htk_Icc).of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have htri := crNormOn_add_le_of_contDiff hK hsm_k hfl_k_sm.neg
    rw [crNormOn_neg] at htri
    have hAk_le : A_seq k ≤ A_max :=
      Finset.le_sup' A_seq (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_Nmax))
    have hBF_k : crNormOn r K (odeTimeFlow T g ((k : ℝ) * Δt) 0) ≤ B_F :=
      (crNormOn_mono_order (Nat.le_succ r) K _).trans (hBF 0 h0_mem _ htk_Icc)
    have htot : crNormOn r K
        (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x) ≤ A_max + B_F := by
      simpa only [sub_eq_add_neg] using htri.trans (add_le_add (hnorm_k.trans hAk_le) hBF_k)
    calc crNormOn r K (fun x ↦ oneStepIter F_hat Δt k x - odeTimeFlow T g ((k : ℝ) * Δt) 0 x)
      _ ≤ A_max + B_F := htot
      _ = C_large * Δt_0 := (div_mul_cancel₀ (A_max + B_F) hΔt0_pos.ne').symm
      _ ≤ C_large * Δt := mul_le_mul_of_nonneg_left hlt hClarge_pos.le
      _ ≤ max C_small C_large * Δt := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔt.1.le

end FirstOrderConvergence

/-! ### 3. Parametric Augmented One-Step Iteration, Defect Bound, and Convergence -/

section ParametricOneStep

/-- Parameter-preserving augmented one-step map `(x, μ) ↦ (F_hat t₁ t₀ (x, μ), μ)`. -/
def augOneStep {α β : Type*} (F_hat : ℝ → ℝ → α × β → α) (t₁ t₀ : ℝ) (x : α × β) : α × β :=
  (F_hat t₁ t₀ x, x.2)

/-- Explicit formula for `augOneStep F_hat t₁ t₀ x`. -/
theorem augOneStep_def {α β : Type*} (F_hat : ℝ → ℝ → α × β → α) (t₁ t₀ : ℝ) (x : α × β) :
    augOneStep F_hat t₁ t₀ x = (F_hat t₁ t₀ x, x.2) := by rfl

@[simp, grind =] theorem augOneStep_fst {α β : Type*} (F_hat : ℝ → ℝ → α × β → α)
    (t₁ t₀ : ℝ) (x : α × β) :
    (augOneStep F_hat t₁ t₀ x).1 = F_hat t₁ t₀ x := by rfl

@[simp, grind =] theorem augOneStep_snd {α β : Type*} (F_hat : ℝ → ℝ → α × β → α)
    (t₁ t₀ : ℝ) (x : α × β) :
    (augOneStep F_hat t₁ t₀ x).2 = x.2 := by rfl

/-- Iterating `augOneStep F_hat` leaves the parameter component `x.2` invariant at every step. -/
@[simp, grind =] theorem oneStepIter_augOneStep_snd {α β : Type*}
    (F_hat : ℝ → ℝ → α × β → α) (Δt : ℝ) (k : ℕ) (x : α × β) :
    (oneStepIter (augOneStep F_hat) Δt k x).2 = x.2 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [ih]

private lemma crNormOn_clm_comp_le_of_eqOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℕ} {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {L : F →L[ℝ] G} (hL : ‖L‖ ≤ 1) {q : E → F} (hq : ContDiffOn ℝ (r : ℕ∞) q U)
    {p : E → G} (hp : Set.EqOn p (⇑L ∘ q) U) :
    crNormOn r K p ≤ crNormOn r K q := by
  have hp_sm : ContDiffOn ℝ (r : ℕ∞) p U := (L.contDiff.comp_contDiffOn hq).congr hp
  rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hU hKU hp_sm hm)
    (crNormOn_nonneg r K q)]
  intro m hm x hx
  have hev : p =ᶠ[𝓝 x] ⇑L ∘ q := Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) hp
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m,
    L.iteratedFDeriv_comp_left (hq.contDiffAt (hU.mem_nhds (hKU hx))) (by exact_mod_cast hm)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul hL (norm_iteratedFDeriv_le_crNormOn hK hU hKU hq hm hx)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma exists_bumped_paramHam_ode {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ (W : Set (PhaseSpace n × ConfigSpace l))
      (g_bump : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l),
      IsOpen W ∧ S ⊆ W ∧ W ⊆ Set.univ ×ˢ I ∧ IsRegularGlobalOde r T g_bump ∧
      ∀ x ∈ W, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        odeTimeFlow T g_bump t t₀ x = (paramLagrangeDAlembertFlow T H f t t₀ x, x.2) := by
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  let g_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ (paramForcedHamiltonianVecField H f p.1.1 p.2 p.1.2, 0)
  have hg_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g_aug (Ω ×ˢ Set.Icc 0 T) :=
    ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1).comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn
          (s := Ω ×ˢ Set.Icc 0 T))
      fun p hp ↦ ⟨trivial, hp.2, hp.1.2⟩).prodMk contDiffOn_const
  obtain ⟨W, F_bump, K_lip, _, hW, hSW, hWΩ, hF_univ, _, _, _, hLip, _, _, hagree⟩ :=
    exists_bumped_flow_on_open hsys.1 (isOpen_univ.prod hsys.2.1) hg_aug
      (fun t s x ↦ (paramLagrangeDAlembertFlow T H f t s x, x.2))
      (fun x hx _ hs ↦ (continuousOn_odeTimeFlow (hsys.isRegularGlobalOde_at hx.2) hs x.1).prodMk
        continuousOn_const)
      (fun x _ _ hs ↦ Prod.ext (paramLagrangeDAlembertFlow_self T H f hs x) rfl)
      (fun _ hx _ _ _ _ ↦ ⟨trivial, hx.2⟩)
      (fun x hx _ hs τ hτ ↦ (hasDerivWithinAt_paramLagrangeDAlembertFlow hsys hs hx.2 hτ).prodMk
        (hasDerivWithinAt_const τ _ x.2))
      (fun y hy s hs γ hc hi _ hd t ht ↦ by
        have hsnd : ∀ τ ∈ Set.Icc 0 T, (γ τ).2 = y.2 := fun τ hτ ↦
          eqOn_Icc_of_hasDerivWithinAt_ode (r := 0) (g := fun _ : ConfigSpace l × ℝ ↦ 0)
            ⟨hsys.1, contDiffOn_const, fun w₀ _ _ ↦ ⟨fun _ ↦ w₀, continuousOn_const, rfl,
              fun _ _ ↦ hasDerivWithinAt_const _ _ w₀⟩⟩
            hs hc.snd continuousOn_const (fun u hu ↦ (hd u hu).snd)
            (fun _ _ ↦ hasDerivWithinAt_const _ _ y.2) (congrArg Prod.snd hi) hτ
        exact Prod.ext (paramLagrangeDAlembertFlow_eq_of_traj hsys hs hy.2 hc.fst
          (congrArg Prod.fst hi) (fun u hu ↦ by
            have hdf := (hd u hu).fst; dsimp only [g_aug] at hdf; rwa [hsnd u hu] at hdf) t ht)
          (hsnd t ht).symm)
      hS hSI
  let g_bump : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ F_bump p.2 p.1
  have hg_bump_reg : IsRegularGlobalOde r T g_bump :=
    ⟨hsys.1, hF_univ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩,
      fun x₀ t₀ ht₀ ↦ ⟨fun τ ↦ ODE.nonautFlow F_bump 0 T t₀ x₀ τ,
        ODE.continuousOn_nonautFlow ht₀ hF_univ.continuousOn hLip x₀,
        ODE.nonautFlow_init F_bump ht₀ x₀,
        fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_univ.continuousOn hLip x₀ ht⟩⟩
  exact ⟨W, g_bump, hW, hSW, hWΩ, hg_bump_reg,
    fun x hx t₀ ht₀ t ht ↦ (hagree x hx t₀ ht₀ t ht).symm⟩

private lemma crNormOn_paramHam_oneStep_error_of_defect_aux {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ (K_bar U_bar : Set (PhaseSpace n × ConfigSpace l))
      (g_bump : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l)
      (ρ C_err δ_max : ℝ),
      IsCompact K_bar ∧ K_bar ⊆ Set.univ ×ˢ I ∧
      IsOpen U_bar ∧ U_bar ⊆ Set.univ ×ˢ I ∧
      K ⊆ K_bar ∧ K_bar ⊆ U_bar ∧ 0 < ρ ∧ 0 < C_err ∧ 0 < δ_max ∧
      IsRegularGlobalOde r T g_bump ∧
      K_bar = Metric.cthickening ρ
        ((fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
          odeTimeFlow T g_bump p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)) ∧
      (∀ x ∈ U_bar, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        odeTimeFlow T g_bump t t₀ x = (paramLagrangeDAlembertFlow T H f t t₀ x, x.2)) ∧
      (∀ t ∈ Set.Icc 0 T,
        Set.MapsTo (fun x ↦ (paramLagrangeDAlembertFlow T H f t 0 x, x.2)) K K_bar) ∧
      ∀ {U' : Set (PhaseSpace n × ConfigSpace l)}, IsOpen U' → K_bar ⊆ U' → U' ⊆ U_bar →
      ∀ (F_hat : ℝ → ℝ → PhaseSpace n × ConfigSpace l → PhaseSpace n) (Δt δ : ℝ),
        0 < Δt → Δt ≤ T → 0 ≤ δ → δ ≤ δ_max →
        (∀ t ∈ Set.Icc 0 (T - Δt), ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U') →
        (∀ t ∈ Set.Icc 0 (T - Δt),
          crNormOn r K_bar
            (fun x ↦ F_hat (t + Δt) t x - paramLagrangeDAlembertFlow T H f (t + Δt) t x) ≤
            δ * Δt) →
        ∀ k : ℕ, (k : ℝ) * Δt ≤ T →
          Set.MapsTo (oneStepIter (augOneStep F_hat) Δt k) K K_bar ∧
          (∃ W_k : Set (PhaseSpace n × ConfigSpace l),
            IsOpen W_k ∧ K ⊆ W_k ∧ W_k ⊆ Set.univ ×ˢ I ∧
            ContDiffOn ℝ (r : ℕ∞) (oneStepIter (augOneStep F_hat) Δt k) W_k) ∧
          crNormOn r K
            (fun x ↦ (oneStepIter (augOneStep F_hat) Δt k x).1 -
              paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x) ≤ C_err * δ := by
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  have hΩ : IsOpen Ω := isOpen_univ.prod hsys.2.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hsys.1.le
  obtain ⟨W₀, g_bump₀, _, hKW₀, _, hg₀_reg, hagree₀⟩ := exists_bumped_paramHam_ode hsys hK hKI
  let K_T : Set (PhaseSpace n × ConfigSpace l) :=
    (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
      (paramLagrangeDAlembertFlow T H f p.2 0 p.1, p.1.2)) '' (K ×ˢ Set.Icc 0 T)
  have hKT_eq₀ : K_T = (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
      odeTimeFlow T g_bump₀ p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T) :=
    Set.image_congr fun p hp ↦ (hagree₀ p.1 (hKW₀ hp.1) 0 h0_mem p.2 hp.2).symm
  have hK_T : IsCompact K_T := by
    rw [hKT_eq₀]
    exact (hK.prod isCompact_Icc).image_of_continuousOn
      ((continuousOn_odeTimeFlow_joint hg₀_reg).comp
        (continuous_snd.prodMk ((continuous_const (y := (0 : ℝ))).prodMk
          continuous_fst)).continuousOn
        fun p hp ↦ ⟨hp.2, h0_mem, trivial⟩)
  have hKT_Ω : K_T ⊆ Ω := by rintro _ ⟨p, hp, rfl⟩; exact ⟨trivial, (hKI hp.1).2⟩
  obtain ⟨η, hη, hthick_Ω⟩ := hK_T.exists_thickening_subset_open hΩ hKT_Ω
  let S_big : Set (PhaseSpace n × ConfigSpace l) := Metric.cthickening (η / 2) K_T
  have hS_big_Ω : S_big ⊆ Ω :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨η / 2, (half_pos hη).le⟩)
      (half_lt_self hη) K_T).trans hthick_Ω
  obtain ⟨W_big, g_bump, _, hSbig_W, _, hg_reg, hagree⟩ :=
    exists_bumped_paramHam_ode hsys hK_T.cthickening hS_big_Ω
  have hKT_Sbig : K_T ⊆ S_big :=
    (Metric.self_subset_thickening (half_pos hη) K_T).trans
      (Metric.thickening_subset_cthickening (η / 2) K_T)
  have hK_Wbig : K ⊆ W_big := fun x hx ↦
    hSbig_W (hKT_Sbig ⟨(x, 0), ⟨hx, h0_mem⟩,
      Prod.ext (paramLagrangeDAlembertFlow_self T H f h0_mem x) rfl⟩)
  have hKT_eq : (fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
      odeTimeFlow T g_bump p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T) = K_T :=
    Set.image_congr fun p hp ↦ hagree p.1 (hK_Wbig hp.1) 0 h0_mem p.2 hp.2
  let ρ : ℝ := η / 6
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨C_err, δ_max, hK_bar_c, hK_sub_c, hCerr, hδmax, hflow_c, hmain_c⟩ :=
    crNormOn_oneStep_error_of_defect_aux hg_reg hK hρ
  rw [hKT_eq] at hK_bar_c hK_sub_c hflow_c hmain_c
  let K_bar : Set (PhaseSpace n × ConfigSpace l) := Metric.cthickening ρ K_T
  let U_bar : Set (PhaseSpace n × ConfigSpace l) := Metric.thickening (2 * ρ) K_T
  have hU_bar : IsOpen U_bar := Metric.isOpen_thickening
  have hKbar_Ubar : K_bar ⊆ U_bar :=
    Metric.cthickening_subset_thickening (δ₁ := ⟨ρ, hρ.le⟩) (by change ρ < 2 * ρ; linarith) K_T
  have hUbar_Sbig : U_bar ⊆ S_big :=
    (Metric.thickening_subset_cthickening (2 * ρ) K_T).trans
      (Metric.cthickening_mono (by dsimp only [ρ]; linarith) K_T)
  have hUbar_Wbig : U_bar ⊆ W_big := hUbar_Sbig.trans hSbig_W
  have hUbar_Ω : U_bar ⊆ Ω := hUbar_Sbig.trans hS_big_Ω
  have hKbar_Ω : K_bar ⊆ Ω := hKbar_Ubar.trans hUbar_Ω
  let ι₁ : PhaseSpace n →L[ℝ] PhaseSpace n × ConfigSpace l :=
    ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)
  have hι₁ : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simp [ι₁, Prod.norm_def]
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  refine ⟨K_bar, U_bar, g_bump, ρ, C_err, δ_max, hK_bar_c, hKbar_Ω, hU_bar, hUbar_Ω, hK_sub_c,
    hKbar_Ubar, hρ, hCerr, hδmax, hg_reg, by rw [hKT_eq],
    fun x hx t₀ ht₀ t ht ↦ hagree x (hUbar_Wbig hx) t₀ ht₀ t ht,
    fun t ht x hx ↦ ?_,
    fun {U'} hU' hKbar_U' hU'_Ubar F_hat Δt δ hΔt0 hΔtT hδ0 hδmax' hF_sm hF_def k hkT ↦ ?_⟩
  · dsimp only
    rw [← hagree x (hK_Wbig hx) 0 h0_mem t ht]
    exact hflow_c t ht hx
  · have haug_sm : ∀ t ∈ Set.Icc 0 (T - Δt),
        ContDiffOn ℝ (r : ℕ∞) (augOneStep F_hat (t + Δt) t) U' := fun t ht ↦ by
      rw [show augOneStep F_hat (t + Δt) t = fun x ↦ (F_hat (t + Δt) t x, x.2) from
        funext fun x ↦ augOneStep_def F_hat (t + Δt) t x]
      exact (hF_sm t ht).prodMk contDiffOn_snd
    have haug_def : ∀ t ∈ Set.Icc 0 (T - Δt),
        crNormOn r K_bar
          (fun x ↦ augOneStep F_hat (t + Δt) t x - odeTimeFlow T g_bump (t + Δt) t x) ≤
          δ * Δt := fun t ht ↦ by
      have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2]⟩
      have hth_Icc : t + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hq_sm : ContDiffOn ℝ (r : ℕ∞)
          (fun x ↦ F_hat (t + Δt) t x - paramLagrangeDAlembertFlow T H f (t + Δt) t x) U' :=
        (hF_sm t ht).sub (((contDiffOn_paramLagrangeDAlembertFlow hsys ht_Icc hth_Icc).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))).mono (hU'_Ubar.trans hUbar_Ω))
      have heq_U' : Set.EqOn
          (fun x ↦ augOneStep F_hat (t + Δt) t x - odeTimeFlow T g_bump (t + Δt) t x)
          (⇑ι₁ ∘ fun x ↦ F_hat (t + Δt) t x - paramLagrangeDAlembertFlow T H f (t + Δt) t x) U' :=
        fun x hx ↦ by
          dsimp only [Function.comp_apply]
          rw [hagree x (hUbar_Wbig (hU'_Ubar hx)) t ht_Icc (t + Δt) hth_Icc]
          ext <;> simp [ι₁, augOneStep_def]
      exact (crNormOn_clm_comp_le_of_eqOn hK_bar_c hU' hKbar_U' hι₁ hq_sm heq_U').trans
        (hF_def t ht)
    obtain ⟨hmap_k, ⟨W_k, hW_k, hKW_k, hΦ_k⟩, herr_k⟩ :=
      hmain_c hU' hKbar_U' (augOneStep F_hat) Δt δ hΔt0 hΔtT hδ0 hδmax' haug_sm haug_def k hkT
    let W_k' : Set (PhaseSpace n × ConfigSpace l) := W_k ∩ U_bar
    have hW_k' : IsOpen W_k' := hW_k.inter hU_bar
    have hKW_k' : K ⊆ W_k' := Set.subset_inter hKW_k (hK_sub_c.trans hKbar_Ubar)
    have htk_Icc : (k : ℝ) * Δt ∈ Set.Icc 0 T := ⟨by positivity, hkT⟩
    have hpair_sm : ContDiffOn ℝ (r : ℕ∞)
        (fun x ↦ oneStepIter (augOneStep F_hat) Δt k x -
          odeTimeFlow T g_bump ((k : ℝ) * Δt) 0 x) W_k' :=
      (hΦ_k.mono Set.inter_subset_left).sub
        ((contDiff_odeTimeFlow hg_reg h0_mem htk_Icc).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn
    have heq_Wk' : Set.EqOn
        (fun x ↦ (oneStepIter (augOneStep F_hat) Δt k x).1 -
          paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x)
        (⇑π₁ ∘ fun x ↦ oneStepIter (augOneStep F_hat) Δt k x -
          odeTimeFlow T g_bump ((k : ℝ) * Δt) 0 x) W_k' := fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [hagree x (hUbar_Wbig hx.2) 0 h0_mem ((k : ℝ) * Δt) htk_Icc]
      simp [π₁]
    refine ⟨hmap_k, ⟨W_k', hW_k', hKW_k', Set.inter_subset_right.trans hUbar_Ω,
      hΦ_k.mono Set.inter_subset_left⟩, ?_⟩
    exact (crNormOn_clm_comp_le_of_eqOn hK hW_k' hKW_k' hπ₁ hpair_sm heq_Wk').trans herr_k

/-- Quantitative compact-set $C^r(K)$ global error bound for parametric augmented one-step
iterations against `paramLagrangeDAlembertFlow` on any compact subset `K ⊆ PhaseSpace n × I`. -/
theorem crNormOn_paramHam_oneStep_error_of_defect {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ (K_bar U_bar : Set (PhaseSpace n × ConfigSpace l)) (C_err δ_max : ℝ),
      IsCompact K_bar ∧ K_bar ⊆ Set.univ ×ˢ I ∧
      IsOpen U_bar ∧ U_bar ⊆ Set.univ ×ˢ I ∧
      K ⊆ K_bar ∧ K_bar ⊆ U_bar ∧ 0 < C_err ∧ 0 < δ_max ∧
      (∀ t ∈ Set.Icc 0 T,
        Set.MapsTo (fun x ↦ (paramLagrangeDAlembertFlow T H f t 0 x, x.2)) K K_bar) ∧
      ∀ (F_hat : ℝ → ℝ → PhaseSpace n × ConfigSpace l → PhaseSpace n) (Δt δ : ℝ),
        0 < Δt → Δt ≤ T → 0 ≤ δ → δ ≤ δ_max →
        (∀ t ∈ Set.Icc 0 (T - Δt), ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U_bar) →
        (∀ t ∈ Set.Icc 0 (T - Δt),
          crNormOn r K_bar
            (fun x ↦ F_hat (t + Δt) t x - paramLagrangeDAlembertFlow T H f (t + Δt) t x) ≤
            δ * Δt) →
        ∀ k : ℕ, (k : ℝ) * Δt ≤ T →
          Set.MapsTo (oneStepIter (augOneStep F_hat) Δt k) K K_bar ∧
          (∃ W_k : Set (PhaseSpace n × ConfigSpace l),
            IsOpen W_k ∧ K ⊆ W_k ∧ W_k ⊆ Set.univ ×ˢ I ∧
            ContDiffOn ℝ (r : ℕ∞) (oneStepIter (augOneStep F_hat) Δt k) W_k) ∧
          crNormOn r K
            (fun x ↦ (oneStepIter (augOneStep F_hat) Δt k x).1 -
              paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x) ≤ C_err * δ := by
  obtain ⟨K_bar, U_bar, _, _, C_err, δ_max, h1, h2, h3, h4, h5, h6, _, h7, h8, _, _, _, h9,
      hmain⟩ := crNormOn_paramHam_oneStep_error_of_defect_aux hsys hK hKI
  exact ⟨K_bar, U_bar, C_err, δ_max, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun F_hat Δt δ hΔt0 hΔtT hδ0 hδmax hsm hdef ↦
      hmain h3 h6 Set.Subset.rfl F_hat Δt δ hΔt0 hΔtT hδ0 hδmax hsm hdef⟩

private lemma norm_fderiv_augOneStep_le {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {F_hat : ℝ → ℝ → α × β → α} {t₁ t₀ : ℝ}
    {x : α × β} (hdiff : DifferentiableAt ℝ (F_hat t₁ t₀) x) {B : ℝ} (hB1 : 1 ≤ B)
    (hbound : ‖fderiv ℝ (F_hat t₁ t₀) x‖ ≤ B) :
    ‖fderiv ℝ (augOneStep F_hat t₁ t₀) x‖ ≤ B := by
  have hev : augOneStep F_hat t₁ t₀ =ᶠ[𝓝 x] fun y : α × β ↦ (F_hat t₁ t₀ y, y.2) :=
    Filter.Eventually.of_forall fun y ↦ augOneStep_def F_hat t₁ t₀ y
  rw [hev.fderiv_eq]
  have hf : HasFDerivAt (fun y : α × β ↦ (F_hat t₁ t₀ y, y.2))
      ((fderiv ℝ (F_hat t₁ t₀) x).prod (ContinuousLinearMap.snd ℝ α β)) x :=
    hdiff.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ α β).hasFDerivAt
  rw [hf.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hB1) fun v ↦ ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · exact ((fderiv ℝ (F_hat t₁ t₀) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg v))
  · exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) hB1)

/-- Local-step $C^r(K)$ convergence of parameter-dependent first-order one-step methods on compact
subsets `K ⊆ PhaseSpace n × I` towards `paramLagrangeDAlembertFlow`. -/
theorem crNormOn_paramHam_oneStep_convergence_local {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {F_hat : ℝ → ℝ → PhaseSpace n × ConfigSpace l → PhaseSpace n}
    (hMethod : ∀ S : Set (PhaseSpace n × ConfigSpace l), IsCompact S → S ⊆ Set.univ ×ˢ I →
      ∃ (U_S : Set (PhaseSpace n × ConfigSpace l)) (δ_S M_S L_S : ℝ),
        IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧
        ∀ Δt ∈ Set.Ioo 0 (min δ_S T), ∀ t ∈ Set.Icc 0 (T - Δt),
          ContDiffOn ℝ (r : ℕ∞) (F_hat (t + Δt) t) U_S ∧
          crNormOn r S
            (fun x ↦ F_hat (t + Δt) t x - paramLagrangeDAlembertFlow T H f (t + Δt) t x) ≤
            M_S * Δt ^ 2 ∧
          (∀ x ∈ S, ‖fderiv ℝ (F_hat (t + Δt) t) x‖ ≤ 1 + L_S * Δt))
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ (C_K Δt_K : ℝ), 0 < C_K ∧ 0 < Δt_K ∧
      ∀ Δt ∈ Set.Ioo 0 (min Δt_K T), ∀ k ≤ ⌊T / Δt⌋₊,
        crNormOn r K
          (fun x ↦ (oneStepIter (augOneStep F_hat) Δt k x).1 -
            paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x) ≤ C_K * Δt := by
  obtain ⟨K_bar, U_bar, g_bump, ρ, C_err, δ_max, hK_bar, hKbar_I, hU_bar, hUbar_I, hK_sub,
      hKbar_Ubar, hρ, hCerr_pos, hδmax_pos, hg_reg, hKbar_eq, hagree_Ubar, _, hdef_bound⟩ :=
    crNormOn_paramHam_oneStep_error_of_defect_aux hsys hK hKI
  obtain ⟨U_S, δ_S, M_S, L_S, hU_S, hKbar_US, hδS_pos, hMS_pos, hLS_pos, hS_spec⟩ :=
    hMethod K_bar hK_bar hKbar_I
  let U' : Set (PhaseSpace n × ConfigSpace l) := U_S ∩ U_bar
  have hU' : IsOpen U' := hU_S.inter hU_bar
  have hKbar_U' : K_bar ⊆ U' := Set.subset_inter hKbar_US hKbar_Ubar
  let C_0 : ℝ := ((Real.exp (L_S * T) - 1) / L_S) * M_S
  have hC0_pos : 0 < C_0 := by
    have hexp : 1 < Real.exp (L_S * T) := Real.one_lt_exp_iff.mpr (mul_pos hLS_pos hsys.1)
    have hsub : 0 < Real.exp (L_S * T) - 1 := sub_pos.mpr hexp
    dsimp only [C_0]; positivity
  let C_K : ℝ := max C_0 (C_err * M_S)
  have hCK_pos : 0 < C_K := lt_of_lt_of_le hC0_pos (le_max_left _ _)
  let Δt_K : ℝ := min δ_S (min (ρ / C_0) (δ_max / M_S))
  have hΔtK_pos : 0 < Δt_K := lt_min hδS_pos (lt_min (div_pos hρ hC0_pos)
    (div_pos hδmax_pos hMS_pos))
  refine ⟨C_K, Δt_K, hCK_pos, hΔtK_pos, fun Δt hΔt k hk ↦ ?_⟩
  have hΔt0 : 0 < Δt := hΔt.1
  have hΔtT : Δt ≤ T := hΔt.2.le.trans (min_le_right _ _)
  have hΔt_K : Δt < Δt_K := hΔt.2.trans_le (min_le_left _ _)
  have hΔt_S : Δt ∈ Set.Ioo 0 (min δ_S T) :=
    ⟨hΔt0, lt_min (hΔt_K.trans_le (min_le_left _ _)) (hΔt.2.trans_le (min_le_right _ _))⟩
  have hkT : (k : ℝ) * Δt ≤ T := mul_le_of_le_floor_div hsys.1 hΔt0 hk
  have hδ_le : M_S * Δt ≤ δ_max := by
    have hlt : Δt < δ_max / M_S :=
      hΔt_K.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact ((lt_div_iff₀ hMS_pos).mp hlt).le
  have hC0_le_ρ : C_0 * Δt ≤ ρ := by
    have hlt : Δt < ρ / C_0 :=
      hΔt_K.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]
    exact ((lt_div_iff₀ hC0_pos).mp hlt).le
  obtain ⟨_, ⟨W_k, hW_k, hKW_k, hWk_I, hΦ_k⟩, herr⟩ :=
    hdef_bound hU' hKbar_U' Set.inter_subset_right F_hat Δt (M_S * Δt) hΔt0 hΔtT
      (mul_nonneg hMS_pos.le hΔt0.le) hδ_le
      (fun t ht ↦ ((hS_spec Δt hΔt_S t ht).1).mono Set.inter_subset_left)
      (fun t ht ↦ by simpa [sq, mul_assoc] using (hS_spec Δt hΔt_S t ht).2.1)
      k hkT
  have hCerr_eq : C_err * (M_S * Δt) = (C_err * M_S) * Δt := by ring
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact (herr.trans_eq hCerr_eq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔt0.le)
  · have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hsys.1.le
    have htk_Icc : (k : ℝ) * Δt ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg k) hΔt0.le, hkT⟩
    have hdiff_sm : ContDiffOn ℝ (r : ℕ∞)
        (fun x ↦ (oneStepIter (augOneStep F_hat) Δt k x).1 -
          paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x) W_k :=
      (contDiff_fst.comp_contDiffOn hΦ_k).sub
        (((contDiffOn_paramLagrangeDAlembertFlow hsys h0_mem htk_Icc).of_le
          (Nat.cast_le.mpr (Nat.le_succ r))).mono hWk_I)
    rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hW_k hKW_k hdiff_sm hm)
      (mul_nonneg hCK_pos.le hΔt0.le)]
    intro m hm x hx
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hKbar_sub' : Metric.cthickening ρ
          ((fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦
            odeTimeFlow T g_bump p.2 0 p.1) '' (K ×ˢ Set.Icc 0 T)) ⊆ U' :=
        hKbar_eq ▸ hKbar_U'
      have hc0 := c0_oneStep_error_of_stab (F_hat := augOneStep F_hat)
        hr_pos hg_reg hU' hΔt0 hMS_pos hLS_pos hKbar_sub' hC0_le_ρ
        (fun t ht ↦ by
          rw [show augOneStep F_hat (t + Δt) t = fun y ↦ (F_hat (t + Δt) t y, y.2) from
            funext fun y ↦ augOneStep_def F_hat (t + Δt) t y]
          exact (((hS_spec Δt hΔt_S t ht).1).mono Set.inter_subset_left).prodMk contDiffOn_snd)
        (fun t ht y hy ↦ by
          have hy_Kbar : y ∈ K_bar := hKbar_eq ▸ hy
          have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2]⟩
          have hth_Icc : t + Δt ∈ Set.Icc 0 T :=
            ⟨by linarith [ht.1, hΔt0], by linarith [ht.2]⟩
          rw [augOneStep_def, hagree_Ubar y (hKbar_Ubar hy_Kbar) t ht_Icc (t + Δt) hth_Icc,
            Prod.norm_def]
          simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _)]
          have h0_sm : ContDiffOn ℝ (r : ℕ∞)
              (fun z ↦ F_hat (t + Δt) t z - paramLagrangeDAlembertFlow T H f (t + Δt) t z) U' :=
            (((hS_spec Δt hΔt_S t ht).1).mono Set.inter_subset_left).sub
              (((contDiffOn_paramLagrangeDAlembertFlow hsys ht_Icc hth_Icc).of_le
                (Nat.cast_le.mpr (Nat.le_succ r))).mono (Set.inter_subset_right.trans hUbar_I))
          have hpt := norm_iteratedFDeriv_le_crNormOn hK_bar hU' hKbar_U' h0_sm (Nat.zero_le r)
            hy_Kbar
          rw [norm_iteratedFDeriv_zero] at hpt
          exact hpt.trans (hS_spec Δt hΔt_S t ht).2.1)
        (fun t ht y hy ↦ by
          have hy_Kbar : y ∈ K_bar := hKbar_eq ▸ hy
          exact norm_fderiv_augOneStep_le
            (((hS_spec Δt hΔt_S t ht).1.contDiffAt
              (hU_S.mem_nhds (hKbar_US hy_Kbar))).differentiableAt
              (Nat.cast_ne_zero.mpr hr_pos.ne'))
            (by linarith [mul_pos hLS_pos hΔt0])
            ((hS_spec Δt hΔt_S t ht).2.2 y hy_Kbar))
        hkT hx
      have hx_Ubar : x ∈ U_bar := hKbar_Ubar (hK_sub hx)
      rw [hagree_Ubar x hx_Ubar 0 h0_mem ((k : ℝ) * Δt) htk_Icc] at hc0
      have hfst_le : ‖(oneStepIter (augOneStep F_hat) Δt k x).1 -
          paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x‖ ≤
          ‖oneStepIter (augOneStep F_hat) Δt k x -
            (paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x, x.2)‖ := by
        simpa only [Prod.fst_sub] using norm_fst_le
          (oneStepIter (augOneStep F_hat) Δt k x -
            (paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x, x.2))
      exact (hfst_le.trans hc0).trans
        (mul_le_mul_of_nonneg_right (le_max_left C_0 _) hΔt0.le)
    | succ q =>
      have hpt := norm_iteratedFDeriv_le_crNormOn hK hW_k hKW_k hdiff_sm hm hx
      exact ((hpt.trans herr).trans_eq hCerr_eq).trans
        (mul_le_mul_of_nonneg_right (le_max_right C_0 _) hΔt0.le)

end ParametricOneStep

end Papers.arxiv_2608_19688
end
end
