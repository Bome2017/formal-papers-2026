module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, Stephen J. Wright,
   "Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions",
   arXiv:2602.10470, https://arxiv.org/abs/2602.10470v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10470.Defs
public import Papers.arxiv_2602_10470.LocalConvergence
public import Papers.arxiv_2602_10470.VariationalTools

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth Unconstrained Specialization (`alg:newton1`, `cor:smooth`) and `eq:super2` Erratum

Section 4 (`L1541–1601`) of `arXiv:2602.10470` (`Ψ ≡ 0`, `alg:newton1`) and `eq:super2` erratum:
`subdifferential_zero_eq`, `fbStep_subdifferential_zero_eq`, `fbResNorm_subdifferential_zero_eq`,
`inexactResNorm_subdifferential_zero_eq`, `mem_solSet_subdifferential_zero_iff`,
`alg3_backtrack_terminates`, `alg3_lsbound`, `alg3_globalconv`, `cor_smooth`,
`cor_smooth_delta_two` (repaired `eq:super2`), `erratum_eq_super2_counterexample`,
`erratum_cor_smooth_counterexample`, and `erratum_cor_smooth_missing_hp_o_counterexample`.

Source: `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`).
`eq:super2` (`L1353–1354`, `L1588`) writes `(F(x_{t+1}) - F^*)^{1+s}` on the RHS instead of
`(F(x_t) - F^*)^{1+s}`; `cor:smooth` also omits `θ ≤ 1`, `δ ≤ 2`, `δ > 0`, and
`‖p̃_t‖ ^ (2 + δ) = o(d_t ^ ((q + 1) / q))` (or `eq:delta`, e.g. `δ = 2, q ≤ 1`).
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Asymptotics

section SmoothHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subdifferential of `Ψ ≡ 0` at every `x : H` is `{0}` (`L1544–1545`). -/
theorem subdifferential_zero_eq (x : H) :
    TauCeti.subdifferential (innerₗ H) (0 : H → EReal) x = {0} :=
  subdifferential_coe_eq_singleton (g := fun _ : H ↦ (0 : H)) (convexOn_const 0 convex_univ)
    (by simpa only [map_zero] using hasFDerivAt_const (0 : ℝ) x)

private lemma resolvent_subdifferential_zero_one (y : H) :
    MonotoneOperator.resolvent (TauCeti.subdifferential (innerₗ H) (0 : H → EReal)) 1 y = y := by
  have hex : ∃ z : H, ∃ u ∈ TauCeti.subdifferential (innerₗ H) (0 : H → EReal) z,
      z + (1 : ℝ) • u = y := ⟨y, 0, by simp [subdifferential_zero_eq], by simp⟩
  obtain ⟨u, hu, heq⟩ := MonotoneOperator.resolvent_spec_of_exists hex
  rw [subdifferential_zero_eq, Set.mem_singleton_iff] at hu; simpa [hu] using heq

/-- When `Ψ ≡ 0`, the forward-backward step equals `g x` (`L1545`). -/
theorem fbStep_subdifferential_zero_eq (g : H → H) (x : H) :
    fbStep g (TauCeti.subdifferential (innerₗ H) 0) x = g x := by
  rw [fbStep_def, resolvent_subdifferential_zero_one]; abel

/-- When `Ψ ≡ 0`, the forward-backward residual norm equals `‖g x‖` (`L1545`). -/
theorem fbResNorm_subdifferential_zero_eq (g : H → H) (x : H) :
    fbResNorm g (TauCeti.subdifferential (innerₗ H) 0) x = ‖g x‖ := by
  rw [fbResNorm_def, fbStep_subdifferential_zero_eq]

/-- When `Ψ ≡ 0`, the inexact subproblem residual norm is `‖g xt + Ht (x - xt)‖`. -/
theorem inexactResNorm_subdifferential_zero_eq (Ht : H →L[ℝ] H) (g : H → H) (xt x : H) :
    inexactResNorm (TauCeti.subdifferential (innerₗ H) 0) Ht g xt x = ‖g xt + Ht (x - xt)‖ := by
  rw [inexactResNorm_def, inexactStep_def, resolvent_subdifferential_zero_one, map_sub]
  congr 1; abel

/-- When `Ψ ≡ 0`, `x ∈ solSet g (∂0)` iff `g x = 0`. -/
theorem mem_solSet_subdifferential_zero_iff (g : H → H) (x : H) :
    x ∈ solSet g (TauCeti.subdifferential (innerₗ H) 0) ↔ g x = 0 := by
  rw [mem_solSet_iff, fbStep_subdifferential_zero_eq]

end SmoothHelpers

section Alg3Global

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma alg3_step_upper_bound {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L c ρ θ C_J ν : ℝ} {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hcand : IsSubprobCandidate g 0 H2 c ρ θ C_J ν xt xtilde Jt)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) {a : ℝ} (ha : 0 ≤ a) : f (xt + a • (xtilde - xt)) ≤
      f xt + (‖xtilde - xt‖ ^ 2 / 2) * (a ^ 2 * L - a * (c * ‖g xt‖ ^ ρ)) := by
  let p := xtilde - xt; rw [isSubprobCandidate_def] at hcand
  have h0 : ⟪g xt, p⟫_ℝ ≤ -(1 / 2 : ℝ) * ⟪(c * ‖g xt‖ ^ ρ) • p + Jt p, p⟫_ℝ := by
    simpa [p, fbResNorm_subdifferential_zero_eq] using (inner_add_psi_sub_le_of_subprobQuad
      (ψ := (0 : H → EReal)) (EReal.coe_ne_bot 0) (EReal.coe_ne_bot 0)
      (EReal.coe_ne_top 0) hcand.2.2.2.1).2
  have h2 : (c * ‖g xt‖ ^ ρ) * ‖p‖ ^ 2 ≤ ⟪(c * ‖g xt‖ ^ ρ) • p + Jt p, p⟫_ℝ := by
    rw [real_inner_comm, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith only [hcand.2.1 p]
  have hsm := hf_lip.apply_le_add_inner_add_div_norm_sq xt (xt + a • p)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha, mul_pow] at hsm
  linarith only [hsm, mul_le_mul_of_nonneg_left (by linarith only [h0, h2] :
    ⟪g xt, p⟫_ℝ ≤ -(1 / 2 : ℝ) * ((c * ‖g xt‖ ^ ρ) * ‖p‖ ^ 2)) ha]

private lemma norm_grad_le_of_subprobCandidate {g : H → H} {H2 : H → H →L[ℝ] H}
    {c ρ θ C_J ν : ℝ} {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hcand : IsSubprobCandidate g 0 H2 c ρ θ C_J ν xt xtilde Jt) (hν0 : 0 ≤ ν) :
    (1 - ν) * ‖g xt‖ ≤ ‖(c * ‖g xt‖ ^ ρ) • ContinuousLinearMap.id ℝ H + Jt‖ * ‖xtilde - xt‖ := by
  let Ht := (c * ‖g xt‖ ^ ρ) • ContinuousLinearMap.id ℝ H + Jt
  rw [isSubprobCandidate_def] at hcand
  have hstop : ‖g xt + Ht (xtilde - xt)‖ ≤ ν * ‖g xt‖ := by
    rw [← inexactResNorm_subdifferential_zero_eq]; simpa only [fbResNorm_subdifferential_zero_eq]
      using hcand.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hν0)
  have htri := norm_sub_le (g xt + Ht (xtilde - xt)) (Ht (xtilde - xt))
  rw [add_sub_cancel_right] at htri
  exact (by linarith only [hstop, htri] : (1 - ν) * ‖g xt‖ ≤ _).trans (Ht.le_opNorm _)

private lemma alg3_subprob_p_ne_zero {g : H → H} {H2 : H → H →L[ℝ] H}
    {c ρ θ C_J ν : ℝ} {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hcand : IsSubprobCandidate g 0 H2 c ρ θ C_J ν xt xtilde Jt)
    (hν : ν ∈ Set.Ico 0 1) (hg_pos : 0 < ‖g xt‖) : xtilde - xt ≠ 0 := fun hp0 ↦ by
  have hbd := norm_grad_le_of_subprobCandidate hcand hν.1
  rw [hp0, norm_zero, mul_zero] at hbd; linarith only [hbd, mul_pos (sub_pos.mpr hν.2) hg_pos]

private lemma alg3_armijo_of_le {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L c ρ θ C_J ν γ δ a : ℝ} {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hcand : IsSubprobCandidate g 0 H2 c ρ θ C_J ν xt xtilde Jt)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (ha : 0 < a) (hp : xtilde - xt ≠ 0)
    (hmul : a * (L + 2 * γ * ‖xtilde - xt‖ ^ δ) ≤ c * ‖g xt‖ ^ ρ) :
    f (xt + a • (xtilde - xt)) ≤ f xt - γ * a ^ 2 * ‖xtilde - xt‖ ^ (2 + δ) := by
  have hlin : a ^ 2 * L - a * (c * ‖g xt‖ ^ ρ) ≤ -2 * γ * a ^ 2 * ‖xtilde - xt‖ ^ δ := by
    nlinarith only [mul_le_mul_of_nonneg_left hmul ha.le]
  have h_rhs : (‖xtilde - xt‖ ^ 2 / 2) * (-2 * γ * a ^ 2 * ‖xtilde - xt‖ ^ δ) =
      -(γ * a ^ 2 * ‖xtilde - xt‖ ^ (2 + δ)) := by
    rw [Real.rpow_add (norm_pos_iff.mpr hp), Real.rpow_two]; ring
  linarith only [alg3_step_upper_bound hcand hf_lip ha.le,
    mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ ‖xtilde - xt‖ ^ 2 / 2), h_rhs]

private lemma alg3BacktrackExp_eq_zero {f : H → ℝ} {β γ δ : ℝ} {xt p : H}
    (h : f (xt + p) ≤ f xt - γ * ‖p‖ ^ (2 + δ)) : alg3BacktrackExp f β γ δ xt p = 0 := by
  classical
  rw [alg3BacktrackExp_def]; split_ifs
  exacts [Nat.eq_zero_of_le_zero (Nat.find_le (by simpa using h)), rfl]

/-- Finite termination and Armijo-type sufficient decrease of Algorithm 3 (`alg:newton1`). -/
theorem alg3_backtrack_terminates {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (htrace : IsAlg3Trace f g H2 β γ ν ρ θ c C_J δ x xtilde J α)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) {t : ℕ}
    (hp_ne : xtilde t - x t ≠ 0) (hg_pos : 0 < ‖g (x t)‖) :
    (∃ m : ℕ, f (x t + β ^ m • (xtilde t - x t)) ≤
        f (x t) - γ * (β ^ m) ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) ∧
    f (x (t + 1)) ≤ f (x t) - γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) := by
  classical
  rw [isAlg3Trace_def] at htrace; rcases htrace with ⟨hβ, hγ, -, -, -, hc, -, -, hstep⟩
  rcases hstep t with ⟨hcand, -, hrun⟩
  have hden : 0 < L + 2 * γ * ‖xtilde t - x t‖ ^ δ := add_pos_of_nonneg_of_pos hf_lip.nonneg
    (mul_pos (mul_pos zero_lt_two hγ.1) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp_ne) δ))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hg_pos ρ)) (inv_pos.mpr hden)) hβ.2
  have hex : ∃ m' : ℕ, f (x t + β ^ m' • (xtilde t - x t)) ≤
      f (x t) - γ * (β ^ m') ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) := ⟨m, alg3_armijo_of_le hcand
    hf_lip (pow_pos hβ.1 m) hp_ne ((lt_div_iff₀ hden).mp (by simpa [div_eq_mul_inv] using hm)).le⟩
  obtain ⟨hα, hx_next⟩ := hrun fun h ↦
    h.elim hp_ne fun h0 ↦ hg_pos.ne' (by rwa [fbResNorm_subdifferential_zero_eq] at h0)
  exact ⟨hex,
    by rw [hx_next, hα]; simp only [alg3BacktrackExp_def, hex, dite_true]; exact Nat.find_spec hex⟩

/-- Explicit backtracking step-size lower bound (`eq:lsbound`) for Algorithm 3 (`alg:newton1`). -/
theorem alg3_lsbound {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (htrace : IsAlg3Trace f g H2 β γ ν ρ θ c C_J δ x xtilde J α)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (t : ℕ) : α t = 1 ∨
      α t ≥ β * (c * ‖g (x t)‖ ^ ρ) * (L + 2 * γ * ‖xtilde t - x t‖ ^ δ)⁻¹ := by
  classical
  let B₀ := TauCeti.subdifferential (innerₗ H) (0 : H → EReal); let p : H := xtilde t - x t
  have htr := htrace; rw [isAlg3Trace_def] at htr; rcases htr with ⟨hβ, hγ, -, -, -, -, -, -, hstep⟩
  rcases hstep t with ⟨hcand, hterm_run, hrun⟩
  by_cases hterm : p = 0 ∨ fbResNorm g B₀ (x t) = 0
  · exact Or.inl (hterm_run hterm).1
  · have hp_ne : p ≠ 0 := fun h ↦ hterm (Or.inl h)
    have hg_pos : 0 < ‖g (x t)‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦
      hterm (Or.inr (by rw [fbResNorm_subdifferential_zero_eq, ← h]))
    obtain ⟨hex, -⟩ := alg3_backtrack_terminates htrace hf_lip hp_ne hg_pos
    obtain ⟨hα, -⟩ := hrun hterm
    rcases Nat.eq_zero_or_pos (alg3BacktrackExp f β γ δ (x t) p) with h0 | hmt_pos
    · exact Or.inl (by rw [hα, h0, pow_zero])
    · right; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmt_pos.ne'
      have hfail : ¬ (f (x t + β ^ k • p) ≤ f (x t) - γ * (β ^ k) ^ 2 * ‖p‖ ^ (2 + δ)) :=
        Nat.find_min hex (by simp only [alg3BacktrackExp_def, p, hex, dite_true] at hk; omega)
      have hlt3 : c * ‖g (x t)‖ ^ ρ < β ^ k * (L + 2 * γ * ‖p‖ ^ δ) := by
        by_contra hle; exact hfail (alg3_armijo_of_le hcand hf_lip (pow_pos hβ.1 k) hp_ne
          (not_lt.mp hle))
      have hden : 0 < L + 2 * γ * ‖p‖ ^ δ := add_pos_of_nonneg_of_pos hf_lip.nonneg
        (mul_pos (mul_pos zero_lt_two hγ.1) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp_ne) δ))
      have hmul := mul_lt_mul_of_pos_left ((div_lt_iff₀ hden).mpr hlt3) hβ.1
      rw [div_eq_mul_inv] at hmul; rw [hα, hk, pow_succ']; linarith only [hmul]

/-- Global convergence (`eq:globalconv`) of Algorithm 3 (`alg:newton1`). -/
theorem alg3_globalconv {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (htrace : IsAlg3Trace f g H2 β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hg_deriv : ∀ z : H, HasFDerivAt g (H2 z) z) (hf_bdd : ∃ Fbar : ℝ, ∀ z : H, Fbar ≤ f z) :
    (∃ t₀ : ℕ, ‖g (x t₀)‖ = 0 ∧ ∀ t ≥ t₀, x t = x t₀) ∨
      ((∀ t : ℕ, 0 < ‖g (x t)‖) ∧ Tendsto (fun t ↦ ‖g (x t)‖) atTop (𝓝 0)) := by
  have htr := htrace; rw [isAlg3Trace_def] at htr
  rcases htr with ⟨hβ, hγ, hν, hρ, hθ, hc, hCJ, hδ, hstep⟩
  have hβ0 := hβ.1; have hγ0 := hγ.1; have hL0 := hf_lip.nonneg
  by_cases hterm : ∃ t₀ : ℕ, ‖g (x t₀)‖ = 0
  · obtain ⟨t₀, ht₀⟩ := hterm; refine Or.inl ⟨t₀, ht₀, Nat.le_induction rfl fun k _ ih ↦ ?_⟩
    rw [((hstep k).2.1 (Or.inr (by rw [fbResNorm_subdifferential_zero_eq, ih, ht₀]))).2, ih]
  · right; push Not at hterm
    have hg_pos : ∀ t : ℕ, 0 < ‖g (x t)‖ :=
      fun t ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hterm t))
    have hp_ne : ∀ t : ℕ, xtilde t - x t ≠ 0 :=
      fun t ↦ alg3_subprob_p_ne_zero (hstep t).1 hν (hg_pos t)
    obtain ⟨Fbar, hFbar⟩ := hf_bdd
    have hsumm : Summable (fun t ↦ γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) :=
      summable_of_sum_range_le (c := f (x 0) - Fbar) (fun _ ↦ by positivity) fun N ↦ by
        have hsum := Finset.sum_le_sum (s := Finset.range N) fun t _ ↦
          show γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) ≤ f (x t) - f (x (t + 1)) by
            linarith only [(alg3_backtrack_terminates htrace hf_lip (hp_ne t) (hg_pos t)).2]
        rw [Finset.sum_range_sub' (fun t ↦ f (x t)) N] at hsum; linarith only [hsum, hFbar (x N)]
    have hsh1 : Tendsto (fun t ↦ α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) atTop (𝓝 0) := by
      simpa [hγ0.ne', mul_assoc] using hsumm.tendsto_atTop_zero.const_mul γ⁻¹
    have hH2_le : ∀ z : H, ‖H2 z‖ ≤ L := fun z ↦ norm_fderiv_le_of_lipschitz_nhds hL0
      (hg_deriv z) (Eventually.of_forall fun y ↦ hf_lip.lipschitz y z)
    refine ⟨hg_pos, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩; by_contra hnot; push Not at hnot
    let r t := ‖g (x t)‖; let m₀ := min 1 η; let M_op := L + 2 + c + C_J
    let p_min := (1 - ν) * m₀ / M_op; let μ_min := c * η ^ ρ; let M_den := L + 2 * γ
    have hM_op : 0 < M_op := by positivity
    have hp_min : 0 < p_min := div_pos (mul_pos (sub_pos.mpr hν.2) (lt_min one_pos hη)) hM_op
    have hq_min : 0 < min p_min 1 := lt_min hp_min one_pos
    have hδ2_nn : 0 ≤ 2 + δ := by linarith only [hδ]
    let eps₀ := min 1 (β ^ 2 * μ_min ^ 2 * M_den⁻¹ ^ 2) * (min p_min 1) ^ (2 + δ)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsh1 eps₀ (by positivity)
    obtain ⟨t, htN, hrt_ge⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hrt_ge
    have h_small := hN t htN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_small
    let P := ‖xtilde t - x t‖
    have hP_ge : p_min ≤ P := by
      have hcand := (hstep t).1; have hbd := norm_grad_le_of_subprobCandidate hcand hν.1
      rw [isSubprobCandidate_def] at hcand
      let Ht := (c * r t ^ ρ) • ContinuousLinearMap.id ℝ H + J t
      have hJ_err : ‖J t - H2 (x t)‖ ≤ C_J * r t ^ θ := by
        simpa [r, fbResNorm_subdifferential_zero_eq] using hcand.2.2.1
      have h1 : ‖(c * r t ^ ρ) • ContinuousLinearMap.id ℝ H‖ ≤ c * r t ^ ρ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      have hr_pow {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) : r t ^ e ≤ max 1 (r t) :=
        (le_total (r t) 1).elim
          (fun h ↦ (Real.rpow_le_one (hg_pos t).le h he0).trans (le_max_left _ _)) fun h ↦
          ((Real.rpow_le_rpow_of_exponent_le h he1).trans_eq (Real.rpow_one _)).trans
            (le_max_right _ _)
      have hHt_max : ‖Ht‖ ≤ M_op * max 1 (r t) := by
        have h2 := (norm_add_le _ _).trans
          (add_le_add h1 ((norm_add_le _ _).trans (add_le_add hJ_err (hH2_le (x t)))))
        rw [show (c * r t ^ ρ) • ContinuousLinearMap.id ℝ H + ((J t - H2 (x t)) + H2 (x t)) = Ht
          by dsimp [Ht]; abel] at h2
        dsimp [M_op]; nlinarith only [h2, hL0, hc, hCJ, hr_pow hρ.1.le hρ.2,
          hr_pow (hρ.1.le.trans hθ) hθ1, le_max_left 1 (r t)]
      have h1' := hbd.trans (mul_le_mul_of_nonneg_right hHt_max (norm_nonneg _))
      refine (div_le_iff₀ hM_op).mpr ?_; rcases le_total (r t) 1 with hr1 | hr1
      · rw [max_eq_left hr1, mul_one] at h1'
        nlinarith only [h1', (min_le_right 1 η).trans hrt_ge, hν.2]
      · rw [max_eq_right hr1] at h1'; have h2 : 1 - ν ≤ M_op * P :=
          le_of_mul_le_mul_right (h1'.trans_eq (by dsimp [r, P]; ring)) (hg_pos t)
        nlinarith only [h2, min_le_left (1 : ℝ) η, hν.2]
    have hP_pos : 0 < P := lt_of_lt_of_le hp_min hP_ge
    suffices h_ge_eps : eps₀ ≤ α t ^ 2 * P ^ (2 + δ) by linarith only [h_small, h_ge_eps]
    rcases alg3_lsbound htrace hf_lip t with hα1 | hα_lb
    · rw [hα1, one_pow, one_mul]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by simpa using Real.rpow_le_rpow hq_min.le ((min_le_left _ _).trans hP_ge) hδ2_nn)
    · let M := max 1 P
      have hM1 : 1 ≤ M := le_max_left 1 P; have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
      have hinv : M_den⁻¹ * M ^ (-δ) ≤ (L + 2 * γ * P ^ δ)⁻¹ := by
        rw [Real.rpow_neg hM_pos.le, ← mul_inv]
        refine inv_anti₀ (add_pos_of_nonneg_of_pos hL0 (by positivity)) ?_
        dsimp [M_den]; nlinarith only [hL0, hγ0, Real.one_le_rpow hM1 hδ,
          Real.rpow_le_rpow hP_pos.le (le_max_right 1 P) hδ]
      have hsq : (β * μ_min * M_den⁻¹) ^ 2 * (M ^ (-δ)) ^ 2 ≤ α t ^ 2 := by
        have h1 : β * μ_min * M_den⁻¹ * M ^ (-δ) ≤ α t := by
          rw [mul_assoc (β * μ_min)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hη.le hrt_ge hρ.1.le) hc.le) hβ0.le) hinv
            (by positivity) (by positivity)).trans hα_lb
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
      have hqM : min p_min 1 ≤ M⁻¹ * P := (le_total P 1).elim
        (fun h ↦ by simpa [M, max_eq_left h] using (min_le_left p_min 1).trans hP_ge)
        (fun h ↦ by simp [M, max_eq_right h, inv_mul_cancel₀ hP_pos.ne'])
      have hq_pow : (min p_min 1) ^ (2 + δ) ≤ (M ^ (-δ)) ^ 2 * P ^ (2 + δ) :=
        ((Real.rpow_le_rpow hq_min.le hqM hδ2_nn).trans_eq (by
          rw [Real.mul_rpow (inv_pos.mpr hM_pos).le hP_pos.le, Real.inv_rpow hM_pos.le,
            ← Real.rpow_neg hM_pos.le])).trans (mul_le_mul_of_nonneg_right (by
          rw [← Real.rpow_natCast (M ^ (-δ)) 2, ← Real.rpow_mul hM_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith only [hδ2]))
          (Real.rpow_nonneg hP_pos.le _))
      have h1_eps : eps₀ ≤ (β * μ_min * M_den⁻¹) ^ 2 * (min p_min 1) ^ (2 + δ) :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans_eq (by ring)) (by positivity)
      exact h1_eps.trans (((mul_le_mul_of_nonneg_left hq_pow (sq_nonneg _)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hP_pos.le _)))

end Alg3Global

section SmoothCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma convex_zero_epigraph : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} :=
  fun _ hp _ hq _ _ ha hb _ ↦ EReal.coe_nonneg.2
    (add_nonneg (mul_nonneg ha (by simpa using hp)) (mul_nonneg hb (by simpa using hq)))

private lemma smooth_isMaximalMonotone :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) (0 : H → EReal)) :=
  MonotoneOperator.isMaximalMonotone_subdifferential ⟨fun _ ↦ EReal.coe_ne_bot 0, 0,
    EReal.coe_ne_top 0⟩ convex_zero_epigraph continuous_const.lowerSemicontinuous

private lemma tendsto_rpow_zero_of_tendsto_zero {u : ℕ → ℝ} (hu_nn : ∀ t, 0 ≤ u t)
    (hu : Tendsto u atTop (𝓝 0)) {α : ℝ} (hα : 0 < α) : Tendsto (fun t ↦ u t ^ α) atTop (𝓝 0) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ (Metric.tendsto_atTop.mp hu ((ε / 2) ^ (1 / α))
    (by positivity)).imp fun _ hN t ht ↦ by
      have hlt := hN t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn t)] at hlt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hu_nn t) α)]
      linarith [(Real.rpow_le_rpow (hu_nn t) hlt.le hα.le).trans_eq
        (by rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hα.ne', Real.rpow_one])]

omit [CompleteSpace H] in
private lemma infDist_tendsto_zero_of_res_tendsto {g : H → H} {κ ε q : ℝ} {x : ℕ → H}
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) 0) κ ε q)
    (hr_lim : Tendsto (fun t ↦ ‖g (x t)‖) atTop (𝓝 0)) : Tendsto (fun t ↦
      Metric.infDist (x t) (solSet g (TauCeti.subdifferential (innerₗ H) 0))) atTop (𝓝 0) := by
  rcases hasHolderErrorBound_iff.mp heb with ⟨hκ, hε, hq_pos, heb_bd⟩
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    ((hr_lim.eventually (Iic_mem_nhds hε)).mono fun t ht ↦ by
      simpa [fbResNorm_subdifferential_zero_eq] using
        heb_bd (x t) (by rwa [fbResNorm_subdifferential_zero_eq]))
    (by simpa using (tendsto_rpow_zero_of_tendsto_zero (fun _ ↦ norm_nonneg _)
      hr_lim hq_pos).const_mul κ)

omit [CompleteSpace H] in
private lemma smooth_obj_gap_nonneg {f : H → ℝ} {g : H → H} {L : ℝ} {xBar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) 0)) (z : H) :
    0 ≤ f z - f xBar := by
  have hmin := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt xBar) z
  rw [(mem_solSet_subdifferential_zero_iff g xBar).mp hxBar, inner_zero_left, add_zero] at hmin
  linarith only [hmin]

private lemma superlinear_of_eventually_zero {u : ℕ → ℝ} {s : ℝ}
    (hu_nn : ∀ t : ℕ, 0 ≤ u t) (hu0 : ∃ t₀ : ℕ, ∀ t ≥ t₀, u t = 0) :
    ((fun t ↦ u (t + 1)) =O[atTop] (fun t ↦ u t ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo u 0 :=
  hu0.elim fun t₀ ht₀ ↦ ⟨Asymptotics.isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨t₀, fun t ht ↦ by
    rw [ht₀ (t + 1) (by omega), norm_zero, one_mul]; exact norm_nonneg _⟩⟩,
    fun r hr ↦ eventually_atTop.mpr ⟨t₀, fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn (t + 1)), ht₀ (t + 1) (by omega)]
      exact mul_nonneg hr.le dist_nonneg⟩⟩

private lemma isBigO_and_qsuperlinear_of_eventually_le_mul_rpow {u : ℕ → ℝ} {C s : ℝ} {t₀ : ℕ}
    (hu_nn : ∀ t : ℕ, 0 ≤ u t) (hu_lim : Tendsto u atTop (𝓝 0)) (hs : 0 < s)
    (hev : ∀ t ≥ t₀, u (t + 1) ≤ C * u t ^ (1 + s)) :
    ((fun t ↦ u (t + 1)) =O[atTop] (fun t ↦ u t ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo u 0 :=
  have hev' : ∀ᶠ t in atTop, u (t + 1) ≤ C * u t ^ (1 + s) := eventually_atTop.mpr ⟨t₀, hev⟩
  ⟨Asymptotics.isBigO_iff.mpr ⟨C, hev'.mono fun t ht ↦ by
    rwa [Real.norm_of_nonneg (hu_nn (t + 1)), Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn t) _)]⟩,
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul
      (by simpa using (tendsto_rpow_zero_of_tendsto_zero hu_nn hu_lim hs).const_mul C)
      (hev'.mono fun t ht ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn (t + 1)),
        Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn t), mul_assoc, mul_comm (u t ^ s),
        ← Real.rpow_one_add' (hu_nn t) (by linarith)])⟩

private lemma cor_smooth_term_aux {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ} {xBar : H}
    (s : ℝ) (htrace : IsAlg3Trace f g H2 β γ ν ρ θ c C_J δ x xtilde J α)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) 0))
    {t₀ : ℕ} (ht₀_g : ‖g (x t₀)‖ = 0) (ht₀_x : ∀ t ≥ t₀, x t = x t₀) :
    let B₀ := TauCeti.subdifferential (innerₗ H) (0 : H → EReal)
    let dSeq := fun t ↦ Metric.infDist (x t) (solSet g B₀)
    let rSeq := fun t ↦ ‖g (x t)‖; let fSeq := fun t ↦ f (x t) - f xBar
    (∃ t₁ : ℕ, ∀ t ≥ t₁, α t = 1) ∧ ((fun t ↦ dSeq (t + 1)) =O[atTop] (fun t ↦ dSeq t ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo dSeq 0 ∧
    ((fun t ↦ rSeq (t + 1)) =O[atTop] (fun t ↦ rSeq t ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo rSeq 0 ∧
    ((fun t ↦ fSeq (t + 1)) =O[atTop] (fun t ↦ fSeq t ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo fSeq 0 := by
  rw [isAlg3Trace_def] at htrace; let B₀ := TauCeti.subdifferential (innerₗ H) (0 : H → EReal)
  let dSeq := fun t ↦ Metric.infDist (x t) (solSet g B₀)
  let rSeq := fun t ↦ ‖g (x t)‖; let fSeq := fun t ↦ f (x t) - f xBar
  have hgap_nn := fun t ↦ smooth_obj_gap_nonneg hf_conv hf_lip hxBar (x t)
  have hd := superlinear_of_eventually_zero (u := dSeq) (s := s) (fun _ ↦ Metric.infDist_nonneg)
    ⟨t₀, fun t ht ↦ Metric.infDist_zero_of_mem
      (by rw [mem_solSet_subdifferential_zero_iff, ht₀_x t ht]; exact norm_eq_zero.mp ht₀_g)⟩
  have hr := superlinear_of_eventually_zero (u := rSeq) (s := s) (fun _ ↦ norm_nonneg _)
    ⟨t₀, fun t ht ↦ by dsimp [rSeq]; rw [ht₀_x t ht, ht₀_g]⟩
  have hgap := superlinear_of_eventually_zero (u := fSeq) (s := s) hgap_nn ⟨t₀, fun t ht ↦
    le_antisymm ((sub_le_norm_grad_mul_infDist hf_conv hf_lip.hasFDerivAt hxBar (x t)).trans_eq
      (by simp [ht₀_x t ht, ht₀_g])) (hgap_nn t)⟩
  exact ⟨⟨t₀, fun t ht ↦ ((htrace.2.2.2.2.2.2.2.2 t).2.1
    (Or.inr (by rw [fbResNorm_subdifferential_zero_eq, ht₀_x t ht, ht₀_g]))).1⟩,
    hd.1, hd.2, hr.1, hr.2, hgap.1, hgap.2⟩

/-- Local superlinear convergence of Algorithm 3 (`cor:smooth`, `L1581–1601`, repaired `eq:super2`)
for general `δ ≤ 2` under `‖p̃_t‖ ^ (2 + δ) = o(d_t ^ ((q + 1) / q))`. -/
theorem cor_smooth {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L β γ ν ρ θ c C_J δ p ζ κ ε q : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    {xBar : H} (htrace : IsAlg3Trace f g H2 β γ ν ρ θ c C_J δ x xtilde J α) (hθ1 : θ ≤ 1)
    (hδ2 : δ ≤ 2) (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hg_deriv : ∀ z : H, HasFDerivAt g (H2 z) z) (hDA : HasHolderDerivOn p ζ g H2
      {z : H | fbResNorm g (TauCeti.subdifferential (innerₗ H) 0) z ≤ ε})
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) 0) κ ε q)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) 0))
    (hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + δ)) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g (TauCeti.subdifferential (innerₗ H) 0)) ^
        ((q + 1) / q))) :
    let B₀ := TauCeti.subdifferential (innerₗ H) (0 : H → EReal)
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ (∀ t : ℕ, α t = 1 ∨
      α t ≥ β * (c * ‖g (x t)‖ ^ ρ) * (L + 2 * γ * ‖xtilde t - x t‖ ^ δ)⁻¹) ∧
    ((∃ t₀ : ℕ, ‖g (x t₀)‖ = 0 ∧ ∀ t ≥ t₀, x t = x t₀) ∨
      ((∀ t : ℕ, 0 < ‖g (x t)‖) ∧ Tendsto (fun t ↦ ‖g (x t)‖) atTop (𝓝 0))) ∧
    (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1) ∧ ((fun t ↦ Metric.infDist (x (t + 1)) (solSet g B₀)) =O[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B₀) ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo (fun t ↦ Metric.infDist (x t) (solSet g B₀)) 0 ∧
    ((fun t ↦ ‖g (x (t + 1))‖) =O[atTop] (fun t ↦ ‖g (x t)‖ ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo (fun t ↦ ‖g (x t)‖) 0 ∧
    ((fun t ↦ f (x (t + 1)) - f xBar) =O[atTop] (fun t ↦ (f (x t) - f xBar) ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo (fun t ↦ f (x t) - f xBar) 0 := by
  intro B₀ s; have hls := alg3_lsbound htrace hf_lip
  rcases alg3_globalconv htrace hθ1 hδ2 hf_lip hg_deriv
      ⟨f xBar, fun z ↦ sub_nonneg.mp (smooth_obj_gap_nonneg hf_conv hf_lip hxBar z)⟩ with
      ⟨t₀, ht₀_g, ht₀_x⟩ | ⟨hg_pos, hr_lim⟩
  · exact ⟨by dsimp [s]; linarith only [lt_min hIneq.1 (lt_min hIneq.2.1 hIneq.2.2)], hls,
      Or.inl ⟨t₀, ht₀_g, ht₀_x⟩, cor_smooth_term_aux s htrace hf_conv hf_lip hxBar ht₀_g ht₀_x⟩
  · rw [isAlg3Trace_def] at htrace; rcases htrace with ⟨-, hγ, hν, hρ, hθ, hc, hCJ, -, hstep⟩
    obtain ⟨hs_pos, ε₁, hε₁, C_d, -, C_r, -, C_final, hC_final, h_onestep⟩ :=
      oneStep_superlinear_holder_pos hf_lip.continuous_grad (smooth_isMaximalMonotone (H := H))
        ⟨xBar, hxBar⟩ heb hf_lip.nonneg (fun x _ y _ ↦ hf_lip.lipschitz x y) hDA hc hρ.1.le hθ hCJ
        hν.1 hIneq
    obtain ⟨hδ₁_pos, hκ₂_pos, hgrowth_bd⟩ := compositeObj_growth_of_holderErrorBound
      (ψ := (0 : H → EReal)) ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
      convex_zero_epigraph continuous_const.lowerSemicontinuous hf_conv hf_lip hxBar heb
    rcases hasHolderErrorBound_iff.mp heb with ⟨hκ, -, hq_pos, heb_bd⟩
    let r t := ‖g (x t)‖; let d t := Metric.infDist (x t) (solSet g B₀)
    let gap t := f (x t) - f xBar; let κ₂ : ℝ := (1 / 2 : ℝ) * (1 / (2 * κ)) ^ (1 / q)
    have hgap_nn := fun t ↦ smooth_obj_gap_nonneg hf_conv hf_lip hxBar (x t)
    have hd_lim := infDist_tendsto_zero_of_res_tendsto heb hr_lim
    have hgap_lim : Tendsto gap atTop (𝓝 0) := squeeze_zero hgap_nn
      (fun t ↦ sub_le_norm_grad_mul_infDist hf_conv hf_lip.hasFDerivAt hxBar (x t))
      (by simpa using hr_lim.mul hd_lim)
    have hq1_pos : 0 < 1 + q := by linarith
    have hp_o_bd : ∀ᶠ t in atTop, γ * ‖xtilde t - x t‖ ^ (2 + δ) ≤ (κ₂ / 2) * d t ^ ((q + 1) / q) :=
      (Asymptotics.isLittleO_iff.mp hp_o (div_pos hκ₂_pos (mul_pos two_pos hγ.1))).mono
        fun t ht ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _)] at ht
          have h_eq : γ * (κ₂ / (2 * γ)) = κ₂ / 2 := by field_simp [hγ.1.ne']
          exact (mul_le_mul_of_nonneg_left ht hγ.1.le).trans_eq
            (by dsimp [d]; rw [← mul_assoc, h_eq])
    have h_pow_lim : Tendsto (fun t ↦ (κ * C_final ^ (1 + q)) * d t ^ (s * (1 + q) / q))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_zero_of_tendsto_zero (fun _ ↦ Metric.infDist_nonneg) hd_lim
        (div_pos (mul_pos hs_pos hq1_pos) hq_pos)).const_mul _
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp ((hr_lim.eventually (Iic_mem_nhds hε₁.1)).and
      ((hd_lim.eventually (Iic_mem_nhds hδ₁_pos)).and
        (hp_o_bd.and (h_pow_lim.eventually (Iic_mem_nhds (half_pos hκ₂_pos))))))
    have hunit : ∀ t ≥ t₀, α t = 1 ∧ d (t + 1) ≤ C_d * d t ^ (1 + s) ∧
        r (t + 1) ≤ C_r * r t ^ (1 + s) ∧
        gap (t + 1) ≤ (κ * C_final ^ (1 + q) * κ₂⁻¹ ^ (1 + s)) * gap t ^ (1 + s) := by
      intro t ht; obtain ⟨hrt_le, hdt_le, hpo_t, hpow_t⟩ := ht₀ t ht
      have hd_nn : 0 ≤ d t := Metric.infDist_nonneg; have hcand := (hstep t).1
      rw [isSubprobCandidate_def] at hcand
      have hrt_fb : fbResNorm g B₀ (x t) ≤ ε₁ := by rwa [fbResNorm_subdifferential_zero_eq]
      obtain ⟨h_contr, h_final, h_r_bd, h_d_bd⟩ := h_onestep
        (by rw [fbResNorm_subdifferential_zero_eq]; exact hg_pos t) hrt_fb hcand.2.1 hcand.2.2.1
        (hcand.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1))
      have h_xt_sharp : κ₂ * d t ^ ((q + 1) / q) ≤ gap t := by
        dsimp [d, gap, κ₂]; simpa [one_div, TauCeti.compositeObj_zero_right, add_comm 1 q] using
          hgrowth_bd (x t) (EReal.coe_ne_top 0) hdt_le
      have hf_xtilde : f (xtilde t) - f xBar ≤
          (κ * C_final ^ (1 + q)) * d t ^ ((1 + s) * (1 + q) / q) := by
        let rn := fbResNorm g B₀ (xtilde t); have hrn : 0 ≤ rn := fbResNorm_nonneg _ _ _
        have h3 : rn ^ (1 + q) ≤ C_final ^ (1 + q) * d t ^ ((1 + s) * (1 + q) / q) :=
          (Real.rpow_le_rpow hrn h_final hq1_pos.le).trans_eq (by
            rw [Real.mul_rpow hC_final (by positivity), ← Real.rpow_mul hd_nn]
            dsimp [d, s]; congr 2; ring)
        exact ((fbResNorm_subdifferential_zero_eq g (xtilde t) ▸
          sub_le_norm_grad_mul_infDist hf_conv hf_lip.hasFDerivAt hxBar (xtilde t)).trans
          ((mul_le_mul_of_nonneg_left (heb_bd (xtilde t) (h_contr.trans (by
            nlinarith only [fbResNorm_nonneg g B₀ (x t), hrt_fb, hε₁.2]))) hrn).trans_eq
            (by rw [Real.rpow_one_add' hrn hq1_pos.ne']; ring))).trans
          ((mul_le_mul_of_nonneg_left h3 hκ.le).trans_eq (by ring))
      have hf_xtilde_le : f (xtilde t) ≤ f (x t) - γ * ‖xtilde t - x t‖ ^ (2 + δ) := by
        have hhalf : (κ * C_final ^ (1 + q)) * d t ^ ((1 + s) * (1 + q) / q) ≤
            (κ₂ / 2) * d t ^ ((q + 1) / q) := by
          rw [show (1 + s) * (1 + q) / q = s * (1 + q) / q + (q + 1) / q by ring,
            Real.rpow_add' hd_nn (by positivity), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow_t (by positivity)
        dsimp [gap] at h_xt_sharp; linarith only [hf_xtilde, hhalf, hpo_t, h_xt_sharp]
      obtain ⟨hα_eq, hx_eq⟩ := (hstep t).2.2 fun h ↦ h.elim
        (alg3_subprob_p_ne_zero (hstep t).1 hν (hg_pos t))
        fun hr0 ↦ (hg_pos t).ne' (by rwa [fbResNorm_subdifferential_zero_eq] at hr0)
      have hα1 : α t = 1 := by
        rw [hα_eq, alg3BacktrackExp_eq_zero (by rwa [add_sub_cancel]), pow_zero]
      have hx_next : x (t + 1) = xtilde t := by rw [hx_eq, hα1, one_smul]; abel
      have h_pow_gap : d t ^ ((1 + s) * (1 + q) / q) ≤ κ₂⁻¹ ^ (1 + s) * gap t ^ (1 + s) := by
        have h1 := Real.rpow_le_rpow (by positivity) ((inv_mul_eq_div κ₂ (gap t)).symm ▸
          (le_div_iff₀' hκ₂_pos).mpr h_xt_sharp) (by linarith only [hs_pos] : 0 ≤ 1 + s)
        rwa [← Real.rpow_mul hd_nn, Real.mul_rpow (inv_pos.mpr hκ₂_pos).le (hgap_nn t),
          show ((q + 1) / q) * (1 + s) = (1 + s) * (1 + q) / q by ring] at h1
      exact ⟨hα1, by simpa [d, hx_next, s] using h_d_bd,
        by simpa [r, fbResNorm_subdifferential_zero_eq, hx_next, s] using h_r_bd,
        (by simpa [gap, hx_next] using hf_xtilde : gap (t + 1) ≤ _).trans
          ((mul_le_mul_of_nonneg_left h_pow_gap (by positivity)).trans_eq (by ring))⟩
    have hd := isBigO_and_qsuperlinear_of_eventually_le_mul_rpow (fun _ ↦ Metric.infDist_nonneg)
      hd_lim hs_pos fun t ht ↦ (hunit t ht).2.1
    have hr := isBigO_and_qsuperlinear_of_eventually_le_mul_rpow (fun _ ↦ norm_nonneg _)
      hr_lim hs_pos fun t ht ↦ (hunit t ht).2.2.1
    have hgap := isBigO_and_qsuperlinear_of_eventually_le_mul_rpow hgap_nn hgap_lim hs_pos
      fun t ht ↦ (hunit t ht).2.2.2
    exact ⟨hs_pos, hls, Or.inr ⟨hg_pos, hr_lim⟩, ⟨t₀, fun t ht ↦ (hunit t ht).1⟩,
      hd.1, hd.2, hr.1, hr.2, hgap.1, hgap.2⟩

/-- Smooth local superlinear convergence (`cor:smooth`, `L1581–1601`, `eq:delta`, repaired
`eq:super2`) with `δ = 2` and `q ≤ 1`, discharging `‖p̃_t‖ ^ 4 = o(d_t ^ ((q + 1) / q))`. -/
theorem cor_smooth_delta_two {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {L β γ ν ρ θ c C_J p ζ κ ε q : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    {xBar : H} (htrace : IsAlg3Trace f g H2 β γ ν ρ θ c C_J 2 x xtilde J α) (hθ1 : θ ≤ 1)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hg_deriv : ∀ z : H, HasFDerivAt g (H2 z) z) (hDA : HasHolderDerivOn p ζ g H2
      {z : H | fbResNorm g (TauCeti.subdifferential (innerₗ H) 0) z ≤ ε})
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) 0) κ ε q) (hq1 : q ≤ 1)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) 0)) :
    let B₀ := TauCeti.subdifferential (innerₗ H) (0 : H → EReal)
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ (∀ t : ℕ, α t = 1 ∨
      α t ≥ β * (c * ‖g (x t)‖ ^ ρ) * (L + 2 * γ * ‖xtilde t - x t‖ ^ (2 : ℝ))⁻¹) ∧
    ((∃ t₀ : ℕ, ‖g (x t₀)‖ = 0 ∧ ∀ t ≥ t₀, x t = x t₀) ∨
      ((∀ t : ℕ, 0 < ‖g (x t)‖) ∧ Tendsto (fun t ↦ ‖g (x t)‖) atTop (𝓝 0))) ∧
    (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1) ∧ ((fun t ↦ Metric.infDist (x (t + 1)) (solSet g B₀)) =O[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B₀) ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo (fun t ↦ Metric.infDist (x t) (solSet g B₀)) 0 ∧
    ((fun t ↦ ‖g (x (t + 1))‖) =O[atTop] (fun t ↦ ‖g (x t)‖ ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo (fun t ↦ ‖g (x t)‖) 0 ∧
    ((fun t ↦ f (x (t + 1)) - f xBar) =O[atTop] (fun t ↦ (f (x t) - f xBar) ^ (1 + s))) ∧
    Optimization.ConvergesQSuperlinearlyTo (fun t ↦ f (x t) - f xBar) 0 := by
  intro B₀ s; have hls := alg3_lsbound htrace hf_lip
  rcases alg3_globalconv htrace hθ1 le_rfl hf_lip hg_deriv
      ⟨f xBar, fun z ↦ sub_nonneg.mp (smooth_obj_gap_nonneg hf_conv hf_lip hxBar z)⟩ with
      ⟨t₀, ht₀_g, ht₀_x⟩ | ⟨hg_pos, hr_lim⟩
  · exact ⟨by dsimp [s]; linarith only [lt_min hIneq.1 (lt_min hIneq.2.1 hIneq.2.2)], hls,
      Or.inl ⟨t₀, ht₀_g, ht₀_x⟩, cor_smooth_term_aux s htrace hf_conv hf_lip hxBar ht₀_g ht₀_x⟩
  · have htr := htrace; rw [isAlg3Trace_def] at htr
    rcases htr with ⟨-, -, hν, hρ, hθ, hc, hCJ, -, hstep⟩
    obtain ⟨ε₁, hε₁, C_p, -, hpb⟩ := oneStep_pbmono hf_lip.continuous_grad
      (smooth_isMaximalMonotone (H := H)) ⟨xBar, hxBar⟩ heb hf_lip.nonneg
      (fun x _ y _ ↦ hf_lip.lipschitz x y) hDA hc hρ.1.le hθ hCJ hν.1 hIneq.2.2
    have hDA' := hasHolderDerivOn_iff.mp hDA; have hq_pos := (hasHolderErrorBound_iff.mp heb).2.2.1
    let m : ℝ := min 1 (1 + p - ρ / q); let σ : ℝ := 4 * m - (q + 1) / q
    have hq_half : (1 / 2 : ℝ) < q := by
      have hp2 : 1 + p ≤ 2 := by linarith only [hDA'.2.1]
      linarith only [hIneq.2.1, mul_le_mul_of_nonneg_right hp2 hq_pos.le]
    have h1pq_pos : 0 < (1 + p) * q := mul_pos (by linarith only [hDA'.1]) hq_pos
    have hdiv1 : 1 / ((1 + p) * q) < 1 + p - ρ / q := (div_lt_iff₀ h1pq_pos).mpr <| by
      rw [show (1 + p - ρ / q) * ((1 + p) * q) = (q + p * q - ρ) * (1 + p) by
        field_simp [hq_pos.ne']]; exact hIneq.2.2
    have hdiv2 : (q + 1) / q ≤ 4 / ((1 + p) * q) := (div_le_div_iff₀ hq_pos h1pq_pos).mpr
      ((by ring : (q + 1) * ((1 + p) * q) = (q + 1) * (1 + p) * q) ▸
        mul_le_mul_of_nonneg_right (by nlinarith only [hDA'.2.1, hq1, hq_pos]) hq_pos.le)
    have hσ_pos : 0 < σ := sub_pos.mpr <| by
      have h4_eq : 4 * (1 / ((1 + p) * q)) = 4 / ((1 + p) * q) := by ring
      dsimp [m]; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      exact lt_min ((div_lt_iff₀ hq_pos).mpr (by linarith only [hq_half, hq1]))
        (by linarith only [hdiv1, hdiv2, h4_eq])
    let d t := Metric.infDist (x t) (solSet g B₀)
    have hcoef_lim : Tendsto (fun t ↦ C_p ^ 4 * d t ^ σ) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_zero_of_tendsto_zero (fun _ ↦ Metric.infDist_nonneg)
        (infDist_tendsto_zero_of_res_tendsto heb hr_lim) hσ_pos).const_mul (C_p ^ 4)
    have hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
        (fun t ↦ d t ^ ((q + 1) / q)) := Asymptotics.isLittleO_iff.mpr fun η hη ↦ by
      filter_upwards [hr_lim.eventually (Iic_mem_nhds hε₁.1),
        hcoef_lim.eventually (Iic_mem_nhds hη)] with t hrt ht_lt
      have hcand := (hstep t).1; rw [isSubprobCandidate_def] at hcand
      have hstep_pb := hpb (by rw [fbResNorm_subdifferential_zero_eq]; exact hg_pos t)
        (by rw [fbResNorm_subdifferential_zero_eq]; exact hrt) hcand.2.1 hcand.2.2.1
        (hcand.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1))
      have hd_nn : 0 ≤ d t := Metric.infDist_nonneg
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine ((pow_le_pow_left₀ (norm_nonneg _) hstep_pb 4).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_right ht_lt (by positivity))
      rw [mul_pow, ← Real.rpow_natCast (d t ^ m) 4, ← Real.rpow_mul hd_nn,
        show m * ((4 : ℕ) : ℝ) = σ + (q + 1) / q by dsimp [σ]; norm_num; ring,
        Real.rpow_add' hd_nn (by positivity), mul_assoc]
    exact cor_smooth htrace hθ1 le_rfl hf_conv hf_lip hg_deriv hDA heb hIneq hxBar hp_o

end SmoothCorollary

section ErratumCounterexamples

private lemma half_sq_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 (fun z : ℝ ↦ z ^ 2 / 2) id := by
  simpa using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ))

private lemma half_sq_convexOn : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h1 : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      ring
    rw [hab, one_mul] at h1; simp only [smul_eq_mul]
    nlinarith only [sq_nonneg (x - y), mul_nonneg ha hb, h1]⟩

private lemma half_sq_holder_setup :
    let g : ℝ → ℝ := id; let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    solSet g B₀ = {0} ∧ HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧
    HasHolderErrorBound g B₀ 1 1 1 ∧ (0 : ℝ) ∈ solSet g B₀ := by
  intro g H2 B₀; have hsol : solSet g B₀ = {0} := by
    ext z; dsimp [B₀]; rw [mem_solSet_subdifferential_zero_iff]; simp [g]
  refine ⟨hsol, hasHolderDerivOn_iff.mpr ⟨zero_lt_one, le_rfl, le_rfl, fun _ _ ↦ hasFDerivAt_id _,
    by simp [H2]⟩, hasHolderErrorBound_iff.mpr ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun z _ ↦ by
      rw [hsol, Metric.infDist_singleton, Real.dist_eq, sub_zero, Real.rpow_one, one_mul,
        fbResNorm_subdifferential_zero_eq]; rfl⟩, hsol ▸ rfl⟩

private lemma seq_pos_le_quarter {step : ℝ → ℝ} (hstep_pos : ∀ z, 0 < z → z ≤ 1 / 4 → 0 < step z)
    (hstep_le : ∀ z, 0 < z → z ≤ 1 / 4 → step z ≤ z / 2) :
    let x : ℕ → ℝ := Nat.rec (1 / 4 : ℝ) fun _ prev ↦ step prev
    (∀ t : ℕ, 0 < x t ∧ x t ≤ 1 / 4) ∧ Tendsto x atTop (𝓝 0) := by
  intro x
  have hx_bd : ∀ t : ℕ, 0 < x t ∧ x t ≤ 1 / 4 := Nat.rec ⟨by norm_num, le_rfl⟩ fun t ⟨hp, hl⟩ ↦
    ⟨hstep_pos _ hp hl, (hstep_le _ hp hl).trans (by linarith only [hl])⟩
  have hx_geom : ∀ t : ℕ, x t ≤ (1 / 2 : ℝ) ^ t * (1 / 4) := Nat.rec (by norm_num) fun t ih ↦
    (hstep_le _ (hx_bd t).1 (hx_bd t).2).trans (by rw [pow_succ']; linarith only [ih])
  exact ⟨hx_bd, squeeze_zero (fun t ↦ (hx_bd t).1.le) hx_geom <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 4 : ℝ)⟩

private lemma half_sq_cand_and_nonterm {xt : ℝ} (hxt : 0 < xt) :
    let xtilde := xt ^ 2 / (1 + xt); let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    IsSubprobCandidate (id : ℝ → ℝ) 0 (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 1 1 0 0 xt xtilde
      (ContinuousLinearMap.id ℝ ℝ) ∧
    (xtilde - xt = -(xt / (1 + xt))) ∧ ¬ (xtilde - xt = 0 ∨ fbResNorm id B₀ xt = 0) ∧
    ‖xtilde - xt‖ ^ (2 + (2 : ℝ)) = (xt / (1 + xt)) ^ 4 := by
  intro xtilde B₀; have h1x : 0 < 1 + xt := by linarith only [hxt]
  have hfb : fbResNorm (id : ℝ → ℝ) B₀ xt = xt := by
    dsimp [B₀]; rw [fbResNorm_subdifferential_zero_eq]; exact abs_of_pos hxt
  have hp_eq : xtilde - xt = -(xt / (1 + xt)) := by dsimp [xtilde]; field_simp [h1x.ne']; ring
  let Ht : ℝ →L[ℝ] ℝ := (1 * fbResNorm (id : ℝ → ℝ) B₀ xt ^ (1 : ℝ)) •
    ContinuousLinearMap.id ℝ ℝ + ContinuousLinearMap.id ℝ ℝ
  have hHt : Ht (xtilde - xt) = -xt := by
    change (1 * fbResNorm (id : ℝ → ℝ) B₀ xt ^ (1 : ℝ)) • (xtilde - xt) + (xtilde - xt) = -xt
    rw [hfb, Real.rpow_one, one_mul, smul_eq_mul, hp_eq]; field_simp [h1x.ne']; ring
  refine ⟨?_, hp_eq, fun h ↦ h.elim (fun h0 ↦ (neg_ne_zero.mpr (div_pos hxt h1x).ne')
      (hp_eq ▸ h0)) (fun h0 ↦ hxt.ne' (hfb ▸ h0)), by
    rw [hp_eq, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hxt h1x),
      show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]⟩
  rw [isSubprobCandidate_def]
  refine ⟨fun _ _ ↦ by simp, fun _ ↦ real_inner_self_nonneg, by simp, ?_, ?_⟩
  · rw [erealSubprobQuad_le_self_iff (ψ := (0 : ℝ → EReal)) (EReal.coe_ne_bot 0)
      (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0), subprobQuad_def, subprobQuad_self]
    refine ⟨EReal.coe_ne_top 0, ?_⟩
    simp only [Pi.zero_apply, EReal.toReal_zero, add_zero, id_eq, RCLike.inner_apply, conj_trivial]
    change (xtilde - xt) * xt + (1 / 2 : ℝ) * ((xtilde - xt) * Ht (xtilde - xt)) ≤ 0
    rw [hHt, hp_eq]; field_simp [h1x.ne']; nlinarith only [sq_nonneg xt, hxt]
  · rw [inexactResNorm_subdifferential_zero_eq]
    change ‖xt + Ht (xtilde - xt)‖ ≤ 0 * min (fbResNorm id _ xt ^ (1 + (1 : ℝ))) _
    rw [hHt, add_neg_cancel, norm_zero, zero_mul]

private lemma erratum_step0_half_sq {xt c₁ c₂ : ℝ} (hxt : 0 < xt) (hxt_le : xt ≤ 1 / 4)
    (hc₁ : c₁ ≤ 1 / 2) (hc₂ : c₂ ≤ 1 / 4) :
    c₁ * (xt ^ 2 / (1 + xt)) ^ 2 ≤ xt ^ 2 / 2 - c₂ * (xt / (1 + xt)) ^ 4 := by
  have h1x : 1 ≤ 1 + xt := by linarith only [hxt]
  have hm1 : c₁ * (xt ^ 2 / (1 + xt)) ^ 2 ≤ (1 / 2 : ℝ) * xt ^ 4 := (mul_le_mul hc₁
    (pow_le_pow_left₀ (by positivity) (div_le_self (sq_nonneg _) h1x) 2) (by positivity)
    (by norm_num)).trans_eq (by ring)
  have hm2 : c₂ * (xt / (1 + xt)) ^ 4 ≤ (1 / 4 : ℝ) * xt ^ 4 := mul_le_mul hc₂
    (pow_le_pow_left₀ (by positivity) (div_le_self hxt.le h1x) 4) (by positivity) (by norm_num)
  nlinarith only [hm1, hm2, show xt ^ 2 ≤ 1 / 16 by nlinarith only [hxt, hxt_le], sq_nonneg xt]

private lemma not_isBigO_half_sq_gap {x : ℕ → ℝ}
    (hx_pos : ∀ t : ℕ, 0 < x t) (hx_lim : Tendsto x atTop (𝓝 0)) :
    ¬ ((fun t ↦ x (t + 1) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) =O[atTop]
      (fun t ↦ (x (t + 1) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) ^ (1 + (1 : ℝ)))) := by
  let u t := x (t + 1) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2
  have hu_pos (t : ℕ) : 0 < u t := by dsimp [u]; norm_num; exact sq_pos_of_pos (hx_pos _)
  intro hO; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hu_lim : Tendsto (fun t ↦ C * u t) atTop (𝓝 0) := by
    simpa [u] using (((hx_lim.comp (tendsto_add_atTop_nat 1)).pow 2).div_const 2).const_mul C
  obtain ⟨t, ht1, ht2⟩ := (hC.and (hu_lim (Iio_mem_nhds one_pos))).exists
  rw [Real.norm_of_nonneg (hu_pos t).le, Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos t).le _),
    show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht1
  linarith only [le_of_mul_le_mul_right (by linarith only [ht1] : 1 * u t ≤ (C * u t) * u t)
    (hu_pos t), Set.mem_Iio.mp ht2]

/-- Counterexample showing literal `eq:super2` (`L1353–1354`) fails under `lemma:unit2`. -/
theorem erratum_eq_super2_counterexample : let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2; let g : ℝ → ℝ := id
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let ψ : ℝ → EReal := 0; let B₀ := TauCeti.subdifferential (innerₗ ℝ) ψ
    let x : ℕ → ℝ := Nat.rec (1 / 4 : ℝ) fun _ prev ↦ prev ^ 2 / (1 + prev) / 2
    let xtilde : ℕ → ℝ := fun t ↦ x t ^ 2 / (1 + x t)
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ; let α : ℕ → ℝ := fun _ ↦ 1
    IsAlg2Trace f g H2 ψ 2 (1 / 2) (1 / 4) 0 1 1 1 0 2 x xtilde J α ∧
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 2 f g ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧ HasHolderErrorBound g B₀ 1 1 1 ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1) ∧
    (0 : ℝ) ∈ solSet g B₀ ∧ ((fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B₀) ^ ((1 + (1 : ℝ)) / 1))) ∧
    ¬ ((fun t ↦ f (x (t + 1)) - f 0) =O[atTop]
      (fun t ↦ (f (x (t + 1)) - f 0) ^ (1 + (1 : ℝ)))) := by
  intro f g H2 ψ B₀ x xtilde J α
  obtain ⟨hx_bd, hx_lim⟩ := seq_pos_le_quarter (step := fun z ↦ z ^ 2 / (1 + z) / 2)
    (fun _ _ _ ↦ by positivity) fun z hz hz1 ↦ by
      nlinarith only [div_le_self (sq_nonneg z) (by linarith only [hz] : 1 ≤ 1 + z), hz, hz1]
  obtain ⟨hsol, hDA_1, heb_1, h0_sol⟩ := half_sq_holder_setup
  have htrace : IsAlg2Trace f g H2 ψ 2 (1 / 2) (1 / 4) 0 1 1 1 0 2 x xtilde J α := by
    classical
    rw [isAlg2Trace_def]
    have hcoe : ((Real.toNNReal (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, le_rfl,
      by norm_num, le_rfl, by norm_num, by simp [ψ], fun t ↦ ?_⟩
    obtain ⟨hcand, _, hnonterm, hnorm4⟩ := half_sq_cand_and_nonterm (hx_bd t).1
    refine ⟨hcand, fun h0 ↦ absurd h0 hnonterm, fun _ ↦ ?_⟩
    have hstep0 : TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ (Real.toNNReal (2 : ℝ)⁻¹)
        (x t + (1 / 2 : ℝ) ^ 0 • (xtilde t - x t))) ≤ TauCeti.compositeObj f ψ (x t) -
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 0) ^ 2 * ‖xtilde t - x t‖ ^ (2 + (2 : ℝ)) := by
      rw [pow_zero, one_smul, add_sub_cancel, show ψ = (0 : ℝ → EReal) from rfl,
        TauCeti.compositeObj_zero_right, TauCeti.compositeObj_zero_right,
        TauCeti.proxGradStep_zero_regularizer, hcoe, hnorm4]
      convert erratum_step0_half_sq (c₁ := 1 / 8) (c₂ := 1 / 4) (hx_bd t).1 (hx_bd t).2
        (by norm_num) le_rfl using 1 <;> · dsimp [f, g, xtilde]; ring
    have hm0 : alg2BacktrackExp f g ψ 2 (1 / 2) (1 / 4) 2 (x t) (xtilde t - x t) = 0 := by
      rw [alg2BacktrackExp_def]; split_ifs
      exacts [Nat.eq_zero_of_le_zero (Nat.find_le hstep0), rfl]
    refine ⟨by dsimp [α]; rw [hm0, pow_zero], ?_⟩
    rw [show α t = 1 from rfl, one_smul, add_sub_cancel, show ψ = (0 : ℝ → EReal) from rfl,
      TauCeti.proxGradStep_zero_regularizer, hcoe]; dsimp [x, g, xtilde]; ring
  have hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + (2 : ℝ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g B₀) ^ ((1 + (1 : ℝ)) / 1)) :=
    Asymptotics.isLittleO_iff.mpr fun η hη ↦
      (hx_lim.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr hη))).mono fun t ht ↦ by
        have hxt0 := (hx_bd t).1
        rw [show B₀ = TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal) from rfl, hsol,
          Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hxt0,
          show (1 + (1 : ℝ)) / 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
        exact ((half_sq_cand_and_nonterm hxt0).2.2.2 ▸ (pow_le_pow_left₀ (by positivity)
          (div_le_self hxt0.le (by linarith only [hxt0])) 4).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right (((sq (x t)).symm ▸ mul_self_le_mul_self
            hxt0.le ht).trans_eq (Real.mul_self_sqrt hη.le)) (sq_nonneg _))
  exact ⟨htrace, half_sq_convexOn, half_sq_hasLipschitzGrad.mono (by norm_num), hDA_1, heb_1,
    by norm_num, h0_sol, hp_o, not_isBigO_half_sq_gap (fun t ↦ (hx_bd t).1) hx_lim⟩

/-- Counterexample showing literal `eq:super2` fails in `cor:smooth` (`L1588`) under
`IsAlg3Trace`. -/
theorem erratum_cor_smooth_counterexample : let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2; let g : ℝ → ℝ := id
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    let x : ℕ → ℝ := Nat.rec (1 / 4 : ℝ) fun _ prev ↦ prev ^ 2 / (1 + prev)
    let xtilde : ℕ → ℝ := fun t ↦ x (t + 1)
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ; let α : ℕ → ℝ := fun _ ↦ 1
    IsAlg3Trace f g H2 (1 / 2) (1 / 4) 0 1 1 1 0 2 x xtilde J α ∧
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ (∀ z : ℝ, HasFDerivAt g (H2 z) z) ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧ HasHolderErrorBound g B₀ 1 1 1 ∧
    ((1 : ℝ) ≤ 1) ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1) ∧
    (0 : ℝ) ∈ solSet g B₀ ∧ ¬ ((fun t ↦ f (x (t + 1)) - f 0) =O[atTop]
      (fun t ↦ (f (x (t + 1)) - f 0) ^ (1 + (1 : ℝ)))) := by
  intro f g H2 B₀ x xtilde J α
  obtain ⟨hx_bd, hx_lim⟩ := seq_pos_le_quarter (step := fun z ↦ z ^ 2 / (1 + z))
    (fun _ _ _ ↦ by positivity) fun z hz hz1 ↦ by
      nlinarith only [div_le_self (sq_nonneg z) (by linarith only [hz] : 1 ≤ 1 + z), hz, hz1]
  obtain ⟨-, hDA_1, heb_1, h0_sol⟩ := half_sq_holder_setup
  have htrace : IsAlg3Trace f g H2 (1 / 2) (1 / 4) 0 1 1 1 0 2 x xtilde J α := by
    rw [isAlg3Trace_def]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, le_rfl, by norm_num, fun t ↦ ?_⟩
    obtain ⟨hcand, _, hnonterm, hnorm4⟩ := half_sq_cand_and_nonterm (hx_bd t).1
    refine ⟨hcand, fun h0 ↦ absurd h0 hnonterm, fun _ ↦ ?_⟩
    have hstep0 : f (x t + (xtilde t - x t)) ≤
        f (x t) - (1 / 4 : ℝ) * ‖xtilde t - x t‖ ^ (2 + (2 : ℝ)) := by
      rw [add_sub_cancel, hnorm4]
      convert erratum_step0_half_sq (c₁ := 1 / 2) (c₂ := 1 / 4)
        (hx_bd t).1 (hx_bd t).2 le_rfl le_rfl using 1; dsimp [f, xtilde]; ring
    refine ⟨by dsimp [α]; rw [alg3BacktrackExp_eq_zero (β := 1 / 2) hstep0, pow_zero],
      by dsimp [α, xtilde]; ring⟩
  exact ⟨htrace, half_sq_convexOn, half_sq_hasLipschitzGrad, fun z ↦ hasFDerivAt_id z,
    hDA_1, heb_1, le_rfl, by norm_num, h0_sol, not_isBigO_half_sq_gap (fun t ↦ (hx_bd t).1) hx_lim⟩

/-- Counterexample showing `cor:smooth` (`L1581–1590`) fails without `δ > 0` and
`‖p̃_t‖ ^ (2 + δ) = o(d_t ^ ((q + 1) / q))`, even with repaired `eq:super2`. -/
theorem erratum_cor_smooth_missing_hp_o_counterexample :
    let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2; let g : ℝ → ℝ := id
    let H2 : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let B₀ := TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal)
    let x : ℕ → ℝ := Nat.rec (1 / 8 : ℝ) fun _ prev ↦ prev * (1 + 2 * prev) / (2 * (1 + prev))
    let xtilde : ℕ → ℝ := fun t ↦ x t ^ 2 / (1 + x t)
    let J : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ; let α : ℕ → ℝ := fun _ ↦ 1 / 2
    IsAlg3Trace f g H2 (1 / 2) (3 / 4) 0 1 1 1 0 0 x xtilde J α ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 2 ∧
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧
    (∀ z : ℝ, HasFDerivAt g (H2 z) z) ∧
    HasHolderDerivOn 1 0 g H2 {z : ℝ | fbResNorm g B₀ z ≤ 1} ∧ HasHolderErrorBound g B₀ 1 1 1 ∧
    ((1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ)) * 1 > 1 ∧ (1 + (1 : ℝ) * 1 - 1) * (1 + 1) > 1) ∧
    (0 : ℝ) ∈ solSet g B₀ ∧ ¬ (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1) ∧
    ¬ Optimization.ConvergesQSuperlinearlyTo (fun t ↦ Metric.infDist (x t) (solSet g B₀)) 0 ∧
    ¬ Optimization.ConvergesQSuperlinearlyTo (fun t ↦ ‖g (x t)‖) 0 ∧
    ¬ Optimization.ConvergesQSuperlinearlyTo (fun t ↦ f (x t) - f 0) 0 ∧
    ¬ ((fun t ↦ f (x (t + 1)) - f 0) =O[atTop] (fun t ↦ (f (x t) - f 0) ^ (1 + (1 : ℝ)))) := by
  intro f g H2 B₀ x xtilde J α
  have hstep_bd : ∀ z : ℝ, 0 < z → z ≤ 1 / 8 →
      0 < z * (1 + 2 * z) / (2 * (1 + z)) ∧
      (1 / 2 : ℝ) * z ≤ z * (1 + 2 * z) / (2 * (1 + z)) ∧
      z * (1 + 2 * z) / (2 * (1 + z)) ≤ (5 / 8 : ℝ) * z := fun z hz hzl ↦
    ⟨by positivity, (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hz]),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hz, hzl])⟩
  have hx_bd : ∀ t : ℕ, 0 < x t ∧ x t ≤ 1 / 8 := Nat.rec ⟨by norm_num, le_rfl⟩ fun t ⟨hp, hl⟩ ↦
    let h := hstep_bd (x t) hp hl
    ⟨h.1, h.2.2.trans (by linarith only [hl])⟩
  have hx_ratio : ∀ t : ℕ, (1 / 2 : ℝ) * x t ≤ x (t + 1) ∧ x (t + 1) ≤ (5 / 8 : ℝ) * x t :=
    fun t ↦ ⟨(hstep_bd (x t) (hx_bd t).1 (hx_bd t).2).2.1,
      (hstep_bd (x t) (hx_bd t).1 (hx_bd t).2).2.2⟩
  have hx_geom : ∀ t : ℕ, x t ≤ (5 / 8 : ℝ) ^ t * (1 / 8) := Nat.rec (by norm_num) fun t ih ↦
    (hx_ratio t).2.trans (by rw [pow_succ']; linarith only [ih])
  have hx_lim : Tendsto x atTop (𝓝 0) := squeeze_zero (fun t ↦ (hx_bd t).1.le) hx_geom <| by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 1)).mul_const (1 / 8 : ℝ)
  obtain ⟨hsol, hDA_1, heb_1, h0_sol⟩ := half_sq_holder_setup
  have htrace : IsAlg3Trace f g H2 (1 / 2) (3 / 4) 0 1 1 1 0 0 x xtilde J α := by
    classical
    rw [isAlg3Trace_def]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, le_rfl, le_rfl, fun t ↦ ?_⟩
    have hxt := (hx_bd t).1; have hxt_le := (hx_bd t).2; have h1x : (1 + x t) ≠ 0 := by linarith
    obtain ⟨hcand, hp_eq, hnonterm, -⟩ := half_sq_cand_and_nonterm hxt
    refine ⟨hcand, fun h0 ↦ absurd h0 hnonterm, fun _ ↦ ?_⟩
    have hm0 : ¬ (f (x t + (1 / 2 : ℝ) ^ 0 • (xtilde t - x t)) ≤
        f (x t) - (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 0) ^ 2 * ‖xtilde t - x t‖ ^ (2 + (0 : ℝ))) := by
      intro hle
      rw [pow_zero, one_smul, one_pow, mul_one, add_zero, Real.rpow_two,
        Real.norm_eq_abs, sq_abs, hp_eq] at hle
      dsimp [f] at hle
      have hnum : 0 ≤ x t ^ 2 * (x t - 1 / 4) := by
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (1 + x t))
        have h_eq : (x t ^ 2 / 2 - 3 / 4 * (-(x t / (1 + x t))) ^ 2 -
            (x t + -(x t / (1 + x t))) ^ 2 / 2) * (1 + x t) ^ 2 = x t ^ 2 * (x t - 1 / 4) := by
          field_simp [h1x]; ring
        linarith only [hmul, h_eq]
      nlinarith only [sq_pos_of_pos hxt, hxt_le, hnum]
    have hm1 : f (x t + (1 / 2 : ℝ) ^ 1 • (xtilde t - x t)) ≤
        f (x t) - (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ 1) ^ 2 * ‖xtilde t - x t‖ ^ (2 + (0 : ℝ)) := by
      rw [pow_one, add_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs, smul_eq_mul, hp_eq]
      dsimp [f]; rw [← sub_nonneg]
      convert div_nonneg (mul_nonneg (sq_nonneg (x t)) (by linarith only [hxt] :
        0 ≤ 3 / 16 + x t / 2)) (sq_nonneg (1 + x t)) using 1
      field_simp [h1x]; ring
    have hex : ∃ m : ℕ, f (x t + (1 / 2 : ℝ) ^ m • (xtilde t - x t)) ≤
        f (x t) - (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m) ^ 2 * ‖xtilde t - x t‖ ^ (2 + (0 : ℝ)) :=
      ⟨1, hm1⟩
    have hm_eq : alg3BacktrackExp f (1 / 2) (3 / 4) 0 (x t) (xtilde t - x t) = 1 := by
      rw [alg3BacktrackExp_def, dite_eq_left hex]
      exact Nat.le_antisymm (Nat.find_le hm1) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
        hm0 <| by have hs := Nat.find_spec hex; rwa [h0] at hs))
    refine ⟨by dsimp [α]; rw [hm_eq, pow_one], ?_⟩
    change x t * (1 + 2 * x t) / (2 * (1 + x t)) = x t + (1 / 2 : ℝ) * (xtilde t - x t)
    rw [hp_eq]; field_simp [h1x]; ring
  have hnot_q : ∀ {u : ℕ → ℝ} {r c : ℝ}, 0 < r → (∀ t, 0 < u t) →
      (∀ t, c * u t ≤ u (t + 1)) → r < c → ¬ Optimization.ConvergesQSuperlinearlyTo u 0 := by
    intro u r c hr hu hrec hrc hq
    obtain ⟨t, ht⟩ := eventually_atTop.mp (hq r hr)
    have h1 := ht t le_rfl
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (hu _),
      abs_of_pos (hu _)] at h1
    nlinarith only [h1, hrec t, hu t, hrc]
  have hnot_O_gap : ¬ ((fun t ↦ f (x (t + 1)) - f 0) =O[atTop]
      (fun t ↦ (f (x t) - f 0) ^ (1 + (1 : ℝ)))) := by
    let u t := f (x t) - f 0
    have hu_pos (t : ℕ) : 0 < u t := by dsimp [u, f]; norm_num; exact sq_pos_of_pos (hx_bd t).1
    have hu_rec (t : ℕ) : (1 / 4 : ℝ) * u t ≤ u (t + 1) := by
      dsimp [u, f]; norm_num; nlinarith only [(hx_ratio t).1, (hx_bd t).1]
    intro hO; obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    have hCu : Tendsto (fun t ↦ C * u t) atTop (𝓝 0) := by
      simpa [u, f] using ((hx_lim.pow 2).div_const 2).const_mul C
    obtain ⟨t, ht1, ht2⟩ := (hC.and (hCu.eventually (Iio_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    change ‖u (t + 1)‖ ≤ C * ‖u t ^ (1 + (1 : ℝ))‖ at ht1
    rw [Real.norm_of_nonneg (hu_pos (t + 1)).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (hu_pos t).le _),
      show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at ht1
    have h2 : (1 / 4 : ℝ) * u t ≤ (C * u t) * u t := (hu_rec t).trans (ht1.trans_eq (by ring))
    linarith only [le_of_mul_le_mul_right h2 (hu_pos t), Set.mem_Iio.mp ht2]
  refine ⟨htrace, le_rfl, by norm_num, half_sq_convexOn, half_sq_hasLipschitzGrad,
    fun z ↦ hasFDerivAt_id z, hDA_1, heb_1, by norm_num, h0_sol,
    fun ⟨t₀, ht₀⟩ ↦ by have h1 := ht₀ t₀ le_rfl; dsimp [α] at h1; norm_num at h1, ?_, ?_, ?_,
    hnot_O_gap⟩
  · refine hnot_q (r := 1 / 4) (c := 1 / 2) (by norm_num) (fun t ↦ by
      rw [show B₀ = TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal) from rfl, hsol,
        Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (hx_bd t).1]
      exact (hx_bd t).1) (fun t ↦ by
      rw [show B₀ = TauCeti.subdifferential (innerₗ ℝ) (0 : ℝ → EReal) from rfl, hsol,
        Metric.infDist_singleton, Real.dist_eq, sub_zero, Metric.infDist_singleton, Real.dist_eq,
        sub_zero, abs_of_pos (hx_bd (t + 1)).1, abs_of_pos (hx_bd t).1]
      exact (hx_ratio t).1) (by norm_num)
  · exact hnot_q (r := 1 / 4) (c := 1 / 2) (by norm_num) (fun t ↦ by
      simpa [g] using (hx_bd t).1.ne') (fun t ↦ by
      simpa [g, abs_of_pos (hx_bd (t + 1)).1, abs_of_pos (hx_bd t).1] using (hx_ratio t).1)
      (by norm_num)
  · exact hnot_q (r := 1 / 8) (c := 1 / 4) (by norm_num) (fun t ↦ by
      dsimp [f]; norm_num; exact sq_pos_of_pos (hx_bd t).1) (fun t ↦ by
      dsimp [f]; norm_num; nlinarith only [(hx_ratio t).1, (hx_bd t).1]) (by norm_num)

end ErratumCounterexamples

end Papers.arxiv_2602_10470
