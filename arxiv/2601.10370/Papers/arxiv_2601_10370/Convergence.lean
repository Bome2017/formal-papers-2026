module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jun-Jie Luo, Abubakar Adamu,
   "A two-step inertial method with a new step-size rule for variational inequalities in hilbert
   spaces", arXiv:2601.10370, https://arxiv.org/abs/2601.10370. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Papers.arxiv_2601_10370.Algorithm

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Convergence Analysis for the Two-Step Inertial Tseng Extragradient Method

Formalization of Section 4 (`\label{lm42}`, and the main weak convergence
theorem) of `A_TWO-STEP_INERTIAL_METHOD-VI.tex` in Lean with
standard axioms.

Because the coupled step-size system (`IsAlg3Trajectory`) can fail to admit a solution on concrete
Lipschitz monotone problems (`not_exists_alg3Step_counterexample`), every Section 4 result is
proved both for `IsAlg3Trajectory` and for the constructively realizable explicit rule
`IsExplicitAlg3Trajectory`, along with an unconditional weak convergence theorem starting from
arbitrary initial points `(u₀, u₁, u₂)`.

## Main declarations

- `Papers.arxiv_2601_10370.lyapunovGamma`, `Papers.arxiv_2601_10370.lyapunovGammaPrime`: the
  two-step inertial Lyapunov energy sequences `Γ_k` and `Γ'_k`.
- `Papers.arxiv_2601_10370.IsAlg3Trajectory.lyapunovGamma_nonneg`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.lyapunovGammaPrime_descent`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.isBounded_range`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.tendsto_norm_sub_zero`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.tendsto_w_sub_y_zero`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.tendsto_u_sub_y_zero`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.exists_tendsto_lyapunov_core` (and
  `IsExplicitAlg3Trajectory.*` counterparts): formalization of Lemma 4.2.
- `Papers.arxiv_2601_10370.IsAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero`,
  `Papers.arxiv_2601_10370.IsExplicitAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero`:
  formalization of Lemma 4.3.
- `Papers.arxiv_2601_10370.IsAlg3Trajectory.tendsto_toWeakSpace`,
  `Papers.arxiv_2601_10370.IsExplicitAlg3Trajectory.tendsto_toWeakSpace`,
  `Papers.arxiv_2601_10370.exists_explicitAlg3Trajectory_tendsto_toWeakSpace`: formalization of
  the main weak convergence theorem (Section 4) into `dualVISolSet C A ⊆ VI(C, A)`.

## Source correspondence

Anchored to Section 4 of `A_TWO-STEP_INERTIAL_METHOD-VI.tex`:

- `Lemma 4.2`: `lyapunovGamma`, `lyapunovGammaPrime`,
  `lyapunovGamma_nonneg`, `lyapunovGammaPrime_nonneg`,
  `IsAlg3Trajectory.lyapunovGammaPrime_descent`,
  `IsAlg3Trajectory.isBounded_range`, `IsAlg3Trajectory.isBounded_range_w`,
  `IsAlg3Trajectory.isBounded_range_y`, `IsAlg3Trajectory.tendsto_norm_sub_zero`,
  `IsAlg3Trajectory.tendsto_w_sub_y_zero`, `IsAlg3Trajectory.tendsto_u_sub_y_zero`,
  `IsAlg3Trajectory.exists_tendsto_lyapunov_core`, and the corresponding
  `IsExplicitAlg3Trajectory` declarations. Note that the LaTeX bound at eq. `\label{Tn=}` uses a
  loose completing-the-square constant `2α`, whereas the sharp parameter bound from `Assumption 2`
  (`Assumption2.lyapunovCoeff_pos`) gives `ca, cd > 0` with
  `ca * ‖x_{k+2} - q‖^2 + cd * ‖x_{k+2} - x_{k+1}‖^2 ≤ Γ_k`.
- `Lemma 4.3`:
  `IsAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero`,
  `IsAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero_of_dual`, and
  `IsExplicitAlg3Trajectory` counterparts.
- `Theorem 4.1` (line 1017): `IsAlg3Trajectory.tendsto_toWeakSpace`,
  `IsExplicitAlg3Trajectory.tendsto_toWeakSpace`, and
  `exists_explicitAlg3Trajectory_tendsto_toWeakSpace`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2601_10370

section LyapunovDefinitions

variable {H : Type*} [NormedAddCommGroup H]

/-- Primary two-step inertial Lyapunov energy at index `k` with anchor `q : H`. -/
noncomputable def lyapunovGamma (p : AlgParams) (u : ℕ → H) (q : H) (k : ℕ) : ℝ :=
  ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 - p.beta * ‖u k - q‖ ^ 2 +
    ((1 - p.mu) / (1 + p.mu)) * (1 + p.beta - p.alpha) * ‖u (k + 2) - u (k + 1)‖ ^ 2

/-- Definitional unfolding of `lyapunovGamma`. -/
lemma lyapunovGamma_def (p : AlgParams) (u : ℕ → H) (q : H) (k : ℕ) :
    lyapunovGamma p u q k =
      ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 - p.beta * ‖u k - q‖ ^ 2 +
        ((1 - p.mu) / (1 + p.mu)) * (1 + p.beta - p.alpha) * ‖u (k + 2) - u (k + 1)‖ ^ 2 :=
  rfl

/-- Augmented monotone Lyapunov energy `Γ'_k = Γ_k + k₁ ‖u (k + 1) - u k‖ ^ 2`. -/
noncomputable def lyapunovGammaPrime (p : AlgParams) (u : ℕ → H) (q : H) (k : ℕ) : ℝ :=
  lyapunovGamma p u q k + Assumption2.k1 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2

/-- Definitional unfolding of `lyapunovGammaPrime`. -/
lemma lyapunovGammaPrime_def (p : AlgParams) (u : ℕ → H) (q : H) (k : ℕ) :
    lyapunovGammaPrime p u q k =
      lyapunovGamma p u q k + Assumption2.k1 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2 :=
  rfl

end LyapunovDefinitions

section CoreConvergenceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_lyapunov_pos_coeffs {α β μ : ℝ} (hA2 : Assumption2 α β μ) :
    ∃ ca cd : ℝ, 0 < ca ∧ 0 < cd ∧
      ∀ a b : H,
        ca * ‖a‖ ^ 2 + cd * ‖a - b‖ ^ 2 ≤
          ‖a‖ ^ 2 - α * ‖b‖ ^ 2 + ((1 - μ) / (1 + μ)) * (1 + β - α) * ‖a - b‖ ^ 2 := by
  have h1ma : 0 < 1 - α := hA2.one_sub_alpha_pos
  have hL_pos : 0 < Assumption2.lyapunovCoeff α β μ := hA2.lyapunovCoeff_pos
  let u : ℝ := min ((1 - α) / 4) (Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 / (4 * (α ^ 2 + 1)))
  have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
  have hu_le1 : u ≤ (1 - α) / 4 := min_le_left _ _
  have hu_le2 : u ≤ Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 / (4 * (α ^ 2 + 1)) :=
    min_le_right _ _
  let s : ℝ := 1 - α - u
  have hs_lower : (1 - α) / 2 < s := by
    dsimp only [s]
    linarith
  have hs_pos : 0 < s := lt_trans (by positivity) hs_lower
  let cd : ℝ := ((1 - μ) / (1 + μ)) * (1 + β - α) - (α + α ^ 2 / s)
  have hdiff_bound : α ^ 2 / s - α ^ 2 / (1 - α) ≤ Assumption2.lyapunovCoeff α β μ / 2 := by
    have heq : α ^ 2 / s - α ^ 2 / (1 - α) = α ^ 2 * u / (s * (1 - α)) := by
      field_simp [hs_pos.ne', h1ma.ne']
      dsimp only [s]
      ring
    have hden_ge : (1 - α) ^ 2 / 2 ≤ s * (1 - α) := by nlinarith
    have hnum_le : α ^ 2 * u ≤ α ^ 2 * (Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 /
        (4 * (α ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left hu_le2 (sq_nonneg α)
    have hfrac_le : α ^ 2 * u / (s * (1 - α)) ≤ α ^ 2 * u / ((1 - α) ^ 2 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg α) hu_pos.le) (by positivity) hden_ge
    have hfin : α ^ 2 * (Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 / (4 * (α ^ 2 + 1))) /
        ((1 - α) ^ 2 / 2) ≤ Assumption2.lyapunovCoeff α β μ / 2 := by
      have ha1 : 0 < α ^ 2 + 1 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have h1 : α ^ 2 / (α ^ 2 + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) ha1.le
      calc α ^ 2 * (Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 / (4 * (α ^ 2 + 1)))
          = (α ^ 2 / (α ^ 2 + 1)) * (Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 / 4) := by
              field_simp [ha1.ne']
        _ ≤ 1 * (Assumption2.lyapunovCoeff α β μ * (1 - α) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Assumption2.lyapunovCoeff α β μ / 2 * ((1 - α) ^ 2 / 2) := by ring
    exact heq ▸ hfrac_le.trans (le_trans (div_le_div_of_nonneg_right hnum_le (by positivity)) hfin)
  have hcd_eq : cd = Assumption2.lyapunovCoeff α β μ - (α ^ 2 / s - α ^ 2 / (1 - α)) := by
    rw [Assumption2.lyapunovCoeff_def]
    dsimp only [cd]
    field_simp [h1ma.ne']
    ring
  have hcd_pos : 0 < cd := by
    rw [hcd_eq]
    linarith
  refine ⟨u, cd, hu_pos, hcd_pos, fun a b ↦ ?_⟩
  have hsq_comm : 0 ≤ s * (s * ‖a‖ ^ 2) + s * (α * ⟪a, a - b⟫_ℝ) +
      s * (α * ⟪a, a - b⟫_ℝ) + α * (α * ‖a - b‖ ^ 2) := by
    have h0 : 0 ≤ ‖s • a + α • (a - b)‖ ^ 2 := sq_nonneg _
    have hexp : ‖s • a + α • (a - b)‖ ^ 2 =
        s * (s * ‖a‖ ^ 2) + s * (α * ⟪a, a - b⟫_ℝ) +
          s * (α * ⟪a, a - b⟫_ℝ) + α * (α * ‖a - b‖ ^ 2) := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg hA2.alpha_nonneg, real_inner_smul_left, real_inner_smul_right]
      ring
    linarith
  have hba : ‖b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, a - b⟫_ℝ + ‖a - b‖ ^ 2 := by
    have hb_eq : b = a - (a - b) := by abel
    conv_lhs => rw [hb_eq, norm_sub_sq_real]
  have hcomb : s * ((‖a‖ ^ 2 - α * ‖b‖ ^ 2 + ((1 - μ) / (1 + μ)) * (1 + β - α) * ‖a - b‖ ^ 2) -
      (u * ‖a‖ ^ 2 + cd * ‖a - b‖ ^ 2)) =
      s * (s * ‖a‖ ^ 2) + s * (α * ⟪a, a - b⟫_ℝ) + s * (α * ⟪a, a - b⟫_ℝ) +
        α * (α * ‖a - b‖ ^ 2) := by
    rw [hba]
    dsimp only [cd]
    field_simp [hs_pos.ne']
    dsimp only [s]
    ring
  have hprod_nonneg : 0 ≤ s *
      ((‖a‖ ^ 2 - α * ‖b‖ ^ 2 + ((1 - μ) / (1 + μ)) * (1 + β - α) * ‖a - b‖ ^ 2) -
        (u * ‖a‖ ^ 2 + cd * ‖a - b‖ ^ 2)) := by
    linarith
  linarith [nonneg_of_mul_nonneg_right hprod_nonneg hs_pos]

omit [CompleteSpace H] in
private lemma lyapunovGamma_lower_bound {p : AlgParams} (u : ℕ → H) (q : H) :
    ∃ ca cd : ℝ, 0 < ca ∧ 0 < cd ∧
      ∀ k : ℕ,
        ca * ‖u (k + 2) - q‖ ^ 2 + cd * ‖u (k + 2) - u (k + 1)‖ ^ 2 -
          p.beta * ‖u k - q‖ ^ 2 ≤ lyapunovGamma p u q k := by
  obtain ⟨ca, cd, hca, hcd, hbound⟩ := exists_lyapunov_pos_coeffs (H := H) p.assump2
  refine ⟨ca, cd, hca, hcd, fun k ↦ ?_⟩
  rw [lyapunovGamma_def]
  have h := hbound (u (k + 2) - q) (u (k + 1) - q)
  have hsub : (u (k + 2) - q) - (u (k + 1) - q) = u (k + 2) - u (k + 1) := by abel
  rw [hsub] at h
  linarith

omit [CompleteSpace H] in
private lemma lyapunovGamma_nonneg_core {p : AlgParams} (u : ℕ → H) (q : H) (k : ℕ) :
    0 ≤ lyapunovGamma p u q k := by
  obtain ⟨ca, cd, hca, hcd, hlower⟩ := lyapunovGamma_lower_bound (p := p) u q
  have h1 : 0 ≤ ca * ‖u (k + 2) - q‖ ^ 2 := mul_nonneg hca.le (sq_nonneg _)
  have h2 : 0 ≤ cd * ‖u (k + 2) - u (k + 1)‖ ^ 2 := mul_nonneg hcd.le (sq_nonneg _)
  have h3 : 0 ≤ -p.beta * ‖u k - q‖ ^ 2 :=
    mul_nonneg (neg_nonneg.mpr p.assump2.beta_nonpos) (sq_nonneg _)
  linarith [hlower k]

omit [CompleteSpace H] in
private lemma lyapunovGammaPrime_nonneg_core {p : AlgParams} (u : ℕ → H) (q : H) (k : ℕ) :
    0 ≤ lyapunovGammaPrime p u q k := by
  rw [lyapunovGammaPrime_def]
  exact add_nonneg (lyapunovGamma_nonneg_core u q k)
    (mul_nonneg p.assump2.k1_pos.le (sq_nonneg _))

private lemma step_contraction_ineq {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {A : H → H} {p : AlgParams} {q w y xNext : H} {lam : ℝ}
    (hq : q ∈ dualVISolSet C A) (hy : y = Metric.nearestPointProj C (w - lam • A w))
    (hxNext : xNext = y - lam • (A y - A w)) (hlam_pos : 0 < lam)
    (hlam_bound : lam * ‖A w - A y‖ ≤ p.mu * ‖w - y‖) :
    ‖xNext - q‖ ^ 2 ≤ ‖w - q‖ ^ 2 - ((1 - p.mu) / (1 + p.mu)) * ‖xNext - w‖ ^ 2 ∧
      ‖xNext - w‖ ≤ (1 + p.mu) * ‖w - y‖ := by
  have hy_mem : y ∈ C := hy ▸ nearestPointProj_mem hC_ne hC_closed hC_conv _
  have hproj : 0 ≤ ⟪(w - lam • A w) - y, y - q⟫_ℝ := by
    rw [hy]
    exact inner_nearestPointProj_sub_nonneg hC_ne hC_closed hC_conv _ hq.1
  have hproj' : ⟪y - w, y - q⟫_ℝ ≤ -lam * ⟪A w, y - q⟫_ℝ := by
    have hvec : (w - lam • A w) - y = -(y - w) - lam • A w := by abel
    rw [hvec, inner_sub_left, inner_neg_left, real_inner_smul_left] at hproj
    linarith
  have hexp1 : ‖xNext - q‖ ^ 2 =
      ‖y - q‖ ^ 2 + lam ^ 2 * ‖A y - A w‖ ^ 2 - 2 * lam * ⟪A y - A w, y - q⟫_ℝ := by
    rw [hxNext, show y - lam • (A y - A w) - q = (y - q) - lam • (A y - A w) by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam_pos.le, real_inner_smul_right,
      real_inner_comm (y - q)]
    ring
  have hyq_exp : ‖y - q‖ ^ 2 = ‖w - q‖ ^ 2 - ‖w - y‖ ^ 2 + 2 * ⟪y - w, y - q⟫_ℝ := by
    have h1 : ‖w - q‖ ^ 2 = ‖(w - y) + (y - q)‖ ^ 2 := by rw [sub_add_sub_cancel]
    rw [h1, norm_add_sq_real]
    have h2 : ⟪w - y, y - q⟫_ℝ = -⟪y - w, y - q⟫_ℝ := by
      rw [show w - y = -(y - w) by abel, inner_neg_left]
    linarith
  have hdual_q : 0 ≤ ⟪A y, y - q⟫_ℝ := hq.2 y hy_mem
  have hAyw_eq : ‖A y - A w‖ = ‖A w - A y‖ := norm_sub_rev (A y) (A w)
  have hlam_sq : lam ^ 2 * ‖A y - A w‖ ^ 2 ≤ p.mu ^ 2 * ‖w - y‖ ^ 2 := by
    rw [hAyw_eq]
    have h0 : 0 ≤ lam * ‖A w - A y‖ := mul_nonneg hlam_pos.le (norm_nonneg _)
    have h1 : 0 ≤ p.mu * ‖w - y‖ := mul_nonneg p.assump2.mu_pos.le (norm_nonneg _)
    calc lam ^ 2 * ‖A w - A y‖ ^ 2 = (lam * ‖A w - A y‖) ^ 2 := by ring
      _ ≤ (p.mu * ‖w - y‖) ^ 2 := sq_le_sq' (by linarith) hlam_bound
      _ = p.mu ^ 2 * ‖w - y‖ ^ 2 := by ring
  have hsub_wy : ‖xNext - q‖ ^ 2 ≤ ‖w - q‖ ^ 2 - (1 - p.mu ^ 2) * ‖w - y‖ ^ 2 := by
    have hinner : 2 * lam * ⟪A y - A w, y - q⟫_ℝ =
        2 * (lam * ⟪A y, y - q⟫_ℝ) - 2 * (lam * ⟪A w, y - q⟫_ℝ) := by
      rw [inner_sub_left]
      ring
    have hlam_dual : 0 ≤ lam * ⟪A y, y - q⟫_ℝ := mul_nonneg hlam_pos.le hdual_q
    have hmu_sq : (1 - p.mu ^ 2) * ‖w - y‖ ^ 2 = ‖w - y‖ ^ 2 - p.mu ^ 2 * ‖w - y‖ ^ 2 := by ring
    linarith
  have hxNext_y : ‖xNext - y‖ ≤ p.mu * ‖w - y‖ := by
    rw [hxNext, show y - lam • (A y - A w) - y = -(lam • (A y - A w)) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hlam_pos.le, hAyw_eq]
    exact hlam_bound
  have hxNext_w : ‖xNext - w‖ ≤ (1 + p.mu) * ‖w - y‖ := by
    calc ‖xNext - w‖ = ‖(xNext - y) + (y - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖xNext - y‖ + ‖y - w‖ := norm_add_le _ _
      _ = ‖xNext - y‖ + ‖w - y‖ := by rw [norm_sub_rev y w]
      _ ≤ p.mu * ‖w - y‖ + ‖w - y‖ := add_le_add hxNext_y le_rfl
      _ = (1 + p.mu) * ‖w - y‖ := by ring
  have h1mu : 0 < 1 + p.mu := p.assump2.one_add_mu_pos
  have h1mm : 0 ≤ 1 - p.mu := p.assump2.one_sub_mu_pos.le
  have hxw_sq : ‖xNext - w‖ ^ 2 ≤ (1 + p.mu) ^ 2 * ‖w - y‖ ^ 2 := by
    have h0 := norm_nonneg (xNext - w)
    calc ‖xNext - w‖ ^ 2 ≤ ((1 + p.mu) * ‖w - y‖) ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg h1mu.le (norm_nonneg (w - y))]) hxNext_w
      _ = (1 + p.mu) ^ 2 * ‖w - y‖ ^ 2 := by ring
  have hratio : ((1 - p.mu) / (1 + p.mu)) * ‖xNext - w‖ ^ 2 ≤ (1 - p.mu ^ 2) * ‖w - y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hxw_sq (div_nonneg h1mm h1mu.le)
    have hid : ((1 - p.mu) / (1 + p.mu)) * ((1 + p.mu) ^ 2 * ‖w - y‖ ^ 2) =
        (1 - p.mu ^ 2) * ‖w - y‖ ^ 2 := by
      field_simp [h1mu.ne']
      ring
    linarith
  exact ⟨by linarith, hxNext_w⟩

omit [CompleteSpace H] in
private lemma two_mul_inner_ge_neg_sq {a b : H} {c : ℝ} (hc : 0 ≤ c) :
    -c * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ 2 * c * ⟪a, b⟫_ℝ := by
  have h := sq_nonneg ‖a + b‖
  rw [norm_add_sq_real] at h
  nlinarith

omit [CompleteSpace H] in
private lemma two_mul_inner_le_pos_sq {a b : H} {c : ℝ} (hc : 0 ≤ c) :
    -c * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ -2 * c * ⟪a, b⟫_ℝ := by
  have h := sq_nonneg ‖a - b‖
  rw [norm_sub_sq_real] at h
  nlinarith

omit [CompleteSpace H] in
private lemma lyapunovGammaPrime_descent_step {p : AlgParams} {u : ℕ → H} {w q : H} {k : ℕ}
    (hw : w = u (k + 2) + p.alpha • (u (k + 2) - u (k + 1)) + p.beta • (u (k + 1) - u k))
    (hstep_ineq : ‖u (k + 3) - q‖ ^ 2 ≤
      ‖w - q‖ ^ 2 - ((1 - p.mu) / (1 + p.mu)) * ‖u (k + 3) - w‖ ^ 2) :
    lyapunovGammaPrime p u q (k + 1) ≤
      lyapunovGammaPrime p u q k - Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2 := by
  let α := p.alpha
  let β := p.beta
  let μ := p.mu
  let r := (1 - μ) / (1 + μ)
  have hr_nonneg : 0 ≤ r := div_nonneg p.assump2.one_sub_mu_pos.le p.assump2.one_add_mu_pos.le
  have hα0 : 0 ≤ α := p.assump2.alpha_nonneg
  have hβ0 : β ≤ 0 := p.assump2.beta_nonpos
  have h1a0 : 0 ≤ 1 + α := p.assump2.one_add_alpha_pos.le
  let d1 : H := u (k + 1) - u k
  let d2 : H := u (k + 2) - u (k + 1)
  let d3 : H := u (k + 3) - u (k + 2)
  have hwq_eq : w - q = (1 + α) • (u (k + 2) - q) - (α - β) • (u (k + 1) - q) -
      β • (u k - q) := by
    rw [hw]
    module
  have hwk_sq := norm_linear_comb_sq (u (k + 2) - q) (u (k + 1) - q) (u k - q) α β
  rw [← hwq_eq] at hwk_sq
  have hsub1 : (u (k + 2) - q) - (u (k + 1) - q) = d2 := by dsimp only [d2]; abel
  have hsub2 : (u (k + 2) - q) - (u k - q) = d2 + d1 := by dsimp only [d2, d1]; abel
  have hsub3 : (u (k + 1) - q) - (u k - q) = d1 := by dsimp only [d1]; abel
  rw [hsub1, hsub2, hsub3] at hwk_sq
  have hdrop : β * (1 + α) * ‖d2 + d1‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hβ0 h1a0) (sq_nonneg _)
  have hwk_le : ‖w - q‖ ^ 2 ≤ (1 + α) * ‖u (k + 2) - q‖ ^ 2 - (α - β) * ‖u (k + 1) - q‖ ^ 2 -
      β * ‖u k - q‖ ^ 2 + (1 + α) * (α - β) * ‖d2‖ ^ 2 - β * (α - β) * ‖d1‖ ^ 2 := by
    linarith
  have hxw_eq : u (k + 3) - w = d3 - α • d2 - β • d1 := by
    rw [hw]
    dsimp only [d3, d2, d1]
    module
  have hxw_exp : ‖u (k + 3) - w‖ ^ 2 =
      ‖d3‖ ^ 2 + α ^ 2 * ‖d2‖ ^ 2 + β ^ 2 * ‖d1‖ ^ 2 - 2 * α * ⟪d3, d2⟫_ℝ -
        2 * β * ⟪d3, d1⟫_ℝ + 2 * α * β * ⟪d2, d1⟫_ℝ := by
    rw [hxw_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, real_inner_comm d2 d3, real_inner_comm d1 d3,
      real_inner_comm d1 d2]
    ring
  have hi1 : -α * (‖d3‖ ^ 2 + ‖d2‖ ^ 2) ≤ -2 * α * ⟪d3, d2⟫_ℝ :=
    two_mul_inner_le_pos_sq hα0
  have hi2 : β * (‖d3‖ ^ 2 + ‖d1‖ ^ 2) ≤ -2 * β * ⟪d3, d1⟫_ℝ := by
    have h := two_mul_inner_ge_neg_sq (a := d3) (b := d1) (neg_nonneg.mpr hβ0)
    linarith
  have hi3 : α * β * (‖d2‖ ^ 2 + ‖d1‖ ^ 2) ≤ 2 * α * β * ⟪d2, d1⟫_ℝ := by
    have h := two_mul_inner_le_pos_sq (a := d2) (b := d1) (mul_nonneg hα0 (neg_nonneg.mpr hβ0))
    linarith
  have hxw_ge : (1 + β - α) * ‖d3‖ ^ 2 + (α ^ 2 - α + α * β) * ‖d2‖ ^ 2 +
      (β ^ 2 + β + α * β) * ‖d1‖ ^ 2 ≤ ‖u (k + 3) - w‖ ^ 2 := by
    linarith
  have hrxw_le : -r * ‖u (k + 3) - w‖ ^ 2 ≤
      -r * ((1 + β - α) * ‖d3‖ ^ 2 + (α ^ 2 - α + α * β) * ‖d2‖ ^ 2 +
        (β ^ 2 + β + α * β) * ‖d1‖ ^ 2) := by
    nlinarith
  have hk_ident :
      lyapunovGammaPrime p u q (k + 1) -
        (lyapunovGammaPrime p u q k - Assumption2.k2 α β μ * ‖d1‖ ^ 2) =
      (‖u (k + 3) - q‖ ^ 2 -
        ((1 + α) * ‖u (k + 2) - q‖ ^ 2 - (α - β) * ‖u (k + 1) - q‖ ^ 2 - β * ‖u k - q‖ ^ 2 +
          (1 + α) * (α - β) * ‖d2‖ ^ 2 - β * (α - β) * ‖d1‖ ^ 2 -
          r * ((1 + β - α) * ‖d3‖ ^ 2 + (α ^ 2 - α + α * β) * ‖d2‖ ^ 2 +
            (β ^ 2 + β + α * β) * ‖d1‖ ^ 2))) := by
    rw [lyapunovGammaPrime_def, lyapunovGammaPrime_def, lyapunovGamma_def, lyapunovGamma_def,
      Assumption2.k1_def, Assumption2.k2_def]
    dsimp only [α, β, μ, r, d3, d2, d1]
    have hpow : k + 1 + 2 = k + 3 := by omega
    have hpow1 : k + 1 + 1 = k + 2 := by omega
    rw [hpow, hpow1]
    ring
  linarith

private lemma lyapunov_trajectory_core {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {A : H → H} {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ}
    (hdual : (dualVISolSet C A).Nonempty)
    (hw : ∀ k, w k = u (k + 2) + p.alpha • (u (k + 2) - u (k + 1)) +
      p.beta • (u (k + 1) - u k))
    (hy : ∀ k, y k = Metric.nearestPointProj C (w k - lam (k + 1) • A (w k)))
    (hxNext : ∀ k, u (k + 3) = y k - lam (k + 1) • (A (y k) - A (w k)))
    (hlam_pos : ∀ k, 0 < lam (k + 1))
    (hlam_bound : ∀ k, lam (k + 1) * ‖A (w k) - A (y k)‖ ≤ p.mu * ‖w k - y k‖) :
    Bornology.IsBounded (Set.range u) ∧ Bornology.IsBounded (Set.range w) ∧
      Bornology.IsBounded (Set.range y) ∧
      Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖u (k + 2) - y k‖) atTop (𝓝 0) ∧
      (∀ q ∈ dualVISolSet C A, ∃ l : ℝ,
        Tendsto (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
          p.beta * ‖u k - q‖ ^ 2) atTop (𝓝 l)) := by
  have hdescent_q : ∀ q ∈ dualVISolSet C A, ∀ k : ℕ,
      lyapunovGammaPrime p u q (k + 1) ≤
        lyapunovGammaPrime p u q k -
          Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2 := by
    intro q hq k
    have hcontr := (step_contraction_ineq hC_ne hC_closed hC_conv hq (hy k) (hxNext k)
      (hlam_pos k) (hlam_bound k)).1
    exact lyapunovGammaPrime_descent_step (hw k) hcontr
  obtain ⟨q₀, hq₀⟩ := hdual
  have hqf := quasi_fejer_additive (u := lyapunovGammaPrime p u q₀)
    (b := fun k ↦ Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2)
    (ε := fun _ ↦ 0) (fun k ↦ lyapunovGammaPrime_nonneg_core u q₀ k)
    (fun k ↦ mul_nonneg p.assump2.k2_pos.le (sq_nonneg _))
    (fun _ ↦ le_rfl)
    (fun k ↦ by simpa only [add_zero] using hdescent_q q₀ hq₀ k)
    summable_zero
  have hk2_pos : 0 < Assumption2.k2 p.alpha p.beta p.mu := p.assump2.k2_pos
  have hnorm_sq_zero : Tendsto (fun k ↦ ‖u (k + 1) - u k‖ ^ 2) atTop (𝓝 0) := by
    have h := hqf.2.1.const_mul (Assumption2.k2 p.alpha p.beta p.mu)⁻¹
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hk2_pos.ne', one_mul] using h
  have hdiff_zero : Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_zero
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h
  have hdiff_shift : Tendsto (fun k ↦ ‖u (k + 2) - u (k + 1)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hdiff_zero.comp (tendsto_add_atTop_nat 1)
  have hdiff_shift2 : Tendsto (fun k ↦ ‖u (k + 3) - u (k + 2)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hdiff_zero.comp (tendsto_add_atTop_nat 2)
  have hxw_zero : Tendsto (fun k ↦ ‖u (k + 3) - w k‖) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, ‖u (k + 3) - w k‖ ≤
        ‖u (k + 3) - u (k + 2)‖ + p.alpha * ‖u (k + 2) - u (k + 1)‖ +
          (-p.beta) * ‖u (k + 1) - u k‖ := fun k ↦ by
      have hvec : u (k + 3) - w k =
          (u (k + 3) - u (k + 2)) + (-(p.alpha • (u (k + 2) - u (k + 1))) +
            -(p.beta • (u (k + 1) - u k))) := by
        rw [hw k]
        abel
      calc ‖u (k + 3) - w k‖
          ≤ ‖u (k + 3) - u (k + 2)‖ +
              ‖-(p.alpha • (u (k + 2) - u (k + 1))) + -(p.beta • (u (k + 1) - u k))‖ := by
              rw [hvec]; exact norm_add_le _ _
        _ ≤ ‖u (k + 3) - u (k + 2)‖ +
              (‖p.alpha • (u (k + 2) - u (k + 1))‖ + ‖p.beta • (u (k + 1) - u k)‖) := by
              gcongr
              simpa only [norm_neg] using norm_add_le
                (-(p.alpha • (u (k + 2) - u (k + 1)))) (-(p.beta • (u (k + 1) - u k)))
        _ = ‖u (k + 3) - u (k + 2)‖ + p.alpha * ‖u (k + 2) - u (k + 1)‖ +
              (-p.beta) * ‖u (k + 1) - u k‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg p.assump2.alpha_nonneg,
                Real.norm_of_nonpos p.assump2.beta_nonpos]
              ring
    have hlim_rhs : Tendsto (fun k ↦ ‖u (k + 3) - u (k + 2)‖ +
        p.alpha * ‖u (k + 2) - u (k + 1)‖ + (-p.beta) * ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (hdiff_shift2.add (hdiff_shift.const_mul p.alpha)).add (hdiff_zero.const_mul (-p.beta))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ norm_nonneg _) hle
  have hwy_zero : Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0) := by
    have h1mm : 0 < 1 - p.mu := p.assump2.one_sub_mu_pos
    have hle : ∀ k : ℕ, ‖w k - y k‖ ≤ (1 - p.mu)⁻¹ * ‖u (k + 3) - w k‖ := fun k ↦ by
      have hlam_eq : ‖u (k + 3) - y k‖ = lam (k + 1) * ‖A (w k) - A (y k)‖ := by
        rw [hxNext k, show y k - lam (k + 1) • (A (y k) - A (w k)) - y k =
          lam (k + 1) • (A (w k) - A (y k)) by module, norm_smul,
          Real.norm_of_nonneg (hlam_pos k).le]
      have htri : ‖w k - y k‖ ≤ ‖w k - u (k + 3)‖ + ‖u (k + 3) - y k‖ := by
        calc ‖w k - y k‖ = ‖(w k - u (k + 3)) + (u (k + 3) - y k)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖w k - u (k + 3)‖ + ‖u (k + 3) - y k‖ := norm_add_le _ _
      have hstep : (1 - p.mu) * ‖w k - y k‖ ≤ ‖u (k + 3) - w k‖ := by
        rw [norm_sub_rev (w k) (u (k + 3)), hlam_eq] at htri
        linarith [hlam_bound k]
      exact (le_inv_mul_iff₀ h1mm).mpr hstep
    have hlim_rhs : Tendsto (fun k ↦ (1 - p.mu)⁻¹ * ‖u (k + 3) - w k‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hxw_zero.const_mul (1 - p.mu)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ norm_nonneg _) hle
  have huy_zero : Tendsto (fun k ↦ ‖u (k + 2) - y k‖) atTop (𝓝 0) := by
    have huw_le : ∀ k : ℕ, ‖u (k + 2) - y k‖ ≤
        p.alpha * ‖u (k + 2) - u (k + 1)‖ + (-p.beta) * ‖u (k + 1) - u k‖ + ‖w k - y k‖ := by
      intro k
      have hvec : u (k + 2) - w k =
          -(p.alpha • (u (k + 2) - u (k + 1))) - p.beta • (u (k + 1) - u k) := by
        rw [hw k]; abel
      have huw : ‖u (k + 2) - w k‖ ≤
          p.alpha * ‖u (k + 2) - u (k + 1)‖ + (-p.beta) * ‖u (k + 1) - u k‖ := by
        calc ‖u (k + 2) - w k‖ = ‖-(p.alpha • (u (k + 2) - u (k + 1))) +
              -(p.beta • (u (k + 1) - u k))‖ := by rw [hvec, sub_eq_add_neg]
          _ ≤ ‖-(p.alpha • (u (k + 2) - u (k + 1)))‖ + ‖-(p.beta • (u (k + 1) - u k))‖ :=
              norm_add_le _ _
          _ = p.alpha * ‖u (k + 2) - u (k + 1)‖ + (-p.beta) * ‖u (k + 1) - u k‖ := by
              rw [norm_neg, norm_neg, norm_smul, norm_smul,
                Real.norm_of_nonneg p.assump2.alpha_nonneg,
                Real.norm_of_nonpos p.assump2.beta_nonpos]
      calc ‖u (k + 2) - y k‖ = ‖(u (k + 2) - w k) + (w k - y k)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖u (k + 2) - w k‖ + ‖w k - y k‖ := norm_add_le _ _
        _ ≤ _ := add_le_add huw le_rfl
    have hlim_rhs : Tendsto (fun k ↦ p.alpha * ‖u (k + 2) - u (k + 1)‖ +
        (-p.beta) * ‖u (k + 1) - u k‖ + ‖w k - y k‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hdiff_shift.const_mul p.alpha).add (hdiff_zero.const_mul (-p.beta))).add hwy_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ norm_nonneg _) huw_le
  have hlim_all : ∀ q ∈ dualVISolSet C A, ∃ l : ℝ,
      Tendsto (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
        p.beta * ‖u k - q‖ ^ 2) atTop (𝓝 l) := by
    intro q hq
    obtain ⟨l, -, hl⟩ := (quasi_fejer_additive (u := lyapunovGammaPrime p u q)
      (b := fun k ↦ Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2)
      (ε := fun _ ↦ 0) (fun k ↦ lyapunovGammaPrime_nonneg_core u q k)
      (fun k ↦ mul_nonneg p.assump2.k2_pos.le (sq_nonneg _)) (fun _ ↦ le_rfl)
      (fun k ↦ by simpa only [add_zero] using hdescent_q q hq k) summable_zero).2.2
    refine ⟨l, ?_⟩
    have htail1 : Tendsto (fun k ↦ ((1 - p.mu) / (1 + p.mu)) * (1 + p.beta - p.alpha) *
        ‖u (k + 2) - u (k + 1)‖ ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ ‖u (k + 2) - u (k + 1)‖ ^ 2) atTop (𝓝 0) := by
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          hdiff_shift.pow 2
      simpa only [mul_zero] using
        hsq.const_mul (((1 - p.mu) / (1 + p.mu)) * (1 + p.beta - p.alpha))
    have htail2 : Tendsto (fun k ↦ Assumption2.k1 p.alpha p.beta p.mu *
        ‖u (k + 1) - u k‖ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using hnorm_sq_zero.const_mul (Assumption2.k1 p.alpha p.beta p.mu)
    have heq : (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
        p.beta * ‖u k - q‖ ^ 2) =
        fun k ↦ lyapunovGammaPrime p u q k - (((1 - p.mu) / (1 + p.mu)) *
          (1 + p.beta - p.alpha) * ‖u (k + 2) - u (k + 1)‖ ^ 2 +
          Assumption2.k1 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2) := by
      funext k
      rw [lyapunovGammaPrime_def, lyapunovGamma_def]
      ring
    rw [heq]
    simpa only [add_zero, sub_zero] using hl.sub (htail1.add htail2)
  obtain ⟨ca, cd, hca, _, hlower⟩ := lyapunovGamma_lower_bound (p := p) u q₀
  have hgp_anti : Antitone (lyapunovGammaPrime p u q₀) := antitone_nat_of_succ_le fun k ↦ by
    have hk2 : 0 ≤ Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2 :=
      mul_nonneg p.assump2.k2_pos.le (sq_nonneg _)
    linarith [hdescent_q q₀ hq₀ k]
  let M₀ : ℝ := Real.sqrt (lyapunovGammaPrime p u q₀ 0 / ca) + ‖q₀‖
  let Ru : ℝ := max (max ‖u 0‖ ‖u 1‖) M₀
  have hbdd_u : Bornology.IsBounded (Set.range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Ru, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases k with _ | _ | k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · have hle0 : lyapunovGammaPrime p u q₀ k ≤ lyapunovGammaPrime p u q₀ 0 :=
        hgp_anti (Nat.zero_le k)
      have hgamma_le : lyapunovGamma p u q₀ k ≤ lyapunovGammaPrime p u q₀ k := by
        rw [lyapunovGammaPrime_def]
        linarith [mul_nonneg p.assump2.k1_pos.le (sq_nonneg ‖u (k + 1) - u k‖)]
      have hca_le : ca * ‖u (k + 2) - q₀‖ ^ 2 ≤ lyapunovGammaPrime p u q₀ 0 := by
        have h1 : 0 ≤ cd * ‖u (k + 2) - u (k + 1)‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
        have h2 : 0 ≤ -p.beta * ‖u k - q₀‖ ^ 2 :=
          mul_nonneg (neg_nonneg.mpr p.assump2.beta_nonpos) (sq_nonneg _)
        linarith [hlower k]
      have hsq_le : ‖u (k + 2) - q₀‖ ^ 2 ≤ lyapunovGammaPrime p u q₀ 0 / ca :=
        (le_div_iff₀ hca).mpr (by linarith)
      have hnorm_sub : ‖u (k + 2) - q₀‖ ≤ Real.sqrt (lyapunovGammaPrime p u q₀ 0 / ca) :=
        Real.le_sqrt_of_sq_le hsq_le
      have hnorm : ‖u (k + 2)‖ ≤ M₀ := by
        calc ‖u (k + 2)‖ = ‖(u (k + 2) - q₀) + q₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖u (k + 2) - q₀‖ + ‖q₀‖ := norm_add_le _ _
          _ ≤ Real.sqrt (lyapunovGammaPrime p u q₀ 0 / ca) + ‖q₀‖ :=
              add_le_add hnorm_sub le_rfl
      exact hnorm.trans (le_max_right _ _)
  obtain ⟨Bu, hBu⟩ := isBounded_iff_forall_norm_le.mp hbdd_u
  have hbdd_w : Bornology.IsBounded (Set.range w) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max Bu 0 * (1 + 2 * p.alpha + 2 * (-p.beta)), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hu_le : ∀ j, ‖u j‖ ≤ max Bu 0 := fun j ↦ (hBu _ ⟨j, rfl⟩).trans (le_max_left _ _)
    have hM : 0 ≤ max Bu 0 := le_max_right _ _
    have hle_diff1 : ‖u (k + 2) - u (k + 1)‖ ≤ 2 * max Bu 0 := by
      calc ‖u (k + 2) - u (k + 1)‖ ≤ ‖u (k + 2)‖ + ‖u (k + 1)‖ := norm_sub_le _ _
        _ ≤ max Bu 0 + max Bu 0 := add_le_add (hu_le _) (hu_le _)
        _ = 2 * max Bu 0 := by ring
    have hle_diff0 : ‖u (k + 1) - u k‖ ≤ 2 * max Bu 0 := by
      calc ‖u (k + 1) - u k‖ ≤ ‖u (k + 1)‖ + ‖u k‖ := norm_sub_le _ _
        _ ≤ max Bu 0 + max Bu 0 := add_le_add (hu_le _) (hu_le _)
        _ = 2 * max Bu 0 := by ring
    rw [hw k]
    calc ‖u (k + 2) + p.alpha • (u (k + 2) - u (k + 1)) + p.beta • (u (k + 1) - u k)‖
        ≤ ‖u (k + 2) + p.alpha • (u (k + 2) - u (k + 1))‖ + ‖p.beta • (u (k + 1) - u k)‖ :=
          norm_add_le _ _
      _ ≤ ‖u (k + 2)‖ + ‖p.alpha • (u (k + 2) - u (k + 1))‖ +
            ‖p.beta • (u (k + 1) - u k)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖u (k + 2)‖ + p.alpha * ‖u (k + 2) - u (k + 1)‖ + (-p.beta) * ‖u (k + 1) - u k‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg p.assump2.alpha_nonneg,
            Real.norm_of_nonpos p.assump2.beta_nonpos]
      _ ≤ max Bu 0 + p.alpha * (2 * max Bu 0) + (-p.beta) * (2 * max Bu 0) := by
          gcongr
          · exact hu_le _
          · exact p.assump2.alpha_nonneg
          · linarith [p.assump2.beta_nonpos]
      _ = max Bu 0 * (1 + 2 * p.alpha + 2 * (-p.beta)) := by ring
  obtain ⟨Bw, hBw⟩ := isBounded_iff_forall_norm_le.mp hbdd_w
  have hbdd_y : Bornology.IsBounded (Set.range y) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hwy_zero 1 one_pos
    let My : ℝ := (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖y k‖
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max My (Bw + 1), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N
    · exact (Finset.le_sup' (fun j ↦ ‖y j‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hwy1 : ‖w k - y k‖ < 1 := by
        simpa only [Real.dist_eq, sub_zero, abs_norm] using hN k (Nat.le_of_not_ge hk)
      calc ‖y k‖ = ‖w k - (w k - y k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w k‖ + ‖w k - y k‖ := norm_sub_le _ _
        _ ≤ Bw + 1 := add_le_add (hBw _ ⟨k, rfl⟩) hwy1.le
        _ ≤ max My (Bw + 1) := le_max_right _ _
  exact ⟨hbdd_u, hbdd_w, hbdd_y, hdiff_zero, hwy_zero, huy_zero, hlim_all⟩

private lemma weakCluster_y_core {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {A : H → H} (hLip : IsLipschitzOperator A)
    (hweak : ∀ (xs : ℕ → H) (v : H), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (xs k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A)
    {w y : ℕ → H} {lam : ℕ → ℝ} {lamMin : ℝ} (hlamMin : 0 < lamMin)
    (hlam_ge : ∀ k, lamMin ≤ lam (k + 1))
    (hy : ∀ k, y k = Metric.nearestPointProj C (w k - lam (k + 1) • A (w k)))
    (hwy : Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0))
    {v_star : H} (hv : v_star ∈ Optimization.weakSeqClusterSet y) :
    v_star ∈ C ∧ (v_star ∈ dualVISolSet C A ∨ A v_star = 0) := by
  obtain ⟨φ, hφ, hy_weak⟩ := hv
  have hy_mem : ∀ k, y k ∈ C := fun k ↦ hy k ▸ nearestPointProj_mem hC_ne hC_closed hC_conv _
  have hvC : v_star ∈ C := by
    have hclosed_w : IsClosed (toWeakSpace ℝ H '' C) := by
      rw [← hC_closed.closure_eq, hC_conv.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem_w : toWeakSpace ℝ H v_star ∈ toWeakSpace ℝ H '' C :=
      hclosed_w.mem_of_tendsto hy_weak (Eventually.of_forall fun j ↦ ⟨y (φ j), hy_mem _, rfl⟩)
    obtain ⟨v', hv'C, hv'eq⟩ := hmem_w
    exact (toWeakSpace ℝ H).injective hv'eq ▸ hv'C
  refine ⟨hvC, ?_⟩
  obtain ⟨L, hL_pos, hL⟩ := hLip
  have hy_bdd : Bornology.IsBounded (Set.range fun j ↦ y (φ j)) :=
    Filter.Tendsto.isBounded_range_of_toWeakSpace hy_weak
  obtain ⟨By, hBy⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  have hBy_nonneg : 0 ≤ By := le_trans (norm_nonneg _) (hBy _ ⟨0, rfl⟩)
  let B_A : ℝ := ‖A 0‖ + L * By
  have hAy_le : ∀ j, ‖A (y (φ j))‖ ≤ B_A := fun j ↦ by
    calc ‖A (y (φ j))‖ = ‖(A (y (φ j)) - A 0) + A 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖A (y (φ j)) - A 0‖ + ‖A 0‖ := norm_add_le _ _
      _ ≤ L * ‖y (φ j) - 0‖ + ‖A 0‖ := add_le_add (hL _ _) le_rfl
      _ ≤ L * By + ‖A 0‖ := by
          rw [sub_zero]
          gcongr
          exact hBy _ ⟨j, rfl⟩
      _ = B_A := by ring
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop (fun j ↦ ‖A (y (φ j))‖) :=
    Filter.isBoundedUnder_of ⟨B_A, fun j ↦ hAy_le j⟩
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖A (y (φ j))‖) :=
    Filter.isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  let L0 : ℝ := Filter.liminf (fun j ↦ ‖A (y (φ j))‖) atTop
  have hL0_nonneg : 0 ≤ L0 :=
    Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  rcases eq_or_lt_of_le hL0_nonneg with hL0_zero | hL0_pos
  · right
    have hnorm0 : ‖A v_star‖ ≤ 0 := by
      calc ‖A v_star‖ ≤ L0 := hweak (fun j ↦ y (φ j)) v_star (fun j ↦ hy_mem (φ j)) hy_weak
        _ = 0 := hL0_zero.symm
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  · left
    refine ⟨hvC, fun x hxC ↦ ?_⟩
    let M₁ : ℝ := L0 / 2
    have hM₁_pos : 0 < M₁ := half_pos hL0_pos
    have hev_M₁ : ∀ᶠ j in atTop, M₁ < ‖A (y (φ j))‖ :=
      Filter.eventually_lt_of_lt_liminf (half_lt_self hL0_pos) hbdd_below
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev_M₁
    have hwy_sub : Tendsto (fun j ↦ ‖w (φ j) - y (φ j)‖) atTop (𝓝 0) :=
      hwy.comp hφ.tendsto_atTop
    let c₀ : ℝ := L + lamMin⁻¹
    have hc₀_nonneg : 0 ≤ c₀ := by positivity
    let η : ℕ → ℝ := fun j ↦
      c₀ * ‖w (φ j) - y (φ j)‖ * (‖x‖ + By) + 1 / ((j : ℝ) + 1)
    have hη_pos : ∀ j, 0 < η j := fun j ↦ by
      have h1 : 0 ≤ c₀ * ‖w (φ j) - y (φ j)‖ * (‖x‖ + By) :=
        mul_nonneg (mul_nonneg hc₀_nonneg (norm_nonneg _)) (add_nonneg (norm_nonneg x) hBy_nonneg)
      have h2 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ c₀ * ‖w (φ j) - y (φ j)‖ * (‖x‖ + By)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          (hwy_sub.const_mul c₀).mul_const (‖x‖ + By)
      have h2 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h1.add h2
    have hinner_lb : ∀ j : ℕ,
        -(c₀ * ‖w (φ j) - y (φ j)‖ * (‖x‖ + By)) ≤ ⟪A (y (φ j)), x - y (φ j)⟫_ℝ := fun j ↦ by
      have hproj : 0 ≤ ⟪(w (φ j) - lam (φ j + 1) • A (w (φ j))) - y (φ j), y (φ j) - x⟫_ℝ := by
        rw [hy (φ j)]
        exact inner_nearestPointProj_sub_nonneg hC_ne hC_closed hC_conv _ hxC
      have hlam_j_pos : 0 < lam (φ j + 1) := lt_of_lt_of_le hlamMin (hlam_ge (φ j))
      have hlam_inv : (lam (φ j + 1))⁻¹ ≤ lamMin⁻¹ :=
        inv_anti₀ hlamMin (hlam_ge (φ j))
      have hAw_lb : ⟪A (w (φ j)), x - y (φ j)⟫_ℝ ≥
          -(lamMin⁻¹ * ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖) := by
        have hsub_eq : (w (φ j) - lam (φ j + 1) • A (w (φ j))) - y (φ j) =
            (w (φ j) - y (φ j)) - lam (φ j + 1) • A (w (φ j)) := by abel
        rw [hsub_eq, inner_sub_left, real_inner_smul_left] at hproj
        have hscaled : ⟪A (w (φ j)), y (φ j) - x⟫_ℝ ≤
            (lam (φ j + 1))⁻¹ * ⟪w (φ j) - y (φ j), y (φ j) - x⟫_ℝ := by
          have := mul_le_mul_of_nonneg_left (show lam (φ j + 1) * ⟪A (w (φ j)), y (φ j) - x⟫_ℝ ≤
            ⟪w (φ j) - y (φ j), y (φ j) - x⟫_ℝ by linarith) (inv_nonneg.mpr hlam_j_pos.le)
          simpa only [← mul_assoc, inv_mul_cancel₀ hlam_j_pos.ne', one_mul] using this
        have hcs : ⟪w (φ j) - y (φ j), y (φ j) - x⟫_ℝ ≤ ‖w (φ j) - y (φ j)‖ * ‖y (φ j) - x‖ :=
          real_inner_le_norm _ _
        have hmul1 : (lam (φ j + 1))⁻¹ * ⟪w (φ j) - y (φ j), y (φ j) - x⟫_ℝ ≤
            lamMin⁻¹ * (‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖) := by
          rw [norm_sub_rev (y (φ j)) x] at hcs
          have hnonneg : 0 ≤ ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖ :=
            mul_nonneg (norm_nonneg _) (norm_nonneg _)
          calc (lam (φ j + 1))⁻¹ * ⟪w (φ j) - y (φ j), y (φ j) - x⟫_ℝ
              ≤ (lam (φ j + 1))⁻¹ * (‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖) :=
                mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hlam_j_pos.le)
            _ ≤ lamMin⁻¹ * (‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖) :=
                mul_le_mul_of_nonneg_right hlam_inv hnonneg
        have hneg_eq : ⟪A (w (φ j)), x - y (φ j)⟫_ℝ = -⟪A (w (φ j)), y (φ j) - x⟫_ℝ := by
          rw [show x - y (φ j) = -(y (φ j) - x) by abel, inner_neg_right]
        linarith
      have hdiff_lb : ⟪A (y (φ j)) - A (w (φ j)), x - y (φ j)⟫_ℝ ≥
          -(L * ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖) := by
        have hcs := real_inner_le_norm (A (w (φ j)) - A (y (φ j))) (x - y (φ j))
        have hneg_eq : ⟪A (y (φ j)) - A (w (φ j)), x - y (φ j)⟫_ℝ =
            -⟪A (w (φ j)) - A (y (φ j)), x - y (φ j)⟫_ℝ := by
          rw [show A (y (φ j)) - A (w (φ j)) = -(A (w (φ j)) - A (y (φ j))) by abel,
            inner_neg_left]
        have hlip := mul_le_mul_of_nonneg_right (hL (w (φ j)) (y (φ j))) (norm_nonneg (x - y (φ j)))
        linarith
      have hsplit : ⟪A (y (φ j)), x - y (φ j)⟫_ℝ =
          ⟪A (y (φ j)) - A (w (φ j)), x - y (φ j)⟫_ℝ + ⟪A (w (φ j)), x - y (φ j)⟫_ℝ := by
        rw [← inner_add_left, sub_add_cancel]
      have hxy_bound : ‖x - y (φ j)‖ ≤ ‖x‖ + By := by
        calc ‖x - y (φ j)‖ ≤ ‖x‖ + ‖y (φ j)‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + By := add_le_add le_rfl (hBy _ ⟨j, rfl⟩)
      have hc₀_mul : c₀ * ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖ ≤
          c₀ * ‖w (φ j) - y (φ j)‖ * (‖x‖ + By) :=
        mul_le_mul_of_nonneg_left hxy_bound (mul_nonneg hc₀_nonneg (norm_nonneg _))
      have hc₀_split : c₀ * ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖ =
          L * ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖ +
            lamMin⁻¹ * ‖w (φ j) - y (φ j)‖ * ‖x - y (φ j)‖ := by
        dsimp only [c₀]
        ring
      linarith
    have hAx_ev : ∀ᶠ j in atTop,
        -(L * η j * M₁⁻¹ * (‖x‖ + η j * M₁⁻¹ + By) + η j * ‖A x‖ * M₁⁻¹) ≤
          ⟪A x, x - y (φ j)⟫_ℝ := by
      refine eventually_atTop.mpr ⟨J₀, fun j hj ↦ ?_⟩
      have hnorm_Ay : M₁ < ‖A (y (φ j))‖ := hJ₀ j hj
      have hAy_pos : 0 < ‖A (y (φ j))‖ := lt_trans hM₁_pos hnorm_Ay
      let rj : H := (‖A (y (φ j))‖ ^ 2)⁻¹ • A (y (φ j))
      have hrj_inner : ⟪A (y (φ j)), rj⟫_ℝ = 1 := by
        dsimp only [rj]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
          inv_mul_cancel₀ (sq_pos_of_pos hAy_pos).ne']
      have hrj_norm : ‖rj‖ ≤ M₁⁻¹ := by
        dsimp only [rj]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), sq, mul_inv,
          mul_assoc, inv_mul_cancel₀ hAy_pos.ne', mul_one]
        exact inv_anti₀ hM₁_pos hnorm_Ay.le
      have hpos_pert : 0 < ⟪A (y (φ j)), (x + η j • rj) - y (φ j)⟫_ℝ := by
        have hvec : (x + η j • rj) - y (φ j) = (x - y (φ j)) + η j • rj := by abel
        rw [hvec, inner_add_right, real_inner_smul_right, hrj_inner, mul_one]
        have hpos_j : (0 : ℝ) < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
        dsimp only [η]
        linarith [hinner_lb j]
      have hquasi_pert : 0 ≤ ⟪A (x + η j • rj), (x + η j • rj) - y (φ j)⟫_ℝ :=
        hquasi (y (φ j)) (Set.mem_univ _) (x + η j • rj) (Set.mem_univ _) hpos_pert
      have hlip_pert : ‖A x - A (x + η j • rj)‖ ≤ L * η j * M₁⁻¹ := by
        calc ‖A x - A (x + η j • rj)‖ ≤ L * ‖x - (x + η j • rj)‖ := hL _ _
          _ = L * (η j * ‖rj‖) := by
              rw [show x - (x + η j • rj) = -(η j • rj) by abel, norm_neg, norm_smul,
                Real.norm_of_nonneg (hη_pos j).le]
          _ ≤ L * (η j * M₁⁻¹) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrj_norm (hη_pos j).le) hL_pos.le
          _ = L * η j * M₁⁻¹ := by ring
      have hdiff_pert_norm : ‖(x + η j • rj) - y (φ j)‖ ≤ ‖x‖ + η j * M₁⁻¹ + By := by
        calc ‖(x + η j • rj) - y (φ j)‖ ≤ ‖x + η j • rj‖ + ‖y (φ j)‖ := norm_sub_le _ _
          _ ≤ (‖x‖ + ‖η j • rj‖) + By := add_le_add (norm_add_le _ _) (hBy _ ⟨j, rfl⟩)
          _ ≤ ‖x‖ + η j * M₁⁻¹ + By := by
              rw [norm_smul, Real.norm_of_nonneg (hη_pos j).le]
              gcongr
      have hcs1 : ⟪A x - A (x + η j • rj), (x + η j • rj) - y (φ j)⟫_ℝ ≥
          -(L * η j * M₁⁻¹ * (‖x‖ + η j * M₁⁻¹ + By)) := by
        have hcs := real_inner_le_norm (A (x + η j • rj) - A x) ((x + η j • rj) - y (φ j))
        have hneg_eq : ⟪A x - A (x + η j • rj), (x + η j • rj) - y (φ j)⟫_ℝ =
            -⟪A (x + η j • rj) - A x, (x + η j • rj) - y (φ j)⟫_ℝ := by
          rw [show A x - A (x + η j • rj) = -(A (x + η j • rj) - A x) by abel, inner_neg_left]
        rw [norm_sub_rev (A (x + η j • rj)) (A x)] at hcs
        have hmul : ‖A x - A (x + η j • rj)‖ * ‖(x + η j • rj) - y (φ j)‖ ≤
            L * η j * M₁⁻¹ * (‖x‖ + η j * M₁⁻¹ + By) :=
          mul_le_mul hlip_pert hdiff_pert_norm (norm_nonneg _) (by positivity)
        linarith
      have hcs2 : ⟪A x, η j • rj⟫_ℝ ≤ η j * ‖A x‖ * M₁⁻¹ := by
        rw [real_inner_smul_right]
        have hcs := real_inner_le_norm (A x) rj
        calc η j * ⟪A x, rj⟫_ℝ ≤ η j * (‖A x‖ * ‖rj‖) :=
              mul_le_mul_of_nonneg_left hcs (hη_pos j).le
          _ ≤ η j * (‖A x‖ * M₁⁻¹) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrj_norm (norm_nonneg _))
                (hη_pos j).le
          _ = η j * ‖A x‖ * M₁⁻¹ := by ring
      have hsum1 : ⟪A x, (x + η j • rj) - y (φ j)⟫_ℝ =
          ⟪A x - A (x + η j • rj), (x + η j • rj) - y (φ j)⟫_ℝ +
            ⟪A (x + η j • rj), (x + η j • rj) - y (φ j)⟫_ℝ := by
        rw [← inner_add_left, sub_add_cancel]
      have hsum2 : ⟪A x, (x + η j • rj) - y (φ j)⟫_ℝ =
          ⟪A x, x - y (φ j)⟫_ℝ + ⟪A x, η j • rj⟫_ℝ := by
        rw [show (x + η j • rj) - y (φ j) = (x - y (φ j)) + η j • rj by abel, inner_add_right]
      linarith
    have hlim_lb : Tendsto (fun j ↦ -(L * η j * M₁⁻¹ * (‖x‖ + η j * M₁⁻¹ + By) +
        η j * ‖A x‖ * M₁⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ L * η j * M₁⁻¹ * (‖x‖ + η j * M₁⁻¹ + By)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul, add_zero] using
          (((hη_lim.const_mul L).mul_const M₁⁻¹)).mul
            ((tendsto_const_nhds.add (hη_lim.mul_const M₁⁻¹)).add tendsto_const_nhds)
      have h2 : Tendsto (fun j ↦ η j * ‖A x‖ * M₁⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using (hη_lim.mul_const ‖A x‖).mul_const M₁⁻¹
      simpa only [add_zero, neg_zero] using (h1.add h2).neg
    have hlim_in : Tendsto (fun j ↦ ⟪A x, x - y (φ j)⟫_ℝ) atTop (𝓝 ⟪A x, x - v_star⟫_ℝ) := by
      have hsub : Tendsto (fun j ↦ ⟪A x, x⟫_ℝ - ⟪A x, y (φ j)⟫_ℝ) atTop
          (𝓝 (⟪A x, x⟫_ℝ - ⟪A x, v_star⟫_ℝ)) :=
        tendsto_const_nhds.sub (tendsto_inner_of_tendsto_toWeakSpace hy_weak (A x))
      simpa only [inner_sub_right] using hsub
    exact le_of_tendsto_of_tendsto hlim_lb hlim_in hAx_ev

private lemma strictMono_shift2 {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    StrictMono (fun j ↦ φ (j + 2) - 2) := by
  intro a b hab
  have ha : a + 2 ≤ φ (a + 2) := hφ.id_le (a + 2)
  have hlt : φ (a + 2) < φ (b + 2) := hφ (by omega)
  dsimp only
  omega

private lemma strictMono_shift2_add {φ : ℕ → ℕ} (hφ : StrictMono φ) (j : ℕ) :
    (φ (j + 2) - 2) + 2 = φ (j + 2) := by
  have hj : j + 2 ≤ φ (j + 2) := hφ.id_le (j + 2)
  omega

omit [CompleteSpace H] in
private lemma tendsto_inner_left_eq_zero {d : ℕ → H}
    (hd : Tendsto (fun j ↦ ‖d j‖) atTop (𝓝 0)) (z : H) :
    Tendsto (fun j ↦ ⟪d j, z⟫_ℝ) atTop (𝓝 0) := by
  have hbound : Tendsto (fun j ↦ ‖d j‖ * ‖z‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hd.mul_const ‖z‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero] using hbound.neg) hbound
    (fun j ↦ by
      have h := abs_real_inner_le_norm (d j) z
      linarith [neg_abs_le ⟪d j, z⟫_ℝ])
    (fun j ↦ le_trans (le_abs_self _) (abs_real_inner_le_norm (d j) z))

private lemma tendsto_toWeakSpace_core {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {A : H → H} (hA1 : Assumption1 C A) (hnonzero : ∀ x ∈ C, A x ≠ 0)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {lamMin : ℝ} (hlamMin : 0 < lamMin)
    (hlam_ge : ∀ k, lamMin ≤ lam (k + 1))
    (hw : ∀ k, w k = u (k + 2) + p.alpha • (u (k + 2) - u (k + 1)) +
      p.beta • (u (k + 1) - u k))
    (hy : ∀ k, y k = Metric.nearestPointProj C (w k - lam (k + 1) • A (w k)))
    (hxNext : ∀ k, u (k + 3) = y k - lam (k + 1) • (A (y k) - A (w k)))
    (hlam_pos : ∀ k, 0 < lam (k + 1))
    (hlam_bound : ∀ k, lam (k + 1) * ‖A (w k) - A (y k)‖ ≤ p.mu * ‖w k - y k‖) :
    ∃ x_star ∈ dualVISolSet C A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) ∧
        GameTheory.IsVariationalInequalitySol C A x_star := by
  obtain ⟨hbdd_u, _, _, hdiff_zero, hwy_zero, huy_zero, hlim_all⟩ :=
    lyapunov_trajectory_core hC_ne hC_closed hC_conv hA1.dual_nonempty hw hy hxNext
      hlam_pos hlam_bound
  have hcluster_dual : ∀ v_star : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun j ↦ toWeakSpace ℝ H (y (φ j))) atTop (𝓝 (toWeakSpace ℝ H v_star)) →
        v_star ∈ dualVISolSet C A := by
    intro v_star φ hφ hy_weak
    have hres := weakCluster_y_core hC_ne hC_closed hC_conv hA1.lipschitz hA1.weak_liminf
      hA1.quasimonotone hlamMin hlam_ge hy hwy_zero ⟨φ, hφ, hy_weak⟩
    rcases hres.2 with hdual | hzero
    · exact hdual
    · exact False.elim (hnonzero v_star hres.1 hzero)
  have hu_cluster_dual : ∀ v_star : H, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun j ↦ toWeakSpace ℝ H (u (φ j))) atTop (𝓝 (toWeakSpace ℝ H v_star)) →
        v_star ∈ dualVISolSet C A := by
    intro v_star φ hφ hu_weak
    let φ' : ℕ → ℕ := fun j ↦ φ (j + 2) - 2
    have hφ' : StrictMono φ' := strictMono_shift2 hφ
    have hφ'_add : ∀ j, φ' j + 2 = φ (j + 2) := fun j ↦ strictMono_shift2_add hφ j
    have hy_weak :
        Tendsto (fun j ↦ toWeakSpace ℝ H (y (φ' j))) atTop (𝓝 (toWeakSpace ℝ H v_star)) := by
      rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]
      intro z
      have hu_in : Tendsto (fun j ↦ ⟪z, u (φ' j + 2)⟫_ℝ) atTop (𝓝 ⟪z, v_star⟫_ℝ) := by
        simpa only [Function.comp_def, hφ'_add] using
          (tendsto_inner_of_tendsto_toWeakSpace hu_weak z).comp (tendsto_add_atTop_nat 2)
      have hdiff_in : Tendsto (fun j ↦ ⟪z, u (φ' j + 2) - y (φ' j)⟫_ℝ) atTop (𝓝 0) := by
        simpa only [real_inner_comm] using
          tendsto_inner_left_eq_zero (huy_zero.comp hφ'.tendsto_atTop) z
      have heq : (fun j ↦ ⟪z, y (φ' j)⟫_ℝ) =
          fun j ↦ ⟪z, u (φ' j + 2)⟫_ℝ - ⟪z, u (φ' j + 2) - y (φ' j)⟫_ℝ := funext fun j ↦ by
        rw [← inner_sub_right, sub_sub_cancel]
      rw [heq]
      simpa only [sub_zero] using hu_in.sub hdiff_in
    exact hcluster_dual v_star φ' hφ' hy_weak
  obtain ⟨x_star, ψ₀, hψ₀, hψ₀_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hbdd_u
  have hx_dual : x_star ∈ dualVISolSet C A := hu_cluster_dual x_star ψ₀ hψ₀ hψ₀_weak
  have hu_unique : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v_star : H,
      Tendsto (fun j ↦ toWeakSpace ℝ H (u (φ j))) atTop (𝓝 (toWeakSpace ℝ H v_star)) →
        v_star = x_star := by
    intro φ hφ v_star hv_weak
    have hv_dual : v_star ∈ dualVISolSet C A := hu_cluster_dual v_star φ hφ hv_weak
    obtain ⟨lv, hlv⟩ := hlim_all v_star hv_dual
    obtain ⟨lx, hlx⟩ := hlim_all x_star hx_dual
    let T : ℕ → ℝ := fun k ↦
      2 * ⟪u (k + 2) - p.alpha • u (k + 1) - p.beta • u k, x_star - v_star⟫_ℝ
    have hT_ident : ∀ k : ℕ, T k =
        (‖u (k + 2) - v_star‖ ^ 2 - p.alpha * ‖u (k + 1) - v_star‖ ^ 2 -
          p.beta * ‖u k - v_star‖ ^ 2) -
        (‖u (k + 2) - x_star‖ ^ 2 - p.alpha * ‖u (k + 1) - x_star‖ ^ 2 -
          p.beta * ‖u k - x_star‖ ^ 2) +
        (1 - p.alpha - p.beta) * (‖x_star‖ ^ 2 - ‖v_star‖ ^ 2) := fun k ↦ by
      have hid (w : H) : 2 * ⟪w, x_star - v_star⟫_ℝ =
          ‖w - v_star‖ ^ 2 - ‖w - x_star‖ ^ 2 - ‖v_star‖ ^ 2 + ‖x_star‖ ^ 2 := by
        rw [norm_sub_sq_real w v_star, norm_sub_sq_real w x_star, inner_sub_right]
        ring
      have h0 := hid (u k)
      have h1 := hid (u (k + 1))
      have h2 := hid (u (k + 2))
      calc T k
          = (2 * ⟪u (k + 2), x_star - v_star⟫_ℝ) -
              p.alpha * (2 * ⟪u (k + 1), x_star - v_star⟫_ℝ) -
              p.beta * (2 * ⟪u k, x_star - v_star⟫_ℝ) := by
            dsimp only [T]
            rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
            ring
        _ = _ := by rw [h2, h1, h0]; ring
    have hT_lim : Tendsto T atTop (𝓝 (lv - lx +
        (1 - p.alpha - p.beta) * (‖x_star‖ ^ 2 - ‖v_star‖ ^ 2))) := by
      have heq : T = fun k ↦
          (‖u (k + 2) - v_star‖ ^ 2 - p.alpha * ‖u (k + 1) - v_star‖ ^ 2 -
            p.beta * ‖u k - v_star‖ ^ 2) -
          (‖u (k + 2) - x_star‖ ^ 2 - p.alpha * ‖u (k + 1) - x_star‖ ^ 2 -
            p.beta * ‖u k - x_star‖ ^ 2) +
          (1 - p.alpha - p.beta) * (‖x_star‖ ^ 2 - ‖v_star‖ ^ 2) := funext hT_ident
      rw [heq]
      exact (hlv.sub hlx).add tendsto_const_nhds
    have hT_sub : ∀ (ξ : ℕ → ℕ) (z : H), StrictMono ξ →
        Tendsto (fun j ↦ toWeakSpace ℝ H (u (ξ j))) atTop (𝓝 (toWeakSpace ℝ H z)) →
          Tendsto (fun j ↦ T (ξ (j + 2) - 2)) atTop
            (𝓝 (2 * (1 - p.alpha - p.beta) * ⟪z, x_star - v_star⟫_ℝ)) := by
      intro ξ z hξ hz_weak
      let ξ' : ℕ → ℕ := fun j ↦ ξ (j + 2) - 2
      have hξ' : StrictMono ξ' := strictMono_shift2 hξ
      have hξ'_add : ∀ j, ξ' j + 2 = ξ (j + 2) := fun j ↦ strictMono_shift2_add hξ j
      have hin2 : Tendsto (fun j ↦ ⟪u (ξ' j + 2), x_star - v_star⟫_ℝ) atTop
          (𝓝 ⟪z, x_star - v_star⟫_ℝ) := by
        have hlim := (tendsto_inner_of_tendsto_toWeakSpace hz_weak (x_star - v_star)).comp
          (tendsto_add_atTop_nat 2)
        simpa only [Function.comp_def, hξ'_add, real_inner_comm (x_star - v_star)] using hlim
      have hdiff1 : Tendsto (fun j ↦ ⟪u (ξ' j + 2) - u (ξ' j + 1), x_star - v_star⟫_ℝ) atTop
          (𝓝 0) :=
        tendsto_inner_left_eq_zero
          (by simpa only [Function.comp_def] using
            (hdiff_zero.comp (tendsto_add_atTop_nat 1)).comp hξ'.tendsto_atTop)
          (x_star - v_star)
      have hdiff0 : Tendsto (fun j ↦ ⟪u (ξ' j + 1) - u (ξ' j), x_star - v_star⟫_ℝ) atTop
          (𝓝 0) :=
        tendsto_inner_left_eq_zero (hdiff_zero.comp hξ'.tendsto_atTop) (x_star - v_star)
      have hin1 : Tendsto (fun j ↦ ⟪u (ξ' j + 1), x_star - v_star⟫_ℝ) atTop
          (𝓝 ⟪z, x_star - v_star⟫_ℝ) := by
        have heq : (fun j ↦ ⟪u (ξ' j + 1), x_star - v_star⟫_ℝ) =
            fun j ↦ ⟪u (ξ' j + 2), x_star - v_star⟫_ℝ -
              ⟪u (ξ' j + 2) - u (ξ' j + 1), x_star - v_star⟫_ℝ := funext fun j ↦ by
          rw [← inner_sub_left, sub_sub_cancel]
        rw [heq]
        simpa only [sub_zero] using hin2.sub hdiff1
      have hin0 : Tendsto (fun j ↦ ⟪u (ξ' j), x_star - v_star⟫_ℝ) atTop
          (𝓝 ⟪z, x_star - v_star⟫_ℝ) := by
        have heq : (fun j ↦ ⟪u (ξ' j), x_star - v_star⟫_ℝ) =
            fun j ↦ ⟪u (ξ' j + 1), x_star - v_star⟫_ℝ -
              ⟪u (ξ' j + 1) - u (ξ' j), x_star - v_star⟫_ℝ := funext fun j ↦ by
          rw [← inner_sub_left, sub_sub_cancel]
        rw [heq]
        simpa only [sub_zero] using hin1.sub hdiff0
      have heq_T : (fun j ↦ T (ξ' j)) = fun j ↦
          2 * (⟪u (ξ' j + 2), x_star - v_star⟫_ℝ -
            p.alpha * ⟪u (ξ' j + 1), x_star - v_star⟫_ℝ -
            p.beta * ⟪u (ξ' j), x_star - v_star⟫_ℝ) := funext fun j ↦ by
        dsimp only [T]
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      rw [heq_T]
      have hcomb := ((hin2.sub (hin1.const_mul p.alpha)).sub (hin0.const_mul p.beta)).const_mul 2
      simpa only [show 2 * (⟪z, x_star - v_star⟫_ℝ - p.alpha * ⟪z, x_star - v_star⟫_ℝ -
        p.beta * ⟪z, x_star - v_star⟫_ℝ) =
          2 * (1 - p.alpha - p.beta) * ⟪z, x_star - v_star⟫_ℝ by ring] using hcomb
    have hlim_v := tendsto_nhds_unique (hT_lim.comp (strictMono_shift2 hφ).tendsto_atTop)
      (hT_sub φ v_star hφ hv_weak)
    have hlim_x := tendsto_nhds_unique (hT_lim.comp (strictMono_shift2 hψ₀).tendsto_atTop)
      (hT_sub ψ₀ x_star hψ₀ hψ₀_weak)
    have hsq_zero : (1 - p.alpha - p.beta) * ‖x_star - v_star‖ ^ 2 = 0 := by
      have hsub : 2 * (1 - p.alpha - p.beta) * ⟪x_star - v_star, x_star - v_star⟫_ℝ = 0 := by
        calc 2 * (1 - p.alpha - p.beta) * ⟪x_star - v_star, x_star - v_star⟫_ℝ
            = 2 * (1 - p.alpha - p.beta) * ⟪x_star, x_star - v_star⟫_ℝ -
                2 * (1 - p.alpha - p.beta) * ⟪v_star, x_star - v_star⟫_ℝ := by
              rw [inner_sub_left]; ring
          _ = 0 := by linarith
      rw [real_inner_self_eq_norm_sq] at hsub
      linarith
    have hpos : 0 < 1 - p.alpha - p.beta := p.assump2.one_sub_alpha_sub_beta_pos
    have hnorm0 : ‖x_star - v_star‖ ^ 2 = 0 := (mul_eq_zero.mp hsq_zero).resolve_left hpos.ne'
    have hsub0 : x_star - v_star = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact (sub_eq_zero.mp hsub0).symm
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
    tendsto_toWeakSpace_of_isBounded_of_subseq_eq hbdd_u hu_unique
  have hA_cont : ContinuousOn A C :=
    hA1.lipschitz.uniformContinuous.continuous.continuousOn
  exact ⟨x_star, hx_dual, hfull, dualVISolSet_subset_viSolSet hC_conv hA_cont hx_dual⟩

end CoreConvergenceHelpers

section LyapunovNonneg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonnegativity of `lyapunovGamma` along any sequence `u` and anchor `q`. -/
theorem lyapunovGamma_nonneg (p : AlgParams) (u : ℕ → H) (q : H) (k : ℕ) :
    0 ≤ lyapunovGamma p u q k :=
  lyapunovGamma_nonneg_core u q k

/-- Nonnegativity of `lyapunovGammaPrime` along any sequence `u` and anchor `q`. -/
theorem lyapunovGammaPrime_nonneg (p : AlgParams) (u : ℕ → H) (q : H) (k : ℕ) :
    0 ≤ lyapunovGammaPrime p u q k :=
  lyapunovGammaPrime_nonneg_core u q k

end LyapunovNonneg

section Section4PublicAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Asymptotic Regularity, Cluster Dichotomy, and Weak Convergence (`IsAlg3Trajectory`) -/

/-- Monotone descent of `lyapunovGammaPrime` along an `IsAlg3Trajectory` for every anchor
`q ∈ dualVISolSet C A`. -/
theorem IsAlg3Trajectory.lyapunovGammaPrime_descent {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) {q : H} (hq : q ∈ dualVISolSet C A)
    (k : ℕ) :
    lyapunovGammaPrime p u q (k + 1) ≤
      lyapunovGammaPrime p u q k -
        Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2 := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  have hstep := htraj.step k
  have hlam_pos := (htraj.lambda_ge_min hL_pos hL (k + 1)).2
  have hcontr := (step_contraction_ineq hC_ne hC_closed hC_conv hq hstep.y_eq hstep.xNext_eq
    hlam_pos hstep.lam_mul_norm_sub_le).1
  exact lyapunovGammaPrime_descent_step hstep.w_eq hcontr

private lemma IsAlg3Trajectory.core_facts {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Bornology.IsBounded (Set.range u) ∧ Bornology.IsBounded (Set.range w) ∧
      Bornology.IsBounded (Set.range y) ∧
      Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖u (k + 2) - y k‖) atTop (𝓝 0) ∧
      (∀ q ∈ dualVISolSet C A, ∃ l : ℝ,
        Tendsto (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
          p.beta * ‖u k - q‖ ^ 2) atTop (𝓝 l)) := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  exact lyapunov_trajectory_core hC_ne hC_closed hC_conv hdual
    (fun k ↦ (htraj.step k).w_eq) (fun k ↦ (htraj.step k).y_eq)
    (fun k ↦ (htraj.step k).xNext_eq) (fun k ↦ (htraj.lambda_ge_min hL_pos hL (k + 1)).2)
    (fun k ↦ (htraj.step k).lam_mul_norm_sub_le)

/-- Boundedness of the iterate sequence `{u k}` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.isBounded_range {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Bornology.IsBounded (Set.range u) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).1

/-- Boundedness of the extrapolated sequence `{w k}` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.isBounded_range_w {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Bornology.IsBounded (Set.range w) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).2.1

/-- Boundedness of the projected sequence `{y k}` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.isBounded_range_y {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Bornology.IsBounded (Set.range y) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).2.2.1

/-- Asymptotic regularity `‖u (k + 1) - u k‖ → 0` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.tendsto_norm_sub_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).2.2.2.1

/-- Asymptotic vanishing `‖w k - y k‖ → 0` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.tendsto_w_sub_y_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).2.2.2.2.1

/-- Asymptotic vanishing `‖u (k + 2) - y k‖ → 0` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.tendsto_u_sub_y_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    Tendsto (fun k ↦ ‖u (k + 2) - y k‖) atTop (𝓝 0) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).2.2.2.2.2.1

/-- Convergence of `‖u (k + 2) - q‖^2 - α ‖u (k + 1) - q‖^2 - β ‖u k - q‖^2` for every
`q ∈ dualVISolSet C A` along an `IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.exists_tendsto_lyapunov_core {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) {q : H} (hq : q ∈ dualVISolSet C A) :
    ∃ l : ℝ, Tendsto (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
      p.beta * ‖u k - q‖ ^ 2) atTop (𝓝 l) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual hLip).2.2.2.2.2.2 q hq

/-- Dichotomy for weak cluster points of `{y k}` along an `IsAlg3Trajectory`: under Lipschitz
continuity, weak-to-norm-liminf continuity on `C`, quasimonotonicity on `H`, and `‖w k - y k‖ → 0`,
every weak cluster point `v_star` of `{y k}` lies in `C` and satisfies
`v_star ∈ dualVISolSet C A ∨ A v_star = 0`. -/
theorem IsAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} (hLip : IsLipschitzOperator A)
    (hweak : ∀ (xs : ℕ → H) (v : H), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (xs k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m)
    (hwy : Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0))
    {v_star : H} (hv : v_star ∈ Optimization.weakSeqClusterSet y) :
    v_star ∈ C ∧ (v_star ∈ dualVISolSet C A ∨ A v_star = 0) := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  let lamMin : ℝ := min (min p.gamma (p.l * p.mu / L)) p.lambda0
  have hlamMin : 0 < lamMin :=
    lt_min (lt_min p.gamma_pos (div_pos (mul_pos p.l_pos p.assump2.mu_pos) hL_pos)) p.lambda0_pos
  exact weakCluster_y_core hC_ne hC_closed hC_conv ⟨L, hL_pos, hL⟩ hweak hquasi hlamMin
    (fun k ↦ (htraj.lambda_ge_min hL_pos hL (k + 1)).1) (fun k ↦ (htraj.step k).y_eq) hwy hv

/-- Weak cluster point dichotomy for `{y k}` along an `IsAlg3Trajectory`, deriving
`‖w k - y k‖ → 0` directly from `(dualVISolSet C A).Nonempty`. -/
theorem IsAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero_of_dual {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    (hweak : ∀ (xs : ℕ → H) (v : H), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (xs k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m)
    {v_star : H} (hv : v_star ∈ Optimization.weakSeqClusterSet y) :
    v_star ∈ C ∧ (v_star ∈ dualVISolSet C A ∨ A v_star = 0) :=
  htraj.weakCluster_y_mem_dualVISolSet_or_eq_zero hC_ne hC_closed hC_conv hLip hweak hquasi
    (htraj.tendsto_w_sub_y_zero hC_ne hC_closed hC_conv hdual hLip) hv

/-- Main weak convergence theorem for `IsAlg3Trajectory`: under `Assumption1 C A`,
`Assumption2` (via `AlgParams`), and `∀ x ∈ C, A x ≠ 0`, the generated sequence `{u k}` converges
weakly to an element `x_star ∈ dualVISolSet C A` (which also solves `VI(C, A)`). -/
theorem IsAlg3Trajectory.tendsto_toWeakSpace {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} (hA1 : Assumption1 C A)
    (hnonzero : ∀ x ∈ C, A x ≠ 0)
    {p : AlgParams} {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) :
    ∃ x_star ∈ dualVISolSet C A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) ∧
        GameTheory.IsVariationalInequalitySol C A x_star := by
  obtain ⟨L, hL_pos, hL⟩ := hA1.lipschitz
  let lamMin : ℝ := min (min p.gamma (p.l * p.mu / L)) p.lambda0
  have hlamMin : 0 < lamMin :=
    lt_min (lt_min p.gamma_pos (div_pos (mul_pos p.l_pos p.assump2.mu_pos) hL_pos)) p.lambda0_pos
  exact tendsto_toWeakSpace_core hC_ne hC_closed hC_conv hA1 hnonzero hlamMin
    (fun k ↦ (htraj.lambda_ge_min hL_pos hL (k + 1)).1)
    (fun k ↦ (htraj.step k).w_eq) (fun k ↦ (htraj.step k).y_eq)
    (fun k ↦ (htraj.step k).xNext_eq) (fun k ↦ (htraj.lambda_ge_min hL_pos hL (k + 1)).2)
    (fun k ↦ (htraj.step k).lam_mul_norm_sub_le)

/-! ### Counterparts for the Constructive Explicit Step-Size Rule (`IsExplicitAlg3Trajectory`) -/

private lemma IsExplicitAlg3Trajectory.lam_pos {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) (k : ℕ) : 0 < lam k := by
  induction k with
  | zero => exact htraj.lam_zero ▸ p.lambda0_pos
  | succ k ih => exact (htraj.step k).lam_pos ih

/-- Monotone descent of `lyapunovGammaPrime` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.lyapunovGammaPrime_descent {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) {q : H} (hq : q ∈ dualVISolSet C A)
    (k : ℕ) :
    lyapunovGammaPrime p u q (k + 1) ≤
      lyapunovGammaPrime p u q k -
        Assumption2.k2 p.alpha p.beta p.mu * ‖u (k + 1) - u k‖ ^ 2 := by
  have hstep := htraj.step k
  have hcontr := (step_contraction_ineq hC_ne hC_closed hC_conv hq hstep.y_eq hstep.xNext_eq
    (htraj.lam_pos (k + 1)) (htraj.lambda_mul_norm_sub_le k)).1
  exact lyapunovGammaPrime_descent_step hstep.w_eq hcontr

private lemma IsExplicitAlg3Trajectory.core_facts {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Bornology.IsBounded (Set.range u) ∧ Bornology.IsBounded (Set.range w) ∧
      Bornology.IsBounded (Set.range y) ∧
      Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖u (k + 2) - y k‖) atTop (𝓝 0) ∧
      (∀ q ∈ dualVISolSet C A, ∃ l : ℝ,
        Tendsto (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
          p.beta * ‖u k - q‖ ^ 2) atTop (𝓝 l)) :=
  lyapunov_trajectory_core hC_ne hC_closed hC_conv hdual
    (fun k ↦ (htraj.step k).w_eq) (fun k ↦ (htraj.step k).y_eq)
    (fun k ↦ (htraj.step k).xNext_eq) (fun k ↦ htraj.lam_pos (k + 1))
    (fun k ↦ htraj.lambda_mul_norm_sub_le k)

/-- Boundedness of the iterate sequence `{u k}` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.isBounded_range {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Bornology.IsBounded (Set.range u) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).1

/-- Boundedness of `{w k}` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.isBounded_range_w {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Bornology.IsBounded (Set.range w) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).2.1

/-- Boundedness of `{y k}` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.isBounded_range_y {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Bornology.IsBounded (Set.range y) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).2.2.1

/-- Asymptotic regularity `‖u (k + 1) - u k‖ → 0` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.tendsto_norm_sub_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Tendsto (fun k ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).2.2.2.1

/-- Asymptotic vanishing `‖w k - y k‖ → 0` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.tendsto_w_sub_y_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).2.2.2.2.1

/-- Asymptotic vanishing `‖u (k + 2) - y k‖ → 0` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.tendsto_u_sub_y_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    Tendsto (fun k ↦ ‖u (k + 2) - y k‖) atTop (𝓝 0) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).2.2.2.2.2.1

/-- Convergence of `‖u (k + 2) - q‖^2 - α ‖u (k + 1) - q‖^2 - β ‖u k - q‖^2` along an
`IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.exists_tendsto_lyapunov_core {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) {q : H} (hq : q ∈ dualVISolSet C A) :
    ∃ l : ℝ, Tendsto (fun k ↦ ‖u (k + 2) - q‖ ^ 2 - p.alpha * ‖u (k + 1) - q‖ ^ 2 -
      p.beta * ‖u k - q‖ ^ 2) atTop (𝓝 l) :=
  (htraj.core_facts hC_ne hC_closed hC_conv hdual).2.2.2.2.2.2 q hq

/-- Dichotomy for weak cluster points of `{y k}` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hLip : IsLipschitzOperator A)
    (hweak : ∀ (xs : ℕ → H) (v : H), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (xs k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m)
    (hwy : Tendsto (fun k ↦ ‖w k - y k‖) atTop (𝓝 0))
    {v_star : H} (hv : v_star ∈ Optimization.weakSeqClusterSet y) :
    v_star ∈ C ∧ (v_star ∈ dualVISolSet C A ∨ A v_star = 0) := by
  obtain ⟨L, hL_pos, hL⟩ := hLip
  let lamMin : ℝ := min (min p.gamma (p.l * p.mu / L)) p.lambda0
  have hlamMin : 0 < lamMin :=
    lt_min (lt_min p.gamma_pos (div_pos (mul_pos p.l_pos p.assump2.mu_pos) hL_pos)) p.lambda0_pos
  exact weakCluster_y_core hC_ne hC_closed hC_conv ⟨L, hL_pos, hL⟩ hweak hquasi hlamMin
    (fun k ↦ (htraj.lambda_ge_min hL_pos hL (k + 1)).1) (fun k ↦ (htraj.step k).y_eq) hwy hv

/-- Weak cluster point dichotomy for `{y k}` along an `IsExplicitAlg3Trajectory`, deriving
`‖w k - y k‖ → 0` directly from `(dualVISolSet C A).Nonempty`. -/
theorem IsExplicitAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero_of_dual {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H}
    (hdual : (dualVISolSet C A).Nonempty) (hLip : IsLipschitzOperator A)
    (hweak : ∀ (xs : ℕ → H) (v : H), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (xs k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m)
    {v_star : H} (hv : v_star ∈ Optimization.weakSeqClusterSet y) :
    v_star ∈ C ∧ (v_star ∈ dualVISolSet C A ∨ A v_star = 0) :=
  htraj.weakCluster_y_mem_dualVISolSet_or_eq_zero hC_ne hC_closed hC_conv hLip hweak hquasi
    (htraj.tendsto_w_sub_y_zero hC_ne hC_closed hC_conv hdual) hv

/-- Main weak convergence theorem for `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.tendsto_toWeakSpace {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} (hA1 : Assumption1 C A)
    (hnonzero : ∀ x ∈ C, A x ≠ 0)
    {p : AlgParams} {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) :
    ∃ x_star ∈ dualVISolSet C A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) ∧
        GameTheory.IsVariationalInequalitySol C A x_star := by
  obtain ⟨L, hL_pos, hL⟩ := hA1.lipschitz
  let lamMin : ℝ := min (min p.gamma (p.l * p.mu / L)) p.lambda0
  have hlamMin : 0 < lamMin :=
    lt_min (lt_min p.gamma_pos (div_pos (mul_pos p.l_pos p.assump2.mu_pos) hL_pos)) p.lambda0_pos
  exact tendsto_toWeakSpace_core hC_ne hC_closed hC_conv hA1 hnonzero hlamMin
    (fun k ↦ (htraj.lambda_ge_min hL_pos hL (k + 1)).1)
    (fun k ↦ (htraj.step k).w_eq) (fun k ↦ (htraj.step k).y_eq)
    (fun k ↦ (htraj.step k).xNext_eq) (fun k ↦ htraj.lam_pos (k + 1))
    (fun k ↦ htraj.lambda_mul_norm_sub_le k)

/-- Unconditional existence and weak convergence theorem from arbitrary starting points
`(u₀, u₁, u₂)` under `Assumption1 C A`, `Assumption2`, and `∀ x ∈ C, A x ≠ 0`. -/
theorem exists_explicitAlg3Trajectory_tendsto_toWeakSpace {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} (hA1 : Assumption1 C A)
    (hnonzero : ∀ x ∈ C, A x ≠ 0) (p : AlgParams) (u₀ u₁ u₂ : H) :
    ∃ u w y lam m, u 0 = u₀ ∧ u 1 = u₁ ∧ u 2 = u₂ ∧
      IsExplicitAlg3Trajectory C A p u w y lam m ∧
      ∃ x_star ∈ dualVISolSet C A,
        Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) ∧
          GameTheory.IsVariationalInequalitySol C A x_star := by
  obtain ⟨u, w, y, lam, m, h0, h1, h2, htraj⟩ :=
    exists_explicitAlg3Trajectory C hA1.lipschitz p u₀ u₁ u₂
  exact ⟨u, w, y, lam, m, h0, h1, h2, htraj,
    htraj.tendsto_toWeakSpace hC_ne hC_closed hC_conv hA1 hnonzero⟩

end Section4PublicAPI

end Papers.arxiv_2601_10370
