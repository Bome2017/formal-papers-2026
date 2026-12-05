module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14839.PFAEG

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Convergence Rates for Parameter-Free Adaptive Extragradient Method (PF-AEG)

Formalization of Theorem 3.4 of Chu–Liu–Huang, *"Parameter-Free Adaptive
Extragradient Methods for Generalized-Smooth Variational Inequalities"* (`arXiv:2610.14839v1`),
under standard Lean axioms:

1. **Contraction factor and extracted stepsize lower bound**: contraction rate `pfaegRho` in
   `(0, 1)` (`pfaegRho_mem_Ioo`), uniform operator-norm bound `pfaegGradBound`, and positive
   stepsize lower bound `pfaegLowerStep` (`pfaegLowerStep_pos`, `pfaegLowerStep_le`).
2. **Global linear convergence (`0 < p ≤ 2`)**: explicit global linear decay
   `dist(z_k, U^*)^2 ≤ c * ρ^k` given any uniform solution-distance bound `B > 0` on `{t_k}`
   (`th33_i_linear`), together with the unconditional existential rate (`th33_i_exists`)
   deduced from full-sequence convergence (`th61_iii_convergence`).
3. **Global sublinear convergence (`p > 2`)**: explicit global polynomial decay
   `dist(z_k, U^*)^2 ≤ c_p / (k + 1)^{2 / (p - 2)}` via Polyak's power-law sequence lemma
   (`th33_ii_sublinear`).

## Main declarations

- `Papers.arxiv_2610_14839.pfaegRho`, `Papers.arxiv_2610_14839.pfaegRho_def`,
  `Papers.arxiv_2610_14839.pfaegRho_mem_Ioo`.
- `Papers.arxiv_2610_14839.pfaegGradBound`, `Papers.arxiv_2610_14839.pfaegGradBound_def`,
  `Papers.arxiv_2610_14839.pfaegGradBound_pos`, `Papers.arxiv_2610_14839.pfaegGradBound_le`,
  `Papers.arxiv_2610_14839.pfaegLowerStep`, `Papers.arxiv_2610_14839.pfaegLowerStep_def`,
  `Papers.arxiv_2610_14839.pfaegLowerStep_pos`, `Papers.arxiv_2610_14839.pfaegLowerStep_le`.
- `Papers.arxiv_2610_14839.th33_i_linear`, `Papers.arxiv_2610_14839.th33_i_exists`,
  `Papers.arxiv_2610_14839.th33_ii_sublinear`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`),
Section 3, Theorem 3.4:
- Contraction factor `\eqref{eq:rho}`: `pfaegRho`, `pfaegRho_def`, `pfaegRho_mem_Ioo`.
- Extracted stepsize lower bound `\underline{\lambda}`: `pfaegGradBound`, `pfaegLowerStep`,
  `pfaegLowerStep_pos`, `pfaegLowerStep_le`.
- Theorem 3.4(i) (`\eqref{eq:global-linear-rate}`): `th33_i_linear`, `th33_i_exists`.
- Theorem 3.4(ii) (`\eqref{eq:global-sublinear-rate}`): `th33_ii_sublinear`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_14839

section RateParameters

variable {m : ℕ}

/-- Linear contraction factor `ρ = 1 - min (1 / 8) (μ * \underline{λ} / B ^ (2 - p))` for PF-AEG
under `p`-quasi-sharpness with `0 < p ≤ 2`. -/
noncomputable def pfaegRho (μ lam_under B p : ℝ) : ℝ :=
  1 - min (1 / 8 : ℝ) (μ * lam_under / B ^ (2 - p))

/-- Definitional unfolding of `pfaegRho`. -/
theorem pfaegRho_def (μ lam_under B p : ℝ) :
    pfaegRho μ lam_under B p = 1 - min (1 / 8 : ℝ) (μ * lam_under / B ^ (2 - p)) :=
  rfl

/-- Strict membership `pfaegRho μ lam_under B p ∈ (0, 1)` whenever `μ > 0`, `lam_under > 0`, and
`B > 0`. -/
theorem pfaegRho_mem_Ioo {μ lam_under B : ℝ} (hμ : 0 < μ) (hlam : 0 < lam_under)
    (hB : 0 < B) (p : ℝ) :
    pfaegRho μ lam_under B p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [pfaegRho_def, Set.mem_Ioo]
  have hB_pow : 0 < B ^ (2 - p) := Real.rpow_pos_of_pos hB (2 - p)
  have hterm : 0 < μ * lam_under / B ^ (2 - p) := div_pos (mul_pos hμ hlam) hB_pow
  have hmin_pos : 0 < min (1 / 8 : ℝ) (μ * lam_under / B ^ (2 - p)) :=
    lt_min (by norm_num) hterm
  have hmin_lt : min (1 / 8 : ℝ) (μ * lam_under / B ^ (2 - p)) < 1 :=
    (min_le_left _ _).trans_lt (by norm_num)
  exact ⟨sub_pos.mpr hmin_lt, sub_lt_self 1 hmin_pos⟩

/-- Uniform operator-norm bound `C > 0` on `{F(z_k)}` extracted from `th61_ii_lower_bound`. -/
noncomputable def pfaegGradBound {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) : ℝ :=
  Classical.choose (th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀)

/-- Definitional unfolding of `pfaegGradBound`. -/
theorem pfaegGradBound_def {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    pfaegGradBound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀ =
      Classical.choose (th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀) :=
  rfl

/-- Strict positivity of `pfaegGradBound`. -/
theorem pfaegGradBound_pos {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    0 < pfaegGradBound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀ :=
  (Classical.choose_spec (th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀)).1

/-- Uniform bound `‖F(z_k)‖ ≤ pfaegGradBound ...` for all `k : ℕ`. -/
theorem pfaegGradBound_le {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (k : ℕ) :
    ‖F (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)‖ ≤
      pfaegGradBound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀ :=
  (Classical.choose_spec (th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀)).2.1 k

/-- Positive stepsize lower bound `\underline{\lambda}` extracted from `th61_ii_lower_bound`. -/
noncomputable def pfaegLowerStep {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) : ℝ :=
  pfaegLambdaUnder lam₀
    (pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ 1) L₀ L₁ α
    (pfaegGradBound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀)

/-- Definitional unfolding of `pfaegLowerStep`. -/
theorem pfaegLowerStep_def {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀ =
      pfaegLambdaUnder lam₀
        (pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ 1) L₀ L₁ α
        (pfaegGradBound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀) :=
  rfl

/-- Strict positivity `0 < pfaegLowerStep ...` of the extracted stepsize lower bound. -/
theorem pfaegLowerStep_pos {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    0 < pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀ :=
  (Classical.choose_spec (th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀)).2.2.1

/-- Uniform lower bound `pfaegLowerStep ... ≤ pfaegStep ... k` for all `k : ℕ`. -/
theorem pfaegLowerStep_le {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (k : ℕ) :
    pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀ ≤
      pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k :=
  (Classical.choose_spec (th61_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀)).2.2.2 k

end RateParameters

section Theorem34

variable {m : ℕ}

private lemma one_step_ratio_estimate {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {p μ : ℝ} (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {t_star : EuclideanSpace ℝ (Fin m)} (ht_star : t_star ∈ viSolSet U F) (k : ℕ) :
    ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1) - t_star‖ ^ 2 ≤
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - t_star‖ ^ 2 -
        (1 - pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k /
          (2 * pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1))) *
          ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
            pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
        2 * μ * pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k *
          Metric.infDist (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)
            (viSolSet U F) ^ p := by
  set z_k := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set t_k := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set lam_k := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k
  set lam_next := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)
  have hlamk : 0 < lam_k := pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have hlamnext : 0 < lam_next :=
    pfaegStep_pos U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ (k + 1)
  have h41 := lem32_one_step hU F z₀ hlam₀ ht_star.1 k
  have hqs := hsol.quasiSharp.mul_infDist_rpow_le_inner
    (pfaegT_mem U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) ht_star
  have hqs_scaled : 2 * μ * lam_k * Metric.infDist t_k (viSolSet U F) ^ p ≤
      2 * lam_k * inner ℝ (F t_k) (t_k - t_star) := by
    calc 2 * μ * lam_k * Metric.infDist t_k (viSolSet U F) ^ p
        = 2 * lam_k * (μ * Metric.infDist t_k (viSolSet U F) ^ p) := by ring
      _ ≤ 2 * lam_k * inner ℝ (F t_k) (t_k - t_star) :=
          mul_le_mul_of_nonneg_left hqs (by positivity)
  have hloc := pfaegStep_local_diff_sq_le U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀ k
  have hdiff_le : lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 ≤
      (lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 := by
    have heq1 : lam_k ^ 2 * ‖F z_k - F t_k‖ ^ 2 =
        (lam_k / lam_next) * (lam_next * lam_k * ‖F z_k - F t_k‖ ^ 2) := by
      field_simp [hlamnext.ne']
    have heq2 : (lam_k / lam_next) * ((1 / 2 : ℝ) * ‖z_k - t_k‖ ^ 2) =
        (lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 := by ring
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_left hloc (div_nonneg hlamk.le hlamnext.le)
  have hsplit : ‖z_k - t_k‖ ^ 2 - (lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 =
      (1 - lam_k / (2 * lam_next)) * ‖z_k - t_k‖ ^ 2 := by ring
  linarith

private lemma exists_tail_quarter_descent {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {lam_under : ℝ} (hlam_under_pos : 0 < lam_under)
    (hlam_under : ∀ k, lam_under ≤ pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) :
    ∃ k₀ ≥ 1, ∀ t_star ∈ viSolSet U F, ∀ k ≥ k₀,
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1) - t_star‖ ^ 2 ≤
        ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k - t_star‖ ^ 2 -
          (1 / 4 : ℝ) *
            ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
              pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
          2 * μ * lam_under *
            Metric.infDist (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k)
              (viSolSet U F) ^ p := by
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set lam := pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  obtain ⟨lam_inf, _, hlam_lim⟩ :=
    lem31_ii_converges U hU.nonempty hU.isClosed hU.convex F z₀ hlam₀
  have hlam_inf_pos : 0 < lam_inf := hlam_under_pos.trans_le (ge_of_tendsto' hlam_lim hlam_under)
  have hratio_lim : Tendsto (fun k ↦ 1 - lam k / (2 * lam (k + 1))) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hnext : Tendsto (fun k ↦ lam (k + 1)) atTop (𝓝 lam_inf) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlam_lim
    have hdiv : Tendsto (fun k ↦ lam k / (2 * lam (k + 1))) atTop
        (𝓝 (lam_inf / (2 * lam_inf))) :=
      hlam_lim.div (hnext.const_mul 2) (by positivity)
    have heq : 1 - lam_inf / (2 * lam_inf) = (1 / 2 : ℝ) := by
      field_simp [hlam_inf_pos.ne']
      norm_num
    rw [← heq]
    exact tendsto_const_nhds.sub hdiv
  have hev : ∀ᶠ k in atTop, (1 / 4 : ℝ) ≤ 1 - lam k / (2 * lam (k + 1)) :=
    ((tendsto_order.mp hratio_lim).1 (1 / 4 : ℝ) (by norm_num)).mono fun _ h ↦ h.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨max K 1, le_max_right K 1, fun t_star ht_star k hk ↦ ?_⟩
  have hratio_ge : (1 / 4 : ℝ) ≤ 1 - lam k / (2 * lam (k + 1)) :=
    hK k ((le_max_left K 1).trans hk)
  have h1 := one_step_ratio_estimate hU hsol z₀ hlam₀ ht_star k
  have h2 : (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 ≤
      (1 - lam k / (2 * lam (k + 1))) * ‖z k - t k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hratio_ge (sq_nonneg _)
  have h3 : 2 * μ * lam_under * Metric.infDist (t k) (viSolSet U F) ^ p ≤
      2 * μ * lam k * Metric.infDist (t k) (viSolSet U F) ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlam_under k) (by positivity))
      (Real.rpow_nonneg Metric.infDist_nonneg p)
  linarith

private lemma exists_tail_infDist_descent {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    let lam_under := pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
    ∃ k₀ ≥ 1, ∀ k ≥ k₀,
      Metric.infDist
          (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ (k + 1)) (viSolSet U F) ^ 2 ≤
        Metric.infDist
            (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ^ 2 -
          (1 / 4 : ℝ) *
            ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
              pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ ^ 2 -
          2 * μ * lam_under *
            Metric.infDist
              (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ^ p := by
  intro lam_under
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  have hlam_pos : 0 < lam_under :=
    pfaegLowerStep_pos hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  have hlam_le : ∀ k, lam_under ≤ pfaegStep U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k :=
    pfaegLowerStep_le hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  obtain ⟨k₀, hk₀, htail⟩ :=
    exists_tail_quarter_descent hU hμ hsol z₀ hlam₀ hlam_pos hlam_le
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨z_star, hz_star, hnearest⟩ :=
    exists_nearest_viSol hU hF.continuousOn hsol.sol_nonempty (z k)
  have hnext_le : Metric.infDist (z (k + 1)) (viSolSet U F) ≤ ‖z (k + 1) - z_star‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hz_star
  have hnext_sq : Metric.infDist (z (k + 1)) (viSolSet U F) ^ 2 ≤ ‖z (k + 1) - z_star‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hnext_le 2
  have hcur_sq : ‖z k - z_star‖ ^ 2 = Metric.infDist (z k) (viSolSet U F) ^ 2 := by
    rw [hnearest]
  have hstep := htail z_star hz_star k hk
  linarith

private lemma infDist_zk_le_norm_sub_add_infDist_tk
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (z₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) (k : ℕ) :
    Metric.infDist (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ≤
      ‖pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k -
          pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k‖ +
        Metric.infDist
          (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) := by
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  have htri : Metric.infDist (z k) (viSolSet U F) ≤
      Metric.infDist (t k) (viSolSet U F) + dist (z k) (t k) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_eq_norm] at htri
  linarith

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hconv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul : (a + b) ^ p ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) := by
    rw [div_le_iff₀ h2p] at hconv
    linarith
  have hpow : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, sub_eq_add_neg]
  calc (a + b) ^ p
      ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) := hmul
    _ = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (a ^ p + b ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow]

/-- **Global linear convergence rate of PF-AEG (explicit distance bound)**: when `0 < p ≤ 2`
and `dist(t_k, U^*) ≤ B` for all `k ≥ 0` with `B > 0`, `ρ = pfaegRho μ \underline{λ} B p ∈ (0, 1)`
and there exists `c > 0` such that `dist(z_k, U^*) ^ 2 ≤ c * ρ ^ k` for all `k ≥ 0`. -/
theorem th33_i_linear {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (B : ℝ) (hB_pos : 0 < B)
    (hB : ∀ k, Metric.infDist
      (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ≤ B) :
    let lam_under := pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
    pfaegRho μ lam_under B p ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ c > 0, ∀ k : ℕ,
        Metric.infDist
          (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ^ 2 ≤
          c * pfaegRho μ lam_under B p ^ k := by
  intro lam_under
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  have hlam_pos : 0 < lam_under :=
    pfaegLowerStep_pos hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  set ρ : ℝ := pfaegRho μ lam_under B p
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := pfaegRho_mem_Ioo hμ hlam_pos hB_pos p
  have hρ_pos : 0 < ρ := hρ_mem.1
  have hρ_lt : ρ < 1 := hρ_mem.2
  refine ⟨hρ_mem, ?_⟩
  obtain ⟨k₀, _, htail⟩ :=
    exists_tail_infDist_descent hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  have hB_pow_pos : 0 < B ^ (2 - p) := Real.rpow_pos_of_pos hB_pos (2 - p)
  have h1mρ : 1 - ρ = min (1 / 8 : ℝ) (μ * lam_under / B ^ (2 - p)) := by
    dsimp only [ρ]
    rw [pfaegRho_def]
    ring
  have hcoeff1 : 2 * (1 - ρ) ≤ (1 / 4 : ℝ) := by
    have hle : 1 - ρ ≤ (1 / 8 : ℝ) := h1mρ ▸ min_le_left _ _
    linarith
  have hcoeff2 : 2 * (1 - ρ) * B ^ (2 - p) ≤ 2 * μ * lam_under := by
    have hle : 1 - ρ ≤ μ * lam_under / B ^ (2 - p) := h1mρ ▸ min_le_right _ _
    have hmul : (1 - ρ) * B ^ (2 - p) ≤ μ * lam_under := (le_div_iff₀ hB_pow_pos).mp hle
    linarith
  have hstep_contr : ∀ k ≥ k₀,
      Metric.infDist (z (k + 1)) (viSolSet U F) ^ 2 ≤
        ρ * Metric.infDist (z k) (viSolSet U F) ^ 2 := by
    intro k hk
    set dz : ℝ := Metric.infDist (z k) (viSolSet U F)
    set dt : ℝ := Metric.infDist (t k) (viSolSet U F)
    have hdz_nonneg : 0 ≤ dz := Metric.infDist_nonneg
    have hdt_nonneg : 0 ≤ dt := Metric.infDist_nonneg
    have hsplit := infDist_zk_le_norm_sub_add_infDist_tk hU F z₀ lam₀ k
    have hdz_sq : dz ^ 2 ≤ 2 * ‖z k - t k‖ ^ 2 + 2 * dt ^ 2 := by
      have h1 : dz ^ 2 ≤ (‖z k - t k‖ + dt) ^ 2 :=
        pow_le_pow_left₀ hdz_nonneg hsplit 2
      have h2 : (‖z k - t k‖ + dt) ^ 2 ≤ 2 * ‖z k - t k‖ ^ 2 + 2 * dt ^ 2 := by
        nlinarith [sq_nonneg (‖z k - t k‖ - dt)]
      exact h1.trans h2
    have hdt_pow : dt ^ 2 ≤ B ^ (2 - p) * dt ^ p := by
      rcases eq_or_lt_of_le hdt_nonneg with hdt0 | hdt_pos
      · rw [← hdt0, zero_pow two_ne_zero, Real.zero_rpow hp0.ne', mul_zero]
      · have hrpow : dt ^ (2 - p) ≤ B ^ (2 - p) :=
          Real.rpow_le_rpow hdt_pos.le (hB k) (sub_nonneg.mpr hp2)
        calc dt ^ 2
            = dt ^ (2 : ℝ) := (Real.rpow_two dt).symm
          _ = dt ^ ((2 - p) + p) := by congr 1; ring
          _ = dt ^ (2 - p) * dt ^ p := Real.rpow_add hdt_pos (2 - p) p
          _ ≤ B ^ (2 - p) * dt ^ p :=
              mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hdt_pos.le p)
    have hdz_bound : dz ^ 2 ≤ 2 * ‖z k - t k‖ ^ 2 + 2 * B ^ (2 - p) * dt ^ p := by
      linarith
    have h1mρ_dz : (1 - ρ) * dz ^ 2 ≤
        (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 + 2 * μ * lam_under * dt ^ p := by
      calc (1 - ρ) * dz ^ 2
          ≤ (1 - ρ) * (2 * ‖z k - t k‖ ^ 2 + 2 * B ^ (2 - p) * dt ^ p) :=
            mul_le_mul_of_nonneg_left hdz_bound (sub_nonneg.mpr hρ_lt.le)
        _ = (2 * (1 - ρ)) * ‖z k - t k‖ ^ 2 + (2 * (1 - ρ) * B ^ (2 - p)) * dt ^ p := by ring
        _ ≤ (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 + (2 * μ * lam_under) * dt ^ p :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hcoeff2 (Real.rpow_nonneg hdt_nonneg p))
        _ = (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 + 2 * μ * lam_under * dt ^ p := by ring
    have hdesc := htail k hk
    change Metric.infDist (z (k + 1)) (viSolSet U F) ^ 2 ≤
      dz ^ 2 - (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 - 2 * μ * lam_under * dt ^ p at hdesc
    linarith
  have htail_pow : ∀ n : ℕ,
      Metric.infDist (z (k₀ + n)) (viSolSet U F) ^ 2 ≤
        ρ ^ n * Metric.infDist (z k₀) (viSolSet U F) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : k₀ ≤ k₀ + n := Nat.le_add_right k₀ n
      have h1 := hstep_contr (k₀ + n) hk
      calc Metric.infDist (z (k₀ + (n + 1))) (viSolSet U F) ^ 2
          = Metric.infDist (z ((k₀ + n) + 1)) (viSolSet U F) ^ 2 := by ring_nf
        _ ≤ ρ * Metric.infDist (z (k₀ + n)) (viSolSet U F) ^ 2 := h1
        _ ≤ ρ * (ρ ^ n * Metric.infDist (z k₀) (viSolSet U F) ^ 2) :=
            mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (n + 1) * Metric.infDist (z k₀) (viSolSet U F) ^ 2 := by
            rw [pow_succ']
            ring
  set S_fin : Finset ℕ := Finset.range (k₀ + 1)
  have hS_ne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩
  set c : ℝ := max 1 (S_fin.sup' hS_ne
    (fun j ↦ Metric.infDist (z j) (viSolSet U F) ^ 2 / ρ ^ j))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, hc_pos, fun k ↦ ?_⟩
  rcases le_or_gt k k₀ with hk_le | hk_gt
  · have hk_mem : k ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hdiv_le : Metric.infDist (z k) (viSolSet U F) ^ 2 / ρ ^ k ≤ c :=
      (Finset.le_sup' (fun j ↦ Metric.infDist (z j) (viSolSet U F) ^ 2 / ρ ^ j) hk_mem).trans
        (le_max_right _ _)
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
    exact (div_le_iff₀ hρk_pos).mp hdiv_le
  · have hk₀_le : k₀ ≤ k := hk_gt.le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk₀_le
    have hk₀_mem : k₀ ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_self k₀)
    have hdiv_le : Metric.infDist (z k₀) (viSolSet U F) ^ 2 / ρ ^ k₀ ≤ c :=
      (Finset.le_sup' (fun j ↦ Metric.infDist (z j) (viSolSet U F) ^ 2 / ρ ^ j) hk₀_mem).trans
        (le_max_right _ _)
    have hρk₀_pos : 0 < ρ ^ k₀ := pow_pos hρ_pos k₀
    have hdk₀_le : Metric.infDist (z k₀) (viSolSet U F) ^ 2 ≤ c * ρ ^ k₀ :=
      (div_le_iff₀ hρk₀_pos).mp hdiv_le
    calc Metric.infDist (z (k₀ + n)) (viSolSet U F) ^ 2
        ≤ ρ ^ n * Metric.infDist (z k₀) (viSolSet U F) ^ 2 := htail_pow n
      _ ≤ ρ ^ n * (c * ρ ^ k₀) := mul_le_mul_of_nonneg_left hdk₀_le (pow_nonneg hρ_pos.le n)
      _ = c * (ρ ^ k₀ * ρ ^ n) := by ring
      _ = c * ρ ^ (k₀ + n) := by rw [← pow_add]

/-- **Global linear convergence rate of PF-AEG**: when `0 < p ≤ 2`, there exist `B > 0` bounding
`dist(t_k, U^*)` uniformly and `c > 0` such that `dist(z_k, U^*) ^ 2 ≤ c * ρ ^ k` for all
`k ≥ 0`. -/
theorem th33_i_exists {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ B > 0,
      (∀ k, Metric.infDist
        (pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ≤ B) ∧
      let lam_under := pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
      pfaegRho μ lam_under B p ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ c > 0, ∀ k : ℕ,
          Metric.infDist
            (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ^ 2 ≤
            c * pfaegRho μ lam_under B p ^ k := by
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  obtain ⟨t_bar, ht_bar, _, ht_lim⟩ :=
    th61_iii_convergence hU hL₀ hL₁ hα0 hα1 hF hp0 hμ hsol z₀ hlam₀
  have hev : ∀ᶠ k in atTop, dist (t k) t_bar < 1 :=
    Metric.tendsto_nhds.mp ht_lim 1 zero_lt_one
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  set S_fin : Finset ℕ := Finset.range (K + 1)
  have hS_ne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  set B : ℝ := max 1 (S_fin.sup' hS_ne (fun j ↦ dist (t j) t_bar))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB : ∀ k, Metric.infDist (t k) (viSolSet U F) ≤ B := by
    intro k
    have hinf_le : Metric.infDist (t k) (viSolSet U F) ≤ dist (t k) t_bar :=
      Metric.infDist_le_dist_of_mem ht_bar
    have hdist_le : dist (t k) t_bar ≤ B := by
      rcases le_or_gt k K with hk_le | hk_gt
      · have hk_mem : k ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
        exact (Finset.le_sup' (fun j ↦ dist (t j) t_bar) hk_mem).trans (le_max_right _ _)
      · exact (hK k hk_gt.le).le.trans (le_max_left _ _)
    exact hinf_le.trans hdist_le
  exact ⟨B, hB_pos, hB,
    th33_i_linear hU hL₀ hL₁ hα0 hα1 hF hp0 hp2 hμ hsol z₀ hlam₀ B hB_pos hB⟩

/-- **Global sublinear convergence rate of PF-AEG**: when `p > 2`, there exists `c_p > 0` such that
`dist(z_k, U^*) ^ 2 ≤ c_p / (k + 1) ^ (2 / (p - 2))` for all `k ≥ 0`. -/
theorem th33_ii_sublinear {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF : IsAlphaSmoothOperator U F L₀ L₁ α)
    {p μ : ℝ} (hp : 2 < p) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U F p μ)
    (z₀ : EuclideanSpace ℝ (Fin m)) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ c_p > 0, ∀ k : ℕ,
      Metric.infDist
          (pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀ k) (viSolSet U F) ^ 2 ≤
        c_p / ((k : ℝ) + 1) ^ (2 / (p - 2)) := by
  set z := pfaegZ U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set t := pfaegT U hU.nonempty hU.isClosed hU.convex F z₀ lam₀
  set lam_bar : ℝ := pfaegLambdaBar lam₀
  have hbar_pos : 0 < lam_bar := pfaegLambdaBar_pos hlam₀
  set lam_under : ℝ := pfaegLowerStep hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  have hlam_pos : 0 < lam_under :=
    pfaegLowerStep_pos hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  obtain ⟨k₀, hk₀, htail⟩ :=
    exists_tail_infDist_descent hU hL₀ hL₁ hα0 hα1 hF hμ hsol z₀ hlam₀
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp
  have hbar_pow_pos : 0 < lam_bar ^ ((p - 2) / 2) := Real.rpow_pos_of_pos hbar_pos _
  set m_min : ℝ := min (μ * lam_under) (1 / (8 * lam_bar ^ ((p - 2) / 2)))
  have hm_min_pos : 0 < m_min :=
    lt_min (mul_pos hμ hlam_pos) (div_pos one_pos (mul_pos (by norm_num) hbar_pow_pos))
  set b_p : ℝ := (2 : ℝ) ^ (2 - p) * m_min
  have hb_p_pos : 0 < b_p := mul_pos (Real.rpow_pos_of_pos two_pos _) hm_min_pos
  have h2pow : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 1) = 2 := by
    rw [← Real.rpow_add two_pos]
    have hexp : (2 - p) + (p - 1) = (1 : ℝ) := by ring
    rw [hexp, Real.rpow_one]
  have hb_coeff1 : b_p * (2 : ℝ) ^ (p - 1) * lam_bar ^ ((p - 2) / 2) ≤ (1 / 4 : ℝ) := by
    have hm1 : m_min ≤ 1 / (8 * lam_bar ^ ((p - 2) / 2)) := min_le_right _ _
    calc b_p * (2 : ℝ) ^ (p - 1) * lam_bar ^ ((p - 2) / 2)
        = ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 1)) * (m_min * lam_bar ^ ((p - 2) / 2)) := by ring
      _ = 2 * (m_min * lam_bar ^ ((p - 2) / 2)) := by rw [h2pow]
      _ ≤ 2 * ((1 / (8 * lam_bar ^ ((p - 2) / 2))) * lam_bar ^ ((p - 2) / 2)) := by gcongr
      _ = (1 / 4 : ℝ) := by field_simp [hbar_pow_pos.ne']; norm_num
  have hb_coeff2 : b_p * (2 : ℝ) ^ (p - 1) ≤ 2 * μ * lam_under := by
    have hm2 : m_min ≤ μ * lam_under := min_le_left _ _
    calc b_p * (2 : ℝ) ^ (p - 1)
        = ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 1)) * m_min := by ring
      _ = 2 * m_min := by rw [h2pow]
      _ ≤ 2 * (μ * lam_under) := by gcongr
      _ = 2 * μ * lam_under := by ring
  set v : ℕ → ℝ := fun k ↦ Metric.infDist (z k) (viSolSet U F) ^ 2
  set q : ℝ := (p - 2) / 2
  have hq_pos : 0 < q := by positivity
  have hrec : ∀ k ≥ k₀, v (k + 1) ≤ v k - b_p * v k ^ (1 + q) := by
    intro k hk
    set dz : ℝ := Metric.infDist (z k) (viSolSet U F)
    set dt : ℝ := Metric.infDist (t k) (viSolSet U F)
    have hdz_nonneg : 0 ≤ dz := Metric.infDist_nonneg
    have hdt_nonneg : 0 ≤ dt := Metric.infDist_nonneg
    have hvk_pow : v k ^ (1 + q) = dz ^ p := by
      change (dz ^ 2) ^ (1 + q) = dz ^ p
      rcases eq_or_lt_of_le hdz_nonneg with hdz0 | hdz_pos
      · rw [← hdz0, zero_pow two_ne_zero, Real.zero_rpow (by positivity),
          Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_two dz, ← Real.rpow_mul hdz_pos.le]
        congr 1
        dsimp only [q]
        ring
    have hsplit := infDist_zk_le_norm_sub_add_infDist_tk hU F z₀ lam₀ k
    have hdz_p1 : dz ^ p ≤ (‖z k - t k‖ + dt) ^ p :=
      Real.rpow_le_rpow hdz_nonneg hsplit (by positivity)
    have hdz_p2 : (‖z k - t k‖ + dt) ^ p ≤
        (2 : ℝ) ^ (p - 1) * (‖z k - t k‖ ^ p + dt ^ p) :=
      add_rpow_le_two_rpow_mul (norm_nonneg _) hdt_nonneg (by linarith)
    have hzt_bar : ‖z k - t k‖ ≤ Real.sqrt lam_bar :=
      norm_zk_sub_tk_le_sqrt_bar hU F z₀ hlam₀ (by omega)
    have hzt_p : ‖z k - t k‖ ^ p ≤ lam_bar ^ ((p - 2) / 2) * ‖z k - t k‖ ^ 2 := by
      rcases eq_or_lt_of_le (norm_nonneg (z k - t k)) with hzt0 | hzt_pos
      · rw [← hzt0, zero_pow two_ne_zero, Real.zero_rpow (by positivity), mul_zero]
      · have hrpow : ‖z k - t k‖ ^ (p - 2) ≤ Real.sqrt lam_bar ^ (p - 2) :=
          Real.rpow_le_rpow hzt_pos.le hzt_bar hp2_pos.le
        have hsqrt_eq : Real.sqrt lam_bar ^ (p - 2) = lam_bar ^ ((p - 2) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbar_pos.le]
          congr 1
          ring
        calc ‖z k - t k‖ ^ p
            = ‖z k - t k‖ ^ ((2 : ℝ) + (p - 2)) := by congr 1; ring
          _ = ‖z k - t k‖ ^ (2 : ℝ) * ‖z k - t k‖ ^ (p - 2) :=
              Real.rpow_add hzt_pos 2 (p - 2)
          _ = ‖z k - t k‖ ^ 2 * ‖z k - t k‖ ^ (p - 2) := by rw [Real.rpow_two]
          _ ≤ ‖z k - t k‖ ^ 2 * lam_bar ^ ((p - 2) / 2) :=
              mul_le_mul_of_nonneg_left (hrpow.trans_eq hsqrt_eq) (sq_nonneg _)
          _ = lam_bar ^ ((p - 2) / 2) * ‖z k - t k‖ ^ 2 := by ring
    have hdz_p3 : dz ^ p ≤
        (2 : ℝ) ^ (p - 1) * (lam_bar ^ ((p - 2) / 2) * ‖z k - t k‖ ^ 2 + dt ^ p) := by
      refine hdz_p1.trans (hdz_p2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      linarith
    have hbp_dz : b_p * dz ^ p ≤
        (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 + 2 * μ * lam_under * dt ^ p := by
      calc b_p * dz ^ p
          ≤ b_p * ((2 : ℝ) ^ (p - 1) * (lam_bar ^ ((p - 2) / 2) * ‖z k - t k‖ ^ 2 + dt ^ p)) :=
            mul_le_mul_of_nonneg_left hdz_p3 hb_p_pos.le
        _ = (b_p * (2 : ℝ) ^ (p - 1) * lam_bar ^ ((p - 2) / 2)) * ‖z k - t k‖ ^ 2 +
              (b_p * (2 : ℝ) ^ (p - 1)) * dt ^ p := by ring
        _ ≤ (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 + (2 * μ * lam_under) * dt ^ p :=
            add_le_add (mul_le_mul_of_nonneg_right hb_coeff1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hb_coeff2 (Real.rpow_nonneg hdt_nonneg p))
        _ = (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 + 2 * μ * lam_under * dt ^ p := by ring
    have hdesc := htail k hk
    change v (k + 1) ≤ v k - (1 / 4 : ℝ) * ‖z k - t k‖ ^ 2 - 2 * μ * lam_under * dt ^ p at hdesc
    rw [hvk_pow]
    linarith
  set a_p : ℝ := b_p * q
  have ha_p_pos : 0 < a_p := mul_pos hb_p_pos hq_pos
  have h1q : 1 / q = 2 / (p - 2) := by
    dsimp only [q]
    field_simp [hp2_pos.ne']
  set S_fin : Finset ℕ := Finset.range (k₀ + 1)
  have hS_ne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₀)⟩
  set c_p : ℝ := max (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2)))
    (S_fin.sup' hS_ne (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (2 / (p - 2)) * v j))
  have hcp_tail_pos : 0 < ((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2)) :=
    Real.rpow_pos_of_pos (div_pos (by positivity) ha_p_pos) _
  have hcp_pos : 0 < c_p := lt_of_lt_of_le hcp_tail_pos (le_max_left _ _)
  refine ⟨c_p, hcp_pos, fun k ↦ ?_⟩
  change v k ≤ c_p / ((k : ℝ) + 1) ^ (2 / (p - 2))
  have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ (2 / (p - 2)) :=
    Real.rpow_pos_of_pos (by positivity) _
  rcases le_or_gt k k₀ with hk_le | hk_gt
  · have hk_mem : k ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hprod_le : ((k : ℝ) + 1) ^ (2 / (p - 2)) * v k ≤ c_p :=
      (Finset.le_sup' (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (2 / (p - 2)) * v j) hk_mem).trans
        (le_max_right _ _)
    rw [le_div_iff₀ hk1_pos, mul_comm]
    exact hprod_le
  · have hk₀_le : k₀ ≤ k := hk_gt.le
    have hpolyak := lem25_polyak_const_from (v := v) hb_p_pos hq_pos (fun j _ ↦ sq_nonneg _)
      hrec hk₀_le
    change v k ≤ v k₀ / (1 + a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) at hpolyak
    rcases eq_or_lt_of_le (sq_nonneg (Metric.infDist (z k₀) (viSolSet U F))) with hvk0 | hvk_pos
    · have hvk0' : v k₀ = 0 := hvk0.symm
      rw [hvk0', zero_div] at hpolyak
      exact hpolyak.trans (div_nonneg hcp_pos.le hk1_pos.le)
    · have hvk0_pos : 0 < v k₀ := hvk_pos
      have hm_ge1 : 1 ≤ k - k₀ := Nat.sub_pos_of_lt hk_gt
      have hm_pos : (0 : ℝ) < ((k - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hm_ge1
      have hvkq_pos : 0 < v k₀ ^ q := Real.rpow_pos_of_pos hvk0_pos q
      have hden_ge : a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ) ≤
          1 + a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ) := by
        linarith
      have hden_pos : 0 < a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ) :=
        mul_pos (mul_pos ha_p_pos hvkq_pos) hm_pos
      have hden_rpow : (a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) ≤
          (1 + a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) :=
        Real.rpow_le_rpow hden_pos.le hden_ge (by positivity)
      have hden_split : (a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) =
          (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) * v k₀ := by
        have hreord : a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ) =
            (a_p * ((k - k₀ : ℕ) : ℝ)) * v k₀ ^ q := by ring
        rw [hreord, Real.mul_rpow (mul_pos ha_p_pos hm_pos).le hvkq_pos.le,
          ← Real.rpow_mul hvk0_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one, h1q]
      have ham_pos : 0 < (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) :=
        Real.rpow_pos_of_pos (mul_pos ha_p_pos hm_pos) _
      have hvk_inv : v k ≤ 1 / (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) := by
        calc v k
            ≤ v k₀ / (1 + a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) := hpolyak
          _ ≤ v k₀ / (a_p * v k₀ ^ q * ((k - k₀ : ℕ) : ℝ)) ^ (1 / q) :=
              div_le_div_of_nonneg_left hvk0_pos.le (Real.rpow_pos_of_pos hden_pos _) hden_rpow
          _ = v k₀ / ((a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) * v k₀) := by rw [hden_split]
          _ = 1 / (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) := by
              field_simp [hvk0_pos.ne', ham_pos.ne']
      have hk_nat : k + 1 ≤ (k₀ + 2) * (k - k₀) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk_gt
        have hsub : k₀ + 1 + r - k₀ = r + 1 := by omega
        rw [hsub]
        nlinarith
      have hk_real : ((k : ℝ) + 1) ≤ (k₀ + 2 : ℝ) * ((k - k₀ : ℕ) : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (((k₀ + 2) * (k - k₀) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hk_nat
        push_cast at hcast ⊢
        exact hcast
      have hk02_pos : (0 : ℝ) < (k₀ : ℝ) + 2 := by positivity
      have hm_lower : ((k : ℝ) + 1) / ((k₀ : ℝ) + 2) ≤ ((k - k₀ : ℕ) : ℝ) :=
        (div_le_iff₀ hk02_pos).mpr (by linarith)
      have ham_lower : (a_p / ((k₀ : ℝ) + 2)) * ((k : ℝ) + 1) ≤ a_p * ((k - k₀ : ℕ) : ℝ) := by
        calc (a_p / ((k₀ : ℝ) + 2)) * ((k : ℝ) + 1)
            = a_p * (((k : ℝ) + 1) / ((k₀ : ℝ) + 2)) := by ring
          _ ≤ a_p * ((k - k₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hm_lower ha_p_pos.le
      have ham_rpow : ((a_p / ((k₀ : ℝ) + 2)) * ((k : ℝ) + 1)) ^ (2 / (p - 2)) ≤
          (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) :=
        Real.rpow_le_rpow (by positivity) ham_lower (by positivity)
      have hsplit_lower : ((a_p / ((k₀ : ℝ) + 2)) * ((k : ℝ) + 1)) ^ (2 / (p - 2)) =
          ((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2))) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have hinv_eq : a_p / ((k₀ : ℝ) + 2) = (((k₀ + 2 : ℝ) / a_p))⁻¹ := by
          field_simp [ha_p_pos.ne', hk02_pos.ne']
        rw [hinv_eq, Real.inv_rpow (by positivity)]
        ring
      have htail_bound : 1 / (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) ≤
          (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2))) / ((k : ℝ) + 1) ^ (2 / (p - 2)) := by
        have hlow_pos :
            0 < ((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2))) :=
          div_pos hk1_pos hcp_tail_pos
        have hle' : ((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2))) ≤
            (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2)) :=
          hsplit_lower ▸ ham_rpow
        calc 1 / (a_p * ((k - k₀ : ℕ) : ℝ)) ^ (2 / (p - 2))
            ≤ 1 / (((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2)))) :=
              one_div_le_one_div_of_le hlow_pos hle'
          _ = (((k₀ + 2 : ℝ) / a_p) ^ (2 / (p - 2))) / ((k : ℝ) + 1) ^ (2 / (p - 2)) := by
              rw [one_div_div]
      exact hvk_inv.trans (htail_bound.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hk1_pos.le))

end Theorem34

end Papers.arxiv_2610_14839
