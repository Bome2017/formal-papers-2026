module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.AAgMethod

/-!
# Optimization Gain Factors and Adaptive Depth Selection for `AAg`

Optimization gain factor `θ_{k+1}`, linear convergence rate predictor `γ_{k+1}`, core dual-norm
inequalities (`θ_{k+1} ≤ 1`, `γ_{k+1} ≤ θ_{k+1} κ`, and the minimum linear-rate estimate), and
the residual-ratio adaptive depth selection rule, proved under standard Lean axioms.

## Main declarations

- **Gain factors & linear-rate bounds**: `aagTheta`, `aagGamma`, `aagTheta_nonneg`,
  `aagGamma_nonneg`, `IsAAgConsDualMinimizer.aagTheta_le_one`,
  `IsAAgConsDualMinimizer.dualFormNorm_aagConstrainedResidualComb_eq_aagTheta_mul`,
  `IsAAgConsDualMinimizer.aagGamma_le_aagTheta_mul`,
  `IsAAgConsDualMinimizer.dualFormNorm_aagConstrainedResidualComb_le_min`.
- **Adaptive depth selection**: `adaptiveDepthNext`, `adaptiveDepthNext_of_lt`,
  `adaptiveDepthNext_of_le`, `le_adaptiveDepthNext`, `adaptiveDepthNext_le_succ`,
  `adaptiveDepthNext_of_nonpos`, `adaptiveDepthStep`, `le_adaptiveDepthStep`,
  `adaptiveDepthStep_le_succ`, `adaptiveDepthNext_real_examples`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`):
  - Section 3 (`\theta_{k+1}`, `\gamma_{k+1}`, lines 344–356): `aagTheta`, `aagGamma`,
    `aagTheta_le_one`, `aagGamma_le_aagTheta_mul`,
    `dualFormNorm_aagConstrainedResidualComb_le_min`.
  - Section 4.4 (adaptive depth update, lines 684–688): `adaptiveDepthNext`, `adaptiveDepthStep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

/-! ### Gain factors `θ_{k+1}`, `γ_{k+1}` and adaptive depth selection -/

section GainFactorsAndAdaptiveDepth

section GainFactors

variable {E Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Optimization gain factor `θ_{k+1}`:
`‖∑ α_j g(q(u_{k-j}))‖_{A⁻¹} / ‖g(q(u_k))‖_{A⁻¹}` (`0` when denominator vanishes). -/
def aagTheta (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) : ℝ :=
  dualFormNorm A (aagConstrainedResidualComb g q u m k α) / dualFormNorm A (g (q (u k)))

/-- Explicit formula unfolding `aagTheta`. -/
theorem aagTheta_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    aagTheta A g q u m k α =
      dualFormNorm A (aagConstrainedResidualComb g q u m k α) /
        dualFormNorm A (g (q (u k))) := by rfl

/-- Sharp linear convergence predictor `γ_{k+1}`:
`‖∑ α_j g(q(u_{k-j}))‖_{A⁻¹} / ‖g(u_k)‖_{A⁻¹}` (`0` when denominator vanishes). -/
def aagGamma (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (α : Fin (min k m + 1) → ℝ) : ℝ :=
  dualFormNorm A (aagConstrainedResidualComb g q u m k α) / dualFormNorm A (g (u k))

/-- Explicit formula unfolding `aagGamma`. -/
theorem aagGamma_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (α : Fin (min k m + 1) → ℝ) :
    aagGamma A g q u m k α =
      dualFormNorm A (aagConstrainedResidualComb g q u m k α) /
        dualFormNorm A (g (u k)) := by rfl

/-- Nonnegativity of `aagTheta`. -/
theorem aagTheta_nonneg (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (α : Fin (min k m + 1) → ℝ) : 0 ≤ aagTheta A g q u m k α :=
  div_nonneg (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)

/-- Nonnegativity of `aagGamma`. -/
theorem aagGamma_nonneg (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (α : Fin (min k m + 1) → ℝ) : 0 ≤ aagGamma A g q u m k α :=
  div_nonneg (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)

/-- Every constrained `AAg` dual minimizer achieves optimization gain `aagTheta ≤ 1`. -/
theorem IsAAgConsDualMinimizer.aagTheta_le_one {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ}
    {q : E → E} {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A g q u m k α) : aagTheta A g q u m k α ≤ 1 := by
  rw [aagTheta_def]
  rcases (dualFormNorm_nonneg A (g (q (u k)))).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hα.dualFormNorm_le_picard

/-- Exact identity `‖∑ α_j g(q(u_{k-j}))‖_{A⁻¹} = aagTheta * ‖g(q(u_k))‖_{A⁻¹}` for every
constrained `AAg` dual minimizer, including when `‖g(q(u_k))‖_{A⁻¹} = 0`. -/
theorem IsAAgConsDualMinimizer.dualFormNorm_aagConstrainedResidualComb_eq_aagTheta_mul
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {α : Fin (min k m + 1) → ℝ} (hα : IsAAgConsDualMinimizer A g q u m k α) :
    dualFormNorm A (aagConstrainedResidualComb g q u m k α) =
      aagTheta A g q u m k α * dualFormNorm A (g (q (u k))) := by
  rw [aagTheta_def]
  rcases (dualFormNorm_nonneg A (g (q (u k)))).eq_or_lt with h0 | hpos
  · have hle := hα.dualFormNorm_le_picard
    rw [← h0] at hle ⊢
    rw [mul_zero]
    exact le_antisymm hle (dualFormNorm_nonneg A _)
  · exact (div_mul_cancel₀ _ hpos.ne').symm

/-- Comparison `aagGamma ≤ aagTheta * κ` whenever
`‖g(q(u_k))‖_{A⁻¹} ≤ κ * ‖g(u_k)‖_{A⁻¹}` with `0 ≤ κ`. -/
theorem IsAAgConsDualMinimizer.aagGamma_le_aagTheta_mul {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ} {α : Fin (min k m + 1) → ℝ}
    (hα : IsAAgConsDualMinimizer A g q u m k α) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : dualFormNorm A (g (q (u k))) ≤ κ * dualFormNorm A (g (u k))) :
    aagGamma A g q u m k α ≤ aagTheta A g q u m k α * κ := by
  rw [aagGamma_def]
  rcases (dualFormNorm_nonneg A (g (u k))).eq_or_lt with hG0 | hGpos
  · rw [← hG0, div_zero]
    exact mul_nonneg (aagTheta_nonneg A g q u m k α) hκ0
  · rw [div_le_iff₀ hGpos, mul_assoc, mul_comm κ (dualFormNorm A (g (u k))), ← mul_assoc]
    calc dualFormNorm A (aagConstrainedResidualComb g q u m k α)
        = aagTheta A g q u m k α * dualFormNorm A (g (q (u k))) :=
          hα.dualFormNorm_aagConstrainedResidualComb_eq_aagTheta_mul
      _ ≤ aagTheta A g q u m k α * (κ * dualFormNorm A (g (u k))) :=
          mul_le_mul_of_nonneg_left hκ (aagTheta_nonneg A g q u m k α)
      _ = aagTheta A g q u m k α * dualFormNorm A (g (u k)) * κ := by ring

/-- Minimum linear-rate bound
`‖∑ α_j g(q(u_{k-j}))‖_{A⁻¹} ≤ min (aagTheta * κ) aagGamma * ‖g(u_k)‖_{A⁻¹}` whenever
`‖g(q(u_k))‖_{A⁻¹} ≤ κ * ‖g(u_k)‖_{A⁻¹}`, handling `‖g(u_k)‖_{A⁻¹} = 0` cleanly. -/
theorem IsAAgConsDualMinimizer.dualFormNorm_aagConstrainedResidualComb_le_min
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {α : Fin (min k m + 1) → ℝ} (hα : IsAAgConsDualMinimizer A g q u m k α) {κ : ℝ}
    (hκ : dualFormNorm A (g (q (u k))) ≤ κ * dualFormNorm A (g (u k))) :
    dualFormNorm A (aagConstrainedResidualComb g q u m k α) ≤
      min (aagTheta A g q u m k α * κ) (aagGamma A g q u m k α) * dualFormNorm A (g (u k)) := by
  rcases (dualFormNorm_nonneg A (g (u k))).eq_or_lt with hG0 | hGpos
  · rw [← hG0, mul_zero] at hκ ⊢
    have hP0 : dualFormNorm A (g (q (u k))) = 0 :=
      le_antisymm hκ (dualFormNorm_nonneg A _)
    have hle := hα.dualFormNorm_le_picard
    rw [hP0] at hle
    exact hle
  · have hθ : dualFormNorm A (aagConstrainedResidualComb g q u m k α) ≤
        (aagTheta A g q u m k α * κ) * dualFormNorm A (g (u k)) := by
      calc dualFormNorm A (aagConstrainedResidualComb g q u m k α)
          = aagTheta A g q u m k α * dualFormNorm A (g (q (u k))) :=
            hα.dualFormNorm_aagConstrainedResidualComb_eq_aagTheta_mul
        _ ≤ aagTheta A g q u m k α * (κ * dualFormNorm A (g (u k))) :=
            mul_le_mul_of_nonneg_left hκ (aagTheta_nonneg A g q u m k α)
        _ = (aagTheta A g q u m k α * κ) * dualFormNorm A (g (u k)) := (mul_assoc _ _ _).symm
    have hγ : dualFormNorm A (aagConstrainedResidualComb g q u m k α) ≤
        aagGamma A g q u m k α * dualFormNorm A (g (u k)) := by
      rw [aagGamma_def, div_mul_cancel₀ _ hGpos.ne']
    rw [min_mul_of_nonneg _ _ hGpos.le]
    exact le_min hθ hγ

end GainFactors

/-- Adaptive depth update rule: increment depth `m` by `1` when
`|γ - currRes / prevRes| < tol`, otherwise retain `m`. -/
def adaptiveDepthNext (γ prevRes currRes tol : ℝ) (m : ℕ) : ℕ :=
  if |γ - currRes / prevRes| < tol then m + 1 else m

/-- Explicit formula unfolding `adaptiveDepthNext`. -/
theorem adaptiveDepthNext_def (γ prevRes currRes tol : ℝ) (m : ℕ) :
    adaptiveDepthNext γ prevRes currRes tol m =
      if |γ - currRes / prevRes| < tol then m + 1 else m := by rfl

/-- When `|γ - currRes / prevRes| < tol`, `adaptiveDepthNext` increments `m` to `m + 1`. -/
theorem adaptiveDepthNext_of_lt {γ prevRes currRes tol : ℝ} (m : ℕ)
    (h : |γ - currRes / prevRes| < tol) : adaptiveDepthNext γ prevRes currRes tol m = m + 1 := by
  rw [adaptiveDepthNext_def]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- When `tol ≤ |γ - currRes / prevRes|`, `adaptiveDepthNext` keeps `m`. -/
theorem adaptiveDepthNext_of_le {γ prevRes currRes tol : ℝ} (m : ℕ)
    (h : tol ≤ |γ - currRes / prevRes|) : adaptiveDepthNext γ prevRes currRes tol m = m := by
  rw [adaptiveDepthNext_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt_of_ge h)

/-- `adaptiveDepthNext` is always non-decreasing (`m ≤ adaptiveDepthNext ...`). -/
theorem le_adaptiveDepthNext (γ prevRes currRes tol : ℝ) (m : ℕ) :
    m ≤ adaptiveDepthNext γ prevRes currRes tol m := by
  rw [adaptiveDepthNext_def]
  split_ifs <;> omega

/-- `adaptiveDepthNext` increases `m` by at most `1`. -/
theorem adaptiveDepthNext_le_succ (γ prevRes currRes tol : ℝ) (m : ℕ) :
    adaptiveDepthNext γ prevRes currRes tol m ≤ m + 1 := by
  rw [adaptiveDepthNext_def]
  split_ifs <;> omega

/-- For nonpositive tolerance `tol ≤ 0`, `adaptiveDepthNext` always retains `m`. -/
theorem adaptiveDepthNext_of_nonpos {γ prevRes currRes tol : ℝ} (htol : tol ≤ 0) (m : ℕ) :
    adaptiveDepthNext γ prevRes currRes tol m = m :=
  adaptiveDepthNext_of_le m (htol.trans (abs_nonneg _))

section AdaptiveDepthStep

variable {E Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Step-indexed adaptive depth update comparing `aagGamma A g q u m k α` against the observed
residual ratio `‖g(u_{k+1})‖_{A⁻¹} / ‖g(u_k)‖_{A⁻¹}`. -/
def adaptiveDepthStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (tol : ℝ) : ℕ :=
  adaptiveDepthNext (aagGamma A g q u m k α) (dualFormNorm A (g (u k)))
    (dualFormNorm A (g (u (k + 1)))) tol m

/-- Explicit formula unfolding `adaptiveDepthStep`. -/
theorem adaptiveDepthStep_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E)
    (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (tol : ℝ) :
    adaptiveDepthStep A g q u m k α tol =
      adaptiveDepthNext (aagGamma A g q u m k α) (dualFormNorm A (g (u k)))
        (dualFormNorm A (g (u (k + 1)))) tol m := by rfl

/-- `adaptiveDepthStep` is always non-decreasing (`m ≤ adaptiveDepthStep ...`). -/
theorem le_adaptiveDepthStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E)
    (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (tol : ℝ) :
    m ≤ adaptiveDepthStep A g q u m k α tol :=
  le_adaptiveDepthNext _ _ _ _ _

/-- `adaptiveDepthStep` increases `m` by at most `1`. -/
theorem adaptiveDepthStep_le_succ (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E)
    (u : ℕ → E) (m k : ℕ) (α : Fin (min k m + 1) → ℝ) (tol : ℝ) :
    adaptiveDepthStep A g q u m k α tol ≤ m + 1 :=
  adaptiveDepthNext_le_succ _ _ _ _ _

end AdaptiveDepthStep

/-- Positive and negative non-vacuity witnesses for `adaptiveDepthNext` with tolerance `1 / 100`. -/
theorem adaptiveDepthNext_real_examples :
    adaptiveDepthNext (1 / 2 : ℝ) 2 1 (1 / 100 : ℝ) 1 = 2 ∧
      adaptiveDepthNext (1 / 2 : ℝ) 2 (3 / 2 : ℝ) (1 / 100 : ℝ) 1 = 1 :=
  ⟨adaptiveDepthNext_of_lt 1 (by norm_num), adaptiveDepthNext_of_le 1 (by norm_num)⟩

end GainFactorsAndAdaptiveDepth

end Papers.arxiv_2605_17664

end
