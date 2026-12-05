module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Gerster, Giuseppe Visconti,
   "Micro-to-macro derivation and stability analysis of an Aw-Rascle-Zhang-type model with
   driver-dependent acceleration", arXiv:2609.15934, https://arxiv.org/abs/2609.15934.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_15934.Macroscopic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Chapman–Enskog Relaxation Expansion and Viscous Hamilton–Jacobi Stability Analysis

This module formalizes Section 4 (`\label{SectionRelaxation}`, Lemmas 4.1 & 4.4, Theorems 4.2 &
4.5, Remarks 4.3 & 4.4, and Corollaries 4.6 & 4.7) of Gerster and Visconti (`arXiv:2609.15934`):

1. **Equilibrium quantities & characteristic speeds**:
   - Equilibrium driver state $W^{\mathrm{eq}}(\rho) = \rho H^{\mathrm{eq}}(\rho)$ (`piuEquilW`),
     effective equilibrium pressure $Q(\rho) = a(H^{\mathrm{eq}}(\rho)) P(\rho)$ (`piuEquilQ`),
     velocity-gradient diffusion coefficient
     $\mu(\rho) = a'(H^{\mathrm{eq}}(\rho)) (H^{\mathrm{eq}})'(\rho) P(\rho) \rho$ (`piuMu`),
     equilibrium pressure sensitivity $q(\rho) = Q'(\rho) \rho$ (`piuSmallQ`), frozen sound
     speed $B(\rho) = a(H^{\mathrm{eq}}(\rho)) P'(\rho) \rho$ (`piuEquilB`), and the fundamental
     splitting $q(\rho) = B(\rho) + \mu(\rho)$ (`piuSmallQ_eq_equilB_add_mu`).
   - Frozen and equilibrium characteristic speeds (`piuLambda1Frozen`, `piuLambda1Eq`) and the
     subcharacteristic cone ordering $\lambda_1^{\mathrm{f}}(\rho, v) \le
     \lambda_1^{\mathrm{eq}}(\rho, v) \le v$ (`piuSubcharacteristicOrdering`).
2. **First-order Chapman–Enskog expansion & diffusive limit** (`Lemma 4.1` / `\label{Oldpaper}`,
   `Theorem 4.2` / `\label{TheoremAwRascle1}`, and `Remark 4.3` / `\label{RemarkDiffusion}`):
   - Exact Chapman–Enskog $\mathcal{O}(1)$ perturbation balance
     (`chapmanEnskog_firstOrder_balance`) and asymptotic $\mathcal{O}(\varepsilon^2)$ Taylor
     expansion (`chapmanEnskog_firstOrder_taylor`).
   - Equilibrium flux $f^{\mathrm{eq}}(\rho, z)$ (`piuEquilFlux`), rank-one diffusion matrix
     $D(\mathbf{u}^{\mathrm{eq}}) = \boldsymbol{\ell} \boldsymbol{r}^T$ (`piuDiffusionMatrix`,
     `piuDiffusionMatrix_eq_dyadic`), exact nullspace cancellation on pure density gradients
     (`piuDiffusionR_mul_grad_eq`), eigenvalues $\lambda_1^D = 0$ and
     $\lambda_2^D = -\mu(\rho) q(\rho)$ (`piuDiffusionMatrix_eigenvalues`), and first-order
     flux expansion (`theoremAwRascle1_flux_expansion`).
3. **Microscopic and non-conservative relaxation**:
   - Microscopic relaxation ODEs (`\eqref{velocityRelaxation}`, `microRelaxation_velocity_ode`) and
     macroscopic non-conservative relaxation PDE (`macroRelaxation_w_and_v_equivalence`).
4. **Second-order Chapman–Enskog expansion & viscous Hamilton–Jacobi system** (`Lemma 4.4` /
   `\label{LemmaSecondOrder}`, `Theorem 4.5` / `\label{TheoremAwRascle2}`, `Corollary 4.6` /
   `\label{CorollaryStable}`, and `Corollary 4.7` / `\label{CorollaryCpos}`):
   - Exact second-order Chapman–Enskog coefficient $h_2$ (`piuSecondOrderH2`,
     `lemmaSecondOrder_chapmanEnskog`), Hamilton–Jacobi coefficient $C(\rho)$ (`piuC`), integrating
     factor rewrite (`theoremAwRascle2_integrating_factor`), full $\mathcal{O}(\varepsilon)$
     viscous Hamilton–Jacobi identity (`theoremAwRascle2_viscous_hj_identity`), stability sign
     condition (`corollaryStable`), Hamilton–Jacobi Jacobian $A^{\mathrm{HJ}}$ (`piuHJJacobian`),
     and light-traffic positivity $C(\rho) > 0$ as $\rho \searrow 0^+$ (`corollaryCpos`).

## Main declarations

* `Papers.arxiv_2609_15934.piuEquilW`, `Papers.arxiv_2609_15934.piuEquilQ`,
  `Papers.arxiv_2609_15934.piuMu`, `Papers.arxiv_2609_15934.piuSmallQ`,
  `Papers.arxiv_2609_15934.piuEquilB`, `Papers.arxiv_2609_15934.piuSmallQ_eq_equilB_add_mu`:
  equilibrium closures and sensitivities.
* `Papers.arxiv_2609_15934.chapmanEnskog_firstOrder_balance`,
  `Papers.arxiv_2609_15934.chapmanEnskog_firstOrder_taylor`: Lemma 4.1.
* `Papers.arxiv_2609_15934.piuDiffusionMatrix`,
  `Papers.arxiv_2609_15934.piuDiffusionMatrix_eq_dyadic`,
  `Papers.arxiv_2609_15934.piuDiffusionR_mul_grad_eq`,
  `Papers.arxiv_2609_15934.theoremAwRascle1_flux_expansion`: Theorem 4.2 and Remark 4.3.
* `Papers.arxiv_2609_15934.piuSubcharacteristicOrdering`: subcharacteristic speed ordering.
* `Papers.arxiv_2609_15934.lemmaSecondOrder_chapmanEnskog`: Lemma 4.4.
* `Papers.arxiv_2609_15934.theoremAwRascle2_viscous_hj_identity`,
  `Papers.arxiv_2609_15934.corollaryStable`, `Papers.arxiv_2609_15934.piuHJJacobian`,
  `Papers.arxiv_2609_15934.corollaryCpos`: Theorem 4.5 and Corollaries 4.6–4.7.

## Source correspondence

* `main.tex`, Section 4:
  Lemma `\label{Oldpaper}`, Theorem `\label{TheoremAwRascle1}`, Remark `\label{RemarkDiffusion}`,
  Subsection `\label{SectionFrozen}`, Subsection `\label{SectionRelaxNonCons}`,
  Lemma `\label{LemmaSecondOrder}`, Theorem `\label{TheoremAwRascle2}`,
  Corollary `\label{CorollaryStable}`, and Corollary `\label{CorollaryCpos}`.

## Formalization Notes

None in Section 4.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_15934

open Set Filter Topology Matrix Asymptotics

/-! ### 1. Equilibrium quantities and characteristic speeds -/

section EquilibriumQuantities

/-- Equilibrium driver density $W^{\mathrm{eq}}(\rho) = \rho H^{\mathrm{eq}}(\rho)$. -/
def piuEquilW (H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ * H ρ

/-- Equilibrium effective pressure $Q(\rho) = a(H^{\mathrm{eq}}(\rho)) P(\rho)$. -/
def piuEquilQ (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  a (H ρ) * piuPressure γ ρ

/-- Equilibrium velocity $v^{\mathrm{eq}}(\rho, z) = z / \rho - Q(\rho)$. -/
def piuEquilVelocity (γ : ℝ) (a H : ℝ → ℝ) (ρ z : ℝ) : ℝ :=
  z / ρ - piuEquilQ γ a H ρ

/-- Consistency $v^{\mathrm{eq}}(\rho, z) = v(\rho, z, W^{\mathrm{eq}}(\rho))$ for $\rho \ne 0$. -/
theorem piuEquilVelocity_eq_piuVelocity {γ : ℝ} {a H : ℝ → ℝ} {ρ z : ℝ} (hρ : ρ ≠ 0) :
    piuEquilVelocity γ a H ρ z = piuVelocity γ a ρ z (piuEquilW H ρ) := by
  simp [piuEquilVelocity, piuEquilQ, piuVelocity_apply, piuEquilW, mul_div_cancel_left₀ _ hρ]

/-- Velocity-gradient diffusion coefficient
$\mu(\rho) := a'(H^{\mathrm{eq}}(\rho)) (H^{\mathrm{eq}})'(\rho) P(\rho) \rho$. -/
def piuMu (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  deriv a (H ρ) * deriv H ρ * piuPressure γ ρ * ρ

/-- Definitional unfolding of `piuMu`. -/
theorem piuMu_def (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) :
    piuMu γ a H ρ = deriv a (H ρ) * deriv H ρ * piuPressure γ ρ * ρ := rfl

/-- Equilibrium pressure sensitivity $q(\rho) := Q'(\rho) \rho$. -/
def piuSmallQ (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  deriv (piuEquilQ γ a H) ρ * ρ

/-- Frozen sound speed $B(\rho) := a(H^{\mathrm{eq}}(\rho)) P'(\rho) \rho$. -/
def piuEquilB (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  a (H ρ) * deriv (piuPressure γ) ρ * ρ

/-- Fundamental splitting $q(\rho) = B(\rho) + \mu(\rho)$ for $\rho > 0$ and differentiable
$a, H$. -/
theorem piuSmallQ_eq_equilB_add_mu {γ : ℝ} {a H : ℝ → ℝ} {ρ : ℝ}
    (ha : DifferentiableAt ℝ a (H ρ)) (hH : DifferentiableAt ℝ H ρ) (hρ : 0 < ρ) :
    piuSmallQ γ a H ρ = piuEquilB γ a H ρ + piuMu γ a H ρ := by
  have hP := (@hasDerivAt_piuPressure γ ρ hρ).congr_deriv (deriv_piuPressure hρ).symm
  have haH : HasDerivAt (fun r ↦ a (H r)) (deriv a (H ρ) * deriv H ρ) ρ :=
    ha.hasDerivAt.comp ρ hH.hasDerivAt
  have hQ : HasDerivAt (piuEquilQ γ a H)
      (deriv a (H ρ) * deriv H ρ * piuPressure γ ρ + a (H ρ) * deriv (piuPressure γ) ρ) ρ :=
    haH.mul hP
  simp only [piuSmallQ, piuEquilB, piuMu, hQ.deriv]
  ring

/-- Negative diffusion coefficient $\mu(\rho) < 0$ whenever $\gamma > 0$, $\rho > 0$, and
$\partial_\rho(a \circ H)(\rho) = a'(H(\rho)) H'(\rho) < 0$. -/
theorem piuMu_neg_of_deriv_comp_neg {γ : ℝ} {a H : ℝ → ℝ} {ρ : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hdec : deriv a (H ρ) * deriv H ρ < 0) :
    piuMu γ a H ρ < 0 := by
  rw [piuMu]
  have hP : 0 < piuPressure γ ρ := piuPressure_pos_of_pos hγ hρ
  have h1 : deriv a (H ρ) * deriv H ρ * piuPressure γ ρ < 0 :=
    mul_neg_of_neg_of_pos hdec hP
  exact mul_neg_of_neg_of_pos h1 hρ

/-- Frozen first characteristic speed $\lambda_1^{\mathrm{f}}(\rho, v) =
\lambda_1(\rho, v, H^{\mathrm{eq}}(\rho)) = v - B(\rho)$. -/
def piuLambda1Frozen (γ : ℝ) (a H : ℝ → ℝ) (ρ v : ℝ) : ℝ :=
  piuLambda1 γ a ρ v (H ρ)

/-- Equilibrium first characteristic speed $\lambda_1^{\mathrm{eq}}(\rho, v) = v - q(\rho)$. -/
def piuLambda1Eq (γ : ℝ) (a H : ℝ → ℝ) (ρ v : ℝ) : ℝ :=
  v - piuSmallQ γ a H ρ

/-- Identity $\lambda_1^{\mathrm{eq}}(\rho, v) = \lambda_1^{\mathrm{f}}(\rho, v) - \mu(\rho)$. -/
theorem piuLambda1Eq_eq_frozen_sub_mu {γ : ℝ} {a H : ℝ → ℝ} {ρ v : ℝ}
    (ha : DifferentiableAt ℝ a (H ρ)) (hH : DifferentiableAt ℝ H ρ) (hρ : 0 < ρ) :
    piuLambda1Eq γ a H ρ v = piuLambda1Frozen γ a H ρ v - piuMu γ a H ρ := by
  rw [piuLambda1Eq, piuSmallQ_eq_equilB_add_mu ha hH hρ, piuLambda1Frozen, piuLambda1_apply,
    piuEquilB]
  ring

/-- Subcharacteristic speed ordering: when $\mu(\rho) \le 0$ and
$q(\rho) \ge 0$, the equilibrium characteristic speed lies inside the frozen characteristic cone:
$\lambda_1^{\mathrm{f}}(\rho, v) \le \lambda_1^{\mathrm{eq}}(\rho, v) \le v$. -/
theorem piuSubcharacteristicOrdering {γ : ℝ} {a H : ℝ → ℝ} {ρ v : ℝ}
    (ha : DifferentiableAt ℝ a (H ρ)) (hH : DifferentiableAt ℝ H ρ) (hρ : 0 < ρ)
    (hμ : piuMu γ a H ρ ≤ 0) (hq : 0 ≤ piuSmallQ γ a H ρ) :
    piuLambda1Frozen γ a H ρ v ≤ piuLambda1Eq γ a H ρ v ∧
      piuLambda1Eq γ a H ρ v ≤ v := by
  have heq := piuLambda1Eq_eq_frozen_sub_mu (γ := γ) (v := v) ha hH hρ
  rw [piuLambda1Eq] at heq ⊢
  constructor <;> linarith

end EquilibriumQuantities

/-! ### 2. First-order Chapman–Enskog expansion -/

section FirstOrderChapmanEnskog

/-- **Lemma 4.1(i) (`\label{Oldpaper}`, $\mathcal{O}(1)$ Chapman–Enskog balance)**:
Along any smooth equilibrium density–velocity field satisfying conservation of mass
$\partial_t \rho + \partial_x(\rho v^{\mathrm{eq}}) = 0$, the material flux of
$W^{\mathrm{eq}}(\rho) = \rho H(\rho)$ satisfies
$\partial_t W^{\mathrm{eq}}(\rho) + \partial_x(W^{\mathrm{eq}}(\rho) v^{\mathrm{eq}}) =
  -\rho^2 H'(\rho) \partial_x v^{\mathrm{eq}}$. -/
theorem chapmanEnskog_firstOrder_balance {H : ℝ → ℝ} {ρ veq : ℝ × ℝ → ℝ} {t x : ℝ}
    (hH : DifferentiableAt ℝ H (ρ (t, x)))
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hvt : DifferentiableAt ℝ (fun y ↦ veq (t, y)) x)
    (hmass : deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * veq (t, y)) x = 0) :
    deriv (fun s ↦ piuEquilW H (ρ (s, x))) t +
        deriv (fun y ↦ piuEquilW H (ρ (t, y)) * veq (t, y)) x =
      -ρ (t, x) ^ 2 * deriv H (ρ (t, x)) * deriv (fun y ↦ veq (t, y)) x := by
  have hHt : DifferentiableAt ℝ (fun s ↦ H (ρ (s, x))) t := hH.comp t hρt
  have hHx : DifferentiableAt ℝ (fun y ↦ H (ρ (t, y))) x := hH.comp x hρx
  have hadvH : deriv (fun s ↦ H (ρ (s, x))) t +
      veq (t, x) * deriv (fun y ↦ H (ρ (t, y))) x =
        -ρ (t, x) * deriv H (ρ (t, x)) * deriv (fun y ↦ veq (t, y)) x := by
    have hd1 : HasDerivAt (fun s ↦ H (ρ (s, x)))
        (deriv H (ρ (t, x)) * deriv (fun s ↦ ρ (s, x)) t) t :=
      hH.hasDerivAt.comp t hρt.hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ H (ρ (t, y)))
        (deriv H (ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x) x :=
      hH.hasDerivAt.comp x hρx.hasDerivAt
    have hd3 : HasDerivAt (fun y ↦ ρ (t, y) * veq (t, y))
        (deriv (fun y ↦ ρ (t, y)) x * veq (t, x) +
          ρ (t, x) * deriv (fun y ↦ veq (t, y)) x) x :=
      hρx.hasDerivAt.mul hvt.hasDerivAt
    rw [hd1.deriv, hd2.deriv]
    rw [hd3.deriv] at hmass
    linear_combination deriv H (ρ (t, x)) * hmass
  have hid := deriv_mul_advection_identity (ζ := fun p ↦ H (ρ p)) hρt hρx hHt hHx hvt
  change deriv (fun s ↦ ρ (s, x) * H (ρ (s, x))) t +
    deriv (fun y ↦ ρ (t, y) * H (ρ (t, y)) * veq (t, y)) x = _
  rw [hid, hmass, hadvH]
  ring

/-- **Lemma 4.1(ii) (`\label{Oldpaper}`, Second-order Taylor expansion in $\varepsilon$)**:
If $a \in C^2(\mathbb{R})$ and $h(\varepsilon) = h_0 + \varepsilon h_1 + \mathcal{O}(\varepsilon^2)$
as $\varepsilon \to 0$, then
$a(h(\varepsilon)) - (a(h_0) + \varepsilon a'(h_0) h_1) = \mathcal{O}(\varepsilon^2)$ as
$\varepsilon \to 0$. -/
theorem chapmanEnskog_firstOrder_taylor {a h : ℝ → ℝ} {h₀ h₁ : ℝ}
    (ha : ContDiff ℝ 2 a)
    (hh : (fun ε ↦ h ε - (h₀ + ε * h₁)) =O[𝓝 0] fun ε ↦ ε ^ 2) :
    (fun ε ↦ a (h ε) - (a h₀ + ε * deriv a h₀ * h₁)) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
  have hh_diff : (fun ε ↦ h ε - h₀) =O[𝓝 0] fun ε ↦ ε := by
    have h1 : (fun ε ↦ ε * h₁) =O[𝓝 0] fun ε ↦ ε :=
      IsBigO.of_bound ‖h₁‖ (Eventually.of_forall fun ε ↦ by rw [norm_mul, mul_comm])
    have h2 : (fun ε ↦ h ε - (h₀ + ε * h₁)) =O[𝓝 0] fun ε ↦ ε :=
      hh.trans (IsBigO.of_bound 1 (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
        exact mul_le_of_le_one_left (abs_nonneg _) hε.le))
    have hsum := h2.add h1
    refine hsum.congr' (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hh_sq : (fun ε ↦ (h ε - h₀) ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
    simpa [sq] using hh_diff.mul hh_diff
  have hh_tendsto : Tendsto h (𝓝 0) (𝓝 h₀) := by
    have hlim : Tendsto (fun ε ↦ h ε - h₀) (𝓝 0) (𝓝 0) :=
      hh_diff.trans_tendsto tendsto_id
    have hsum : Tendsto (fun ε ↦ (h ε - h₀) + h₀) (𝓝 0) (𝓝 (0 + h₀)) :=
      hlim.add tendsto_const_nhds
    rw [zero_add] at hsum
    exact hsum.congr fun ε ↦ by ring
  have htay_eval : ∀ y, taylorWithinEval a 2 univ h₀ y =
      a h₀ + deriv a h₀ * (y - h₀) + 2⁻¹ * deriv (deriv a) h₀ * (y - h₀) ^ 2 := by
    intro y
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ,
      Nat.factorial, smul_eq_mul]
    ring
  have htay : (fun y ↦ a y - taylorWithinEval a 2 univ h₀ y) =o[𝓝 h₀] fun y ↦ (y - h₀) ^ 2 :=
    taylor_isLittleO_univ (x₀ := h₀) ha
  have hcomp : (fun ε ↦ a (h ε) - taylorWithinEval a 2 univ h₀ (h ε)) =O[𝓝 0]
      fun ε ↦ (h ε - h₀) ^ 2 :=
    (htay.comp_tendsto hh_tendsto).isBigO
  have hrem1 : (fun ε ↦ a (h ε) - taylorWithinEval a 2 univ h₀ (h ε)) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    hcomp.trans hh_sq
  have hrem2 : (fun ε ↦ 2⁻¹ * deriv (deriv a) h₀ * (h ε - h₀) ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    hh_sq.const_mul_left (2⁻¹ * deriv (deriv a) h₀)
  have hrem3 : (fun ε ↦ deriv a h₀ * (h ε - (h₀ + ε * h₁))) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    hh.const_mul_left (deriv a h₀)
  refine ((hrem1.add hrem2).add hrem3).congr'
    (Eventually.of_forall fun ε ↦ by dsimp only; rw [htay_eval]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

end FirstOrderChapmanEnskog

/-! ### 3. Diffusive relaxation limit and dyadic diffusion matrix -/

section DiffusiveRelaxation

/-- Equilibrium $2 \times 2$ flux $f^{\mathrm{eq}}(\rho, z) =
(z - \rho Q(\rho), z^2 / \rho - z Q(\rho))^T$. -/
def piuEquilFlux (γ : ℝ) (a H : ℝ → ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 1 - U 0 * piuEquilQ γ a H (U 0),
    U 1 ^ 2 / U 0 - U 1 * piuEquilQ γ a H (U 0)]

/-- Left dyadic factor $\boldsymbol{\ell}(\rho, v) = \mu(\rho) (1, v + Q(\rho))^T$. -/
def piuDiffusionEll (γ : ℝ) (a H : ℝ → ℝ) (ρ v : ℝ) : Fin 2 → ℝ :=
  ![piuMu γ a H ρ, piuMu γ a H ρ * (v + piuEquilQ γ a H ρ)]

/-- Right dyadic factor $\boldsymbol{r}(\rho, v) = (-v - Q(\rho) - q(\rho), 1)^T$. -/
def piuDiffusionR (γ : ℝ) (a H : ℝ → ℝ) (ρ v : ℝ) : Fin 2 → ℝ :=
  ![-v - piuEquilQ γ a H ρ - piuSmallQ γ a H ρ, 1]

/-- Chapman–Enskog diffusion matrix $D(\mathbf{u}^{\mathrm{eq}})$. -/
def piuDiffusionMatrix (γ : ℝ) (a H : ℝ → ℝ) (ρ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  piuMu γ a H ρ •
    !![-(v + piuEquilQ γ a H ρ + piuSmallQ γ a H ρ), 1;
       -(v + piuEquilQ γ a H ρ) * (v + piuEquilQ γ a H ρ + piuSmallQ γ a H ρ),
       v + piuEquilQ γ a H ρ]

/-- **Remark 4.3 (`\label{RemarkDiffusion}`, Rank-one dyadic factorization)**:
$D(\rho, v) = \boldsymbol{\ell}(\rho, v) \boldsymbol{r}(\rho, v)^T$. -/
theorem piuDiffusionMatrix_eq_dyadic (γ : ℝ) (a H : ℝ → ℝ) (ρ v : ℝ) :
    piuDiffusionMatrix γ a H ρ v =
      Matrix.of fun i j ↦ piuDiffusionEll γ a H ρ v i * piuDiffusionR γ a H ρ v j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp [piuDiffusionMatrix, piuDiffusionEll, piuDiffusionR] <;>
    ring

/-- **Remark 4.3 (`\label{RemarkDiffusion}`, Density-gradient nullspace cancellation)**:
Along the equilibrium manifold $z^{\mathrm{eq}}(x) = \rho(x)(v^{\mathrm{eq}}(x) + Q(\rho(x)))$,
$\partial_x z^{\mathrm{eq}} = (v^{\mathrm{eq}} + Q(\rho) + q(\rho)) \partial_x \rho +
\rho \partial_x v^{\mathrm{eq}}$, so $\boldsymbol{r}(\rho, v^{\mathrm{eq}})^T
(\partial_x \rho, \partial_x z^{\mathrm{eq}})^T = \rho \partial_x v^{\mathrm{eq}}$ and
$D(\rho, v^{\mathrm{eq}}) (\partial_x \rho, \partial_x z^{\mathrm{eq}})^T =
\mu(\rho) \partial_x v^{\mathrm{eq}} (\rho, z^{\mathrm{eq}})^T$. -/
theorem piuDiffusionR_mul_grad_eq {γ : ℝ} {a H : ℝ → ℝ} {ρ veq : ℝ → ℝ} {x : ℝ}
    (hQ : DifferentiableAt ℝ (piuEquilQ γ a H) (ρ x))
    (hρx : DifferentiableAt ℝ ρ x) (hvx : DifferentiableAt ℝ veq x) :
    let zeq : ℝ → ℝ := fun y ↦ ρ y * (veq y + piuEquilQ γ a H (ρ y))
    (piuDiffusionR γ a H (ρ x) (veq x) 0 * deriv ρ x +
        piuDiffusionR γ a H (ρ x) (veq x) 1 * deriv zeq x = ρ x * deriv veq x) ∧
      (∀ i : Fin 2,
        Matrix.mulVec (piuDiffusionMatrix γ a H (ρ x) (veq x)) ![deriv ρ x, deriv zeq x] i =
          piuMu γ a H (ρ x) * deriv veq x * ![ρ x, zeq x] i) := by
  dsimp only
  set zeq : ℝ → ℝ := fun y ↦ ρ y * (veq y + piuEquilQ γ a H (ρ y))
  have hQx : HasDerivAt (fun y ↦ piuEquilQ γ a H (ρ y))
      (deriv (piuEquilQ γ a H) (ρ x) * deriv ρ x) x :=
    hQ.hasDerivAt.comp x hρx.hasDerivAt
  have hzx : HasDerivAt zeq
      (deriv ρ x * (veq x + piuEquilQ γ a H (ρ x)) +
        ρ x * (deriv veq x + deriv (piuEquilQ γ a H) (ρ x) * deriv ρ x)) x :=
    hρx.hasDerivAt.mul (hvx.hasDerivAt.add hQx)
  have hdot : piuDiffusionR γ a H (ρ x) (veq x) 0 * deriv ρ x +
      piuDiffusionR γ a H (ρ x) (veq x) 1 * deriv zeq x = ρ x * deriv veq x := by
    simp only [piuDiffusionR, Matrix.cons_val_zero, Matrix.cons_val_one, hzx.deriv, piuSmallQ]
    ring
  refine ⟨hdot, fun i ↦ ?_⟩
  rcases i with ⟨_ | _ | k, hk⟩
  · change Matrix.mulVec (piuDiffusionMatrix γ a H (ρ x) (veq x)) ![deriv ρ x, deriv zeq x] 0 =
      piuMu γ a H (ρ x) * deriv veq x * ![ρ x, zeq x] 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, piuDiffusionMatrix,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, hzx.deriv, piuSmallQ]
    ring
  · change Matrix.mulVec (piuDiffusionMatrix γ a H (ρ x) (veq x)) ![deriv ρ x, deriv zeq x] 1 =
      piuMu γ a H (ρ x) * deriv veq x * ![ρ x, zeq x] 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, piuDiffusionMatrix,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, hzx.deriv, piuSmallQ, zeq]
    ring
  · omega

/-- **Theorem 4.2(i) (`\label{TheoremAwRascle1}`, Diffusion matrix eigenvalues)**:
$D(\rho, v)$ has eigenvalues $\lambda_1^D = 0$ (with eigenvector $(1, v + Q(\rho) + q(\rho))^T$)
and $\lambda_2^D(\rho) = -\mu(\rho) q(\rho) = (\lambda_1^{\mathrm{eq}}(\rho, v) -
\lambda_1^{\mathrm{f}}(\rho, v)) q(\rho)$ (with eigenvector $(1, v + Q(\rho))^T$). -/
theorem piuDiffusionMatrix_eigenvalues {γ : ℝ} {a H : ℝ → ℝ} {ρ v : ℝ}
    (ha : DifferentiableAt ℝ a (H ρ)) (hH : DifferentiableAt ℝ H ρ) (hρ : 0 < ρ) :
    let e1 : Fin 2 → ℝ := ![1, v + piuEquilQ γ a H ρ + piuSmallQ γ a H ρ]
    let e2 : Fin 2 → ℝ := ![1, v + piuEquilQ γ a H ρ]
    let lam2 : ℝ := -piuMu γ a H ρ * piuSmallQ γ a H ρ
    Matrix.mulVec (piuDiffusionMatrix γ a H ρ v) e1 = 0 ∧
      Matrix.mulVec (piuDiffusionMatrix γ a H ρ v) e2 = lam2 • e2 ∧
      lam2 = (piuLambda1Eq γ a H ρ v - piuLambda1Frozen γ a H ρ v) * piuSmallQ γ a H ρ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, piuDiffusionMatrix] <;> ring
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, piuDiffusionMatrix] <;> ring
  · rw [piuLambda1Eq_eq_frozen_sub_mu ha hH hρ]
    ring

/-- **Theorem 4.2(ii) (`\label{TheoremAwRascle1}`, Diffusive flux expansion)**:
Substituting $v = v^{\mathrm{eq}} - \varepsilon \mu(\rho) \partial_x v^{\mathrm{eq}}$ into the
conservation fluxes $(\rho v, z v)$ yields
$(\rho v^{\mathrm{eq}} - \varepsilon \rho \mu(\rho) \partial_x v^{\mathrm{eq}},
  z v^{\mathrm{eq}} - \varepsilon z \mu(\rho) \partial_x v^{\mathrm{eq}})$, so moving the
$\mathcal{O}(\varepsilon)$ flux correction to the right-hand side gives
$\varepsilon \partial_x(\rho \mu(\rho) \partial_x v^{\mathrm{eq}})$ and
$\varepsilon \partial_x(z \mu(\rho) \partial_x v^{\mathrm{eq}})$. -/
theorem theoremAwRascle1_flux_expansion (γ : ℝ) (a H : ℝ → ℝ) (ρ z veq vx ε : ℝ) :
    let v := veq - ε * piuMu γ a H ρ * vx
    ρ * v = ρ * veq - ε * (ρ * piuMu γ a H ρ * vx) ∧
      z * v = z * veq - ε * (z * piuMu γ a H ρ * vx) := by
  dsimp only
  constructor <;> ring

end DiffusiveRelaxation

/-! ### 4. Microscopic and non-conservative relaxation -/

section MicroscopicAndNonConsRelaxation

/-- **Section 4.3 (`\label{SectionRelaxNonCons}`, Microscopic velocity relaxation
`\eqref{velocityRelaxation}`)**:
When a vehicle's generalized velocity $\omega_i(t) = v_i(t) + a(h_i(t)) P(\rho_i(t))$ is
conserved ($\dot{\omega}_i = 0$) while density satisfies $\dot{\rho}_i = -\rho_i \Delta v_i$
and driver state relaxes via $\dot{h}_i = -(h_i - H^{\mathrm{eq}}(\rho_i)) / \varepsilon$,
the vehicle acceleration obeys
$\dot{v}_i = a(h_i) P'(\rho_i) \rho_i \Delta v_i +
  a'(h_i) P(\rho_i)(h_i - H^{\mathrm{eq}}(\rho_i)) / \varepsilon$. -/
theorem microRelaxation_velocity_ode {γ ε : ℝ} {a H : ℝ → ℝ} {ρ v h : ℝ → ℝ} {t Δv : ℝ}
    (ha : DifferentiableAt ℝ a (h t))
    (hρp : 0 < ρ t)
    (hρd : DifferentiableAt ℝ ρ t) (hvd : DifferentiableAt ℝ v t) (hhd : DifferentiableAt ℝ h t)
    (hρ_ode : deriv ρ t = -ρ t * Δv)
    (hh_ode : deriv h t = -(h t - H (ρ t)) / ε)
    (hω_inv : deriv (fun s ↦ piuOmega γ a (ρ s) (v s) (h s)) t = 0) :
    deriv v t =
      a (h t) * deriv (piuPressure γ) (ρ t) * ρ t * Δv +
        deriv a (h t) * piuPressure γ (ρ t) * ((h t - H (ρ t)) / ε) := by
  have ha_d : HasDerivAt (fun s ↦ a (h s)) (deriv a (h t) * deriv h t) t :=
    ha.hasDerivAt.comp t hhd.hasDerivAt
  have hP_d : HasDerivAt (fun s ↦ piuPressure γ (ρ s))
      (deriv (piuPressure γ) (ρ t) * deriv ρ t) t :=
    ((@hasDerivAt_piuPressure γ (ρ t) hρp).congr_deriv
      (deriv_piuPressure hρp).symm).comp t hρd.hasDerivAt
  have hω_d := hvd.hasDerivAt.add (ha_d.mul hP_d)
  change deriv ((fun s ↦ v s) + (fun s ↦ a (h s)) * fun s ↦ piuPressure γ (ρ s)) t = 0 at hω_inv
  rw [hω_d.deriv, hρ_ode, hh_ode] at hω_inv
  linear_combination hω_inv

/-- **Section 4.3 (`\label{SectionRelaxNonCons}`, Non-conservative velocity relaxation PDE)**:
For smooth $(\rho, v, h)$ with $\rho(t, x) > 0$ satisfying conservation of mass
$\partial_t \rho + \partial_x(\rho v) = 0$, the conservative relaxation equation
$\partial_t(\rho h) + \partial_x(\rho h v) = -(\rho h - W^{\mathrm{eq}}(\rho)) / \varepsilon$
is equivalent to $\partial_t h + v \partial_x h = -(h - H^{\mathrm{eq}}(\rho)) / \varepsilon$;
when in addition $\partial_t \omega + v \partial_x \omega = 0$, the velocity satisfies
$\partial_t v + (v - a(h) P'(\rho) \rho) \partial_x v =
  a'(h) P(\rho) (h - H^{\mathrm{eq}}(\rho)) / \varepsilon$. -/
theorem macroRelaxation_w_and_v_equivalence {γ ε : ℝ} {a H : ℝ → ℝ}
    {ρ v h : ℝ × ℝ → ℝ} {t x : ℝ}
    (ha : DifferentiableAt ℝ a (h (t, x)))
    (hρp : 0 < ρ (t, x))
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hvt : DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (hvx : DifferentiableAt ℝ (fun y ↦ v (t, y)) x)
    (hht : DifferentiableAt ℝ (fun s ↦ h (s, x)) t)
    (hhx : DifferentiableAt ℝ (fun y ↦ h (t, y)) x)
    (hmass : deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0) :
    (deriv (fun s ↦ ρ (s, x) * h (s, x)) t +
        deriv (fun y ↦ ρ (t, y) * h (t, y) * v (t, y)) x =
      -(ρ (t, x) * h (t, x) - piuEquilW H (ρ (t, x))) / ε ↔
      deriv (fun s ↦ h (s, x)) t + v (t, x) * deriv (fun y ↦ h (t, y)) x =
        -(h (t, x) - H (ρ (t, x))) / ε) ∧
    (deriv (fun s ↦ h (s, x)) t + v (t, x) * deriv (fun y ↦ h (t, y)) x =
        -(h (t, x) - H (ρ (t, x))) / ε →
      deriv (fun s ↦ piuOmega γ a (ρ (s, x)) (v (s, x)) (h (s, x))) t +
        v (t, x) * deriv (fun y ↦ piuOmega γ a (ρ (t, y)) (v (t, y)) (h (t, y))) x = 0 →
      deriv (fun s ↦ v (s, x)) t +
          piuLambda1 γ a (ρ (t, x)) (v (t, x)) (h (t, x)) * deriv (fun y ↦ v (t, y)) x =
        deriv a (h (t, x)) * piuPressure γ (ρ (t, x)) *
          ((h (t, x) - H (ρ (t, x))) / ε)) := by
  have hρne : ρ (t, x) ≠ 0 := hρp.ne'
  refine ⟨?_, ?_⟩
  · rw [deriv_mul_advection_identity hρt hρx hht hhx hvx, hmass, mul_zero, zero_add]
    have hrhs : -(ρ (t, x) * h (t, x) - piuEquilW H (ρ (t, x))) / ε =
        ρ (t, x) * (-(h (t, x) - H (ρ (t, x))) / ε) := by
      rw [piuEquilW]; ring
    rw [hrhs]
    exact mul_right_inj' hρne
  · intro heqh heqω
    have hP_at : HasDerivAt (piuPressure γ) (deriv (piuPressure γ) (ρ (t, x))) (ρ (t, x)) :=
      (@hasDerivAt_piuPressure γ (ρ (t, x)) hρp).congr_deriv (deriv_piuPressure hρp).symm
    have hPt : HasDerivAt (fun s ↦ piuPressure γ (ρ (s, x)))
        (deriv (piuPressure γ) (ρ (t, x)) * deriv (fun s ↦ ρ (s, x)) t) t :=
      (hP_at.comp t hρt.hasDerivAt : HasDerivAt (piuPressure γ ∘ fun s ↦ ρ (s, x)) _ t)
    have hPx : HasDerivAt (fun y ↦ piuPressure γ (ρ (t, y)))
        (deriv (piuPressure γ) (ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x) x :=
      (hP_at.comp x hρx.hasDerivAt : HasDerivAt (piuPressure γ ∘ fun y ↦ ρ (t, y)) _ x)
    have ha_at : HasDerivAt a (deriv a (h (t, x))) (h (t, x)) := ha.hasDerivAt
    have hat : HasDerivAt (fun s ↦ a (h (s, x)))
        (deriv a (h (t, x)) * deriv (fun s ↦ h (s, x)) t) t :=
      ha_at.comp t hht.hasDerivAt
    have hax : HasDerivAt (fun y ↦ a (h (t, y)))
        (deriv a (h (t, x)) * deriv (fun y ↦ h (t, y)) x) x :=
      ha_at.comp x hhx.hasDerivAt
    have hωt := hvt.hasDerivAt.add (hat.mul hPt)
    have hωx := hvx.hasDerivAt.add (hax.mul hPx)
    have hρvx : HasDerivAt (fun y ↦ ρ (t, y) * v (t, y))
        (deriv (fun y ↦ ρ (t, y)) x * v (t, x) + ρ (t, x) * deriv (fun y ↦ v (t, y)) x) x :=
      hρx.hasDerivAt.mul hvx.hasDerivAt
    change deriv ((fun s ↦ v (s, x)) +
        (fun s ↦ a (h (s, x))) * fun s ↦ piuPressure γ (ρ (s, x))) t +
        v (t, x) * deriv ((fun y ↦ v (t, y)) +
          (fun y ↦ a (h (t, y))) * fun y ↦ piuPressure γ (ρ (t, y))) x = 0 at heqω
    rw [hωt.deriv, hωx.deriv] at heqω
    rw [hρvx.deriv] at hmass
    rw [piuLambda1_apply]
    linear_combination heqω - deriv a (h (t, x)) * piuPressure γ (ρ (t, x)) * heqh -
      a (h (t, x)) * deriv (piuPressure γ) (ρ (t, x)) * hmass

end MicroscopicAndNonConsRelaxation

/-! ### 5. Second-order Chapman–Enskog and viscous Hamilton–Jacobi system -/

section SecondOrderAndHamiltonJacobi

/-- Second-order Chapman–Enskog coefficient $h_2$ in Lemma 4.4 (`\label{LemmaSecondOrder}`,
`\eqref{Lemmah2}`). -/
def piuSecondOrderH2 (γ : ℝ) (a H : ℝ → ℝ) (ρ α ρ_x α_x : ℝ) : ℝ :=
  ρ * (2 * deriv H ρ + ρ * deriv (deriv H) ρ) * α ^ 2 -
    ρ * deriv H ρ * piuSmallQ γ a H ρ * α_x -
    ρ * deriv H ρ * deriv (piuSmallQ γ a H) ρ * α * ρ_x +
    deriv a (H ρ) * piuPressure γ ρ * ρ * deriv H ρ ^ 2 * α * ρ_x

/-- **Lemma 4.4 (`\label{LemmaSecondOrder}`, Second-order Chapman–Enskog expansion)**:
Given $h_1(t, x) = \rho(t, x) H'(\rho(t, x)) \alpha(t, x)$ with
$\alpha = \partial_x v^{\mathrm{eq}}$, along the equilibrium mass equation
$\partial_t \rho + v^{\mathrm{eq}} \partial_x \rho = -\rho \alpha$
and differentiated equilibrium velocity equation
$\partial_t \alpha + v^{\mathrm{eq}} \partial_x \alpha =
  q(\rho) \partial_x \alpha + q'(\rho) \alpha \partial_x \rho - \alpha^2$,
the second-order Chapman–Enskog balance
$-h_2 = \partial_t h_1 + v^{\mathrm{eq}} \partial_x h_1 -
  a'(H(\rho)) P(\rho) \rho H'(\rho)^2 \alpha \partial_x \rho$
yields the exact expression `piuSecondOrderH2` for $h_2$. -/
theorem lemmaSecondOrder_chapmanEnskog {γ : ℝ} {a H : ℝ → ℝ}
    {ρ veq α : ℝ × ℝ → ℝ} {t x : ℝ}
    (hH2 : DifferentiableAt ℝ (deriv H) (ρ (t, x)))
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hαt : DifferentiableAt ℝ (fun s ↦ α (s, x)) t)
    (hαx : DifferentiableAt ℝ (fun y ↦ α (t, y)) x)
    (hmass_eq : deriv (fun s ↦ ρ (s, x)) t + veq (t, x) * deriv (fun y ↦ ρ (t, y)) x =
      -ρ (t, x) * α (t, x))
    (hα_eq : deriv (fun s ↦ α (s, x)) t + veq (t, x) * deriv (fun y ↦ α (t, y)) x =
      piuSmallQ γ a H (ρ (t, x)) * deriv (fun y ↦ α (t, y)) x +
        deriv (piuSmallQ γ a H) (ρ (t, x)) * α (t, x) * deriv (fun y ↦ ρ (t, y)) x -
        α (t, x) ^ 2) :
    let h1 : ℝ × ℝ → ℝ := fun p ↦ ρ p * deriv H (ρ p) * α p;
    -(deriv (fun s ↦ h1 (s, x)) t + veq (t, x) * deriv (fun y ↦ h1 (t, y)) x -
        deriv a (H (ρ (t, x))) * piuPressure γ (ρ (t, x)) * ρ (t, x) *
          deriv H (ρ (t, x)) ^ 2 * α (t, x) * deriv (fun y ↦ ρ (t, y)) x) =
      piuSecondOrderH2 γ a H (ρ (t, x)) (α (t, x))
        (deriv (fun y ↦ ρ (t, y)) x) (deriv (fun y ↦ α (t, y)) x) := by
  dsimp only
  have hH2_at : HasDerivAt (deriv H) (deriv (deriv H) (ρ (t, x))) (ρ (t, x)) := hH2.hasDerivAt
  have hHt : HasDerivAt (fun s ↦ deriv H (ρ (s, x)))
      (deriv (deriv H) (ρ (t, x)) * deriv (fun s ↦ ρ (s, x)) t) t :=
    (hH2_at.comp t hρt.hasDerivAt : HasDerivAt (deriv H ∘ fun s ↦ ρ (s, x)) _ t)
  have hHx : HasDerivAt (fun y ↦ deriv H (ρ (t, y)))
      (deriv (deriv H) (ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x) x :=
    (hH2_at.comp x hρx.hasDerivAt : HasDerivAt (deriv H ∘ fun y ↦ ρ (t, y)) _ x)
  have h1t : HasDerivAt (fun s ↦ (ρ (s, x) * deriv H (ρ (s, x))) * α (s, x))
      ((deriv (fun s ↦ ρ (s, x)) t * deriv H (ρ (t, x)) +
          ρ (t, x) * (deriv (deriv H) (ρ (t, x)) * deriv (fun s ↦ ρ (s, x)) t)) * α (t, x) +
        (ρ (t, x) * deriv H (ρ (t, x))) * deriv (fun s ↦ α (s, x)) t) t :=
    (hρt.hasDerivAt.mul hHt).mul hαt.hasDerivAt
  have h1x : HasDerivAt (fun y ↦ (ρ (t, y) * deriv H (ρ (t, y))) * α (t, y))
      ((deriv (fun y ↦ ρ (t, y)) x * deriv H (ρ (t, x)) +
          ρ (t, x) * (deriv (deriv H) (ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x)) * α (t, x) +
        (ρ (t, x) * deriv H (ρ (t, x))) * deriv (fun y ↦ α (t, y)) x) x :=
    (hρx.hasDerivAt.mul hHx).mul hαx.hasDerivAt
  rw [h1t.deriv, h1x.deriv, piuSecondOrderH2]
  linear_combination
    -(deriv H (ρ (t, x)) + ρ (t, x) * deriv (deriv H) (ρ (t, x))) * α (t, x) * hmass_eq -
    ρ (t, x) * deriv H (ρ (t, x)) * hα_eq

/-- Auxiliary Hamilton–Jacobi coefficient $\widetilde{C}(\rho)$. -/
def piuCtilde (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (2 * deriv H ρ + ρ * deriv (deriv H) ρ) / deriv H ρ +
    ρ * deriv H ρ * (deriv (deriv a) (H ρ) / deriv a (H ρ))

/-- Hamilton–Jacobi nonlinear wave-speed correction coefficient $C(\rho)$. -/
def piuC (γ : ℝ) (a H : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  piuCtilde a H ρ + ρ * (deriv (piuPressure γ) ρ / piuPressure γ ρ)

/-- **Theorem 4.5(i) (`\label{TheoremAwRascle2}`, Integrating-factor diffusion identity)**:
Whenever $M(\rho) \ne 0$, $B(\rho) \ne 0$, $\rho \ne 0$, and $M'(\rho) / M(\rho) =
-\mu(\rho) / (\rho B(\rho))$, the non-conservative diffusion operator rewrites in conservative
integrating-factor form:
$-(B'(\rho) - \mu(\rho)/\rho) \partial_x v \partial_x \rho - B(\rho) \partial_x^2 v =
  -M(\rho)^{-1} \partial_x(M(\rho) B(\rho) \partial_x v)$. -/
theorem theoremAwRascle2_integrating_factor {γ : ℝ} {a H M : ℝ → ℝ}
    {ρ v vx : ℝ → ℝ} {x : ℝ}
    (hM : DifferentiableAt ℝ M (ρ x))
    (hB : DifferentiableAt ℝ (piuEquilB γ a H) (ρ x))
    (hρx : DifferentiableAt ℝ ρ x)
    (hvx : DifferentiableAt ℝ vx x)
    (hM_ode : deriv M (ρ x) =
      -(piuMu γ a H (ρ x) / (ρ x * piuEquilB γ a H (ρ x))) * M (ρ x))
    (hM_ne : M (ρ x) ≠ 0) (hB_ne : piuEquilB γ a H (ρ x) ≠ 0) (hρ_ne : ρ x ≠ 0)
    (hvx_eq : ∀ y, vx y = deriv v y) :
    -(deriv (piuEquilB γ a H) (ρ x) - piuMu γ a H (ρ x) / ρ x) * deriv v x * deriv ρ x -
        piuEquilB γ a H (ρ x) * deriv (deriv v) x =
      -(M (ρ x))⁻¹ * deriv (fun y ↦ M (ρ y) * piuEquilB γ a H (ρ y) * deriv v y) x := by
  have hMx : HasDerivAt (fun y ↦ M (ρ y)) (deriv M (ρ x) * deriv ρ x) x :=
    hM.hasDerivAt.comp x hρx.hasDerivAt
  have hBx : HasDerivAt (fun y ↦ piuEquilB γ a H (ρ y))
      (deriv (piuEquilB γ a H) (ρ x) * deriv ρ x) x :=
    hB.hasDerivAt.comp x hρx.hasDerivAt
  have hvx_eq' : deriv v = vx := funext fun y ↦ (hvx_eq y).symm
  have hprod : HasDerivAt (fun y ↦ (M (ρ y) * piuEquilB γ a H (ρ y)) * vx y)
      ((deriv M (ρ x) * deriv ρ x * piuEquilB γ a H (ρ x) +
          M (ρ x) * (deriv (piuEquilB γ a H) (ρ x) * deriv ρ x)) * vx x +
        (M (ρ x) * piuEquilB γ a H (ρ x)) * deriv vx x) x :=
    (hMx.mul hBx).mul hvx.hasDerivAt
  have hfun_eq : (fun y ↦ M (ρ y) * piuEquilB γ a H (ρ y) * deriv v y) =
      fun y ↦ (M (ρ y) * piuEquilB γ a H (ρ y)) * vx y := by
    ext y; rw [hvx_eq y]
  rw [hfun_eq, hprod.deriv, hvx_eq', hM_ode]
  field_simp [hM_ne, hB_ne, hρ_ne]
  ring

/-- **Theorem 4.5(ii) (`\label{TheoremAwRascle2}`, Viscous Hamilton–Jacobi
$\mathcal{O}(\varepsilon)$ algebra)**:
Combining the relaxation source expansion $a'(h) P(\rho) (h - H(\rho)) / \varepsilon$ with the
convective expansion $(v - a(h) P'(\rho) \rho) \partial_x v$ via $q(\rho) = B(\rho) + \mu(\rho)$
and $v = v^{\mathrm{eq}} - \varepsilon \mu(\rho) \alpha + \mathcal{O}(\varepsilon^2)$ yields the
exact $\mathcal{O}(\varepsilon)$ coefficient
$\mu(\rho) [C(\rho) v_x^2 - (B'(\rho) - \mu(\rho)/\rho) v_x \rho_x - B(\rho) v_{xx}]$. -/
theorem theoremAwRascle2_viscous_hj_identity {γ : ℝ} {a H : ℝ → ℝ}
    {ρ vx vxx ρx : ℝ}
    (ha : DifferentiableAt ℝ a (H ρ)) (hH : DifferentiableAt ℝ H ρ) (hρ : 0 < ρ)
    (ha' : deriv a (H ρ) ≠ 0) (hH' : deriv H ρ ≠ 0) (hP : piuPressure γ ρ ≠ 0)
    (hq' : deriv (piuSmallQ γ a H) ρ =
      deriv (piuEquilB γ a H) ρ + deriv (piuMu γ a H) ρ) :
    let μ := piuMu γ a H ρ
    let q := piuSmallQ γ a H ρ
    let B := piuEquilB γ a H ρ
    let C := piuC γ a H ρ
    let φ := deriv a (H ρ) * deriv H ρ * deriv (piuPressure γ) ρ * ρ ^ 2
    let src_eps := μ * (piuCtilde a H ρ * vx ^ 2 + deriv (piuMu γ a H) ρ * ρx * vx + μ * vxx -
      (deriv (piuSmallQ γ a H) ρ - μ / ρ) * vx * ρx - q * vxx)
    src_eps + φ * vx ^ 2 =
      μ * (C * vx ^ 2 - (deriv (piuEquilB γ a H) ρ - μ / ρ) * vx * ρx - B * vxx) := by
  dsimp only
  have hqBμ : piuSmallQ γ a H ρ = piuEquilB γ a H ρ + piuMu γ a H ρ :=
    piuSmallQ_eq_equilB_add_mu ha hH hρ
  have hμ_ne : piuMu γ a H ρ ≠ 0 := by
    rw [piuMu]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hH') hP) hρ.ne'
  have hφ_div : deriv a (H ρ) * deriv H ρ * deriv (piuPressure γ) ρ * ρ ^ 2 =
      piuMu γ a H ρ * (ρ * (deriv (piuPressure γ) ρ / piuPressure γ ρ)) := by
    rw [piuMu]
    field_simp [hP]
  rw [piuC, hφ_div, hqBμ, hq']
  ring

/-- **Corollary 4.6 (`\label{CorollaryStable}`, Stabilizing diffusive effect)**:
When $\gamma > 0$, $\rho > 0$, and $\partial_\rho(a \circ H)(\rho) < 0$, we have $\mu(\rho) < 0$,
so both Theorem 4.2 and Theorem 4.5 add positive parabolic diffusion to the velocity equation. -/
theorem corollaryStable {γ : ℝ} {a H : ℝ → ℝ} {ρ : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hdec : deriv a (H ρ) * deriv H ρ < 0) :
    piuMu γ a H ρ < 0 :=
  piuMu_neg_of_deriv_comp_neg hγ hρ hdec

/-- First Hamilton–Jacobi characteristic speed
$\lambda_1^{\mathrm{HJ}}(\rho, v, \alpha, \varepsilon) =
v - q(\rho) - \varepsilon \mu(\rho) C(\rho) \alpha$. -/
def piuHJLambda1 (γ : ℝ) (a H : ℝ → ℝ) (ρ v α ε : ℝ) : ℝ :=
  v - piuSmallQ γ a H ρ - ε * piuMu γ a H ρ * piuC γ a H ρ * α

/-- Second Hamilton–Jacobi characteristic speed
$\lambda_2^{\mathrm{HJ}}(\rho, v, \alpha, \varepsilon) =
v - q(\rho) - 2 \varepsilon \mu(\rho) C(\rho) \alpha$. -/
def piuHJLambda2 (γ : ℝ) (a H : ℝ → ℝ) (ρ v α ε : ℝ) : ℝ :=
  v - piuSmallQ γ a H ρ - 2 * ε * piuMu γ a H ρ * piuC γ a H ρ * α

/-- Hamilton–Jacobi $3 \times 3$ Jacobian matrix $A^{\mathrm{HJ}}(\rho, v, \alpha)$. -/
def piuHJJacobian (γ : ℝ) (a H : ℝ → ℝ) (ρ v α ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![v, ρ, 0;
     0, piuHJLambda1 γ a H ρ v α ε, 0;
     -α * deriv (piuSmallQ γ a H) ρ -
       ε * deriv (fun r ↦ piuMu γ a H r * piuC γ a H r) ρ * α ^ 2,
     α,
     piuHJLambda2 γ a H ρ v α ε]

/-- Eigenvalues of $A^{\mathrm{HJ}}(\rho, v, \alpha)$: $(0, 0, 1)^T$ is an eigenvector with
eigenvalue $\lambda_2^{\mathrm{HJ}}$ (`piuHJLambda2`), and the diagonal entries of the upper-left
$2 \times 2$ block are $v$ (`piuLambdaV`) and $\lambda_1^{\mathrm{HJ}}$ (`piuHJLambda1`). -/
theorem piuHJJacobian_eigenstructure (γ : ℝ) (a H : ℝ → ℝ) (ρ v α ε : ℝ) :
    Matrix.mulVec (piuHJJacobian γ a H ρ v α ε) ![0, 0, 1] =
      piuHJLambda2 γ a H ρ v α ε • ![0, 0, 1] ∧
      piuHJJacobian γ a H ρ v α ε 0 0 = piuLambdaV v ∧
      piuHJJacobian γ a H ρ v α ε 1 1 = piuHJLambda1 γ a H ρ v α ε ∧
      piuHJJacobian γ a H ρ v α ε 2 2 = piuHJLambda2 γ a H ρ v α ε := by
  refine ⟨?_, rfl, rfl, rfl⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, piuHJJacobian]

/-- **Hamilton–Jacobi wave-speed shift sign (`\eqref{ImportantCondition}`)**:
$\lambda_1^{\mathrm{HJ}}(\rho, v, \alpha, \varepsilon) - \lambda_1^{\mathrm{eq}}(\rho, v) =
  -\varepsilon \mu(\rho) C(\rho) \alpha$, so for $\varepsilon > 0$ and $\mu(\rho) C(\rho) < 0$,
the shift $\lambda_1^{\mathrm{HJ}} - \lambda_1^{\mathrm{eq}}$ has the exact same sign as
$\alpha = \partial_x v^{\mathrm{eq}}$. -/
theorem piuHJ_speed_diff_sign {γ : ℝ} {a H : ℝ → ℝ} {ρ v α ε : ℝ}
    (hε : 0 < ε) (hμC : piuMu γ a H ρ * piuC γ a H ρ < 0) :
    piuHJLambda1 γ a H ρ v α ε - piuLambda1Eq γ a H ρ v =
      -ε * (piuMu γ a H ρ * piuC γ a H ρ) * α ∧
      (0 < α → piuLambda1Eq γ a H ρ v < piuHJLambda1 γ a H ρ v α ε) ∧
      (α < 0 → piuHJLambda1 γ a H ρ v α ε < piuLambda1Eq γ a H ρ v) := by
  have hdiff : piuHJLambda1 γ a H ρ v α ε - piuLambda1Eq γ a H ρ v =
      -ε * (piuMu γ a H ρ * piuC γ a H ρ) * α := by
    rw [piuHJLambda1, piuLambda1Eq]; ring
  have hpos : 0 < -ε * (piuMu γ a H ρ * piuC γ a H ρ) := by nlinarith
  refine ⟨hdiff, fun hα ↦ ?_, fun hα ↦ ?_⟩ <;> nlinarith

/-- **Corollary 4.7 (`\label{CorollaryCpos}`, Hamilton–Jacobi correction in light traffic)**:
If as $\rho \searrow 0^+$:
1. $a'(H(\rho)) \to a'(H_0) \ne 0$, $H(\rho) \to H_0$, and $a''$ is continuous at $H_0$;
2. $\rho H'(\rho) \to 0$;
3. $\rho (P'(\rho) / P(\rho)) + \rho (H''(\rho) / H'(\rho)) \to L > -2$,
then $C(\rho) \to 2 + L > 0$ as $\rho \searrow 0^+$, so there exists $\rho^* > 0$ such that
$C(\rho) > 0$ for all $\rho \in (0, \rho^*)$. In particular, for the power-law pressure
$P(\rho) = \rho^\gamma / \gamma$ ($\gamma > 0$), $\rho P'(\rho) / P(\rho) = \gamma$, so
$\lim_{\rho \searrow 0^+} \rho H''(\rho) / H'(\rho) > -\gamma - 2$ implies $C(\rho) > 0$ near
vacuum. -/
theorem corollaryCpos {γ H₀ L : ℝ} {a H : ℝ → ℝ}
    (hH_lim : Tendsto H (nhdsWithin 0 (Ioi 0)) (𝓝 H₀))
    (ha'_lim : Tendsto (fun ρ ↦ deriv a (H ρ)) (nhdsWithin 0 (Ioi 0)) (𝓝 (deriv a H₀)))
    (ha'_ne : deriv a H₀ ≠ 0)
    (ha''_cont : ContinuousAt (deriv (deriv a)) H₀)
    (hH'_ne : ∀ᶠ ρ in nhdsWithin 0 (Ioi 0), deriv H ρ ≠ 0)
    (hρH'_lim : Tendsto (fun ρ ↦ ρ * deriv H ρ) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (hL_lim : Tendsto (fun ρ ↦ ρ * (deriv (piuPressure γ) ρ / piuPressure γ ρ) +
      ρ * (deriv (deriv H) ρ / deriv H ρ)) (nhdsWithin 0 (Ioi 0)) (𝓝 L))
    (hL : -2 < L) :
    Tendsto (piuC γ a H) (nhdsWithin 0 (Ioi 0)) (𝓝 (2 + L)) ∧
      ∃ ρ_star > 0, ∀ ρ ∈ Ioo 0 ρ_star, 0 < piuC γ a H ρ := by
  have ha''_lim : Tendsto (fun ρ ↦ deriv (deriv a) (H ρ)) (nhdsWithin 0 (Ioi 0))
      (𝓝 (deriv (deriv a) H₀)) :=
    ha''_cont.tendsto.comp hH_lim
  have hquot_lim : Tendsto (fun ρ ↦ deriv (deriv a) (H ρ) / deriv a (H ρ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (deriv (deriv a) H₀ / deriv a H₀)) :=
    ha''_lim.div ha'_lim ha'_ne
  have hprod_lim : Tendsto (fun ρ ↦ ρ * deriv H ρ * (deriv (deriv a) (H ρ) / deriv a (H ρ)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa using hρH'_lim.mul hquot_lim
  have hC_ev : piuC γ a H =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ρ ↦ 2 + (ρ * (deriv (piuPressure γ) ρ / piuPressure γ ρ) +
        ρ * (deriv (deriv H) ρ / deriv H ρ)) +
        ρ * deriv H ρ * (deriv (deriv a) (H ρ) / deriv a (H ρ)) := by
    filter_upwards [hH'_ne] with ρ hH'
    simp only [piuC, piuCtilde]
    field_simp [hH']
    ring
  have hC_lim : Tendsto (piuC γ a H) (nhdsWithin 0 (Ioi 0)) (𝓝 (2 + L)) := by
    have hsum := ((tendsto_const_nhds (x := (2 : ℝ))).add hL_lim).add hprod_lim
    rw [add_zero] at hsum
    exact hsum.congr' hC_ev.symm
  refine ⟨hC_lim, ?_⟩
  have hev_pos : ∀ᶠ ρ in nhdsWithin 0 (Ioi 0), 0 < piuC γ a H ρ :=
    hC_lim.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_pos
  refine ⟨δ, hδ_pos, fun ρ hρ ↦ hδ ?_ hρ.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ.1]
  exact hρ.2

end SecondOrderAndHamiltonJacobi

end Papers.arxiv_2609_15934
