module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_29554.FullVAndCostate
public import Papers.arxiv_2606_29554.OptimizerKernels
public import Papers.arxiv_2606_29554.SecondOrderTransport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backward-Sensitivity Costate Duality and Frozen-$P$ Specialization

Formalization of Appendix A.9 (`app:costate`) and its reduction to the frozen-$P$ second-order
transport coefficient (`prop:second-order-transport`, `eq:second-order-word`) of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.hadamardLinear`,
  `Papers.arxiv_2606_29554.frozenDispGen`,
  `Papers.arxiv_2606_29554.tangentGradGen`,
  `Papers.arxiv_2606_29554.tangentMomGen`,
  `Papers.arxiv_2606_29554.tangentSecondMomGen`,
  `Papers.arxiv_2606_29554.tangentDispGen`,
  `Papers.arxiv_2606_29554.costateMuUnscaledGen`,
  `Papers.arxiv_2606_29554.costateMuGen`,
  `Papers.arxiv_2606_29554.costateOmegaGen`,
  `Papers.arxiv_2606_29554.costateNuGen`,
  `Papers.arxiv_2606_29554.costateAlphaGen`, and
  `Papers.arxiv_2606_29554.costate_adjoint_duality_gen`: Operator-parameterized forward
  tangent and backward-sensitivity costate recursions over step-indexed linear operators
  `(R_op, S_op)` and general discrete adjoint identity (`appendix/A_proofs.tex:247-255`).
- `Papers.arxiv_2606_29554.costateMu`, `Papers.arxiv_2606_29554.costateOmega`,
  `Papers.arxiv_2606_29554.costateNu`, `Papers.arxiv_2606_29554.costateAlpha`, and
  `Papers.arxiv_2606_29554.costate_adjoint_duality`: Instantiation of the generalized costate
  duality to full-$v$ AdamW (`hadamardLinear (adamWPrecondVec ...)` and
  `hadamardLinear (adamWPrecondDerivVec ... ⊙ m_t^0)`).
- `Papers.arxiv_2606_29554.frozenAdamWMom_eq`,
  `Papers.arxiv_2606_29554.frozenP_prefix_disp_eq`,
  `Papers.arxiv_2606_29554.costate_reduces_to_frozenP`, and
  `Papers.arxiv_2606_29554.tangentDispGen_frozenP_eq`: Reduction of the generalized costate
  sweep directly to `SecondOrderTransport.frozenPSecondCoeff` (`appendix/A_proofs.tex:257`)
  for any self-adjoint `P_0`, replacing `R_t` by `P_0 / (1 - \beta_1^{s+t})` and setting
  `S_t = 0, \lambda = 0`.
- `Papers.arxiv_2606_29554.fullV_costate_nonvacuous_witness` and
  `Papers.arxiv_2606_29554.costate_reduces_to_frozenP_nonvacuous`: Non-vacuous witnesses for
  full-$v$ costate duality (`d = 1`, `K = 2`) and the frozen-$P$ reduction (`d = 2`, `K = 2`,
  non-diagonal self-adjoint `P_0`).

## Source correspondence

- `sections/04_second_order.tex`: ,
   (bridge to full AdamW, lines 47–52).
- `appendix/A_proofs.tex`:  (`lines 244-258`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Finset

section GeneralizedCostateDuality

variable {Domain : Type*} {d : ℕ}

/-- Linear operator on `EuclideanSpace ℝ (Fin d)` given by Hadamard multiplication with `c`. -/
noncomputable def hadamardLinear (c : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := hadamardProd c
  map_add' := hadamardProd_add_right c
  map_smul' := fun a x => hadamardProd_smul_right a c x

@[simp]
theorem hadamardLinear_apply (c x : EuclideanSpace ℝ (Fin d)) :
    hadamardLinear c x = hadamardProd c x := by rfl

theorem hadamardLinear_selfAdjoint (c x y : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (hadamardLinear c x) y =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (hadamardLinear c y) :=
  inner_hadamardProd_left c x y

/-- Generalized frozen-gradient parameter displacement `x_t` with `x_0 = 0` under step-indexed
linear preconditioners `R_op` (`appendix/A_proofs.tex:220, 257`). -/
noncomputable def frozenDispGen
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (β₁ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if t < K then
      frozenDispGen R_op g β₁ lam θ₀ m₀ w t -
        R_op t (frozenAdamWMom g β₁ m₀ w (t + 1)) - lam • θ₀
    else frozenDispGen R_op g β₁ lam θ₀ m₀ w t

@[simp]
theorem frozenDispGen_zero
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (β₁ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    frozenDispGen R_op g β₁ lam θ₀ m₀ w 0 = 0 := by
  simp [frozenDispGen]

theorem frozenDispGen_step
    {R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {g : Domain → EuclideanSpace ℝ (Fin d)}
    {β₁ lam : ℝ} {θ₀ m₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    frozenDispGen R_op g β₁ lam θ₀ m₀ w (t + 1) =
      frozenDispGen R_op g β₁ lam θ₀ m₀ w t -
        R_op t (frozenAdamWMom g β₁ m₀ w (t + 1)) - lam • θ₀ := by
  simp [frozenDispGen, ht]

/-- Generalized first-order gradient tangent `\dot{g}_{t+1} = H_{w_t} x_t`. -/
noncomputable def tangentGradGen
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : Fin K) : EuclideanSpace ℝ (Fin d) :=
  H (w t) (frozenDispGen R_op g β₁ lam θ₀ m₀ w t.1)

/-- Generalized first-moment tangent `\dot{m}_t` with `\dot{m}_0 = 0`. -/
noncomputable def tangentMomGen
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if ht : t < K then
      β₁ • tangentMomGen R_op g H β₁ lam θ₀ m₀ w t +
        (1 - β₁) • tangentGradGen R_op g H β₁ lam θ₀ m₀ w ⟨t, ht⟩
    else tangentMomGen R_op g H β₁ lam θ₀ m₀ w t

/-- Generalized second-moment tangent `\dot{v}_t` with `\dot{v}_0 = 0`. -/
noncomputable def tangentSecondMomGen
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ β₂ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if ht : t < K then
      β₂ • tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w t +
        (2 * (1 - β₂)) • hadamardProd (g (w ⟨t, ht⟩))
          (tangentGradGen R_op g H β₁ lam θ₀ m₀ w ⟨t, ht⟩)
    else tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w t

/-- Generalized second-order live residual coefficient `z_t` with `z_0 = 0` under step
operators `(R_op, S_op)` (`appendix/A_proofs.tex:235-236, 257`). -/
noncomputable def tangentDispGen
    (R_op S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ β₂ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if t < K then
      tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w t -
        R_op t (tangentMomGen R_op g H β₁ lam θ₀ m₀ w (t + 1)) -
        S_op t (tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w (t + 1))
    else tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w t

@[simp]
theorem tangentMomGen_zero
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    tangentMomGen R_op g H β₁ lam θ₀ m₀ w 0 = 0 := by
  simp [tangentMomGen]

@[simp]
theorem tangentSecondMomGen_zero
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ β₂ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w 0 = 0 := by
  simp [tangentSecondMomGen]

@[simp]
theorem tangentDispGen_zero
    (R_op S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ β₂ lam : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w 0 = 0 := by
  simp [tangentDispGen]

theorem tangentMomGen_step
    {R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {g : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {β₁ lam : ℝ} {θ₀ m₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    tangentMomGen R_op g H β₁ lam θ₀ m₀ w (t + 1) =
      β₁ • tangentMomGen R_op g H β₁ lam θ₀ m₀ w t +
        (1 - β₁) • tangentGradGen R_op g H β₁ lam θ₀ m₀ w ⟨t, ht⟩ := by
  simp [tangentMomGen, ht]

theorem tangentSecondMomGen_step
    {R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {g : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {β₁ β₂ lam : ℝ} {θ₀ m₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w (t + 1) =
      β₂ • tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w t +
        (2 * (1 - β₂)) • hadamardProd (g (w ⟨t, ht⟩))
          (tangentGradGen R_op g H β₁ lam θ₀ m₀ w ⟨t, ht⟩) := by
  simp [tangentSecondMomGen, ht]

theorem tangentDispGen_step
    {R_op S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {g : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {β₁ β₂ lam : ℝ} {θ₀ m₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w (t + 1) =
      tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w t -
        R_op t (tangentMomGen R_op g H β₁ lam θ₀ m₀ w (t + 1)) -
        S_op t (tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w (t + 1)) := by
  simp [tangentDispGen, ht]

/-- Unscaled generalized backward costate `\tilde{\mu}_t` under step preconditioners `R_op`
(`appendix/A_proofs.tex:248`). -/
noncomputable def costateMuUnscaledGen
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (gE : EuclideanSpace ℝ (Fin d)) (K t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.Ico t K, (β₁ ^ (j - t)) • R_op j gE

/-- Generalized backward first-moment costate `\mu_t = (1 - \beta_1) \tilde{\mu}_t`
(`appendix/A_proofs.tex:248`). -/
noncomputable def costateMuGen
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (gE : EuclideanSpace ℝ (Fin d)) (K t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 - β₁) • costateMuUnscaledGen R_op β₁ gE K t

/-- Generalized backward preconditioner-derivative source `\omega_u = S_u g_E`
(`appendix/A_proofs.tex:249`). -/
noncomputable def costateOmegaGen
    (S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (gE : EuclideanSpace ℝ (Fin d)) {K : ℕ} (u : Fin K) : EuclideanSpace ℝ (Fin d) :=
  S_op u.1 gE

/-- Generalized backward second-moment costate `\nu_t` under step operators `S_op`
(`appendix/A_proofs.tex:250`). -/
noncomputable def costateNuGen
    (S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₂ : ℝ) (gE : EuclideanSpace ℝ (Fin d)) (K t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.Ico t K, (β₂ ^ (j - t)) • S_op j gE

/-- Generalized total backward gradient costate
`\alpha_u = \mu_u + 2(1 - \beta_2) g_{w_u} \odot \nu_u` (`appendix/A_proofs.tex:251`). -/
noncomputable def costateAlphaGen
    (R_op S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ) (gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (u : Fin K) : EuclideanSpace ℝ (Fin d) :=
  costateMuGen R_op β₁ gE K u.1 +
    (2 * (1 - β₂)) • hadamardProd (g (w u)) (costateNuGen S_op β₂ gE K u.1)

@[simp]
theorem costateMuUnscaledGen_end
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (gE : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    costateMuUnscaledGen R_op β₁ gE K K = 0 := by simp [costateMuUnscaledGen]

@[simp]
theorem costateMuGen_end
    (R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ : ℝ) (gE : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    costateMuGen R_op β₁ gE K K = 0 := by simp [costateMuGen]

@[simp]
theorem costateNuGen_end
    (S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₂ : ℝ) (gE : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    costateNuGen S_op β₂ gE K K = 0 := by simp [costateNuGen]

theorem costateMuUnscaledGen_step
    {R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {β₁ : ℝ} {gE : EuclideanSpace ℝ (Fin d)} {K t : ℕ} (ht : t < K) :
    costateMuUnscaledGen R_op β₁ gE K t =
      R_op t gE + β₁ • costateMuUnscaledGen R_op β₁ gE K (t + 1) := by
  unfold costateMuUnscaledGen
  rw [Finset.sum_eq_sum_Ico_succ_bot ht, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj => ?_
  rw [show j - t = (j - (t + 1)) + 1 by have := (Finset.mem_Ico.mp hj).1; omega,
    pow_succ', smul_smul]

theorem costateMuGen_step
    {R_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {β₁ : ℝ} {gE : EuclideanSpace ℝ (Fin d)} {K t : ℕ} (ht : t < K) :
    costateMuGen R_op β₁ gE K t =
      (1 - β₁) • R_op t gE + β₁ • costateMuGen R_op β₁ gE K (t + 1) := by
  unfold costateMuGen
  rw [costateMuUnscaledGen_step ht, smul_add, smul_smul, smul_smul, mul_comm (1 - β₁) β₁]

theorem costateNuGen_step
    {S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {β₂ : ℝ} {gE : EuclideanSpace ℝ (Fin d)} {K t : ℕ} (ht : t < K) :
    costateNuGen S_op β₂ gE K t =
      costateOmegaGen S_op gE ⟨t, ht⟩ + β₂ • costateNuGen S_op β₂ gE K (t + 1) := by
  unfold costateNuGen costateOmegaGen
  rw [Finset.sum_eq_sum_Ico_succ_bot ht, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj => ?_
  rw [show j - t = (j - (t + 1)) + 1 by have := (Finset.mem_Ico.mp hj).1; omega,
    pow_succ', smul_smul]

/-- **Generalized discrete adjoint duality identity** (`appendix/A_proofs.tex:255, 257`):
For any self-adjoint step operators `R_op t` and `S_op t` (`t < K`), the generalized forward
tangent readout `\langle g_E, z_K(w) \rangle` equals the negative inner product of the
backward costates `\alpha_u` with the frozen-trajectory gradient perturbations `H_{w_u} x_u`. -/
theorem costate_adjoint_duality_gen
    (R_op S_op : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (β₁ β₂ lam : ℝ) (θ₀ m₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain)
    (hR_adj : ∀ t < K, ∀ x y : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (R_op t x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (R_op t y))
    (hS_adj : ∀ t < K, ∀ x y : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (S_op t x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (S_op t y)) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w K) =
      -∑ u : Fin K,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (costateAlphaGen R_op S_op g β₁ β₂ gE w u)
          (H (w u) (frozenDispGen R_op g β₁ lam θ₀ m₀ w u.1)) := by
  let z := tangentDispGen R_op S_op g H β₁ β₂ lam θ₀ m₀ w
  let dm := tangentMomGen R_op g H β₁ lam θ₀ m₀ w
  let dv := tangentSecondMomGen R_op g H β₁ β₂ lam θ₀ m₀ w
  let μtilde := costateMuUnscaledGen R_op β₁ gE K
  let ν := costateNuGen S_op β₂ gE K
  have htel : ∀ t ≤ K,
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (z t) -
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (β₁ • μtilde t) (dm t) -
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (β₂ • ν t) (dv t) =
      -∑ u ∈ Finset.range t,
        if hu : u < K then
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _
            (costateAlphaGen R_op S_op g β₁ β₂ gE w ⟨u, hu⟩)
            (H (w ⟨u, hu⟩) (frozenDispGen R_op g β₁ lam θ₀ m₀ w u))
        else 0 := by
    intro t htK
    induction t with
    | zero => simp [z, dm, dv]
    | succ t ih =>
      have ht : t < K := Nat.lt_of_succ_le htK
      rw [Finset.sum_range_succ]; simp only [ht, dite_true]; rw [neg_add, ← ih ht.le]
      let dg_t := tangentGradGen R_op g H β₁ lam θ₀ m₀ w ⟨t, ht⟩
      have hz_step : z (t + 1) = z t - R_op t (dm (t + 1)) - S_op t (dv (t + 1)) :=
        tangentDispGen_step ht
      have hdm_step : dm (t + 1) = β₁ • dm t + (1 - β₁) • dg_t := tangentMomGen_step ht
      have hdv_step : dv (t + 1) = β₂ • dv t +
          (2 * (1 - β₂)) • hadamardProd (g (w ⟨t, ht⟩)) dg_t := tangentSecondMomGen_step ht
      have hμ_step : μtilde t = R_op t gE + β₁ • μtilde (t + 1) :=
        costateMuUnscaledGen_step ht
      have hν_step : ν t = S_op t gE + β₂ • ν (t + 1) := costateNuGen_step ht
      have h1 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (R_op t (dm (t + 1))) =
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (R_op t gE) (dm (t + 1)) := by
        rw [real_inner_comm, hR_adj t ht, real_inner_comm]
      have h2 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (S_op t (dv (t + 1))) =
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (S_op t gE) (dv (t + 1)) := by
        rw [real_inner_comm, hS_adj t ht, real_inner_comm]
      have h3 : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (ν t)
            (hadamardProd (g (w ⟨t, ht⟩)) dg_t) =
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (hadamardProd (g (w ⟨t, ht⟩)) (ν t)) dg_t := by
        rw [inner_hadamardProd_left]
      rw [hz_step, inner_sub_right, inner_sub_right, h1, h2]
      have hcomb :
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (z t) -
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (R_op t gE) (dm (t + 1)) -
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (S_op t gE) (dv (t + 1)) -
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (β₁ • μtilde (t + 1)) (dm (t + 1)) -
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (β₂ • ν (t + 1)) (dv (t + 1)) =
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (z t) -
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (μtilde t) (dm (t + 1)) -
            @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (ν t) (dv (t + 1)) := by
        rw [hμ_step, hν_step, inner_add_left, inner_add_left]; ring
      rw [hcomb, hdm_step, hdv_step, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left, h3]
      have hα : costateAlphaGen R_op S_op g β₁ β₂ gE w ⟨t, ht⟩ =
          (1 - β₁) • μtilde t + (2 * (1 - β₂)) • hadamardProd (g (w ⟨t, ht⟩)) (ν t) := rfl
      have hdg_def : dg_t = H (w ⟨t, ht⟩) (frozenDispGen R_op g β₁ lam θ₀ m₀ w t) := rfl
      rw [hα, ← hdg_def, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]; ring
  have hK := htel K le_rfl
  simp only [μtilde, ν, costateMuUnscaledGen_end, costateNuGen_end, smul_zero, inner_zero_left,
    sub_zero] at hK
  rw [hK, ← Fin.sum_univ_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun u _ => by simp only [u.2, dite_true]

end GeneralizedCostateDuality

section CostateDuality

variable {Domain : Type*} {d : ℕ}

private noncomputable def fullVRop (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  hadamardLinear (adamWPrecondVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1)))

private noncomputable def fullVSop (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  hadamardLinear
    (hadamardProd
      (adamWPrecondDerivVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1)))
      (frozenAdamWMom g β₁ m₀ w (t + 1)))

private lemma frozenDispGen_fullV_eq (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) {t : ℕ} (htK : t ≤ K) :
    frozenDispGen (fullVRop g s β₁ β₂ ε v₀ w) g β₁ lam θ₀ m₀ w t =
      frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < K := Nat.lt_of_succ_le htK
    rw [frozenDispGen_step ht, frozenAdamWDisp_step ht, ih ht.le]
    simp [fullVRop]

private lemma tangentMomGen_fullV_eq (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) {t : ℕ} (htK : t ≤ K) :
    tangentMomGen (fullVRop g s β₁ β₂ ε v₀ w) g H β₁ lam θ₀ m₀ w t =
      fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < K := Nat.lt_of_succ_le htK
    rw [tangentMomGen_step ht, fullVTangentMom_step ht, ih ht.le]
    simp [tangentGradGen, fullVTangentGrad_apply, frozenDispGen_fullV_eq _ _ _ _ _ _ _ _ _ _ ht.le]

private lemma tangentSecondMomGen_fullV_eq (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) {t : ℕ} (htK : t ≤ K) :
    tangentSecondMomGen (fullVRop g s β₁ β₂ ε v₀ w) g H β₁ β₂ lam θ₀ m₀ w t =
      fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < K := Nat.lt_of_succ_le htK
    rw [tangentSecondMomGen_step ht, fullVTangentSecondMom_step ht, ih ht.le]
    simp [tangentGradGen, fullVTangentGrad_apply, frozenDispGen_fullV_eq _ _ _ _ _ _ _ _ _ _ ht.le]

private lemma tangentDispGen_fullV_eq (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) {t : ℕ} (htK : t ≤ K) :
    tangentDispGen (fullVRop g s β₁ β₂ ε v₀ w) (fullVSop g s β₁ β₂ ε m₀ v₀ w)
        g H β₁ β₂ lam θ₀ m₀ w t =
      fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < K := Nat.lt_of_succ_le htK
    rw [tangentDispGen_step ht, fullVTangentDisp_step ht, ih ht.le,
      tangentMomGen_fullV_eq _ _ _ _ _ _ _ _ _ _ _ htK,
      tangentSecondMomGen_fullV_eq _ _ _ _ _ _ _ _ _ _ _ htK]
    simp only [fullVRop, fullVSop, hadamardLinear_apply]
    congr 1
    ext i; simp; ring

/-- Unscaled backward-sensitivity costate `\tilde{\mu}_t` (`t \le K`) with `\tilde{\mu}_K = 0` and
`\tilde{\mu}_t = R_{t+1}(v_{t+1}^0) \odot g_E + \beta_1 \tilde{\mu}_{t+1}`, satisfying
`\mu_t = (1 - \beta_1) \tilde{\mu}_t` (`appendix/A_proofs.tex:248`). -/
noncomputable def costateMuUnscaled (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  costateMuUnscaledGen (fullVRop g s β₁ β₂ ε v₀ w) β₁ gE K t

/-- Backward-sensitivity first-moment costate `\mu_t` (`0`-indexed `t \le K`, corresponding to
paper `\mu_{t+1}` with `\mu_{K+1} = 0`; `appendix/A_proofs.tex:248`). -/
noncomputable def costateMu (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  costateMuGen (fullVRop g s β₁ β₂ ε v₀ w) β₁ gE K t

/-- Backward-sensitivity preconditioner-derivative source `\omega_u` (`0`-indexed `u : Fin K`,
corresponding to paper `\omega_{u+1}`; `appendix/A_proofs.tex:249`). -/
noncomputable def costateOmega (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (m₀ v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (u : Fin K) : EuclideanSpace ℝ (Fin d) :=
  costateOmegaGen (fullVSop g s β₁ β₂ ε m₀ v₀ w) gE u

/-- Backward-sensitivity second-moment costate `\nu_t` (`0`-indexed `t \le K`, corresponding to
paper `\nu_{t+1}` with `\nu_{K+1} = 0`; `appendix/A_proofs.tex:250`). -/
noncomputable def costateNu (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (m₀ v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  costateNuGen (fullVSop g s β₁ β₂ ε m₀ v₀ w) β₂ gE K t

/-- Total backward-sensitivity gradient costate
`\alpha_u = \mu_u + 2(1 - \beta_2) g_{w_u} \odot \nu_u`
(`0`-indexed `u : Fin K`, corresponding to paper `\alpha_{u+1}`; `appendix/A_proofs.tex:251`). -/
noncomputable def costateAlpha (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (m₀ v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (u : Fin K) : EuclideanSpace ℝ (Fin d) :=
  costateAlphaGen (fullVRop g s β₁ β₂ ε v₀ w) (fullVSop g s β₁ β₂ ε m₀ v₀ w)
    g β₁ β₂ gE w u

@[simp]
theorem costateMuUnscaled_end (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    costateMuUnscaled g s β₁ β₂ ε v₀ gE w K = 0 := by
  simp [costateMuUnscaled]

@[simp]
theorem costateMu_end (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    costateMu g s β₁ β₂ ε v₀ gE w K = 0 := by
  simp [costateMu]

@[simp]
theorem costateNu_end (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε : ℝ) (m₀ v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    costateNu g s β₁ β₂ ε m₀ v₀ gE w K = 0 := by
  simp [costateNu]

theorem costateMuUnscaled_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε : ℝ} {v₀ gE : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    costateMuUnscaled g s β₁ β₂ ε v₀ gE w t =
      hadamardProd (adamWPrecondVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1))) gE +
        β₁ • costateMuUnscaled g s β₁ β₂ ε v₀ gE w (t + 1) := by
  simpa [costateMuUnscaled, fullVRop] using
    costateMuUnscaledGen_step (R_op := fullVRop g s β₁ β₂ ε v₀ w) (β₁ := β₁) (gE := gE) ht

/-- Backward recurrence for `\mu_t` (`appendix/A_proofs.tex:248`):
`\mu_t = (1 - \beta_1)(R_{t+1}(v_{t+1}^0) \odot g_E) + \beta_1 \mu_{t+1}`. -/
theorem costateMu_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε : ℝ} {v₀ gE : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    costateMu g s β₁ β₂ ε v₀ gE w t =
      (1 - β₁) •
          hadamardProd (adamWPrecondVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1))) gE +
        β₁ • costateMu g s β₁ β₂ ε v₀ gE w (t + 1) := by
  simpa [costateMu, fullVRop] using
    costateMuGen_step (R_op := fullVRop g s β₁ β₂ ε v₀ w) (β₁ := β₁) (gE := gE) ht

/-- Backward recurrence for `\nu_t` (`appendix/A_proofs.tex:250`):
`\nu_t = \omega_t + \beta_2 \nu_{t+1}`. -/
theorem costateNu_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε : ℝ} {m₀ v₀ gE : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    costateNu g s β₁ β₂ ε m₀ v₀ gE w t =
      costateOmega g s β₁ β₂ ε m₀ v₀ gE w ⟨t, ht⟩ +
        β₂ • costateNu g s β₁ β₂ ε m₀ v₀ gE w (t + 1) := by
  simpa [costateNu, costateOmega] using
    costateNuGen_step (S_op := fullVSop g s β₁ β₂ ε m₀ v₀ w) (β₂ := β₂) (gE := gE) ht

/-- **Discrete adjoint duality identity** (`appendix/A_proofs.tex:255`):
The forward full-$v$ tangent readout `\langle g_E, z_K(w) \rangle` equals the negative inner
product of the backward costates `\alpha_u` with the frozen-trajectory gradient perturbations
`H_{w_u} x_u`: `\langle g_E, z_K(w) \rangle =`
`-\sum_{u : \mathrm{Fin}\,K} \langle \alpha_u, H_{w_u} x_u \rangle`. -/
theorem costate_adjoint_duality
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w K) =
      -∑ u : Fin K,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (costateAlpha g s β₁ β₂ ε m₀ v₀ gE w u)
          (H (w u) (frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w u.1)) := by
  have hgen := costate_adjoint_duality_gen
    (fullVRop g s β₁ β₂ ε v₀ w) (fullVSop g s β₁ β₂ ε m₀ v₀ w) g H β₁ β₂ lam θ₀ m₀ gE w
    (fun _ _ x y => hadamardLinear_selfAdjoint _ x y)
    (fun _ _ x y => hadamardLinear_selfAdjoint _ x y)
  rw [tangentDispGen_fullV_eq (htK := le_rfl)] at hgen
  rw [hgen]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [costateAlpha, frozenDispGen_fullV_eq (htK := u.2.le)]

end CostateDuality

section FrozenPSpecialization

variable {Domain : Type*} {d : ℕ}

/-- Unrolling of the frozen-gradient first-moment buffer `m_t^0` (`appendix/A_proofs.tex:143`):
`m_t^0 = \beta_1^t m_0 + (1 - \beta_1) \sum_{r : \mathrm{Fin}\,t} \beta_1^{t - 1 - r} g_{w_r}`. -/
theorem frozenAdamWMom_eq (g : Domain → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ} (w : Fin K → Domain) {t : ℕ} (htK : t ≤ K) :
    frozenAdamWMom g β₁ m₀ w t =
      (β₁ ^ t) • m₀ +
        (1 - β₁) • ∑ r : Fin t,
          (β₁ ^ (t - 1 - r.1)) • g (w ⟨r.1, Nat.lt_of_lt_of_le r.2 htK⟩) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t < K := Nat.lt_of_succ_le htK
    rw [frozenAdamWMom_step ht, ih ht.le, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_smul, smul_add, smul_smul, Finset.smul_sum]
    have hpow : β₁ * β₁ ^ t = β₁ ^ (t + 1) := by ring
    have hsum : ∑ i : Fin t, (β₁ * ((1 - β₁) * β₁ ^ (t - 1 - i.1))) •
          g (w ⟨i.1, Nat.lt_of_lt_of_le i.2 ht.le⟩) =
        ∑ i : Fin t, ((1 - β₁) * β₁ ^ (t - i.1)) •
          g (w ⟨i.1, Nat.lt_of_lt_of_le i.2 ht.le⟩) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show t - i.1 = (t - 1 - i.1) + 1 by omega, pow_succ']; congr 1; ring
    rw [hpow, hsum]; abel

/-- When the step preconditioner is `R_t = P_0 / (1 - \beta_1^{s + t + 1})` and `\lambda = 0`,
the generalized frozen-gradient displacement `x_u` equals the frozen-$P$ first-order prefix
`-A_u^{(s,\beta_1)} P_0 m_0 - \sum_{r < u} W_{r,u}^{(s,\beta_1)} P_0 g_{w_r}`
(`appendix/A_proofs.tex:155`). -/
theorem frozenP_prefix_disp_eq
    (P₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) {u : ℕ} (huK : u ≤ K) :
    let R_P : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => (1 / (1 - β₁ ^ (s + t + 1))) • P₀
    frozenDispGen R_P g β₁ 0 θ₀ m₀ w u =
      -(adamWWarmCoeff s β₁ u) • P₀ m₀ -
        ∑ r : Fin u,
          (adamWKernel s β₁ r.1 u) • P₀ (g (w ⟨r.1, Nat.lt_of_lt_of_le r.2 huK⟩)) := by
  intro R_P
  induction u with
  | zero => simp [adamWWarmCoeff_def]
  | succ u ih =>
    have hu : u < K := Nat.lt_of_succ_le huK
    rw [frozenDispGen_step hu, zero_smul, sub_zero]
    change frozenDispGen R_P g β₁ 0 θ₀ m₀ w u -
        (1 / (1 - β₁ ^ (s + u + 1))) • P₀ (frozenAdamWMom g β₁ m₀ w (u + 1)) = _
    rw [ih hu.le, frozenAdamWMom_eq g β₁ m₀ w huK, map_add, map_smul, map_smul, map_sum,
      Finset.smul_sum]
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_smul, map_smul, smul_add, smul_smul, Finset.smul_sum]
    have hwarm_step : adamWWarmCoeff s β₁ u + (1 / (1 - β₁ ^ (s + u + 1))) * β₁ ^ (u + 1) =
        adamWWarmCoeff s β₁ (u + 1) := by
      rw [adamWWarmCoeff_def, adamWWarmCoeff_def, Finset.sum_range_succ]; ring
    have hker_last : (1 / (1 - β₁ ^ (s + u + 1))) * (1 - β₁) =
        adamWKernel s β₁ u (u + 1) := by
      rw [adamWKernel_def, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.sub_self, pow_zero]
      ring
    have hsum_combine :
        (∑ r : Fin u, (adamWKernel s β₁ r.1 u) •
          P₀ (g (w ⟨r.1, Nat.lt_of_lt_of_le r.2 hu.le⟩))) +
        (∑ r : Fin u, ((1 / (1 - β₁ ^ (s + u + 1))) * ((1 - β₁) * β₁ ^ (u - r.1))) •
          P₀ (g (w ⟨r.1, Nat.lt_of_lt_of_le r.2 hu.le⟩))) =
        ∑ r : Fin u, (adamWKernel s β₁ r.1 (u + 1)) •
          P₀ (g (w ⟨r.1, Nat.lt_of_lt_of_le r.2 hu.le⟩)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← add_smul, adamWKernel_def, adamWKernel_def,
        Finset.sum_Ico_succ_top (Nat.le_of_lt r.2)]
      ring_nf
    rw [← hwarm_step, ← hker_last, ← hsum_combine]
    simp only [add_smul, neg_add_rev, neg_smul]; abel

private lemma frozenPSecondCoeff_ofFn
    (P₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ : ℝ) (m₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    frozenPSecondCoeff P₀ g H s β₁ m₀ (List.ofFn w) =
      ∑ u : Fin K,
        (adamWKernel s β₁ u.1 K) •
          P₀ (H (w u)
            ((adamWWarmCoeff s β₁ u.1) • P₀ m₀ +
              ∑ r : Fin u.1,
                (adamWKernel s β₁ r.1 u.1) • P₀ (g (w ⟨r.1, Nat.lt_trans r.2 u.2⟩)))) := by
  rw [frozenPSecondCoeff_def]
  rw [← Equiv.sum_comp (finCongr (List.length_ofFn (f := w))).symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [List.length_ofFn, finCongr_symm_apply, Fin.val_cast, Fin.getElem_fin,
    List.getElem_ofFn]
  congr 3
  refine congrArg (adamWWarmCoeff s β₁ u.1 • P₀ m₀ + ·) ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [List.getElem_take, List.getElem_ofFn]

/-- **Reduction to frozen-$P$ second-order transport** (`appendix/A_proofs.tex:257`,
`prop:second-order-transport`, `eq:second-order-word`):
When the step operators are replaced by `R_t = P_0 / (1 - \beta_1^{s + t + 1})` (for any
self-adjoint `P_0`), `S_t = 0`, and `\lambda = 0`, the backward costate contraction
`-\sum_{u : \mathrm{Fin}\,K} \langle \alpha_u, H_{w_u} x_u \rangle` reduces identically to
`\langle g_E, C_2(w) \rangle` using `SecondOrderTransport.frozenPSecondCoeff`. -/
theorem costate_reduces_to_frozenP
    (P₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ : ℝ) (θ₀ m₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain)
    (hP_symm : ∀ x y : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (P₀ x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (P₀ y)) :
    let R_P : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => (1 / (1 - β₁ ^ (s + t + 1))) • P₀;
    -∑ u : Fin K,
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _
          (costateAlphaGen R_P (fun _ => 0) g β₁ β₂ gE w u)
          (H (w u) (frozenDispGen R_P g β₁ 0 θ₀ m₀ w u.1)) =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (frozenPSecondCoeff P₀ g H s β₁ m₀ (List.ofFn w)) := by
  intro R_P
  have hν_zero : ∀ t ≤ K, costateNuGen (fun _ : ℕ => (0 : _ →ₗ[ℝ] _)) β₂ gE K t = 0 :=
    fun t _ => Finset.sum_eq_zero fun j _ => by simp
  have hμ_eq : ∀ t ≤ K, costateMuGen R_P β₁ gE K t = (adamWKernel s β₁ t K) • P₀ gE := by
    intro t _; unfold costateMuGen costateMuUnscaledGen
    rw [adamWKernel_def, Finset.smul_sum, mul_smul, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (1 - β₁) • (β₁ ^ (j - t)) • ((1 / (1 - β₁ ^ (s + j + 1))) • P₀ gE) = _
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [frozenPSecondCoeff_ofFn, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hα_u : costateAlphaGen R_P (fun _ => 0) g β₁ β₂ gE w u =
      (adamWKernel s β₁ u.1 K) • P₀ gE := by
    unfold costateAlphaGen
    rw [hμ_eq u.1 u.2.le, hν_zero u.1 u.2.le, hadamardProd_zero_right, smul_zero, add_zero]
  rw [hα_u, frozenP_prefix_disp_eq P₀ g s β₁ θ₀ m₀ w u.2.le]
  let pref := (adamWWarmCoeff s β₁ u.1) • P₀ m₀ +
    ∑ r : Fin u.1,
      (adamWKernel s β₁ r.1 u.1) • P₀ (g (w ⟨r.1, Nat.lt_trans r.2 u.2⟩))
  have hx_eq : -(adamWWarmCoeff s β₁ u.1) • P₀ m₀ -
      ∑ r : Fin u.1, (adamWKernel s β₁ r.1 u.1) • P₀ (g (w ⟨r.1, Nat.lt_trans r.2 u.2⟩)) =
      -pref := by dsimp [pref]; simp only [neg_smul]; abel
  change -@inner ℝ (EuclideanSpace ℝ (Fin d)) _ ((adamWKernel s β₁ u.1 K) • P₀ gE)
      (H (w u) (-(adamWWarmCoeff s β₁ u.1) • P₀ m₀ -
        ∑ r : Fin u.1,
          (adamWKernel s β₁ r.1 u.1) • P₀ (g (w ⟨r.1, Nat.lt_trans r.2 u.2⟩)))) =
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE ((adamWKernel s β₁ u.1 K) • P₀ (H (w u) pref))
  rw [hx_eq, map_neg, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right, hP_symm]
  simp only [starRingEnd_apply, star_trivial]

/-- Combined forward-backward reduction to frozen-$P$ second-order transport
(`appendix/A_proofs.tex:257`): when `R_t = P_0 / (1 - \beta_1^{s + t + 1})` (with self-adjoint
`P_0`), `S_t = 0`, and `\lambda = 0`, the forward tangent readout
`\langle g_E, z_K(w) \rangle` equals `\langle g_E, C_2(w) \rangle`. -/
theorem tangentDispGen_frozenP_eq
    (P₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ : ℝ) (θ₀ m₀ gE : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain)
    (hP_symm : ∀ x y : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (P₀ x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (P₀ y)) :
    let R_P : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => (1 / (1 - β₁ ^ (s + t + 1))) • P₀;
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (tangentDispGen R_P (fun _ => 0) g H β₁ β₂ 0 θ₀ m₀ w K) =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (frozenPSecondCoeff P₀ g H s β₁ m₀ (List.ofFn w)) := by
  intro R_P
  have hR_adj : ∀ t < K, ∀ x y : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (R_P t x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (R_P t y) := by
    intro t _ x y
    change @inner ℝ (EuclideanSpace ℝ (Fin d)) _ ((1 / (1 - β₁ ^ (s + t + 1))) • P₀ x) y =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x ((1 / (1 - β₁ ^ (s + t + 1))) • P₀ y)
    rw [inner_smul_left, inner_smul_right, hP_symm]
    simp only [starRingEnd_apply, star_trivial]
  have hS_adj : ∀ t < K, ∀ x y : EuclideanSpace ℝ (Fin d),
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ ((0 : _ →ₗ[ℝ] _) x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x ((0 : _ →ₗ[ℝ] _) y) := by
    intro _ _ _ _; simp
  rw [costate_adjoint_duality_gen R_P (fun _ => 0) g H β₁ β₂ 0 θ₀ m₀ gE w hR_adj hS_adj]
  exact costate_reduces_to_frozenP P₀ g H s β₁ β₂ θ₀ m₀ gE w hP_symm

end FrozenPSpecialization

section NonVacuousWitness

/-- Non-vacuous coordinate benchmark (`d = 1`, `K = 2`): on a concrete two-step trajectory with
strictly positive de-biased second moments (`v_1^0 / c_1 = 4`, `v_2^0 / c_2 = 4`), the forward
full-$v$ tangent residual `\langle g_E, z_2 \rangle` is nonzero and matches the backward costate
contraction `-\sum_{u : \mathrm{Fin}\,2} \langle \alpha_u, H_{w_u} x_u \rangle`. -/
theorem fullV_costate_nonvacuous_witness :
    let g : Bool → EuclideanSpace ℝ (Fin 1) := fun b => if b then !₂[1] else !₂[2]
    let H : Bool → EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun b => if b then LinearMap.id else (2 : ℝ) • LinearMap.id
    let w : Fin 2 → Bool := fun i => i = 0
    let v₀ : EuclideanSpace ℝ (Fin 1) := !₂[3]
    let m₀ : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let θ₀ : EuclideanSpace ℝ (Fin 1) := !₂[0]
    let gE : EuclideanSpace ℝ (Fin 1) := !₂[1]
    (∀ t (_ht : t < 2),
        1 ≤ (frozenAdamWSecondMom g (1 / 2) v₀ w (t + 1)) 0 / adamWBeta2Denom 0 t (1 / 2)) ∧
      @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ gE
          (fullVTangentDisp g H 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w 2) ≠ 0 ∧
      @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ gE
          (fullVTangentDisp g H 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w 2) =
        -∑ u : Fin 2,
          @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
            (costateAlpha g 0 (1 / 2) (1 / 2) 1 m₀ v₀ gE w u)
            (H (w u) (frozenAdamWDisp g 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w u.1)) := by
  intro g H w v₀ m₀ θ₀ gE
  have hv1 : (frozenAdamWSecondMom g (1 / 2) v₀ w 1) 0 = 2 := by
    rw [frozenAdamWSecondMom_step (by omega : 0 < 2), frozenAdamWSecondMom_zero]
    simp [g, w, v₀]; norm_num
  have hv2 : (frozenAdamWSecondMom g (1 / 2) v₀ w 2) 0 = 3 := by
    rw [frozenAdamWSecondMom_step (by omega : 1 < 2),
      frozenAdamWSecondMom_step (by omega : 0 < 2), frozenAdamWSecondMom_zero]
    simp [g, w, v₀]; norm_num
  have hm1 : (frozenAdamWMom g (1 / 2) m₀ w 1) 0 = 1 := by
    rw [frozenAdamWMom_step (by omega : 0 < 2), frozenAdamWMom_zero]; simp [g, w, m₀]
  have hm2 : (frozenAdamWMom g (1 / 2) m₀ w 2) 0 = 3 / 2 := by
    rw [frozenAdamWMom_step (by omega : 1 < 2),
      frozenAdamWMom_step (by omega : 0 < 2), frozenAdamWMom_zero]; simp [g, w, m₀]; norm_num
  refine ⟨?_, ?_, costate_adjoint_duality g H 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ gE w⟩
  · intro t _ht; interval_cases t
    · rw [hv1, adamWBeta2Denom_def]; norm_num
    · rw [hv2, adamWBeta2Denom_def]; norm_num
  · rw [costate_adjoint_duality, Fin.sum_univ_two]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hR0 : (adamWPrecondVec 0 0 (1 / 2) (1 / 2) 1
        (frozenAdamWSecondMom g (1 / 2) v₀ w 1)) 0 = 2 / 3 := by
      rw [adamWPrecondVec_apply, hv1]
      simp only [adamWPrecondCoord_def, adamWBeta1Denom_def, adamWBeta2Denom_def]; norm_num [h4]
    have hR1 : (adamWPrecondVec 0 1 (1 / 2) (1 / 2) 1
        (frozenAdamWSecondMom g (1 / 2) v₀ w 2)) 0 = 4 / 9 := by
      rw [adamWPrecondVec_apply, hv2]
      simp only [adamWPrecondCoord_def, adamWBeta1Denom_def, adamWBeta2Denom_def]; norm_num [h4]
    have hr'1 : (adamWPrecondDerivVec 0 1 (1 / 2) (1 / 2) 1
        (frozenAdamWSecondMom g (1 / 2) v₀ w 2)) 0 = -(4 / 81) := by
      rw [adamWPrecondDerivVec_apply, hv2]
      simp only [adamWPrecondDerivCoord_def, adamWBeta1Denom_def, adamWBeta2Denom_def]
      norm_num [h4]
    have hx0 := frozenAdamWDisp_zero g 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w
    have hx1 : (frozenAdamWDisp g 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w (1 : Fin 2).1) 0 = -(2 / 3) := by
      change (frozenAdamWDisp g 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w 1) 0 = -(2 / 3)
      rw [frozenAdamWDisp_step (by omega : 0 < 2), frozenAdamWDisp_zero]
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, hadamardProd_apply,
        smul_eq_mul, zero_mul, sub_zero, zero_sub]
      rw [hR0, hm1]; norm_num
    have hν1 : (costateNu g 0 (1 / 2) (1 / 2) 1 m₀ v₀ gE w (1 : Fin 2).1) 0 = -(2 / 27) := by
      change (costateNu g 0 (1 / 2) (1 / 2) 1 m₀ v₀ gE w 1) 0 = -(2 / 27)
      rw [costateNu_step (by omega : 1 < 2), costateNu_end, smul_zero, add_zero]
      simp only [costateOmega, costateOmegaGen, fullVSop, hadamardLinear_apply, hadamardProd_apply,
        gE, Matrix.cons_val_zero]
      rw [hr'1, hm2]; norm_num
    have hμ1 : (costateMu g 0 (1 / 2) (1 / 2) 1 v₀ gE w (1 : Fin 2).1) 0 = 2 / 9 := by
      change (costateMu g 0 (1 / 2) (1 / 2) 1 v₀ gE w 1) 0 = 2 / 9
      rw [costateMu_step (by omega : 1 < 2), costateMu_end, smul_zero, add_zero]
      simp only [PiLp.smul_apply, hadamardProd_apply, smul_eq_mul, gE, Matrix.cons_val_zero]
      rw [hR1]; norm_num
    have hα1 : (costateAlpha g 0 (1 / 2) (1 / 2) 1 m₀ v₀ gE w 1) 0 = 2 / 27 := by
      unfold costateAlpha costateAlphaGen
      rw [PiLp.add_apply, PiLp.smul_apply, hadamardProd_apply, smul_eq_mul]
      change (costateMu g 0 (1 / 2) (1 / 2) 1 v₀ gE w (1 : Fin 2).1) 0 +
        2 * (1 - 1 / 2) *
          ((g (w 1)) 0 * (costateNu g 0 (1 / 2) (1 / 2) 1 m₀ v₀ gE w (1 : Fin 2).1) 0) =
        2 / 27
      rw [hμ1, hν1]; simp [g, w]; norm_num
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    rw [show (0 : Fin 2).1 = 0 from rfl, hx0, map_zero]
    have hH1 : (H (w 1) (frozenAdamWDisp g 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w
        (1 : Fin 2).1)) 0 = -(4 / 3) := by
      change ((2 : ℝ) • frozenAdamWDisp g 0 (1 / 2) (1 / 2) 1 0 θ₀ m₀ v₀ w (1 : Fin 2).1) 0 =
        -(4 / 3)
      rw [PiLp.smul_apply, smul_eq_mul, hx1]; norm_num
    simp only [Fin.isValue, PiLp.zero_apply]; rw [hH1, hα1]; norm_num

/-- Non-vacuous witness (`d = 2`, `K = 2`, non-diagonal self-adjoint `P_0`) certifying
`costate_reduces_to_frozenP` and `tangentDispGen_frozenP_eq` with nonzero second-order
readout `\langle g_E, C_2(w) \rangle \neq 0`. -/
theorem costate_reduces_to_frozenP_nonvacuous :
    let P₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x => !₂[2 * x 0 + x 1, x 0 + 2 * x 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
    let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b => if b then !₂[1, 0] else !₂[0, 1]
    let H : Bool → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ => LinearMap.id
    let w : Fin 2 → Bool := fun i => i = 0
    let m₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let gE : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let R_P : ℕ → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun t => (1 / (1 - (1 / 2 : ℝ) ^ (0 + t + 1))) • P₀;
    (P₀ !₂[1, 0]) 1 ≠ 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2),
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (P₀ x) y =
          @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x (P₀ y)) ∧
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ gE
          (frozenPSecondCoeff P₀ g H 0 (1 / 2) m₀ (List.ofFn w)) ≠ 0 ∧
      -∑ u : Fin 2,
          @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
            (costateAlphaGen R_P (fun _ => 0) g (1 / 2) (1 / 2) gE w u)
            (H (w u) (frozenDispGen R_P g (1 / 2) 0 θ₀ m₀ w u.1)) =
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ gE
          (frozenPSecondCoeff P₀ g H 0 (1 / 2) m₀ (List.ofFn w)) ∧
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ gE
          (tangentDispGen R_P (fun _ => 0) g H (1 / 2) (1 / 2) 0 θ₀ m₀ w 2) =
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ gE
          (frozenPSecondCoeff P₀ g H 0 (1 / 2) m₀ (List.ofFn w)) := by
  intro P₀ g H w m₀ θ₀ gE R_P
  have hP_symm : ∀ x y : EuclideanSpace ℝ (Fin 2),
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (P₀ x) y =
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x (P₀ y) := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, P₀, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨?_, hP_symm, ?_,
    costate_reduces_to_frozenP P₀ g H 0 (1 / 2) (1 / 2) θ₀ m₀ gE w hP_symm,
    tangentDispGen_frozenP_eq P₀ g H 0 (1 / 2) (1 / 2) θ₀ m₀ gE w hP_symm⟩
  · simp [P₀]
  · rw [frozenPSecondCoeff_ofFn, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
    simp only [Fin.sum_univ_zero, add_zero, Fin.sum_univ_one, Fin.isValue, Fin.val_zero]
    have hA0 : adamWWarmCoeff 0 (1 / 2) 0 = 0 := by simp [adamWWarmCoeff_def]
    have hA1 : adamWWarmCoeff 0 (1 / 2) 1 = 1 := by simp [adamWWarmCoeff_def]; norm_num
    have hW01 : adamWKernel 0 (1 / 2) 0 1 = 1 := by
      simp [adamWKernel_def, Nat.Ico_succ_singleton]; norm_num
    have hW12 : adamWKernel 0 (1 / 2) 1 2 = 2 / 3 := by
      simp [adamWKernel_def, Nat.Ico_succ_singleton]; norm_num
    rw [hA0, hA1, hW01, hW12]
    simp only [zero_smul, map_zero, smul_zero, one_smul, Fin.zero_eta]
    simp only [w, H, LinearMap.id_coe, id_eq, g, P₀, LinearMap.coe_mk, AddHom.coe_mk, m₀, gE,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      decide_true, ↓reduceIte]
    norm_num

end NonVacuousWitness

end Papers.arxiv_2606_29554
