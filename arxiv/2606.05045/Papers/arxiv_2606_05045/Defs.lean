module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mjalled, Martin Mönnigmann, "Learning
   Control-Affine Reduced-Order Models via Autoencoders", arXiv:2606.05045 (v1),
   https://arxiv.org/abs/2606.05045v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Control-Affine Reduced-Order Modeling Definitions and Loss Functionals

Core mathematical carriers, discrete-time rollout recurrences, and training loss functionals for
data-driven control-affine reduced-order models (ROMs) via autoencoders (`arXiv:2606.05045v1`),
proved under standard Lean axioms on canonical `NormedAddCommGroup`, `InnerProductSpace`,
`EuclideanSpace`, `Matrix`, and `Dynamics.stateRollout` carriers:

1. **Autoencoder reconstruction and loss**: high-dimensional state reconstruction
   `reconstructionApprox`, reconstruction error `reconstructionError`, inner-product norm-squared
   bridge `norm_reconstructionError_sq_eq_inner`, and mean-squared autoencoder loss `aeLoss` with
   nonnegativity and exact zero-loss characterization.
2. **Decoupled latent rollout and loss**: $M$-step latent rollout `latentRollout` via
   `Dynamics.stateRollout` and $M$-step rollout loss `decoupledLatentLoss`.
3. **Control-affine latent dynamics and joint losses**: control-affine transition
   `controlAffineStep`, autonomous drift and fixed-point equilibrium characterization, $M$-step
   control-affine rollout `controlAffineRollout`, latent consistency loss `latentConsistencyLoss`,
   end-to-end dynamics loss `endToEndDynLoss`, and weighted multi-objective loss
   `multiObjectiveLoss`.
4. **Input autoencoder extensions**: control autoencoder loss `controlAeLoss`, input-encoded
   rollout `controlAffineInputAeRollout`, and augmented four-term loss
   `augmentedMultiObjectiveLoss`.

## Main declarations

- `Papers.arxiv_2606_05045.reconstructionApprox`,
  `Papers.arxiv_2606_05045.reconstructionError`, `Papers.arxiv_2606_05045.aeLoss`,
  `Papers.arxiv_2606_05045.aeLoss_eq_zero_iff`.
- `Papers.arxiv_2606_05045.latentRollout`, `Papers.arxiv_2606_05045.decoupledLatentLoss`,
  `Papers.arxiv_2606_05045.decoupledLatentLoss_eq_zero_iff`.
- `Papers.arxiv_2606_05045.controlAffineStep`,
  `Papers.arxiv_2606_05045.controlAffineRollout`,
  `Papers.arxiv_2606_05045.latentConsistencyLoss`,
  `Papers.arxiv_2606_05045.endToEndDynLoss`,
  `Papers.arxiv_2606_05045.multiObjectiveLoss`.
- `Papers.arxiv_2606_05045.controlAeLoss`,
  `Papers.arxiv_2606_05045.controlAffineInputAeRollout`,
  `Papers.arxiv_2606_05045.augmentedMultiObjectiveLoss`.

## Source correspondence

In `Mjalled_ControlAffine_ROM.tex` (`arXiv:2606.05045v1`):
- `\label{sec:modeling}`, `\label{eq:opt-ae-alone}`:
  `reconstructionApprox`, `reconstructionError`, `norm_reconstructionError_sq_eq_inner`,
  `aeLoss`, `aeLoss_nonneg`, `aeLoss_eq_zero_iff`.
- `\label{eq:low-dim-dyn}`, `\label{eq:opt-lat-dyn-alone}`:
  `latentRollout`, `decoupledLatentLoss`, `decoupledLatentLoss_nonneg`,
  `decoupledLatentLoss_eq_zero_iff`.
- `\label{sec:control-affine}`, `\label{eq:rollouts}`:
  `controlAffineStep`, `controlAffineRollout`, `latentConsistencyLoss`, `endToEndDynLoss`,
  `multiObjectiveLoss`.
- `\label{eq:control-AE}`, `\label{eq:rollouts-with-input-encoder}`:
  `controlAeLoss`, `controlAffineInputAeRollout`, `augmentedMultiObjectiveLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05045

open PaperLib
open scoped BigOperators RealInnerProductSpace

/-! ### Autoencoder reconstruction error and mean-squared reconstruction loss -/

section ReconstructionMap

variable {X : Type*} {r : ℕ}

/-- Reconstructed high-dimensional state $\tilde{\mathbf{x}} = \mathcal{D}(\mathcal{E}(\mathbf{x}))$
produced by composing encoder `E` with decoder `D`. -/
def reconstructionApprox (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : X) : X :=
  D (E x)

theorem reconstructionApprox_def (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) :
    reconstructionApprox E D = fun x ↦ D (E x) := by rfl

@[simp, grind =]
theorem reconstructionApprox_apply (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : X) :
    reconstructionApprox E D x = D (E x) := by rfl

end ReconstructionMap

section AutoencoderLoss

variable {X : Type*} [NormedAddCommGroup X] {r : ℕ}

/-- Pointwise autoencoder reconstruction error
$\mathbf{e} = \mathbf{x} - \mathcal{D}(\mathcal{E}(\mathbf{x}))$ in the high-dimensional state
space `X`. -/
def reconstructionError (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : X) : X :=
  x - D (E x)

theorem reconstructionError_def (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) :
    reconstructionError E D = fun x ↦ x - D (E x) := by rfl

@[simp, grind =]
theorem reconstructionError_apply (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : X) :
    reconstructionError E D x = x - D (E x) := by rfl

/-- The reconstruction error at `x` vanishes if and only if `D (E x) = x`. -/
theorem reconstructionError_eq_zero_iff (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : X) :
    reconstructionError E D x = 0 ↔ D (E x) = x := by
  rw [reconstructionError_apply, sub_eq_zero, eq_comm]

/-- Mean-squared autoencoder reconstruction loss over `N` state snapshots, averaging
$\|\mathbf{x}_k - \mathcal{D}(\mathcal{E}(\mathbf{x}_k))\|_{\mathcal{X}}^2$ for `k < N`. -/
noncomputable def aeLoss (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : ℕ → X) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖x k - D (E (x k))‖ ^ 2

theorem aeLoss_def (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : ℕ → X) (N : ℕ) :
    aeLoss E D x N = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖x k - D (E (x k))‖ ^ 2 := by rfl

/-- The autoencoder reconstruction loss `aeLoss` is always nonnegative. -/
theorem aeLoss_nonneg (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : ℕ → X) (N : ℕ) :
    0 ≤ aeLoss E D x N := by
  rw [aeLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a nonempty dataset (`0 < N`), `aeLoss E D x N = 0` holds if and only if the autoencoder
achieves exact reconstruction `D (E (x k)) = x k` at every training index `k < N`. -/
theorem aeLoss_eq_zero_iff (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : ℕ → X) {N : ℕ} (hN : 0 < N) :
    aeLoss E D x N = 0 ↔ ∀ k < N, D (E (x k)) = x k := by
  rw [aeLoss_def, mul_eq_zero]
  have hN_ne : ((N : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hk0 := sq_eq_zero_iff.mp (h k (Finset.mem_range.mpr hk))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hk0)).symm
  · rw [h k (Finset.mem_range.mp hk), sub_self, norm_zero, zero_pow two_ne_zero]

end AutoencoderLoss

section InnerProductBridge

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {r : ℕ}

/-- In a real inner product space `X`, the squared norm of the reconstruction error equals its
self-inner-product $\langle \mathbf{e}, \mathbf{e} \rangle_{\mathcal{X}}$. -/
theorem norm_reconstructionError_sq_eq_inner (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X) (x : X) :
    ‖reconstructionError E D x‖ ^ 2 = ⟪reconstructionError E D x, reconstructionError E D x⟫ :=
  (real_inner_self_eq_norm_sq (reconstructionError E D x)).symm

end InnerProductBridge

/-! ### Multi-step latent rollout and decoupled latent dynamics loss -/

section LatentRollout

variable {r m : ℕ}

/-- Recursive $l$-step latent state prediction $\hat{\mathbf{z}}_{l \mid k}$ starting from initial
latent state `z₀` at time index `k` under reduced transition map `G` and control sequence `u`,
defined via `Dynamics.stateRollout`. -/
def latentRollout
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z₀ : EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  Dynamics.stateRollout (fun _ z v ↦ G z v) z₀ (fun t ↦ u (k + t)) l

theorem latentRollout_def
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z₀ : EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    latentRollout G z₀ u k l =
      Dynamics.stateRollout (fun _ z v ↦ G z v) z₀ (fun t ↦ u (k + t)) l := by rfl

@[simp, grind =]
theorem latentRollout_zero
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z₀ : EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    latentRollout G z₀ u k 0 = z₀ := by rfl

@[simp, grind =]
theorem latentRollout_succ
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z₀ : EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    latentRollout G z₀ u k (l + 1) = G (latentRollout G z₀ u k l) (u (k + l)) := by rfl

/-- Decoupled $M$-step rollout loss for learning latent dynamics `G` on a latent trajectory `z`
from `0` to `N - M - 1` over horizon `1 .. M`. -/
noncomputable def decoupledLatentLoss
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) : ℝ :=
  ((N - M : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.range (N - M), ∑ l ∈ Finset.Icc 1 M,
      ‖z (k + l) - latentRollout G (z k) u k l‖ ^ 2

theorem decoupledLatentLoss_def
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    decoupledLatentLoss G z u M N =
      ((N - M : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (N - M), ∑ l ∈ Finset.Icc 1 M,
          ‖z (k + l) - latentRollout G (z k) u k l‖ ^ 2 := by rfl

/-- The decoupled latent rollout loss `decoupledLatentLoss` is always nonnegative. -/
theorem decoupledLatentLoss_nonneg
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    0 ≤ decoupledLatentLoss G z u M N := by
  rw [decoupledLatentLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `M < N`, `decoupledLatentLoss G z u M N = 0` holds if and only if every $l$-step rollout
prediction agrees with `z (k + l)` for all `k < N - M` and `l ∈ Finset.Icc 1 M`. -/
theorem decoupledLatentLoss_eq_zero_iff
    (G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r))
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    {M N : ℕ} (hMN : M < N) :
    decoupledLatentLoss G z u M N = 0 ↔
      ∀ k < N - M, ∀ l ∈ Finset.Icc 1 M, latentRollout G (z k) u k l = z (k + l) := by
  rw [decoupledLatentLoss_def, mul_eq_zero]
  have hsub : 0 < N - M := Nat.sub_pos_of_lt hMN
  have hne : (((N - M : ℕ) : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hsub.ne')
  rw [or_iff_right hne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h k hk l hl ↦ ?_, fun h k hk ↦ ?_⟩
  · have hkl := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (h k (Finset.mem_range.mpr hk)) l hl
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hkl))).symm
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [h k (Finset.mem_range.mp hk) l hl, sub_self, norm_zero, zero_pow two_ne_zero]

end LatentRollout

/-! ### Control-affine latent dynamics and multi-objective ROM loss -/

section ControlAffineLatent

variable {X : Type*} {r m : ℕ}

/-- One-step nonlinear control-affine latent transition
$\mathbf{z}_{k+1} = \mathbf{a}(\mathbf{z}_k) + \mathbf{B}(\mathbf{z}_k)\mathbf{u}_k$ on
$\mathbb{R}^r$ with drift map `a` and state-dependent input matrix `B`. -/
noncomputable def controlAffineStep
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin r) :=
  a z + (B z).toEuclideanLin u

theorem controlAffineStep_def
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ) :
    controlAffineStep a B = fun z u ↦ a z + (B z).toEuclideanLin u := by rfl

@[simp, grind =]
theorem controlAffineStep_apply
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineStep a B z u = a z + (B z).toEuclideanLin u := by rfl

/-- Under zero control input (`u = 0`), `controlAffineStep` reduces to the autonomous drift
`a z`. -/
theorem controlAffineStep_zero_right
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    controlAffineStep a B z 0 = a z := by
  simp [controlAffineStep_apply]

/-- A latent state `z` is an equilibrium of the autonomous (`u = 0`) control-affine dynamics if and
only if it is a fixed point `a z = z` of the drift map `a`. -/
theorem controlAffineStep_zero_eq_self_iff
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) :
    controlAffineStep a B z 0 = z ↔ a z = z := by
  rw [controlAffineStep_zero_right]

/-- At any fixed state `z`, `controlAffineStep a B z` preserves affine combinations of control
inputs `c₁ • u₁ + c₂ • u₂` whenever `c₁ + c₂ = 1`. -/
theorem controlAffineStep_affine_combination
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (u₁ u₂ : EuclideanSpace ℝ (Fin m))
    {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) :
    controlAffineStep a B z (c₁ • u₁ + c₂ • u₂) =
      c₁ • controlAffineStep a B z u₁ + c₂ • controlAffineStep a B z u₂ := by
  rw [controlAffineStep_apply, controlAffineStep_apply, controlAffineStep_apply,
    map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hc, one_smul]

/-- Recursive $l$-step control-affine latent prediction $\hat{\mathbf{z}}_{l \mid k}$ initialized at
the encoded state $\hat{\mathbf{z}}_{0 \mid k} = \mathcal{E}(\mathbf{x}_k)$. -/
noncomputable def controlAffineRollout
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  latentRollout (controlAffineStep a B) (E (x k)) u k l

theorem controlAffineRollout_def
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    controlAffineRollout E a B x u k l =
      latentRollout (controlAffineStep a B) (E (x k)) u k l := by rfl

@[simp, grind =]
theorem controlAffineRollout_zero
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    controlAffineRollout E a B x u k 0 = E (x k) := by rfl

@[simp, grind =]
theorem controlAffineRollout_succ
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    controlAffineRollout E a B x u k (l + 1) =
      a (controlAffineRollout E a B x u k l) +
        (B (controlAffineRollout E a B x u k l)).toEuclideanLin (u (k + l)) := by
  rw [controlAffineRollout_def, latentRollout_succ, controlAffineStep_apply,
    ← controlAffineRollout_def]

/-- Latent consistency loss coupling the state encoder `E` to the $M$-step control-affine rollout
predictions over indices `k < N - M` and `l ∈ 1 .. M`. -/
noncomputable def latentConsistencyLoss
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) : ℝ :=
  ((N - M : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.range (N - M), ∑ l ∈ Finset.Icc 1 M,
      ‖E (x (k + l)) - controlAffineRollout E a B x u k l‖ ^ 2

theorem latentConsistencyLoss_def
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    latentConsistencyLoss E a B x u M N =
      ((N - M : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (N - M), ∑ l ∈ Finset.Icc 1 M,
          ‖E (x (k + l)) - controlAffineRollout E a B x u k l‖ ^ 2 := by rfl

/-- `latentConsistencyLoss` equals `decoupledLatentLoss` evaluated on the encoded trajectory
`t ↦ E (x t)` under `controlAffineStep a B`. -/
theorem latentConsistencyLoss_eq_decoupledLatentLoss
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    latentConsistencyLoss E a B x u M N =
      decoupledLatentLoss (controlAffineStep a B) (fun t ↦ E (x t)) u M N := by rfl

end ControlAffineLatent

section ControlAffineHighDimLoss

variable {X : Type*} [NormedAddCommGroup X] {r m : ℕ}

/-- End-to-end high-dimensional dynamics loss comparing true states `x (k + l)` against decoded
rollout predictions `D (controlAffineRollout E a B x u k l)`. -/
noncomputable def endToEndDynLoss
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) : ℝ :=
  ((N - M : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.range (N - M), ∑ l ∈ Finset.Icc 1 M,
      ‖x (k + l) - D (controlAffineRollout E a B x u k l)‖ ^ 2

theorem endToEndDynLoss_def
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    endToEndDynLoss E D a B x u M N =
      ((N - M : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (N - M), ∑ l ∈ Finset.Icc 1 M,
          ‖x (k + l) - D (controlAffineRollout E a B x u k l)‖ ^ 2 := by rfl

/-- Joint three-term multi-objective ROM loss combining `aeLoss`, `latentConsistencyLoss`, and
`endToEndDynLoss` with scalar weights `γ₁, γ₂, γ₃`. -/
noncomputable def multiObjectiveLoss (γ₁ γ₂ γ₃ : ℝ)
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) : ℝ :=
  γ₁ * aeLoss E D x N + γ₂ * latentConsistencyLoss E a B x u M N +
    γ₃ * endToEndDynLoss E D a B x u M N

theorem multiObjectiveLoss_def (γ₁ γ₂ γ₃ : ℝ)
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    multiObjectiveLoss γ₁ γ₂ γ₃ E D a B x u M N =
      γ₁ * aeLoss E D x N + γ₂ * latentConsistencyLoss E a B x u M N +
        γ₃ * endToEndDynLoss E D a B x u M N := by rfl

end ControlAffineHighDimLoss

/-! ### Optional input autoencoder loss and rollout -/

section InputAutoencoderLatent

variable {X : Type*} {r m m' : ℕ}

/-- Control-input autoencoder reconstruction loss compressing physical inputs in $\mathbb{R}^m$ to
latent inputs in $\mathbb{R}^{m'}$ over `N` snapshots. -/
noncomputable def controlAeLoss
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖u k - Du (Eu (u k))‖ ^ 2

theorem controlAeLoss_def
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    controlAeLoss Eu Du u N =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖u k - Du (Eu (u k))‖ ^ 2 := by rfl

/-- `controlAeLoss` is an instance of `aeLoss` on the Euclidean input space
`EuclideanSpace ℝ (Fin m)`. -/
theorem controlAeLoss_eq_aeLoss
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    controlAeLoss Eu Du u N = aeLoss Eu Du u N := by rfl

/-- For `0 < N`, `controlAeLoss Eu Du u N = 0` holds if and only if `Du (Eu (u k)) = u k` for all
`k < N`. -/
theorem controlAeLoss_eq_zero_iff
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) {N : ℕ} (hN : 0 < N) :
    controlAeLoss Eu Du u N = 0 ↔ ∀ k < N, Du (Eu (u k)) = u k :=
  aeLoss_eq_zero_iff Eu Du u hN

/-- Control-affine rollout driven by latent inputs encoded by an input encoder `Eu`. -/
noncomputable def controlAffineInputAeRollout
    (E : X → EuclideanSpace ℝ (Fin r))
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    EuclideanSpace ℝ (Fin r) :=
  controlAffineRollout E a B x (fun t ↦ Eu (u t)) k l

theorem controlAffineInputAeRollout_def
    (E : X → EuclideanSpace ℝ (Fin r))
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    controlAffineInputAeRollout E Eu a B x u k l =
      controlAffineRollout E a B x (fun t ↦ Eu (u t)) k l := by rfl

@[simp, grind =]
theorem controlAffineInputAeRollout_zero
    (E : X → EuclideanSpace ℝ (Fin r))
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    controlAffineInputAeRollout E Eu a B x u k 0 = E (x k) := by
  rw [controlAffineInputAeRollout_def, controlAffineRollout_zero]

@[simp, grind =]
theorem controlAffineInputAeRollout_succ
    (E : X → EuclideanSpace ℝ (Fin r))
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k l : ℕ) :
    controlAffineInputAeRollout E Eu a B x u k (l + 1) =
      a (controlAffineInputAeRollout E Eu a B x u k l) +
        (B (controlAffineInputAeRollout E Eu a B x u k l)).toEuclideanLin (Eu (u (k + l))) := by
  rw [controlAffineInputAeRollout_def, controlAffineRollout_succ,
    ← controlAffineInputAeRollout_def]

end InputAutoencoderLatent

section InputAutoencoderAugmentedLoss

variable {X : Type*} [NormedAddCommGroup X] {r m m' : ℕ}

/-- Four-term multi-objective ROM loss augmenting `multiObjectiveLoss` with the weighted control
autoencoder loss $\gamma_4 \mathcal{L}_{\mathrm{C\text{-}AE}}$. -/
noncomputable def augmentedMultiObjectiveLoss (γ₁ γ₂ γ₃ γ₄ : ℝ)
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) : ℝ :=
  multiObjectiveLoss γ₁ γ₂ γ₃ E D a B x (fun t ↦ Eu (u t)) M N +
    γ₄ * controlAeLoss Eu Du u N

theorem augmentedMultiObjectiveLoss_def (γ₁ γ₂ γ₃ γ₄ : ℝ)
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    augmentedMultiObjectiveLoss γ₁ γ₂ γ₃ γ₄ E D Eu Du a B x u M N =
      multiObjectiveLoss γ₁ γ₂ γ₃ E D a B x (fun t ↦ Eu (u t)) M N +
        γ₄ * controlAeLoss Eu Du u N := by rfl

end InputAutoencoderAugmentedLoss

end Papers.arxiv_2606_05045
