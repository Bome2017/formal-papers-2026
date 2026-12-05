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

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2606_05045.Defs

/-!
# Latent Consistency versus End-to-End Dynamics Loss

Nonnegativity, zero-loss characterizations, Lipschitz error propagation, and the asymmetric
implication between the latent consistency loss $\mathcal{L}_{\mathrm{lat\text{-}cons}}$ and
the end-to-end reduced-order dynamics loss $\mathcal{L}_{\mathrm{dyn}}$ (`arXiv:2606.05045v1`),
proved under standard Lean axioms:

1. **Nonnegativity and exact zero-loss characterizations**: nonnegativity of
   `latentConsistencyLoss`, `endToEndDynLoss`, `controlAeLoss`, `multiObjectiveLoss`, and
   `augmentedMultiObjectiveLoss`, together with exact rollout-agreement characterizations when
   `M < N`.
2. **Forward consistency implication and Lipschitz bound**: under exact autoencoder
   reconstruction on the training snapshots, vanishing `latentConsistencyLoss` forces vanishing
   `endToEndDynLoss`, and for any $K$-Lipschitz decoder `D`, `endToEndDynLoss` is bounded above
   by $K^2 \cdot \mathrm{latentConsistencyLoss}$.
3. **Failure of the converse and decoder-fiber mechanism**: exact equivalence when `D` is
   injective, strict positivity of `latentConsistencyLoss` alongside vanishing `endToEndDynLoss`
   whenever a rollout lands in a non-encoded point of the same decoder fiber, failure of the
   universal converse, and a non-degenerate reduced-dimension (`r < n`) witness with an
   injective state trajectory and piecewise-linear ReLU-realizable maps.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2606_05045`:
- `latentConsistencyLoss_nonneg`, `endToEndDynLoss_nonneg`, `controlAeLoss_nonneg`,
  `multiObjectiveLoss_nonneg`, `augmentedMultiObjectiveLoss_nonneg`.
- `latentConsistencyLoss_eq_zero_iff`, `endToEndDynLoss_eq_zero_iff`.
- `endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero`,
  `endToEndDynLoss_eq_zero_of_aeLoss_eq_zero`, `endToEndDynLoss_le_of_lipschitzWith`.
- `latentConsistencyLoss_eq_zero_iff_endToEndDynLoss_eq_zero_of_injective`,
  `endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos_of_fiber`,
  `not_forall_latentConsistencyLoss_eq_zero_of_endToEndDynLoss_eq_zero`, `prop_loss`,
  `exists_nondegenerate_endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos`.

## Source correspondence

In `Mjalled_ControlAffine_ROM.tex` (`arXiv:2606.05045v1`):
- `\label{sec:control-affine}`,
  `\label{eq:loss-dyn}`: `latentConsistencyLoss_nonneg`, `endToEndDynLoss_nonneg`,
  `controlAeLoss_nonneg`, `multiObjectiveLoss_nonneg`, `augmentedMultiObjectiveLoss_nonneg`,
  `latentConsistencyLoss_eq_zero_iff`, `endToEndDynLoss_eq_zero_iff`,
  `endToEndDynLoss_le_of_lipschitzWith`.
- `\label{prop:loss}`: `endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero`,
  `endToEndDynLoss_eq_zero_of_aeLoss_eq_zero`,
  `latentConsistencyLoss_eq_zero_iff_endToEndDynLoss_eq_zero_of_injective`,
  `endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos_of_fiber`,
  `not_forall_latentConsistencyLoss_eq_zero_of_endToEndDynLoss_eq_zero`, `prop_loss`,
  `exists_nondegenerate_endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05045

open scoped BigOperators NNReal

/-! ### Nonnegativity and exact zero-loss characterizations -/

section LossNonnegAndZeroIff

/-- The latent consistency loss `latentConsistencyLoss` is always nonnegative. -/
theorem latentConsistencyLoss_nonneg {X : Type*} {r m : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    0 ≤ latentConsistencyLoss E a B x u M N := by
  rw [latentConsistencyLoss_eq_decoupledLatentLoss]
  exact decoupledLatentLoss_nonneg (controlAffineStep a B) (fun t ↦ E (x t)) u M N

/-- The end-to-end high-dimensional dynamics loss `endToEndDynLoss` is always nonnegative. -/
theorem endToEndDynLoss_nonneg {X : Type*} [NormedAddCommGroup X] {r m : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    0 ≤ endToEndDynLoss E D a B x u M N := by
  rw [endToEndDynLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The control-input autoencoder loss `controlAeLoss` is always nonnegative. -/
theorem controlAeLoss_nonneg {m m' : ℕ}
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (N : ℕ) :
    0 ≤ controlAeLoss Eu Du u N := by
  rw [controlAeLoss_eq_aeLoss]
  exact aeLoss_nonneg Eu Du u N

/-- For nonnegative weights `0 ≤ γ₁`, `0 ≤ γ₂`, `0 ≤ γ₃`, the three-term joint training
objective `multiObjectiveLoss` is nonnegative. -/
theorem multiObjectiveLoss_nonneg {X : Type*} [NormedAddCommGroup X] {r m : ℕ}
    {γ₁ γ₂ γ₃ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃)
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    0 ≤ multiObjectiveLoss γ₁ γ₂ γ₃ E D a B x u M N := by
  rw [multiObjectiveLoss_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg hγ₁ (aeLoss_nonneg E D x N))
      (mul_nonneg hγ₂ (latentConsistencyLoss_nonneg E a B x u M N)))
    (mul_nonneg hγ₃ (endToEndDynLoss_nonneg E D a B x u M N))

/-- For nonnegative weights `0 ≤ γ₁`, `0 ≤ γ₂`, `0 ≤ γ₃`, `0 ≤ γ₄`, the four-term input-encoded
training objective `augmentedMultiObjectiveLoss` is nonnegative. -/
theorem augmentedMultiObjectiveLoss_nonneg {X : Type*} [NormedAddCommGroup X] {r m m' : ℕ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hγ₃ : 0 ≤ γ₃) (hγ₄ : 0 ≤ γ₄)
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
    (Du : EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m') ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) (M N : ℕ) :
    0 ≤ augmentedMultiObjectiveLoss γ₁ γ₂ γ₃ γ₄ E D Eu Du a B x u M N := by
  rw [augmentedMultiObjectiveLoss_def]
  exact add_nonneg
    (multiObjectiveLoss_nonneg hγ₁ hγ₂ hγ₃ E D a B x (fun t ↦ Eu (u t)) M N)
    (mul_nonneg hγ₄ (controlAeLoss_nonneg Eu Du u N))

/-- When `M < N`, `latentConsistencyLoss E a B x u M N = 0` holds if and only if every $l$-step
control-affine rollout prediction matches the encoded state `E (x (k + l))` for all `k < N - M`
and `l ∈ Finset.Icc 1 M`. -/
theorem latentConsistencyLoss_eq_zero_iff {X : Type*} {r m : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) {M N : ℕ} (hMN : M < N) :
    latentConsistencyLoss E a B x u M N = 0 ↔
      ∀ k < N - M, ∀ l ∈ Finset.Icc 1 M,
        controlAffineRollout E a B x u k l = E (x (k + l)) := by
  rw [latentConsistencyLoss_eq_decoupledLatentLoss,
    decoupledLatentLoss_eq_zero_iff (controlAffineStep a B) (fun t ↦ E (x t)) u hMN]
  simp_rw [← controlAffineRollout_def]

/-- When `M < N`, `endToEndDynLoss E D a B x u M N = 0` holds if and only if every decoded
$l$-step control-affine rollout prediction equals `x (k + l)` for all `k < N - M` and
`l ∈ Finset.Icc 1 M`. -/
theorem endToEndDynLoss_eq_zero_iff {X : Type*} [NormedAddCommGroup X] {r m : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)) {M N : ℕ} (hMN : M < N) :
    endToEndDynLoss E D a B x u M N = 0 ↔
      ∀ k < N - M, ∀ l ∈ Finset.Icc 1 M,
        D (controlAffineRollout E a B x u k l) = x (k + l) := by
  rw [endToEndDynLoss_def, mul_eq_zero]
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

end LossNonnegAndZeroIff

/-! ### Forward implication and quantitative Lipschitz bound -/

section ForwardImplication

/-- If the autoencoder reconstructs every training snapshot `x j` (`j < N`) without error, then
zero latent consistency loss implies zero end-to-end dynamics loss. -/
theorem endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hAE : ∀ j < N, D (E (x j)) = x j)
    (hlat : latentConsistencyLoss E a B x u M N = 0) :
    endToEndDynLoss E D a B x u M N = 0 := by
  by_cases hMN : M < N
  · rw [endToEndDynLoss_eq_zero_iff E D a B x u hMN]
    have hlat' := (latentConsistencyLoss_eq_zero_iff E a B x u hMN).mp hlat
    intro k hk l hl
    have hl_le : l ≤ M := (Finset.mem_Icc.mp hl).2
    rw [hlat' k hk l hl]
    exact hAE (k + l) (by omega)
  · have hsub : N - M = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hMN)
    simp [endToEndDynLoss_def, hsub]

/-- On any nonempty dataset (`0 < N`), vanishing mean-squared autoencoder loss `aeLoss` together
with vanishing `latentConsistencyLoss` implies vanishing `endToEndDynLoss`. -/
theorem endToEndDynLoss_eq_zero_of_aeLoss_eq_zero
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hN : 0 < N)
    (hAE : aeLoss E D x N = 0)
    (hlat : latentConsistencyLoss E a B x u M N = 0) :
    endToEndDynLoss E D a B x u M N = 0 :=
  endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero E D a B x u
    ((aeLoss_eq_zero_iff E D x hN).mp hAE) hlat

/-- Quantitative counterpart of the forward loss implication: if the decoder `D` is
$K$-Lipschitz and the autoencoder achieves exact reconstruction on the training snapshots, then
$\mathcal{L}_{\mathrm{dyn}} \le K^2 \mathcal{L}_{\mathrm{lat\text{-}cons}}$. -/
theorem endToEndDynLoss_le_of_lipschitzWith
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ} {K : ℝ≥0}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hLip : LipschitzWith K D)
    (hAE : ∀ j < N, D (E (x j)) = x j) :
    endToEndDynLoss E D a B x u M N ≤
      (K : ℝ) ^ 2 * latentConsistencyLoss E a B x u M N := by
  rw [endToEndDynLoss_def, latentConsistencyLoss_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hk_lt : k < N - M := Finset.mem_range.mp hk
  have hl_le : l ≤ M := (Finset.mem_Icc.mp hl).2
  have hkl_lt : k + l < N := by omega
  have hnorm :
      ‖x (k + l) - D (controlAffineRollout E a B x u k l)‖ ≤
        (K : ℝ) * ‖E (x (k + l)) - controlAffineRollout E a B x u k l‖ := by
    calc
      ‖x (k + l) - D (controlAffineRollout E a B x u k l)‖
        = ‖D (E (x (k + l))) - D (controlAffineRollout E a B x u k l)‖ := by
          rw [hAE (k + l) hkl_lt]
      _ = dist (D (E (x (k + l)))) (D (controlAffineRollout E a B x u k l)) :=
          (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist (E (x (k + l))) (controlAffineRollout E a B x u k l) :=
          hLip.dist_le_mul _ _
      _ = (K : ℝ) * ‖E (x (k + l)) - controlAffineRollout E a B x u k l‖ := by
          rw [dist_eq_norm]
  calc
    ‖x (k + l) - D (controlAffineRollout E a B x u k l)‖ ^ 2
      ≤ ((K : ℝ) * ‖E (x (k + l)) - controlAffineRollout E a B x u k l‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (K : ℝ) ^ 2 * ‖E (x (k + l)) - controlAffineRollout E a B x u k l‖ ^ 2 :=
        mul_pow _ _ 2

end ForwardImplication

/-! ### Decoder fibers, injective sharpness, and failure of the converse -/

section ConverseFailure

/-- When the decoder `D` is injective and exact reconstruction holds on the training snapshots,
vanishing end-to-end dynamics loss is equivalent to vanishing latent consistency loss. -/
theorem latentConsistencyLoss_eq_zero_iff_endToEndDynLoss_eq_zero_of_injective
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hInj : Function.Injective D)
    (hAE : ∀ j < N, D (E (x j)) = x j) :
    endToEndDynLoss E D a B x u M N = 0 ↔
      latentConsistencyLoss E a B x u M N = 0 := by
  refine ⟨fun hdyn ↦ ?_,
    endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero E D a B x u hAE⟩
  by_cases hMN : M < N
  · rw [latentConsistencyLoss_eq_zero_iff E a B x u hMN]
    have hdyn' := (endToEndDynLoss_eq_zero_iff E D a B x u hMN).mp hdyn
    intro k hk l hl
    have hl_le : l ≤ M := (Finset.mem_Icc.mp hl).2
    apply hInj
    rw [hdyn' k hk l hl, hAE (k + l) (by omega)]
  · have hsub : N - M = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hMN)
    simp [latentConsistencyLoss_def, hsub]

/-- Many-to-one decoder fiber mechanism: when `M < N`, if every rollout prediction decodes to
the true snapshot `x (k + l)` while at least one rollout prediction differs from `E (x (k + l))`
in the same decoder fiber, then `endToEndDynLoss` vanishes whereas `latentConsistencyLoss` is
strictly positive. -/
theorem endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos_of_fiber
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ}
    (E : X → EuclideanSpace ℝ (Fin r))
    (D : EuclideanSpace ℝ (Fin r) → X)
    (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (hMN : M < N)
    (hfiber : ∀ k < N - M, ∀ l ∈ Finset.Icc 1 M,
      D (controlAffineRollout E a B x u k l) = x (k + l))
    (hne : ∃ k < N - M, ∃ l ∈ Finset.Icc 1 M,
      controlAffineRollout E a B x u k l ≠ E (x (k + l))) :
    endToEndDynLoss E D a B x u M N = 0 ∧
      0 < latentConsistencyLoss E a B x u M N := by
  refine ⟨(endToEndDynLoss_eq_zero_iff E D a B x u hMN).mpr hfiber, ?_⟩
  refine lt_of_le_of_ne (latentConsistencyLoss_nonneg E a B x u M N) (Ne.symm fun hzero ↦ ?_)
  rcases hne with ⟨k, hk, l, hl, hkl_ne⟩
  exact hkl_ne ((latentConsistencyLoss_eq_zero_iff E a B x u hMN).mp hzero k hk l hl)

/-- For any normed state space `X`, positive latent dimension `0 < r`, positive rollout horizon
`0 < M`, and `M < N`, exact autoencoder reconstruction and vanishing `endToEndDynLoss` do not in
general imply vanishing `latentConsistencyLoss`. -/
theorem not_forall_latentConsistencyLoss_eq_zero_of_endToEndDynLoss_eq_zero
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ}
    (hr : 0 < r) (hM : 0 < M) (hMN : M < N) :
    ¬ ∀ (E : X → EuclideanSpace ℝ (Fin r)) (D : EuclideanSpace ℝ (Fin r) → X)
        (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
        (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
        (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)),
        (∀ j < N, D (E (x j)) = x j) →
          endToEndDynLoss E D a B x u M N = 0 →
            latentConsistencyLoss E a B x u M N = 0 := by
  intro hAll
  let i₀ : Fin r := ⟨0, hr⟩
  let E : X → EuclideanSpace ℝ (Fin r) := fun _ ↦ 0
  let D : EuclideanSpace ℝ (Fin r) → X := fun _ ↦ 0
  let a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
    fun _ ↦ EuclideanSpace.single i₀ 1
  let B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ := fun _ ↦ 0
  let x : ℕ → X := fun _ ↦ 0
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun _ ↦ 0
  have hfiber : ∀ k < N - M, ∀ l ∈ Finset.Icc 1 M,
      D (controlAffineRollout E a B x u k l) = x (k + l) := fun _ _ _ _ ↦ rfl
  have hne : ∃ k < N - M, ∃ l ∈ Finset.Icc 1 M,
      controlAffineRollout E a B x u k l ≠ E (x (k + l)) := by
    refine ⟨0, Nat.sub_pos_of_lt hMN, 1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, ?_⟩
    rw [show (1 : ℕ) = 0 + 1 from rfl, controlAffineRollout_succ]
    intro hEq
    have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin r) ↦ z i₀) hEq
    simp [E, a, B, u, i₀] at hcoord
  have ⟨hdyn, hpos⟩ :=
    endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos_of_fiber E D a B x u hMN hfiber hne
  exact hpos.ne' (hAll E D a B x u (fun _ _ ↦ rfl) hdyn)

/-- Under exact autoencoder reconstruction on the training set, vanishing latent consistency
loss always implies vanishing end-to-end dynamics loss, whereas the converse implication fails
whenever `0 < r`, `0 < M`, and `M < N`. -/
theorem prop_loss
    {X : Type*} [NormedAddCommGroup X] {r m M N : ℕ}
    (hr : 0 < r) (hM : 0 < M) (hMN : M < N) :
    (∀ (E : X → EuclideanSpace ℝ (Fin r)) (D : EuclideanSpace ℝ (Fin r) → X)
        (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
        (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
        (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)),
        (∀ j < N, D (E (x j)) = x j) →
          latentConsistencyLoss E a B x u M N = 0 →
            endToEndDynLoss E D a B x u M N = 0) ∧
      ¬ ∀ (E : X → EuclideanSpace ℝ (Fin r)) (D : EuclideanSpace ℝ (Fin r) → X)
          (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
          (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
          (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m)),
          (∀ j < N, D (E (x j)) = x j) →
            endToEndDynLoss E D a B x u M N = 0 →
              latentConsistencyLoss E a B x u M N = 0 :=
  ⟨fun E D a B x u hAE hlat ↦
      endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero E D a B x u hAE hlat,
    not_forall_latentConsistencyLoss_eq_zero_of_endToEndDynLoss_eq_zero hr hM hMN⟩

/-- Non-degenerate reduced-order (`0 < r < n`) witness on `EuclideanSpace ℝ (Fin n)`: there
exist a linear projection encoder `E`, a piecewise-linear ReLU-realizable decoder `D` and drift
`a`, an input map `B`, an injective state trajectory `x` of pairwise distinct snapshots, and a
control sequence `u` achieving exact snapshot reconstruction (`aeLoss E D x N = 0`), zero
end-to-end dynamics loss (`endToEndDynLoss E D a B x u M N = 0`), and strictly positive latent
consistency loss (`0 < latentConsistencyLoss E a B x u M N`). -/
theorem exists_nondegenerate_endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos
    {r n m M N : ℕ} (hr : 0 < r) (hrn : r < n) (hM : 0 < M) (hMN : M < N) :
    ∃ (E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
      (D : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n))
      (a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
      (B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin n))
      (u : ℕ → EuclideanSpace ℝ (Fin m)),
      Function.Injective x ∧
        (∀ j < N, D (E (x j)) = x j) ∧
        aeLoss E D x N = 0 ∧
        endToEndDynLoss E D a B x u M N = 0 ∧
        0 < latentConsistencyLoss E a B x u M N := by
  let i₀ : Fin r := ⟨0, hr⟩
  let e₀ : Fin n := ⟨r, hrn⟩
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (k : ℝ) • EuclideanSpace.single e₀ 1
  let E : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) :=
    fun y ↦ (y e₀) • EuclideanSpace.single i₀ 1
  let D : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ |z i₀| • EuclideanSpace.single e₀ 1
  let a : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
    fun z ↦ -(|z i₀| + 1) • EuclideanSpace.single i₀ 1
  let B : EuclideanSpace ℝ (Fin r) → Matrix (Fin r) (Fin m) ℝ := fun _ ↦ 0
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun _ ↦ 0
  have hx_inj : Function.Injective x := by
    intro k₁ k₂ hk
    simpa [x, e₀] using congr_arg (fun y : EuclideanSpace ℝ (Fin n) ↦ y e₀) hk
  have hAE_all : ∀ j, D (E (x j)) = x j := by
    intro j
    simp [D, E, x, i₀, e₀]
  have hneg_abs : ∀ m_idx : ℕ,
      |(-(m_idx : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)) i₀| = (m_idx : ℝ) := by
    intro m_idx
    have hm : (0 : ℝ) ≤ m_idx := Nat.cast_nonneg m_idx
    simp [i₀, abs_of_nonneg hm]
  have hroll_succ : ∀ k t,
      controlAffineRollout E a B x u k (t + 1) =
        -((k + (t + 1) : ℕ) : ℝ) • EuclideanSpace.single i₀ 1 := by
    intro k t
    induction t with
    | zero =>
      rw [controlAffineRollout_succ, controlAffineRollout_zero]
      have hk_abs : |(E (x k)) i₀| = (k : ℝ) := by
        simp [E, x, i₀, e₀]
      simp [a, B, u, hk_abs, Nat.cast_add]
    | succ t ih =>
      rw [controlAffineRollout_succ, ih]
      simp only [a, B, u, map_zero, add_zero, hneg_abs (k + (t + 1))]
      congr 1
      push_cast
      ring
  have hfiber : ∀ k < N - M, ∀ l ∈ Finset.Icc 1 M,
      D (controlAffineRollout E a B x u k l) = x (k + l) := by
    intro k _ l hl
    have hl_pos : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hl_pos
    rw [hroll_succ k t]
    simp only [D, x, hneg_abs (k + (t + 1))]
  have hne : ∃ k < N - M, ∃ l ∈ Finset.Icc 1 M,
      controlAffineRollout E a B x u k l ≠ E (x (k + l)) := by
    refine ⟨0, Nat.sub_pos_of_lt hMN, 1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, ?_⟩
    intro hEq
    rw [show (1 : ℕ) = 0 + 1 from rfl, hroll_succ 0 0] at hEq
    have hcoord : (-1 : ℝ) = 1 := by
      simpa [E, x, i₀, e₀] using congr_arg (fun z : EuclideanSpace ℝ (Fin r) ↦ z i₀) hEq
    linarith
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le M) hMN
  have hae : aeLoss E D x N = 0 :=
    (aeLoss_eq_zero_iff E D x hN).mpr fun j _ ↦ hAE_all j
  have ⟨hdyn, hpos⟩ :=
    endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos_of_fiber E D a B x u hMN hfiber hne
  exact ⟨E, D, a, B, x, u, hx_inj, fun j _ ↦ hAE_all j, hae, hdyn, hpos⟩

end ConverseFailure

end Papers.arxiv_2606_05045
