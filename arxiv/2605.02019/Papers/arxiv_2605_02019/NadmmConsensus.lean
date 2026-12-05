module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anja Hellander, Daniel Axehill,
   "Multi-Agent Motion Planning for Simultaneous Arrival using Time-Reversed Search and
   Distributed Optimal Control", arXiv:2605.02019, https://arxiv.org/abs/2605.02019. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02019.DistributedNadmm
public import PaperLib.Optimization.Control.DirectTranscription

/-!
# Algorithm 3 Parallel Consensus NADMM and ZOH Direct-Transcription Bridge

Formalizes the per-agent augmented Lagrangian `(11)`, parallel consensus Algorithm 3,
fixed-point equivalence with primal consensus and balanced dual multipliers, smooth stationarity,
and zero-order-hold (ZOH) piecewise-linear Euler direct-transcription bridge from Section IV.A of
Hellander and Axehill (`arXiv:2605.02019`).

## Main declarations

- `nadmmAgentAugLag`, `nadmmAgentAugLag_coe_eq_admmAugLagrangian`: per-agent augmented Lagrangian
  `(11)` and exact bridge to `ADMM.admmAugLagrangian`.
- `alg3Consensus`, `alg3DualHalfUpdate`, `alg3DualUpdate`, `alg3Broadcast`, `alg3Broadcast_id`,
  `IsAlg3Step`, `IsAlg3FixedPoint`, `alg3Consensus_eq_avg_add_dual`, `alg3_dual_sum_formula`,
  `alg3_fixedPoint_iff_consensus_and_dual_balanced`, `alg3_fixedPoint_stationarity`:
  parallel consensus NADMM iteration (Algorithm 3, lines 5–11), dual-sum residual identity,
  exact equivalence between Algorithm 3 fixed points and consensus with balanced duals, and
  first-order stationarity.
- `IsMampDiscreteEulerFeasible`, `mampZOHNonlinearProgram`,
  `mamp_zoh_direct_transcription_bridge`, `twoAgentCorridor_zoh_transcription_witness`:
  zero-order-hold direct transcription of continuous-time MAMP onto `Optimization.NonlinearProgram`
  via `Dynamics.piecewiseLinearCurve`, `Dynamics.clampedPiecewiseConstFun`, and
  `Dynamics.discreteRKSum`.

## Source correspondence

Section IV.A (`improvement.tex`, lines 60–90):
- Per-agent augmented Lagrangian `(11)` (`improvement.tex:64-66`):
  `nadmmAgentAugLag`, `nadmmAgentAugLag_coe_eq_admmAugLagrangian`.
- Algorithm 3 (`\label{alg:admm}`, `improvement.tex:69-89`):
  `alg3Consensus`, `alg3DualHalfUpdate`, `alg3DualUpdate`, `alg3Broadcast`, `alg3Broadcast_id`,
  `IsAlg3Step`, `IsAlg3FixedPoint`, `alg3_dual_sum_formula`,
  `alg3_fixedPoint_iff_consensus_and_dual_balanced`, `alg3_fixedPoint_stationarity`.
- Direct transcription (`improvement.tex:61`):
  `IsMampDiscreteEulerFeasible`, `mampZOHNonlinearProgram`,
  `mamp_zoh_direct_transcription_bridge`, `twoAgentCorridor_zoh_transcription_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set
open scoped InnerProductSpace BigOperators Gradient

/-! ### 1. Per-Agent Augmented Lagrangian (11) and Algorithm 3 Consensus NADMM -/

section Algorithm3Consensus

variable {H_u H_ξ H_z : Type*}
variable [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u]
variable [NormedAddCommGroup H_ξ] [InnerProductSpace ℝ H_ξ]
variable [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z]

/-- Per-agent augmented Lagrangian (11) (`improvement.tex:65`):
`ℒ_i((u, ξ̃), ξ, z) = J_i(u, ξ̃) + ⟪z, W (ξ̃ - ξ)⟫_ℝ + (β / 2) * ‖W (ξ̃ - ξ)‖ ^ 2`. -/
noncomputable def nadmmAgentAugLag (J_i : H_u → H_ξ → ℝ) (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (u : H_u) (ξ_tilde : H_ξ) (ξ : H_ξ) (z : H_z) : ℝ :=
  J_i u ξ_tilde + ⟪z, W (ξ_tilde - ξ)⟫_ℝ + (β / 2) * ‖W (ξ_tilde - ξ)‖ ^ 2

omit [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u] in
lemma nadmmAgentAugLag_def (J_i : H_u → H_ξ → ℝ) (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (u : H_u) (ξ_tilde : H_ξ) (ξ : H_ξ) (z : H_z) :
    nadmmAgentAugLag J_i W β u ξ_tilde ξ z =
      J_i u ξ_tilde + ⟪z, W (ξ_tilde - ξ)⟫_ℝ + (β / 2) * ‖W (ξ_tilde - ξ)‖ ^ 2 :=
  rfl

omit [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u] in
@[simp, grind =]
lemma nadmmAgentAugLag_apply (J_i : H_u → H_ξ → ℝ) (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (u : H_u) (ξ_tilde : H_ξ) (ξ : H_ξ) (z : H_z) :
    nadmmAgentAugLag J_i W β u ξ_tilde ξ z =
      J_i u ξ_tilde + ⟪z, W (ξ_tilde - ξ)⟫_ℝ + (β / 2) * ‖W (ξ_tilde - ξ)‖ ^ 2 :=
  rfl

/-- Exact bridge between `nadmmAgentAugLag` and `ADMM.admmAugLagrangian` on the product Hilbert
space `WithLp 2 (H_u × H_ξ)`. -/
theorem nadmmAgentAugLag_coe_eq_admmAugLagrangian
    (J_i : H_u → H_ξ → ℝ) (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (u : H_u) (ξ_tilde : H_ξ) (ξ : H_ξ) (z : H_z) :
    (nadmmAgentAugLag J_i W β u ξ_tilde ξ z : EReal) =
      ADMM.admmAugLagrangian
        (fun p : WithLp 2 (H_u × H_ξ) ↦ (J_i (WithLp.ofLp p).1 (WithLp.ofLp p).2 : EReal))
        (fun _ : H_ξ ↦ (0 : EReal))
        (W.comp (WithLp.sndL 2 ℝ H_u H_ξ)) (-W) 0 β
        (WithLp.toLp 2 (u, ξ_tilde)) ξ z := by
  have hres :
      (W.comp (WithLp.sndL 2 ℝ H_u H_ξ)) (WithLp.toLp 2 (u, ξ_tilde)) + (-W) ξ - 0 =
        W (ξ_tilde - ξ) := by
    simp [sub_eq_add_neg]
  rw [ADMM.admmAugLagrangian_eq, nadmmAgentAugLag_def, hres]
  simp [add_assoc, EReal.coe_add]

/-- Algorithm 3 global consensus averaging step (line 6): `ξ^{s+1} = K⁻¹ • ∑_{j=1}^K ξ̂_j`. -/
noncomputable def alg3Consensus {K : ℕ} (xiHat : Fin K → H_ξ) : H_ξ :=
  (K : ℝ)⁻¹ • ∑ j : Fin K, xiHat j

lemma alg3Consensus_def {K : ℕ} (xiHat : Fin K → H_ξ) :
    alg3Consensus xiHat = (K : ℝ)⁻¹ • ∑ j : Fin K, xiHat j :=
  rfl

@[simp, grind =]
lemma alg3Consensus_apply {K : ℕ} (xiHat : Fin K → H_ξ) :
    alg3Consensus xiHat = (K : ℝ)⁻¹ • ∑ j : Fin K, xiHat j :=
  rfl

/-- Algorithm 3 relaxed half dual update (line 7):
`z_i^{s+1/2} = z_i^s + β (1 - λ) W (ξ̃_i^s - ξ^{s+1})`. -/
noncomputable def alg3DualHalfUpdate (W : H_ξ →L[ℝ] H_z) (β lam : ℝ)
    (xiTilde xi : H_ξ) (z : H_z) : H_z :=
  z + (β * (1 - lam)) • W (xiTilde - xi)

lemma alg3DualHalfUpdate_def (W : H_ξ →L[ℝ] H_z) (β lam : ℝ)
    (xiTilde xi : H_ξ) (z : H_z) :
    alg3DualHalfUpdate W β lam xiTilde xi z = z + (β * (1 - lam)) • W (xiTilde - xi) :=
  rfl

@[simp, grind =]
lemma alg3DualHalfUpdate_apply (W : H_ξ →L[ℝ] H_z) (β lam : ℝ)
    (xiTilde xi : H_ξ) (z : H_z) :
    alg3DualHalfUpdate W β lam xiTilde xi z = z + (β * (1 - lam)) • W (xiTilde - xi) :=
  rfl

/-- Algorithm 3 full dual update (line 9):
`z_i^{s+1} = z_i^{s+1/2} + β W (ξ̃_i^{s+1} - ξ^{s+1})`. -/
noncomputable def alg3DualUpdate (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (xiTildeNext xi : H_ξ) (zHalf : H_z) : H_z :=
  zHalf + β • W (xiTildeNext - xi)

lemma alg3DualUpdate_def (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (xiTildeNext xi : H_ξ) (zHalf : H_z) :
    alg3DualUpdate W β xiTildeNext xi zHalf = zHalf + β • W (xiTildeNext - xi) :=
  rfl

@[simp, grind =]
lemma alg3DualUpdate_apply (W : H_ξ →L[ℝ] H_z) (β : ℝ)
    (xiTildeNext xi : H_ξ) (zHalf : H_z) :
    alg3DualUpdate W β xiTildeNext xi zHalf = zHalf + β • W (xiTildeNext - xi) :=
  rfl

/-- Algorithm 3 agent broadcast estimate (line 10): `ξ̂_i = ξ̃_i^{s+1} + β⁻¹ • W^* z_i^{s+1}`. -/
noncomputable def alg3Broadcast [CompleteSpace H_ξ] [CompleteSpace H_z]
    (W : H_ξ →L[ℝ] H_z) (β : ℝ) (xiTildeNext : H_ξ) (zNext : H_z) : H_ξ :=
  xiTildeNext + β⁻¹ • W.adjoint zNext

/-- For `W = id`, Algorithm 3 line 10 simplifies directly to `ξ̃_i^{s+1} + β⁻¹ • z_i^{s+1}`. -/
@[simp]
theorem alg3Broadcast_id [CompleteSpace H_ξ]
    (β : ℝ) (xiTildeNext zNext : H_ξ) :
    alg3Broadcast (ContinuousLinearMap.id ℝ H_ξ) β xiTildeNext zNext =
      xiTildeNext + β⁻¹ • zNext := by
  have hadj : (ContinuousLinearMap.id ℝ H_ξ).adjoint zNext = zNext := by
    apply ext_inner_right ℝ
    intro w
    simp [ContinuousLinearMap.adjoint_inner_left]
  simp [alg3Broadcast, hadj]

/-- One parallel iteration of Algorithm 3 across `K` agents (`improvement.tex:76-85`). -/
def IsAlg3Step {K : ℕ} [CompleteSpace H_ξ] [CompleteSpace H_z]
    (J : Fin K → H_u → H_ξ → ℝ) (W : Fin K → H_ξ →L[ℝ] H_z) (β lam : ℝ)
    (xiTilde : Fin K → H_ξ) (z : Fin K → H_z) (xiHat : Fin K → H_ξ)
    (xiTildeNext : Fin K → H_ξ) (uTildeNext : Fin K → H_u)
    (xiNext : H_ξ) (zNext : Fin K → H_z) (xiHatNext : Fin K → H_ξ) : Prop :=
  xiNext = alg3Consensus xiHat ∧
    ∀ i : Fin K,
      let zHalf := alg3DualHalfUpdate (W i) β lam (xiTilde i) xiNext (z i)
      (∀ u' ξ', nadmmAgentAugLag (J i) (W i) β (uTildeNext i) (xiTildeNext i) xiNext zHalf ≤
          nadmmAgentAugLag (J i) (W i) β u' ξ' xiNext zHalf) ∧
        zNext i = alg3DualUpdate (W i) β (xiTildeNext i) xiNext zHalf ∧
        xiHatNext i = alg3Broadcast (W i) β (xiTildeNext i) (zNext i)

/-- Fixed point of Algorithm 3. -/
def IsAlg3FixedPoint {K : ℕ} [CompleteSpace H_ξ] [CompleteSpace H_z]
    (J : Fin K → H_u → H_ξ → ℝ) (W : Fin K → H_ξ →L[ℝ] H_z) (β lam : ℝ)
    (xiTilde : Fin K → H_ξ) (uTilde : Fin K → H_u)
    (xi : H_ξ) (z : Fin K → H_z) (xiHat : Fin K → H_ξ) : Prop :=
  IsAlg3Step J W β lam xiTilde z xiHat xiTilde uTilde xi z xiHat

/-- Average of unit-weight broadcasts `ξ̂_j = ξ̃_j + β⁻¹ • z_j` decomposes into the primal
average plus `((K : ℝ) * β)⁻¹ • ∑ j, z j`. -/
theorem alg3Consensus_eq_avg_add_dual {K : ℕ} [CompleteSpace H_ξ]
    (β : ℝ) (xiTilde z : Fin K → H_ξ) :
    alg3Consensus (fun j ↦ alg3Broadcast (ContinuousLinearMap.id ℝ H_ξ) β (xiTilde j) (z j)) =
      ((K : ℝ)⁻¹ • ∑ j : Fin K, xiTilde j) + ((K : ℝ) * β)⁻¹ • ∑ j : Fin K, z j := by
  simp only [alg3Consensus_apply, alg3Broadcast_id, Finset.sum_add_distrib, ← Finset.smul_sum,
    smul_add, smul_smul, mul_inv_rev, mul_comm (β⁻¹)]

omit [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u] in
/-- **Consensus and dual-balance theorem for Algorithm 3**: at any fixed point with `0 < K`,
`β ≠ 0`, `lam ≠ 2` (covering the relaxation regime `lam ∈ (0, 2)` in `improvement.tex:30`), and
unit consensus weights `W i = id`, all local trajectory-horizon copies agree (`xiTilde i = xi`)
and the dual variables sum to zero (`∑ j, z j = 0`). -/
theorem alg3_dual_sum_formula {K : ℕ} [CompleteSpace H_ξ]
    {J : Fin K → H_u → H_ξ → ℝ} {β lam : ℝ} (hK : 0 < K) (hβ : β ≠ 0) (hlam : lam ≠ 2)
    {xiTilde : Fin K → H_ξ} {uTilde : Fin K → H_u}
    {xi : H_ξ} {z : Fin K → H_ξ} {xiHat : Fin K → H_ξ}
    (hfix : IsAlg3FixedPoint J (fun _ ↦ ContinuousLinearMap.id ℝ H_ξ) β lam
      xiTilde uTilde xi z xiHat) :
    (∀ i : Fin K, xiTilde i = xi) ∧ (∑ j : Fin K, z j) = 0 := by
  rcases hfix with ⟨hxi_eq, hagents⟩
  have hcons : ∀ i : Fin K, xiTilde i = xi := by
    intro i
    rcases hagents i with ⟨_, hz_eq, _⟩
    dsimp only at hz_eq
    rw [alg3DualUpdate_apply, alg3DualHalfUpdate_apply, ContinuousLinearMap.id_apply] at hz_eq
    have hsmul : (β * (2 - lam)) • (xiTilde i - xi) = 0 := by
      have hsub := congr_arg (fun w ↦ w - z i) hz_eq
      have hlin : z i + (β * (1 - lam)) • (xiTilde i - xi) + β • (xiTilde i - xi) - z i =
          (β * (2 - lam)) • (xiTilde i - xi) := by
        rw [add_assoc, add_sub_cancel_left, ← add_smul]
        congr 1
        ring
      rw [← hlin, ← hsub, sub_self]
    exact sub_eq_zero.mp
      ((smul_eq_zero.mp hsmul).resolve_left (mul_ne_zero hβ (sub_ne_zero.mpr hlam.symm)))
  have hsum_z : (∑ j : Fin K, z j) = 0 := by
    have hhat : xiHat = fun j ↦ xiTilde j + β⁻¹ • z j := funext fun j ↦ by
      have hh := (hagents j).2.2
      dsimp only at hh
      rwa [alg3Broadcast_id] at hh
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have havg : (K : ℝ)⁻¹ • ∑ j : Fin K, (xiTilde j + β⁻¹ • z j) = xi := by
      rw [← hhat, ← alg3Consensus_apply, ← hxi_eq]
    have hsum_hat : (∑ j : Fin K, (xiTilde j + β⁻¹ • z j)) = (K : ℝ) • xi := by
      have h0 := congr_arg (fun w ↦ (K : ℝ) • w) havg
      rwa [smul_smul, mul_inv_cancel₀ hK_ne, one_smul] at h0
    rw [Finset.sum_add_distrib, ← Finset.smul_sum] at hsum_hat
    have hsum_xi : (∑ j : Fin K, xiTilde j) = (K : ℝ) • xi := by
      simp only [hcons, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℝ K xi).symm
    rw [hsum_xi] at hsum_hat
    have hβz : β⁻¹ • ∑ j : Fin K, z j = 0 := by
      simpa using congr_arg (fun w ↦ w - (K : ℝ) • xi) hsum_hat
    exact (smul_eq_zero.mp hβz).resolve_left (inv_ne_zero hβ)
  exact ⟨hcons, hsum_z⟩

omit [NormedAddCommGroup H_u] [InnerProductSpace ℝ H_u] in
/-- **Complete fixed-point characterization of Algorithm 3**: for `0 < K`, `β ≠ 0`, `lam ≠ 2`,
and `W i = id`, a tuple `(xiTilde, uTilde, xi, z, xiHat)` is an Algorithm 3 fixed point if and only
if all agents agree on `xi`, the dual multipliers balance (`∑ j, z j = 0`), each broadcast equals
`xi + β⁻¹ • z i`, and each `(uTilde i, xi)` minimizes `nadmmAgentAugLag`. -/
theorem alg3_fixedPoint_iff_consensus_and_dual_balanced {K : ℕ} [CompleteSpace H_ξ]
    {J : Fin K → H_u → H_ξ → ℝ} {β lam : ℝ} (hK : 0 < K) (hβ : β ≠ 0) (hlam : lam ≠ 2)
    {xiTilde : Fin K → H_ξ} {uTilde : Fin K → H_u}
    {xi : H_ξ} {z : Fin K → H_ξ} {xiHat : Fin K → H_ξ} :
    IsAlg3FixedPoint J (fun _ ↦ ContinuousLinearMap.id ℝ H_ξ) β lam
        xiTilde uTilde xi z xiHat ↔
      (∀ i : Fin K, xiTilde i = xi) ∧
        (∑ j : Fin K, z j) = 0 ∧
        (∀ i : Fin K, xiHat i = xi + β⁻¹ • z i) ∧
        ∀ i : Fin K, ∀ u' ξ',
          nadmmAgentAugLag (J i) (ContinuousLinearMap.id ℝ H_ξ) β (uTilde i) xi xi (z i) ≤
            nadmmAgentAugLag (J i) (ContinuousLinearMap.id ℝ H_ξ) β u' ξ' xi (z i) := by
  constructor
  · intro hfix
    obtain ⟨hcons, hsum_z⟩ := alg3_dual_sum_formula hK hβ hlam hfix
    rcases hfix with ⟨_, hagents⟩
    refine ⟨hcons, hsum_z, fun i ↦ ?_, fun i u' ξ' ↦ ?_⟩
    · have hh := (hagents i).2.2
      dsimp only at hh
      rw [alg3Broadcast_id, hcons i] at hh
      exact hh
    · have hmin := (hagents i).1
      dsimp only at hmin
      have hhalf : alg3DualHalfUpdate (ContinuousLinearMap.id ℝ H_ξ) β lam (xiTilde i) xi (z i) =
          z i := by
        simp [hcons i]
      rw [hhalf, hcons i] at hmin
      exact hmin u' ξ'
  · rintro ⟨hcons, hsum_z, hhat, hmin⟩
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [alg3Consensus_apply]
      have hsum : (∑ j : Fin K, xiHat j) = (K : ℝ) • xi := by
        simp only [hhat, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Finset.smul_sum, hsum_z, smul_zero, add_zero]
        exact (Nat.cast_smul_eq_nsmul ℝ K xi).symm
      rw [hsum, smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
    · have hhalf : alg3DualHalfUpdate (ContinuousLinearMap.id ℝ H_ξ) β lam (xiTilde i) xi (z i) =
          z i := by
        simp [hcons i]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        rw [hhalf, hcons i]
        exact hmin i
      · dsimp only
        rw [hhalf, alg3DualUpdate_apply, hcons i, sub_self, map_zero, smul_zero, add_zero]
      · dsimp only
        rw [alg3Broadcast_id, hcons i, hhat i]

/-- **Smooth stationarity at an Algorithm 3 fixed point**: if each `J i` has partial gradients
`gu i` and `gξ i` at `(uTilde i, xi)`, then `gu i = 0` for every agent `i` and
`∑ i : Fin K, gξ i = 0`. -/
theorem alg3_fixedPoint_stationarity {K : ℕ} [CompleteSpace H_u] [CompleteSpace H_ξ]
    {J : Fin K → H_u → H_ξ → ℝ} {β lam : ℝ} (hK : 0 < K) (hβ : β ≠ 0) (hlam : lam ≠ 2)
    {xiTilde : Fin K → H_ξ} {uTilde : Fin K → H_u}
    {xi : H_ξ} {z : Fin K → H_ξ} {xiHat : Fin K → H_ξ}
    (hfix : IsAlg3FixedPoint J (fun _ ↦ ContinuousLinearMap.id ℝ H_ξ) β lam
      xiTilde uTilde xi z xiHat)
    {gu : Fin K → H_u} {gξ : Fin K → H_ξ}
    (hgu : ∀ i : Fin K, HasGradientAt (fun u ↦ J i u xi) (gu i) (uTilde i))
    (hgξ : ∀ i : Fin K, HasGradientAt (fun y ↦ J i (uTilde i) y) (gξ i) xi) :
    (∀ i : Fin K, gu i = 0) ∧ (∑ i : Fin K, gξ i) = 0 := by
  obtain ⟨_, hsum_z, _, hmin⟩ :=
    (alg3_fixedPoint_iff_consensus_and_dual_balanced hK hβ hlam).mp hfix
  have hgu_zero : ∀ i : Fin K, gu i = 0 := fun i ↦ by
    have hloc : IsLocalMin (fun u ↦ J i u xi) (uTilde i) :=
      Filter.Eventually.of_forall fun u' ↦ by
        have h := hmin i u' xi
        simpa [nadmmAgentAugLag_def] using h
    have hfd := hloc.hasFDerivAt_eq_zero (hgu i).hasFDerivAt
    exact (InnerProductSpace.toDual ℝ H_u).injective (by simpa using hfd)
  have hgξ_eq : ∀ i : Fin K, gξ i + z i = 0 := fun i ↦ by
    have hloc : IsLocalMin
        (fun y ↦ nadmmAgentAugLag (J i) (ContinuousLinearMap.id ℝ H_ξ) β (uTilde i) y xi (z i))
        xi :=
      Filter.Eventually.of_forall fun y' ↦ hmin i (uTilde i) y'
    have hlin : HasGradientAt (fun y ↦ ⟪z i, y - xi⟫_ℝ) (z i) xi := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : (fun y ↦ ⟪z i, y - xi⟫_ℝ) = fun y ↦ ⟪z i, y⟫_ℝ - ⟪z i, xi⟫_ℝ :=
        funext fun y ↦ inner_sub_right _ _ _
      rw [heq]
      exact (InnerProductSpace.toDual ℝ H_ξ (z i)).hasFDerivAt.sub_const _
    have hpen : HasGradientAt (fun y ↦ (β / 2) * ‖y - xi‖ ^ 2) 0 xi := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsq : HasFDerivAt (fun y ↦ ‖y - xi‖ ^ 2) ((InnerProductSpace.toDual ℝ H_ξ) 0) xi := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : H_ξ) hc] with h hh
        rw [mem_ball_zero_iff] at hh
        simp only [add_sub_cancel_left, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sub_zero, map_zero, zero_apply, Real.norm_eq_abs, abs_sq]
        calc ‖h‖ ^ 2 = ‖h‖ * ‖h‖ := by ring
          _ ≤ c * ‖h‖ := by gcongr
      simpa using hsq.const_mul (β / 2)
    have hgrad : HasGradientAt
        (fun y ↦ nadmmAgentAugLag (J i) (ContinuousLinearMap.id ℝ H_ξ) β (uTilde i) y xi (z i))
        (gξ i + z i) xi := by
      have h0 := ((hgξ i).add hlin).add hpen
      rw [map_zero, add_zero, ← LinearIsometryEquiv.map_add] at h0
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [Prod.map, Pi.add_apply])
    have hfd := hloc.hasFDerivAt_eq_zero hgrad.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ H_ξ).injective (by simpa using hfd)
  refine ⟨hgu_zero, ?_⟩
  have hsum_add : (∑ i : Fin K, (gξ i + z i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hgξ_eq i
  rw [Finset.sum_add_distrib, hsum_z, add_zero] at hsum_add
  exact hsum_add

end Algorithm3Consensus

/-! ### 2. Zero-Order-Hold Direct-Transcription Bridge to Nonlinear Programming -/

section ZOHDirectTranscription

/-- Discrete forward-Euler zero-order-hold feasibility of grid trajectories `(z, u)` over `N`
steps on `[0, t_f]` for a `MampProblem K` (`improvement.tex:61`). -/
def IsMampDiscreteEulerFeasible {K : ℕ} (P : MampProblem K) (N : ℕ) (t_f : ℝ)
    (z : (i : Fin K) → ℕ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℕ → EuclideanSpace ℝ (Fin (P.controlDim i))) : Prop :=
  0 < N ∧ 0 < t_f ∧
    (∀ i : Fin K, z i 0 = P.initState i ∧ z i N = P.goalState i) ∧
    (∀ i : Fin K, ∀ k < N, u i k ∈ (P.agent i).controlSet) ∧
    (∀ i : Fin K, ∀ k < N,
      z i (k + 1) = z i k + Dynamics.timeGridStep 0 t_f N • (P.agent i).f (z i k) (u i k)) ∧
    (∀ i : Fin K, ∀ k ≤ N, z i k ∈ P.freeSpace i) ∧
    (∀ i j : Fin K, i ≠ j → ∀ k ≤ N,
      Disjoint ((P.agent i).footprint (z i k)) ((P.agent j).footprint (z j k)))

/-- Decision variable space for the direct-transcription NLP on `N` steps. -/
abbrev ZOHDecisionSpace {K : ℕ} (P : MampProblem K) (N : ℕ) : Type :=
  ((i : Fin K) → Fin (N + 1) → EuclideanSpace ℝ (Fin (P.stateDim i))) ×
    ((i : Fin K) → Fin N → EuclideanSpace ℝ (Fin (P.controlDim i)))

/-- Equality constraint index type for `mampZOHNonlinearProgram`:
- `inl (i, d)`: initial-state defect `(z_i(0) - x_{s,i})_d = 0`,
- `inr (inl (i, d))`: terminal-state defect `(z_i(N) - x_{i,f})_d = 0`,
- `inr (inr (i, k, d))`: Euler collocation defect
  `(z_i(k+1) - z_i(k) - h f_i(z_i(k), u_i(k)))_d = 0`. -/
abbrev ZOHEqIndex {K : ℕ} (P : MampProblem K) (N : ℕ) : Type :=
  ((i : Fin K) × Fin (P.stateDim i)) ⊕
    (((i : Fin K) × Fin (P.stateDim i)) ⊕
      ((i : Fin K) × Fin N × Fin (P.stateDim i)))

/-- Finite-dimensional equality-constrained `Optimization.NonlinearProgram` produced by
zero-order-hold Euler direct transcription of `P` with `N` time steps on `[0, t_f]`. -/
noncomputable def mampZOHNonlinearProgram {K : ℕ} (P : MampProblem K) (N : ℕ) (t_f : ℝ) :
    Optimization.NonlinearProgram (ZOHDecisionSpace P N) (ZOHEqIndex P N) Empty where
  obj p :=
    ∑ i : Fin K,
      Dynamics.discreteRKSum (fun _ ↦ (P.agent i).runningCost) 0 t_f N
        (fun k ↦ if hk : k < N + 1 then p.1 i ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < N then p.2 i ⟨k, hk⟩ else 0)
  eqCon idx p :=
    match idx with
    | Sum.inl ⟨i, d⟩ => (p.1 i ⟨0, Nat.zero_lt_succ N⟩ - P.initState i) d
    | Sum.inr (Sum.inl ⟨i, d⟩) => (p.1 i ⟨N, Nat.lt_succ_self N⟩ - P.goalState i) d
    | Sum.inr (Sum.inr ⟨i, k, d⟩) =>
        (p.1 i ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ - p.1 i ⟨k.1, Nat.lt_succ_of_lt k.2⟩ -
          Dynamics.timeGridStep 0 t_f N • (P.agent i).f (p.1 i ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
            (p.2 i k)) d
  ineqCon e _ := e.elim

/-- **ZOH direct-transcription bridge (`improvement.tex:61`)**: any discrete Euler-feasible rollout
`(z, u)` lifts to continuous piecewise-linear state trajectories
`x_i = Dynamics.piecewiseLinearCurve 0 t_f N (z i)` and clamped piecewise-constant ZOH controls
`u_i = Dynamics.clampedPiecewiseConstFun 0 t_f N (u i)` such that:
1. each `(x_i, u_i)` is a `Dynamics.IsPiecewiseAdmissibleProcess` for the step-frozen ZOH dynamics
   and matches `P.initState i` and `P.goalState i` at `0` and `t_f`;
2. the step-frozen ZOH running cost integral equals the discrete Riemann-sum objective
   `∑ i, discreteRKSum ...`;
3. the restricted grid decision vector satisfies every equality constraint of
   `mampZOHNonlinearProgram P N t_f`. -/
theorem mamp_zoh_direct_transcription_bridge {K : ℕ} (P : MampProblem K) {N : ℕ} {t_f : ℝ}
    {z : (i : Fin K) → ℕ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u : (i : Fin K) → ℕ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (h_euler : IsMampDiscreteEulerFeasible P N t_f z u) :
    let x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)) :=
      fun i ↦ Dynamics.piecewiseLinearCurve 0 t_f N (z i)
    let u_zoh : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)) :=
      fun i ↦ Dynamics.clampedPiecewiseConstFun 0 t_f N (u i)
    let p_nlp : ZOHDecisionSpace P N :=
      (fun i k ↦ z i k.1, fun i k ↦ u i k.1)
    (∀ i : Fin K,
      Dynamics.IsPiecewiseAdmissibleProcess
        (fun t _ v ↦ (P.agent i).f (Dynamics.clampedPiecewiseConstFun 0 t_f N (z i) t) v)
        (fun t _ v ↦ (P.agent i).runningCost
          (Dynamics.clampedPiecewiseConstFun 0 t_f N (z i) t) v)
        (P.agent i).controlSet 0 t_f (P.initState i) (x i) (u_zoh i) ∧
      x i 0 = P.initState i ∧ x i t_f = P.goalState i) ∧
    (∑ i : Fin K,
      ∫ t in (0 : ℝ)..t_f,
        (P.agent i).runningCost (Dynamics.clampedPiecewiseConstFun 0 t_f N (z i) t) (u_zoh i t)) =
      ∑ i : Fin K,
        Dynamics.discreteRKSum (fun _ ↦ (P.agent i).runningCost) 0 t_f N (z i) (u i) ∧
    (∀ idx : ZOHEqIndex P N, (mampZOHNonlinearProgram P N t_f).eqCon idx p_nlp = 0) := by
  rcases h_euler with ⟨hN, htf, hbound, hu_mem, hstep, _, _⟩
  dsimp only
  refine ⟨fun i ↦ ?_, ?_, fun idx ↦ ?_⟩
  · refine ⟨Dynamics.isPiecewiseAdmissibleProcess_piecewiseLinearCurve_zoh htf hN
        (hbound i).1 (hu_mem i) (hstep i), ?_, ?_⟩
    · rw [Dynamics.piecewiseLinearCurve_left htf hN (z i), (hbound i).1]
    · rw [Dynamics.piecewiseLinearCurve_right htf hN (z i), (hbound i).2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbolza := Dynamics.bolzaCost_piecewiseLinearCurve_zoh
      (P.agent i).runningCost (fun _ ↦ (0 : ℝ)) htf hN (z i) (u i)
    rw [Dynamics.bolzaCost_apply] at hbolza
    simpa only [add_zero] using hbolza
  · rcases idx with ⟨i, d⟩ | ⟨i, d⟩ | ⟨i, k, d⟩
    · simp [mampZOHNonlinearProgram, (hbound i).1]
    · simp [mampZOHNonlinearProgram, (hbound i).2]
    · simp [mampZOHNonlinearProgram, hstep i k.1 k.2]

/-- Discrete 2-step grid trajectory for `twoAgentCorridorProblem` on `[0, 1]`. -/
noncomputable def corridorGridState (i : Fin 2) (k : ℕ) : Workspace2D :=
  if i = 0 then !₂[-2 + 2 * (k : ℝ), 3] else !₂[2 - 2 * (k : ℝ), -3]

/-- Discrete 2-step constant ZOH control for `twoAgentCorridorProblem`. -/
noncomputable def corridorGridCtrl (i : Fin 2) (_ : ℕ) : Workspace2D :=
  if i = 0 then !₂[4, 0] else !₂[-4, 0]

/-- Non-degenerate 2-agent planar ZOH direct-transcription witness on `twoAgentCorridorProblem`
with `N = 2` steps and `t_f = 1`. -/
theorem twoAgentCorridor_zoh_transcription_witness :
    IsMampDiscreteEulerFeasible twoAgentCorridorProblem 2 1 corridorGridState corridorGridCtrl ∧
    (∀ idx : ZOHEqIndex twoAgentCorridorProblem 2,
      (mampZOHNonlinearProgram twoAgentCorridorProblem 2 1).eqCon idx
        (fun i k ↦ corridorGridState i k.1, fun i k ↦ corridorGridCtrl i k.1) = 0) := by
  have hfeas : IsMampDiscreteEulerFeasible twoAgentCorridorProblem 2 1
      corridorGridState corridorGridCtrl := by
    refine ⟨by norm_num, by norm_num, fun i ↦ ?_,
      fun _ _ _ ↦ by
        rw [twoAgentCorridorProblem_agent, planarBoxAgent_controlSet]; exact Set.mem_univ _,
      fun i k _ ↦ ?_, fun i k hk ↦ ?_, fun i j hij k _ ↦ ?_⟩
    · fin_cases i
      · constructor
        · ext d; fin_cases d <;>
            simp [twoAgentCorridorProblem_initState, corridorGridState]
        · ext d; fin_cases d <;>
            simp [twoAgentCorridorProblem_goalState, corridorGridState]; norm_num
      · constructor
        · ext d; fin_cases d <;>
            simp [twoAgentCorridorProblem_initState, corridorGridState]
        · ext d; fin_cases d <;>
            simp [twoAgentCorridorProblem_goalState, corridorGridState]; norm_num
    · have hstep : Dynamics.timeGridStep 0 1 2 = 1 / 2 := by
        simp [Dynamics.timeGridStep_apply]
      rw [twoAgentCorridorProblem_agent, planarBoxAgent_f, hstep]
      fin_cases i
      · ext d; fin_cases d
        · change -2 + 2 * (↑(k + 1) : ℝ) = (-2 + 2 * (k : ℝ)) + (1 / 2 : ℝ) * 4; push_cast; ring
        · change (3 : ℝ) = 3 + (1 / 2 : ℝ) * 0; ring
      · ext d; fin_cases d
        · change 2 - 2 * (↑(k + 1) : ℝ) = (2 - 2 * (k : ℝ)) + (1 / 2 : ℝ) * (-4); push_cast; ring
        · change (-3 : ℝ) = -3 + (1 / 2 : ℝ) * 0; ring
    · refine (MampProblem.mem_freeSpace_iff twoAgentCorridorProblem i _).mpr ?_
      rw [twoAgentCorridorProblem_workspace, twoAgentCorridorProblem_obstacle,
        twoAgentCorridorProblem_agent, planarBoxAgent_footprint]
      have hk_le : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk
      refine ⟨fun q hq ↦ ?_, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
      · fin_cases i
        · change |q 0 - (corridorGridState 0 k) 0| ≤ 1 / 2 ∧
            |q 1 - (corridorGridState 0 k) 1| ≤ 1 / 2 at hq
          change |q 0| ≤ 10 ∧ |q 1| ≤ 10
          have hx : (corridorGridState 0 k) 0 = -2 + 2 * (k : ℝ) := by simp [corridorGridState]
          have hy : (corridorGridState 0 k) 1 = 3 := by simp [corridorGridState]
          rcases abs_le.mp hq.1 with ⟨_, _⟩
          rcases abs_le.mp hq.2 with ⟨_, _⟩
          exact ⟨abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · change |q 0 - (corridorGridState 1 k) 0| ≤ 1 / 2 ∧
            |q 1 - (corridorGridState 1 k) 1| ≤ 1 / 2 at hq
          change |q 0| ≤ 10 ∧ |q 1| ≤ 10
          have hx : (corridorGridState 1 k) 0 = 2 - 2 * (k : ℝ) := by simp [corridorGridState]
          have hy : (corridorGridState 1 k) 1 = -3 := by simp [corridorGridState]
          rcases abs_le.mp hq.1 with ⟨_, _⟩
          rcases abs_le.mp hq.2 with ⟨_, _⟩
          exact ⟨abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · fin_cases i
        · have hq1 : |q 1 - (corridorGridState 0 k) 1| ≤ 1 / 2 := hq.2
          have ho1 : |q 1| ≤ 1 := hq_obs.2
          have hy : (corridorGridState 0 k) 1 = 3 := by simp [corridorGridState]
          rcases abs_le.mp hq1 with ⟨_, _⟩
          rcases abs_le.mp ho1 with ⟨_, _⟩
          linarith
        · have hq1 : |q 1 - (corridorGridState 1 k) 1| ≤ 1 / 2 := hq.2
          have ho1 : |q 1| ≤ 1 := hq_obs.2
          have hy : (corridorGridState 1 k) 1 = -3 := by simp [corridorGridState]
          rcases abs_le.mp hq1 with ⟨_, _⟩
          rcases abs_le.mp ho1 with ⟨_, _⟩
          linarith
    · rw [twoAgentCorridorProblem_agent, twoAgentCorridorProblem_agent, planarBoxAgent_footprint]
      refine Set.disjoint_left.mpr fun q hqi hqj ↦ ?_
      have hqi1 : |q 1 - (corridorGridState i k) 1| ≤ 1 / 2 := hqi.2
      have hqj1 : |q 1 - (corridorGridState j k) 1| ≤ 1 / 2 := hqj.2
      rcases abs_le.mp hqi1 with ⟨_, _⟩
      rcases abs_le.mp hqj1 with ⟨_, _⟩
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at *
      · exact absurd rfl hij
      · have hy0 : (corridorGridState 0 k) 1 = 3 := by simp [corridorGridState]
        have hy1 : (corridorGridState 1 k) 1 = -3 := by simp [corridorGridState]
        linarith
      · have hy1 : (corridorGridState 1 k) 1 = -3 := by simp [corridorGridState]
        have hy0 : (corridorGridState 0 k) 1 = 3 := by simp [corridorGridState]
        linarith
      · exact absurd rfl hij
  exact ⟨hfeas, (mamp_zoh_direct_transcription_bridge twoAgentCorridorProblem hfeas).2.2⟩

end ZOHDirectTranscription

end Papers.arxiv_2605_02019
