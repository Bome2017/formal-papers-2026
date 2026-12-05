module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen, Ngoc Hung
   Nguyen, Trinh Van Chien, Symeon Chatzinotas, "Multi-Timescale Latent-Action DRL for Joint
   Optimization in Edge-Cloud Networks", arXiv:2607.18288, https://arxiv.org/abs/2607.18288.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18288.SystemModel
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Timescale Latent-Action DRL Formulation, Action Space Encoding, and Rewards

Formalization of Section IV (`main.tex:659–915`) and the resource utilization metric of
Section V.B (`main.tex:996–1001`) of *Multi-Timescale Latent-Action DRL for Joint Optimization
in Edge-Cloud Networks* (`arXiv:2607.18288`).

## Main definitions

- `ppoPolicyRatio`, `ppoClip`, `ppoClipSurrogate`, `tdError`, `gae`, `ppoTotalObjective`:
  PPO clipped surrogate objective, Generalized Advantage Estimation, and total actor–critic
  objective (`eq:clip_objective`, `eq:total_loss_PPO`, `main.tex:668–675`).
- `fullActionDim`, `ActionTriplet`, `binaryToScalarIndex`: long-term combinatorial action space
  dimension `D_{full} = MK + NK + MK^2 + MK`, action mapping table `V_{3 × K(K+1)N}`, and
  binary-to-scalar index encoding (`main.tex:684–721`, `eq:binary_to_scalar_index`).
- `discretizedPower`, `userAvgE2ELatency`, `longTermReward`, `shortTermReward`,
  `avgResourceUtilization`: short-term discretized transmit power (`main.tex:899`), long- and
  short-term rewards (`eq:reward_longterm`, `main.tex:846, 911`), and resource utilization
  (`main.tex:998`).

## Main results

- `ppoPolicyRatio_eq_div`, `ppoClipSurrogate_le_unclipped`, `ppoClipSurrogate_of_nonneg`,
  `ppoClipSurrogate_of_nonpos`, `gae_zero_lambda`, `gae_succ_rec`, `gae_one_lambda_telescope`:
  exact algebraic properties of PPO clipping and GAE.
- `card_longTermBinary_eq_two_pow`: `|𝒜_L| = 2^{D_{full}}` (`main.tex:686`).
- `card_actionTriplet`: `|V| = K(K+1)N` (`main.tex:696`).
- `binaryToScalarIndex_lt`, `binaryToScalarIndex_bijective`: exact bijectivity between
  `{0, 1}^d` and `{0, …, 2^d - 1}` (`eq:binary_to_scalar_index`, `main.tex:719–721`).
- `discretizedPower_inFeasibleP`, `longTermReward_eq_neg_avgE2ELatency`,
  `longTermReward_eq_avg_shortTermReward`: power feasibility and two-timescale reward alignment.
-/

public section

namespace Papers.arxiv_2607_18288

/-! ### Section IV.A: Proximal Policy Optimization (PPO) and GAE (`main.tex:664–676`) -/

/-- Policy probability ratio `r_t(θ) = exp(log π_θ(a_t | s_t) - log π_{θ_{old}}(a_t | s_t))`
(`main.tex:669`). -/
@[expose] noncomputable def ppoPolicyRatio (logPiNew logPiOld : ℝ) : ℝ :=
  Real.exp (logPiNew - logPiOld)

/-- The PPO policy ratio is strictly positive. -/
theorem ppoPolicyRatio_pos (logPiNew logPiOld : ℝ) :
    0 < ppoPolicyRatio logPiNew logPiOld :=
  Real.exp_pos _

/-- When the current and old policies agree, `r_t(θ_{old}) = 1`. -/
theorem ppoPolicyRatio_self (logPi : ℝ) :
    ppoPolicyRatio logPi logPi = 1 := by
  unfold ppoPolicyRatio
  rw [sub_self, Real.exp_zero]

/-- For positive policy probabilities `pNew, pOld > 0`, the log-space ratio equals `pNew / pOld`. -/
theorem ppoPolicyRatio_eq_div {pNew pOld : ℝ} (hNew : 0 < pNew) (hOld : 0 < pOld) :
    ppoPolicyRatio (Real.log pNew) (Real.log pOld) = pNew / pOld := by
  unfold ppoPolicyRatio
  rw [Real.exp_sub, Real.exp_log hNew, Real.exp_log hOld]

/-- Symmetric clipping function `clip(r, 1 - ε, 1 + ε)` (`eq:clip_objective`, `main.tex:668`). -/
@[expose] noncomputable def ppoClip (r eps : ℝ) : ℝ :=
  max (1 - eps) (min r (1 + eps))

/-- For `ε ≥ 0`, `clip(r, 1 - ε, 1 + ε)` lies in `[1 - ε, 1 + ε]`. -/
theorem ppoClip_mem_Icc {r eps : ℝ} (heps : 0 ≤ eps) :
    1 - eps ≤ ppoClip r eps ∧ ppoClip r eps ≤ 1 + eps := by
  unfold ppoClip
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- For `r ∈ [1 - ε, 1 + ε]`, clipping leaves `r` unchanged. -/
theorem ppoClip_of_mem_Icc {r eps : ℝ} (hlo : 1 - eps ≤ r) (hhi : r ≤ 1 + eps) :
    ppoClip r eps = r := by
  unfold ppoClip
  rw [min_eq_left hhi, max_eq_right hlo]

/-- At `r = 1` with `ε ≥ 0`, `clip(1, 1 - ε, 1 + ε) = 1`. -/
theorem ppoClip_one {eps : ℝ} (heps : 0 ≤ eps) : ppoClip 1 eps = 1 :=
  ppoClip_of_mem_Icc (by linarith) (by linarith)

/-- Per-step PPO clipped surrogate integrand
`min(r_t(θ) Â_t, clip(r_t(θ), 1 - ε, 1 + ε) Â_t)` (`eq:clip_objective`, `main.tex:668`). -/
@[expose] noncomputable def ppoClipSurrogate (r adv eps : ℝ) : ℝ :=
  min (r * adv) (ppoClip r eps * adv)

/-- The clipped surrogate is always a pessimistic lower bound on the unclipped objective
`r_t(θ) Â_t`. -/
theorem ppoClipSurrogate_le_unclipped (r adv eps : ℝ) :
    ppoClipSurrogate r adv eps ≤ r * adv :=
  min_le_left _ _

/-- At `r = 1` with `ε ≥ 0`, the clipped surrogate equals the advantage estimate `Â_t`. -/
theorem ppoClipSurrogate_at_one {adv eps : ℝ} (heps : 0 ≤ eps) :
    ppoClipSurrogate 1 adv eps = adv := by
  unfold ppoClipSurrogate
  rw [ppoClip_one heps, one_mul, min_self]

/-- For `ε ≥ 0` and nonnegative advantage `Â_t ≥ 0`, the clipped surrogate clips only from above
at `1 + ε`: `ppoClipSurrogate r adv eps = min r (1 + eps) * adv`. -/
theorem ppoClipSurrogate_of_nonneg {r adv eps : ℝ} (heps : 0 ≤ eps) (hadv : 0 ≤ adv) :
    ppoClipSurrogate r adv eps = min r (1 + eps) * adv := by
  unfold ppoClipSurrogate ppoClip
  have h1 : min (r * adv) (max (1 - eps) (min r (1 + eps)) * adv) =
      min r (max (1 - eps) (min r (1 + eps))) * adv := by
    rw [← min_mul_of_nonneg _ _ hadv]
  rw [h1]
  congr 1
  by_cases hr : r ≤ 1 - eps
  · have hle : r ≤ 1 + eps := by linarith
    rw [min_eq_left hle, max_eq_left hr, min_eq_left hr]
  · push Not at hr
    by_cases hr2 : r ≤ 1 + eps
    · rw [min_eq_left hr2, max_eq_right hr.le, min_self]
    · push Not at hr2
      rw [min_eq_right hr2.le, max_eq_right (by linarith), min_eq_right hr2.le]

/-- For `ε ≥ 0` and nonpositive advantage `Â_t ≤ 0`, the clipped surrogate clips only from below
at `1 - ε`: `ppoClipSurrogate r adv eps = max r (1 - eps) * adv`. -/
theorem ppoClipSurrogate_of_nonpos {r adv eps : ℝ} (heps : 0 ≤ eps) (hadv : adv ≤ 0) :
    ppoClipSurrogate r adv eps = max r (1 - eps) * adv := by
  unfold ppoClipSurrogate ppoClip
  have hmin_max : ∀ a b : ℝ, min (a * adv) (b * adv) = max a b * adv := by
    intro a b
    by_cases hab : a ≤ b
    · rw [max_eq_right hab, min_eq_right (mul_le_mul_of_nonpos_right hab hadv)]
    · push Not at hab
      rw [max_eq_left hab.le, min_eq_left (mul_le_mul_of_nonpos_right hab.le hadv)]
  rw [hmin_max]
  congr 1
  by_cases hr : r ≤ 1 - eps
  · have hle : r ≤ 1 + eps := by linarith
    rw [min_eq_left hle, max_eq_left hr, max_eq_right hr]
  · push Not at hr
    by_cases hr2 : r ≤ 1 + eps
    · rw [min_eq_left hr2, max_eq_right hr.le, max_self, max_eq_left hr.le]
    · push Not at hr2
      have h12 : 1 - eps ≤ 1 + eps := by linarith
      rw [min_eq_right hr2.le, max_eq_right h12, max_eq_left hr2.le, max_eq_left hr.le]

/-- Temporal-difference (TD) error `δ_t = r_t + γ V_φ(s_{t+1}) - V_φ(s_t)`
(`main.tex:669`). -/
@[expose] def tdError (rew γ vNext vCur : ℝ) : ℝ :=
  rew + γ * vNext - vCur

/-- Generalized Advantage Estimation (GAE)
`Â_t = ∑_{l=0}^{N_{rol} - t - 1} (γ λ)^l δ_{t+l}` (`main.tex:669`). -/
@[expose] def gae (γ lam : ℝ) (delta : ℕ → ℝ) (t horizon : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (horizon - t), (γ * lam) ^ l * delta (t + l)

/-- Backward one-step GAE recurrence: for `t < N_{rol}`,
`Â_t = δ_t + γ λ Â_{t+1}`. -/
theorem gae_succ_rec (γ lam : ℝ) (delta : ℕ → ℝ) {t horizon : ℕ} (ht : t < horizon) :
    gae γ lam delta t horizon = delta t + γ * lam * gae γ lam delta (t + 1) horizon := by
  unfold gae
  have hsub : horizon - t = (horizon - (t + 1)) + 1 := by omega
  rw [hsub, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, add_zero]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hidx : t + (l + 1) = t + 1 + l := by omega
  rw [hidx, pow_succ']
  ring

/-- At `λ = 0` and `t < N_{rol}`, GAE collapses to the one-step TD error `δ_t`. -/
theorem gae_zero_lambda (γ : ℝ) (delta : ℕ → ℝ) {t horizon : ℕ} (ht : t < horizon) :
    gae γ 0 delta t horizon = delta t := by
  rw [gae_succ_rec γ 0 delta ht]
  ring

/-- At `λ = 1` and `t ≤ N_{rol}`, GAE telescopes exactly to the discounted Monte Carlo return
with terminal bootstrap value minus the baseline `V(s_t)`. -/
theorem gae_one_lambda_telescope (γ : ℝ) (rew val : ℕ → ℝ) (horizon : ℕ) :
    ∀ t : ℕ, t ≤ horizon →
      gae γ 1 (fun k ↦ tdError (rew k) γ (val (k + 1)) (val k)) t horizon =
        (∑ l ∈ Finset.range (horizon - t), γ ^ l * rew (t + l)) +
          γ ^ (horizon - t) * val horizon - val t := by
  intro t ht
  obtain ⟨k, hk⟩ : ∃ k : ℕ, horizon - t = k := ⟨horizon - t, rfl⟩
  induction k generalizing t with
  | zero =>
    have hteq : t = horizon := by omega
    subst hteq
    unfold gae
    simp
  | succ k ih =>
    have htlt : t < horizon := by omega
    have hstep := gae_succ_rec γ 1 (fun j ↦ tdError (rew j) γ (val (j + 1)) (val j)) htlt
    have hk1 : horizon - (t + 1) = k := by omega
    have hrec := ih (t + 1) (by omega) hk1
    rw [hstep, hrec, hk, Finset.sum_range_succ']
    unfold tdError
    have hmul :
        γ * (∑ l ∈ Finset.range (horizon - (t + 1)), γ ^ l * rew (t + 1 + l)) =
        ∑ l ∈ Finset.range k, γ ^ (l + 1) * rew (t + (l + 1)) := by
      rw [hk1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hidx : t + 1 + l = t + (l + 1) := by omega
      rw [hidx, pow_succ']
      ring
    rw [hk1] at hrec
    calc
      rew t + γ * val (t + 1) - val t +
          γ * 1 * ((∑ l ∈ Finset.range (horizon - (t + 1)), γ ^ l * rew (t + 1 + l)) +
            γ ^ (horizon - (t + 1)) * val horizon - val (t + 1))
        = rew t + γ * (∑ l ∈ Finset.range (horizon - (t + 1)), γ ^ l * rew (t + 1 + l)) +
            γ * γ ^ (horizon - (t + 1)) * val horizon - val t := by ring
      _ = rew t + (∑ l ∈ Finset.range k, γ ^ (l + 1) * rew (t + (l + 1))) +
            γ ^ (k + 1) * val horizon - val t := by
          rw [hmul, hk1, pow_succ']
      _ = (∑ l ∈ Finset.range k, γ ^ (l + 1) * rew (t + (l + 1))) +
            γ ^ 0 * rew (t + 0) + γ ^ (k + 1) * val horizon - val t := by
          simp only [pow_zero, one_mul, add_zero]
          ring

/-- Combined PPO actor–critic training objective
`L_{total}(θ, φ) = L_π(θ) - λ_V L_V(φ) + λ_H H[π_θ(· | s_t)]`
(`eq:total_loss_PPO`, `main.tex:673`). -/
@[expose] def ppoTotalObjective (policyObj criticLoss entropy lamV lamH : ℝ) : ℝ :=
  policyObj - lamV * criticLoss + lamH * entropy

/-! ### Section IV.B: Long-Term Action Space Dimension & Mapping Table (`main.tex:678–722`) -/

/-- Full binary dimension of the unconstrained long-term action space
`D_{full} = MK + NK + MK^2 + MK` (`main.tex:685`). -/
@[expose] def fullActionDim (M K N : ℕ) : ℕ :=
  M * K + N * K + M * K ^ 2 + M * K

/-- Bijection between `{x : ℝ // IsBinary x}` and `Bool`. -/
private noncomputable def isBinaryEquivBool : {x : ℝ // IsBinary x} ≃ Bool where
  toFun x := by classical exact decide (x.1 = 1)
  invFun b := if b then ⟨1, IsBinary.one⟩ else ⟨0, IsBinary.zero⟩
  left_inv x := by
    classical
    rcases x with ⟨v, hv⟩
    rcases hv.eq_zero_or_one with rfl | rfl
    · simp
    · simp
  right_inv b := by
    classical
    cases b <;> simp

/-- Explicit bijection between binary long-term decisions `{b // b.IsBinary}` and the product
of four Boolean arrays of sizes `NK`, `MK`, `MK²`, and `MK` (`main.tex:684–686`). -/
noncomputable def longTermBinaryEquiv (UE ES Svc : Type*) :
    {b : LongTermDecision UE ES Svc // b.IsBinary} ≃
      (ES → Svc → Bool) × (UE → ES → Bool) × (UE → ES → ES → Bool) × (UE → ES → Bool) where
  toFun b :=
    (fun k n ↦ isBinaryEquivBool ⟨b.1.svcDeploy k n, b.2.svcDeploy_bin k n⟩,
     fun m k ↦ isBinaryEquivBool ⟨b.1.userAssoc m k, b.2.userAssoc_bin m k⟩,
     fun m k k' ↦ isBinaryEquivBool ⟨b.1.taskDelegate m k k', b.2.taskDelegate_bin m k k'⟩,
     fun m k ↦ isBinaryEquivBool ⟨b.1.cloudForward m k, b.2.cloudForward_bin m k⟩)
  invFun t :=
    ⟨{ svcDeploy := fun k n ↦ (isBinaryEquivBool.symm (t.1 k n)).1
       userAssoc := fun m k ↦ (isBinaryEquivBool.symm (t.2.1 m k)).1
       taskDelegate := fun m k k' ↦ (isBinaryEquivBool.symm (t.2.2.1 m k k')).1
       cloudForward := fun m k ↦ (isBinaryEquivBool.symm (t.2.2.2 m k)).1 },
     ⟨fun k n ↦ (isBinaryEquivBool.symm (t.1 k n)).2,
      fun m k ↦ (isBinaryEquivBool.symm (t.2.1 m k)).2,
      fun m k k' ↦ (isBinaryEquivBool.symm (t.2.2.1 m k k')).2,
      fun m k ↦ (isBinaryEquivBool.symm (t.2.2.2 m k)).2⟩⟩
  left_inv b := by
    apply Subtype.ext
    ext k n <;>
      simp only [Equiv.symm_apply_apply]
  right_inv t := by
    rcases t with ⟨t1, t2, t3, t4⟩
    ext k n <;>
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Cardinality of the full binary long-term action space (`main.tex:685–686`):
`|𝒜_L| = 2^{D_{full}}` with `D_{full} = MK + NK + MK^2 + MK`. -/
theorem card_longTermBinary_eq_two_pow (UE ES Svc : Type*)
    [Fintype UE] [Fintype ES] [Fintype Svc] :
    Nat.card {b : LongTermDecision UE ES Svc // b.IsBinary} =
      2 ^ fullActionDim (Fintype.card UE) (Fintype.card ES) (Fintype.card Svc) := by
  classical
  rw [Nat.card_congr (longTermBinaryEquiv UE ES Svc), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, fullActionDim]
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

/-- A single candidate row of the long-term action mapping table `𝒱_{3 × K(K+1)N}`
(`main.tex:696, 786–795`), specifying the associated ES `k ∈ K`, the executing server
`k' ∈ K ∪ {cs}` (`none` denotes the cloud server), and the deployed service `n ∈ N`. -/
@[ext]
structure ActionTriplet (ES Svc : Type*) where
  /-- Associated edge server `k ∈ K`. -/
  assocES : ES
  /-- Executing server: `some k'` for ES `k'`, or `none` for the cloud server CS. -/
  execServer : Option ES
  /-- Deployed service `n ∈ N`. -/
  deployedSvc : Svc

/-- Exact row count of the action mapping table (`main.tex:696`):
`|𝒱| = K (K + 1) N`. -/
theorem card_actionTriplet (ES Svc : Type*) [Fintype ES] [Fintype Svc] :
    Nat.card (ActionTriplet ES Svc) =
      Fintype.card ES * (Fintype.card ES + 1) * Fintype.card Svc := by
  let e : ActionTriplet ES Svc ≃ ES × Option ES × Svc :=
    { toFun := fun t ↦ (t.assocES, t.execServer, t.deployedSvc)
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_option]
  ring

/-- Binary-to-scalar action table index `u = ∑_{i=1}^{|v|} v_i 2^{i-1}`
(`eq:binary_to_scalar_index`, `main.tex:719`, 0-indexed over `Fin d`). -/
@[expose] def binaryToScalarIndex {d : ℕ} (v : Fin d → Fin 2) : ℕ :=
  ∑ i : Fin d, (v i).val * 2 ^ i.val

/-- Range bound (`main.tex:721`): for any binary vector `v ∈ {0, 1}^d`,
`u = ∑_{i=0}^{d-1} v_i 2^i < 2^d`. -/
theorem binaryToScalarIndex_lt : ∀ {d : ℕ} (v : Fin d → Fin 2), binaryToScalarIndex v < 2 ^ d
  | 0, _ => by simp [binaryToScalarIndex]
  | d + 1, v => by
    unfold binaryToScalarIndex
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail :
        ∑ x : Fin d, (v x.succ).val * 2 ^ (x.val + 1) =
        2 * binaryToScalarIndex (fun x : Fin d ↦ v x.succ) := by
      unfold binaryToScalarIndex
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_succ]
      ring
    rw [htail]
    have h0 : (v 0).val ≤ 1 := Nat.le_of_lt_succ (v 0).isLt
    have hih : binaryToScalarIndex (fun x : Fin d ↦ v x.succ) < 2 ^ d :=
      binaryToScalarIndex_lt (fun x ↦ v x.succ)
    rw [pow_succ']
    omega

/-- Injectivity of the binary-to-scalar index map (`eq:binary_to_scalar_index`). -/
theorem binaryToScalarIndex_injective :
    ∀ {d : ℕ}, Function.Injective (binaryToScalarIndex (d := d))
  | 0, v, w, _ => Subsingleton.elim v w
  | d + 1, v, w, h => by
    unfold binaryToScalarIndex at h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at h
    have htail : ∀ u : Fin (d + 1) → Fin 2,
        ∑ x : Fin d, (u x.succ).val * 2 ^ (x.val + 1) =
        2 * binaryToScalarIndex (fun x : Fin d ↦ u x.succ) := by
      intro u
      unfold binaryToScalarIndex
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_succ]
      ring
    rw [htail v, htail w] at h
    have h0eq : (v 0).val = (w 0).val := by
      have := (v 0).isLt
      have := (w 0).isLt
      omega
    have hrest :
        binaryToScalarIndex (fun x : Fin d ↦ v x.succ) =
        binaryToScalarIndex (fun x : Fin d ↦ w x.succ) := by omega
    have hsucc := binaryToScalarIndex_injective hrest
    funext i
    refine Fin.cases ?_ ?_ i
    · exact Fin.ext h0eq
    · intro j
      exact congrFun hsucc j

/-- Exact bijectivity of `binaryToScalarIndex` between `{0, 1}^d` and `Fin (2 ^ d)`
(`eq:binary_to_scalar_index`, `main.tex:719–721`). -/
theorem binaryToScalarIndex_bijective (d : ℕ) :
    Function.Bijective (fun v : Fin d → Fin 2 ↦
      (⟨binaryToScalarIndex v, binaryToScalarIndex_lt v⟩ : Fin (2 ^ d))) := by
  have hinj :
      Function.Injective (fun v : Fin d → Fin 2 ↦
        (⟨binaryToScalarIndex v, binaryToScalarIndex_lt v⟩ : Fin (2 ^ d))) := by
    intro v w h
    exact binaryToScalarIndex_injective (congrArg Fin.val h)
  have hcard : Fintype.card (Fin d → Fin 2) = Fintype.card (Fin (2 ^ d)) := by
    simp
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-! ### Section IV.C & V.B: Discretized Power, Rewards, and Resource Utilization -/

/-- Discretized short-term transmit power `p_m[t_s] = (p̂_m[t_s] / 10) P_m^{max}` with
`p̂_m[t_s] ∈ {1, …, 10}` (`main.tex:899`, represented by `level : Fin 10` via `level.val + 1`). -/
@[expose] noncomputable def discretizedPower (level : Fin 10) (pMax : ℝ) : ℝ :=
  ((level.val + 1 : ℕ) : ℝ) / 10 * pMax

/-- Selecting level `5` (`⟨4, _⟩ : Fin 10`) yields half the maximum transmit power
`P_m^{max} / 2`. -/
theorem discretizedPower_half (pMax : ℝ) :
    discretizedPower ⟨4, by omega⟩ pMax = pMax / 2 := by
  unfold discretizedPower
  norm_num
  ring

/-- Every discretized power level lies in `[0, P_m^{max}]` whenever `0 ≤ P_m^{max}`. -/
theorem discretizedPower_mem_Icc (level : Fin 10) {pMax : ℝ} (hp : 0 ≤ pMax) :
    0 ≤ discretizedPower level pMax ∧ discretizedPower level pMax ≤ pMax := by
  unfold discretizedPower
  have h10 : ((level.val + 1 : ℕ) : ℝ) ≤ 10 := by
    exact_mod_cast Nat.succ_le_of_lt level.isLt
  constructor
  · positivity
  · nlinarith

/-- Every discretized power level is strictly positive whenever `0 < P_m^{max}`. -/
theorem discretizedPower_pos (level : Fin 10) {pMax : ℝ} (hp : 0 < pMax) :
    0 < discretizedPower level pMax := by
  unfold discretizedPower
  positivity

/-- Discretized short-term transmit powers are automatically feasible in `𝒫[t_s]` (`setp`,
`main.tex:512, 899`). -/
theorem discretizedPower_inFeasibleP {UE : Type*} (level : UE → Fin 10) {pMax : UE → ℝ}
    (hp : ∀ m : UE, 0 ≤ pMax m) :
    InFeasibleP pMax (fun m ↦ discretizedPower (level m) (pMax m)) :=
  fun m ↦ discretizedPower_mem_Icc (level m) (hp m)

/-- Average e2e latency of UE `m` over the `S` short-term slots within long-term frame `t`:
`τ̄_m^{e2e}[t] = (∑_{s ∈ S} τ_m^{e2e}[t_s]) / S` (`main.tex:848`). -/
@[expose] noncomputable def userAvgE2ELatency {UE Slot : Type*} [Fintype Slot]
    (tauE2E : UE → Slot → ℝ) (m : UE) : ℝ :=
  (∑ s : Slot, tauE2E m s) / (Fintype.card Slot : ℝ)

/-- Long-term agent global reward `R^L[t] = -(1 / M) ∑_{m ∈ M} τ̄_m^{e2e}[t]`
(`eq:reward_longterm`, `main.tex:846`). -/
@[expose] noncomputable def longTermReward {UE Slot : Type*} [Fintype UE] [Fintype Slot]
    (tauE2E : UE → Slot → ℝ) : ℝ :=
  -(1 / (Fintype.card UE : ℝ)) * ∑ m : UE, userAvgE2ELatency tauE2E m

/-- Short-term agent global reward `R^s[t_s] = -(1 / M) ∑_{m ∈ M} τ_m^{e2e}[t_s]`
(`main.tex:911`). -/
@[expose] noncomputable def shortTermReward {UE : Type*} [Fintype UE]
    (tauE2E : UE → ℝ) : ℝ :=
  -(1 / (Fintype.card UE : ℝ)) * ∑ m : UE, tauE2E m

/-- Exact alignment between the long-term reward (`eq:reward_longterm`, `main.tex:846`) and the
negative JSCP average e2e latency objective (`main.tex:480`): `R^L[t] = -ξ`. -/
theorem longTermReward_eq_neg_avgE2ELatency {UE Slot : Type*} [Fintype UE] [Fintype Slot]
    (tauE2E : UE → Slot → ℝ) :
    longTermReward tauE2E = -avgE2ELatency tauE2E := by
  rw [avgE2ELatency_eq_avg_user_avg]
  unfold longTermReward userAvgE2ELatency
  ring

/-- The long-term global reward `R^L[t]` equals the temporal average of the short-term global
rewards `R^s[t_s]` over `s ∈ S` (`main.tex:846, 911`). -/
theorem longTermReward_eq_avg_shortTermReward {UE Slot : Type*} [Fintype UE] [Fintype Slot]
    (tauE2E : UE → Slot → ℝ) :
    longTermReward tauE2E =
      (1 / (Fintype.card Slot : ℝ)) * ∑ s : Slot, shortTermReward (fun m ↦ tauE2E m s) := by
  unfold longTermReward userAvgE2ELatency shortTermReward
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  ring

/-- Average system resource utilization metric (`main.tex:998`):
`η̄ = (1 / (T S (∑_{k ∈ K} f_{max}^k + f_{max}^{cs}))) ∑_{t ∈ T} ∑_{t_s ∈ S} C̃[t, t_s]`. -/
@[expose] noncomputable def avgResourceUtilization {Frame Slot ES : Type*}
    [Fintype Frame] [Fintype Slot] [Fintype ES]
    (fMaxES : ES → ℝ) (fMaxCS : ℝ) (processedCycles : Frame → Slot → ℝ) : ℝ :=
  (1 / ((Fintype.card Frame : ℝ) * (Fintype.card Slot : ℝ) *
      ((∑ k : ES, fMaxES k) + fMaxCS))) *
    ∑ t : Frame, ∑ s : Slot, processedCycles t s

/-- Resource utilization lies in `[0, 1]` whenever processed cycles per slot are nonnegative
and bounded above by total edge-plus-cloud capacity `(∑_k f_{max}^k + f_{max}^{cs}) > 0`. -/
theorem avgResourceUtilization_mem_Icc {Frame Slot ES : Type*}
    [Fintype Frame] [Fintype Slot] [Fintype ES] [Nonempty Frame] [Nonempty Slot]
    {fMaxES : ES → ℝ} {fMaxCS : ℝ} {processedCycles : Frame → Slot → ℝ}
    (hcap : 0 < (∑ k : ES, fMaxES k) + fMaxCS)
    (hnonneg : ∀ t s, 0 ≤ processedCycles t s)
    (hle : ∀ t s, processedCycles t s ≤ (∑ k : ES, fMaxES k) + fMaxCS) :
    0 ≤ avgResourceUtilization fMaxES fMaxCS processedCycles ∧
      avgResourceUtilization fMaxES fMaxCS processedCycles ≤ 1 := by
  unfold avgResourceUtilization
  set C : ℝ := (∑ k : ES, fMaxES k) + fMaxCS
  set T : ℝ := (Fintype.card Frame : ℝ)
  set S : ℝ := (Fintype.card Slot : ℝ)
  have hden : 0 < T * S * C :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)) hcap
  constructor
  · have hsum : 0 ≤ ∑ t : Frame, ∑ s : Slot, processedCycles t s :=
      Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦ hnonneg t s
    positivity
  · have hsum_le : ∑ t : Frame, ∑ s : Slot, processedCycles t s ≤ T * S * C := by
      calc
        ∑ t : Frame, ∑ s : Slot, processedCycles t s
          ≤ ∑ _t : Frame, ∑ _s : Slot, C :=
            Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ hle t s
        _ = T * S * C := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, T, S]
            ring
    have hmul : (1 / (T * S * C)) * (T * S * C) = 1 := by
      exact one_div_mul_cancel hden.ne'
    calc
      (1 / (T * S * C)) * ∑ t : Frame, ∑ s : Slot, processedCycles t s
        ≤ (1 / (T * S * C)) * (T * S * C) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := hmul

end Papers.arxiv_2607_18288
