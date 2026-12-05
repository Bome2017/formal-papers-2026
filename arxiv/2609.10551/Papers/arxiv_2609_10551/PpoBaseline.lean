module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, "EVTradeMatch: A
Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading", arXiv:2609.10551v1,
https://arxiv.org/abs/2609.10551v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_10551.Baselines

/-!
# Proximal Policy Optimization (PPO) Baseline and Fragile-Event Analysis for EVTradeMatch

Formalization of the PPO learning-based baseline (Section 4.8.3) and feasible-opportunity-space
asymmetry analysis (Section 5.2, `\label{sec:omega_analysis}`) in
Rahman--Barros--Jurdak--Koggalahewa (*EVTradeMatch: A Mobility-Aware Multi-Objective Matching
Framework for EV--EV Energy Trading*, arXiv:2609.10551):

1. **PPO clipped surrogate objective (Schulman et al. 2017)**: `ppoClip`, `ppoClip_mem_Icc`,
   `ppoClip_eq_of_mem_Icc`, `ppoClippedSurrogate`, and upper-bound / clipping theorems.
2. **Generalized Advantage Estimation (GAE, Schulman et al. 2015)**: `tdResidual`, `gaeAdvantage`,
   `gaeAdvantage_lam_zero`, `gaeAdvantage_last`, backward recurrence `gaeAdvantage_castSucc`, and
   `lam = 1` telescoping identity `gaeAdvantage_lam_one`.
3. **Scalarized four-objective reward and MILP bridge**: `ppoStepReward`, `ppoScalarizedReward`,
   `ppoScalarizedReward_eq_sum`, and `ppoScalarizedReward_eq_milp`.
4. **Masked environment rollout**: `ppoValidActions`, `ppoRolloutAux`, `ppoRollout`,
   `ppoMaskedPolicy`, `ppoGreedyRollout`, unconditional `IsSessionSetFeasible`/`IsMilpFeasible`
   safety, `IsMaximalFeasible` termination, and the `3 *` cardinality bound.
5. **Concrete witnesses**: `ppoBaseline_witness`, `omegaAsymmetryInstance`, and
   `fragileEventGreedyBlocking_witness` showing local greedy blocking of a fragile consumer
   decision event despite full aggregate feasibility.

## Main declarations

- `Papers.arxiv_2609_10551.ppoClip`, `Papers.arxiv_2609_10551.ppoClip_mem_Icc`,
  `Papers.arxiv_2609_10551.ppoClip_eq_of_mem_Icc`,
  `Papers.arxiv_2609_10551.ppoClippedSurrogate`,
  `Papers.arxiv_2609_10551.ppoClippedSurrogate_le_of_nonneg`,
  `Papers.arxiv_2609_10551.ppoClippedSurrogate_le_of_nonpos`.
- `Papers.arxiv_2609_10551.tdResidual`, `Papers.arxiv_2609_10551.gaeAdvantage`,
  `Papers.arxiv_2609_10551.gaeAdvantage_lam_zero`,
  `Papers.arxiv_2609_10551.gaeAdvantage_last`,
  `Papers.arxiv_2609_10551.gaeAdvantage_castSucc`,
  `Papers.arxiv_2609_10551.gaeAdvantage_lam_one`.
- `Papers.arxiv_2609_10551.ppoStepReward`, `Papers.arxiv_2609_10551.ppoScalarizedReward`,
  `Papers.arxiv_2609_10551.ppoScalarizedReward_eq_sum`,
  `Papers.arxiv_2609_10551.ppoScalarizedReward_eq_milp`.
- `Papers.arxiv_2609_10551.ppoValidActions`,
  `Papers.arxiv_2609_10551.ppoValidActions_eq_empty_iff_isMaximalFeasible`,
  `Papers.arxiv_2609_10551.ppoRollout`,
  `Papers.arxiv_2609_10551.ppoRollout_isSessionSetFeasible`,
  `Papers.arxiv_2609_10551.ppoRollout_isMilpFeasible`,
  `Papers.arxiv_2609_10551.ppoRollout_isMaximalFeasible`,
  `Papers.arxiv_2609_10551.ppoMaskedPolicy`, `Papers.arxiv_2609_10551.ppoGreedyRollout`,
  `Papers.arxiv_2609_10551.ppoGreedyRollout_def`,
  `Papers.arxiv_2609_10551.ppoGreedyRollout_isMaximalFeasible`,
  `Papers.arxiv_2609_10551.card_le_three_mul_card_of_ppoGreedyRollout`.
- `Papers.arxiv_2609_10551.ppoBaseline_witness`,
  `Papers.arxiv_2609_10551.omegaAsymmetryInstance`,
  `Papers.arxiv_2609_10551.fragileEventGreedyBlocking_witness`.

## Source correspondence

* Section 4 (Research Methodology): Section 4.8.3 (Proximal Policy Optimization).
* Section 5 (Experimental Results): Section 5.2 (Feasible opportunity-space asymmetry analysis).
-/

@[expose] public section

namespace Papers.arxiv_2609_10551

/-! ### 1. PPO clipped surrogate objective (Schulman et al. 2017) -/

section PpoClipping

/-- Ratio clipping function `clip(r, 1 - ε, 1 + ε)` in the PPO surrogate objective. -/
def ppoClip (eps r : ℝ) : ℝ := max (1 - eps) (min r (1 + eps))
lemma ppoClip_def (eps r : ℝ) : ppoClip eps r = max (1 - eps) (min r (1 + eps)) := rfl

/-- When `0 ≤ eps`, `ppoClip eps r` lies in `[1 - eps, 1 + eps]`. -/
theorem ppoClip_mem_Icc {eps : ℝ} (heps : 0 ≤ eps) (r : ℝ) :
    ppoClip eps r ∈ Set.Icc (1 - eps) (1 + eps) := by
  rw [ppoClip_def, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- At unit importance ratio `r = 1` with `0 ≤ eps`, `ppoClip eps 1 = 1`. -/
@[simp, grind =] theorem ppoClip_one {eps : ℝ} (heps : 0 ≤ eps) : ppoClip eps 1 = 1 := by
  rw [ppoClip_def, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Inside the trust region `r ∈ [1 - eps, 1 + eps]`, `ppoClip eps r = r`. -/
theorem ppoClip_eq_of_mem_Icc {eps r : ℝ} (hr : r ∈ Set.Icc (1 - eps) (1 + eps)) :
    ppoClip eps r = r := by
  rw [ppoClip_def, min_eq_left hr.2, max_eq_right hr.1]

/-- PPO clipped surrogate objective `min (r * A, clip(r, 1 - ε, 1 + ε) * A)` (Schulman et al.
2017). -/
def ppoClippedSurrogate (eps r A : ℝ) : ℝ := min (r * A) (ppoClip eps r * A)
lemma ppoClippedSurrogate_def (eps r A : ℝ) :
    ppoClippedSurrogate eps r A = min (r * A) (ppoClip eps r * A) := rfl

/-- At unit importance ratio `r = 1` with `0 ≤ eps`, `ppoClippedSurrogate eps 1 A = A`. -/
@[simp, grind =] theorem ppoClippedSurrogate_one {eps : ℝ} (heps : 0 ≤ eps) (A : ℝ) :
    ppoClippedSurrogate eps 1 A = A := by
  rw [ppoClippedSurrogate_def, ppoClip_one heps, one_mul, min_self]

/-- The clipped surrogate never exceeds the unclipped term `r * A`. -/
theorem ppoClippedSurrogate_le_unclipped (eps r A : ℝ) :
    ppoClippedSurrogate eps r A ≤ r * A := min_le_left _ _

/-- The clipped surrogate never exceeds the clipped term `ppoClip eps r * A`. -/
theorem ppoClippedSurrogate_le_clipped (eps r A : ℝ) :
    ppoClippedSurrogate eps r A ≤ ppoClip eps r * A := min_le_right _ _

/-- Inside `[1 - eps, 1 + eps]`, `ppoClippedSurrogate eps r A` equals `r * A`. -/
theorem ppoClippedSurrogate_eq_of_mem_Icc {eps r : ℝ} (hr : r ∈ Set.Icc (1 - eps) (1 + eps))
    (A : ℝ) : ppoClippedSurrogate eps r A = r * A := by
  rw [ppoClippedSurrogate_def, ppoClip_eq_of_mem_Icc hr, min_self]

/-- For nonnegative advantage `0 ≤ A` and `0 ≤ eps`, the clipped surrogate never exceeds
`(1 + eps) * A`. -/
theorem ppoClippedSurrogate_le_of_nonneg {eps : ℝ} (heps : 0 ≤ eps) (r : ℝ) {A : ℝ}
    (hA : 0 ≤ A) : ppoClippedSurrogate eps r A ≤ (1 + eps) * A :=
  (ppoClippedSurrogate_le_clipped eps r A).trans
    (mul_le_mul_of_nonneg_right (ppoClip_mem_Icc heps r).2 hA)

/-- For nonpositive advantage `A ≤ 0` and `0 ≤ eps`, the clipped surrogate never exceeds
`(1 - eps) * A`. -/
theorem ppoClippedSurrogate_le_of_nonpos {eps : ℝ} (heps : 0 ≤ eps) (r : ℝ) {A : ℝ}
    (hA : A ≤ 0) : ppoClippedSurrogate eps r A ≤ (1 - eps) * A :=
  (ppoClippedSurrogate_le_clipped eps r A).trans
    (mul_le_mul_of_nonpos_right (ppoClip_mem_Icc heps r).1 hA)

end PpoClipping

/-! ### 2. Generalized Advantage Estimation (GAE, Schulman et al. 2015) -/

section GaeEstimation

/-- One-step temporal-difference residual `δ_t = r_t + γ * V(t + 1) - V(t)`. -/
def tdResidual {N : ℕ} (gam : ℝ) (r : Fin N → ℝ) (V : Fin (N + 1) → ℝ) (t : Fin N) : ℝ :=
  r t + gam * V t.succ - V t.castSucc
lemma tdResidual_def {N : ℕ} (gam : ℝ) (r : Fin N → ℝ) (V : Fin (N + 1) → ℝ) (t : Fin N) :
    tdResidual gam r V t = r t + gam * V t.succ - V t.castSucc := rfl

/-- Finite-horizon Generalized Advantage Estimator
`Â_t^{GAE(γ, λ)} = ∑_{k=0}^{N-1-t} (γ λ)^k δ_{t+k}` (Schulman et al. 2015). -/
def gaeAdvantage {N : ℕ} (gam lam : ℝ) (r : Fin N → ℝ) (V : Fin (N + 1) → ℝ) (t : Fin N) : ℝ :=
  ∑ k : Fin (N - t.1), (gam * lam) ^ k.1 * tdResidual gam r V ⟨t.1 + k.1, by omega⟩
lemma gaeAdvantage_def {N : ℕ} (gam lam : ℝ) (r : Fin N → ℝ) (V : Fin (N + 1) → ℝ)
    (t : Fin N) : gaeAdvantage gam lam r V t =
      ∑ k : Fin (N - t.1), (gam * lam) ^ k.1 * tdResidual gam r V ⟨t.1 + k.1, by omega⟩ := rfl

/-- At `λ = 0`, GAE reduces to the one-step TD residual `δ_t`. -/
@[simp, grind =] theorem gaeAdvantage_lam_zero {N : ℕ} (gam : ℝ) (r : Fin N → ℝ)
    (V : Fin (N + 1) → ℝ) (t : Fin N) : gaeAdvantage gam 0 r V t = tdResidual gam r V t := by
  have hm : N - t.1 = (N - t.1 - 1) + 1 := by omega
  let e : Fin (N - t.1) ≃ Fin ((N - t.1 - 1) + 1) := finCongr hm
  rw [gaeAdvantage_def, ← e.symm.sum_comp, Fin.sum_univ_succ]
  have hz : (gam * 0) ^ (e.symm 0).1 *
      tdResidual gam r V ⟨t.1 + (e.symm 0).1, by omega⟩ = tdResidual gam r V t := by
    have h0 : (e.symm 0).1 = 0 := rfl
    simp [h0]
  have hrest : ∀ i : Fin (N - t.1 - 1), (gam * 0) ^ (e.symm i.succ).1 *
      tdResidual gam r V ⟨t.1 + (e.symm i.succ).1, by omega⟩ = 0 := fun i ↦ by
    have hpow : (gam * 0) ^ (e.symm i.succ).1 = 0 := by
      rw [show (e.symm i.succ).1 = i.1 + 1 from rfl, mul_zero, zero_pow (Nat.succ_ne_zero _)]
    rw [hpow, zero_mul]
  rw [hz, Finset.sum_eq_zero (fun i _ ↦ hrest i), add_zero]

/-- At the final step `Fin.last M`, GAE equals `tdResidual gam r V (Fin.last M)`. -/
@[simp, grind =] theorem gaeAdvantage_last {M : ℕ} (gam lam : ℝ) (r : Fin (M + 1) → ℝ)
    (V : Fin (M + 2) → ℝ) :
    gaeAdvantage gam lam r V (Fin.last M) = tdResidual gam r V (Fin.last M) := by
  have hm : M + 1 - (Fin.last M).1 = 1 := by simp
  let e : Fin (M + 1 - (Fin.last M).1) ≃ Fin 1 := finCongr hm
  rw [gaeAdvantage_def, ← e.symm.sum_comp, Fin.sum_univ_one]
  have h0 : (e.symm 0).1 = 0 := rfl
  have hpow0 : (gam * lam) ^ (e.symm 0).1 = 1 := by rw [h0, pow_zero]
  have harg : (⟨(Fin.last M).1 + (e.symm 0).1, by omega⟩ : Fin (M + 1)) = Fin.last M := by
    ext; simp [h0]
  rw [hpow0, one_mul, harg]

/-- Backward temporal recurrence `Â_t = δ_t + γ λ Â_{t+1}` for GAE. -/
theorem gaeAdvantage_castSucc {M : ℕ} (gam lam : ℝ) (r : Fin (M + 1) → ℝ)
    (V : Fin (M + 2) → ℝ) (t : Fin M) :
    gaeAdvantage gam lam r V t.castSucc =
      tdResidual gam r V t.castSucc + gam * lam * gaeAdvantage gam lam r V t.succ := by
  have hsplit : M + 1 - t.castSucc.1 = (M + 1 - t.succ.1) + 1 := by simp; omega
  let e : Fin (M + 1 - t.castSucc.1) ≃ Fin ((M + 1 - t.succ.1) + 1) := finCongr hsplit
  rw [gaeAdvantage_def, gaeAdvantage_def, ← e.symm.sum_comp, Fin.sum_univ_succ, Finset.mul_sum]
  have hhead : (gam * lam) ^ (e.symm 0).1 *
      tdResidual gam r V ⟨t.castSucc.1 + (e.symm 0).1, by omega⟩ =
      tdResidual gam r V t.castSucc := by
    have h0 : (e.symm 0).1 = 0 := rfl
    have hpow0 : (gam * lam) ^ (e.symm 0).1 = 1 := by rw [h0, pow_zero]
    have harg : (⟨t.castSucc.1 + (e.symm 0).1, by omega⟩ : Fin (M + 1)) = t.castSucc := by
      ext; simp [h0]
    rw [hpow0, one_mul, harg]
  rw [hhead]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (gam * lam) ^ (e.symm k.succ).1 = gam * lam * (gam * lam) ^ k.1 := by
    rw [show (e.symm k.succ).1 = k.1 + 1 from rfl, pow_succ']
  have h2 : (⟨t.castSucc.1 + (e.symm k.succ).1, by omega⟩ : Fin (M + 1)) =
      ⟨t.succ.1 + k.1, by omega⟩ := by
    ext; simp [show (e.symm k.succ).1 = k.1 + 1 from rfl]; omega
  rw [h1, h2]; ring

/-- At `λ = 1`, GAE telescopes to the discounted Monte Carlo return minus value baseline:
`Â_t^{GAE(γ, 1)} = ∑_{k=0}^{N-1-t} γ^k r_{t+k} + γ^{N-t} V(N) - V(t)`. -/
theorem gaeAdvantage_lam_one {N : ℕ} (gam : ℝ) (r : Fin N → ℝ) (V : Fin (N + 1) → ℝ)
    (t : Fin N) :
    gaeAdvantage gam 1 r V t =
      (∑ k : Fin (N - t.1), gam ^ k.1 * r ⟨t.1 + k.1, by omega⟩) +
        gam ^ (N - t.1) * V (Fin.last N) - V t.castSucc := by
  suffices hgen : ∀ d : ℕ, ∀ t : Fin N, N - t.1 = d →
      gaeAdvantage gam 1 r V t =
        (∑ k : Fin (N - t.1), gam ^ k.1 * r ⟨t.1 + k.1, by omega⟩) +
          gam ^ (N - t.1) * V (Fin.last N) - V t.castSucc from
    hgen (N - t.1) t rfl
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t hd
    cases N with
    | zero => exact Fin.elim0 t
    | succ M =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ t.isLt) with hlast | hlt
      · have htl : t = Fin.last M := Fin.ext (by simp [hlast])
        rw [htl, gaeAdvantage_last, tdResidual_def]
        have hlen : M + 1 - (Fin.last M).1 = 1 := by simp
        let e : Fin (M + 1 - (Fin.last M).1) ≃ Fin 1 := finCongr hlen
        rw [← e.symm.sum_comp, Fin.sum_univ_one]
        have h0 : (e.symm 0).1 = 0 := rfl
        have hpow0 : gam ^ (e.symm 0).1 = 1 := by rw [h0, pow_zero]
        have harg : (⟨(Fin.last M).1 + (e.symm 0).1, by omega⟩ : Fin (M + 1)) = Fin.last M := by
          ext; simp [h0]
        have hfl2 : (Fin.last M).succ = Fin.last (M + 1) := rfl
        rw [hpow0, one_mul, harg, hlen, pow_one, hfl2]
      · let t' : Fin M := ⟨t.1, hlt⟩
        have ht' : t'.castSucc = t := Fin.ext rfl
        rw [← ht', gaeAdvantage_castSucc, tdResidual_def, mul_one]
        have hsub : M + 1 - t'.succ.1 < d := by rw [← hd]; simp [t']; omega
        rw [ih (M + 1 - t'.succ.1) hsub t'.succ rfl]
        have hsplit : M + 1 - t'.castSucc.1 = (M + 1 - t'.succ.1) + 1 := by simp; omega
        let e : Fin (M + 1 - t'.castSucc.1) ≃ Fin ((M + 1 - t'.succ.1) + 1) := finCongr hsplit
        rw [← e.symm.sum_comp, Fin.sum_univ_succ]
        have hhead : gam ^ (e.symm 0).1 * r ⟨t'.castSucc.1 + (e.symm 0).1, by omega⟩ =
            r t'.castSucc := by
          have h0 : (e.symm 0).1 = 0 := rfl
          have hpow0 : gam ^ (e.symm 0).1 = 1 := by rw [h0, pow_zero]
          have harg : (⟨t'.castSucc.1 + (e.symm 0).1, by omega⟩ : Fin (M + 1)) = t'.castSucc := by
            ext; simp [h0]
          rw [hpow0, one_mul, harg]
        have htail : ∑ k : Fin (M + 1 - t'.succ.1),
              gam ^ (e.symm k.succ).1 * r ⟨t'.castSucc.1 + (e.symm k.succ).1, by omega⟩ =
            gam * ∑ k : Fin (M + 1 - t'.succ.1), gam ^ k.1 * r ⟨t'.succ.1 + k.1, by omega⟩ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : gam ^ (e.symm k.succ).1 = gam * gam ^ k.1 := by
            rw [show (e.symm k.succ).1 = k.1 + 1 from rfl, pow_succ']
          have h2 : (⟨t'.castSucc.1 + (e.symm k.succ).1, by omega⟩ : Fin (M + 1)) =
              ⟨t'.succ.1 + k.1, by omega⟩ := by
            ext; simp [show (e.symm k.succ).1 = k.1 + 1 from rfl]; omega
          rw [h1, h2]; ring
        have hpow : M + 1 - t'.castSucc.1 = (M + 1 - t'.succ.1) + 1 := hsplit
        have hcs : t'.castSucc.succ = t'.succ.castSucc := rfl
        rw [hhead, htail, hpow, pow_succ', hcs]; ring

end GaeEstimation

/-! ### 3. Scalarized four-objective reward and MILP bridge -/

section ScalarizedReward
variable {C S K : Type*} {T : ℕ}

/-- Per-step scalarized PPO reward contribution `w₁ + w₂ * \bar{E} - w₃ * c_mob + w₄ * q` for a
single selected session `s`. -/
noncomputable def ppoStepReward (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ)
    (s : Session C S K T) : ℝ :=
  w₁ + w₂ * inst.maxTransfer s.consumer s.provider s.wcp -
    w₃ * inst.sessionMobilityCost s.consumer s.provider s.wcp +
    w₄ * inst.pairSuit s.consumer s.provider s.wcp
lemma ppoStepReward_def (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ)
    (s : Session C S K T) : ppoStepReward inst w₁ w₂ w₃ w₄ s =
      w₁ + w₂ * inst.maxTransfer s.consumer s.provider s.wcp -
        w₃ * inst.sessionMobilityCost s.consumer s.provider s.wcp +
        w₄ * inst.pairSuit s.consumer s.provider s.wcp := rfl

/-- Episode-level scalarized four-objective PPO reward combining `(f₁, f₂, f₃, f₄)` with fixed
weights `w₁, w₂, w₃, w₄`. -/
noncomputable def ppoScalarizedReward (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ)
    (M : Finset (Session C S K T)) : ℝ :=
  w₁ * sessionSetMatchCount M + w₂ * sessionSetTransferredEnergy inst M -
    w₃ * sessionSetMobilityCost inst M + w₄ * sessionSetSuitability inst M
lemma ppoScalarizedReward_def (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ)
    (M : Finset (Session C S K T)) : ppoScalarizedReward inst w₁ w₂ w₃ w₄ M =
      w₁ * sessionSetMatchCount M + w₂ * sessionSetTransferredEnergy inst M -
        w₃ * sessionSetMobilityCost inst M + w₄ * sessionSetSuitability inst M := rfl

/-- Additivity of `ppoScalarizedReward` across selected sessions. -/
theorem ppoScalarizedReward_eq_sum (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ)
    (M : Finset (Session C S K T)) :
    ppoScalarizedReward inst w₁ w₂ w₃ w₄ M = ∑ s ∈ M, ppoStepReward inst w₁ w₂ w₃ w₄ s := by
  rw [ppoScalarizedReward_def, sessionSetMatchCount_eq_card, sessionSetTransferredEnergy_def,
    sessionSetMobilityCost_def, sessionSetSuitability_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  simp only [ppoStepReward_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_comm _ w₁]

/-- Exact agreement between `ppoScalarizedReward` and the four MILP objectives applied to
`sessionIndicator M`. -/
theorem ppoScalarizedReward_eq_milp [Fintype C] [Fintype S] [Fintype K]
    (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ) (M : Finset (Session C S K T)) :
    ppoScalarizedReward inst w₁ w₂ w₃ w₄ M =
      w₁ * matchCountObj (sessionIndicator M) +
        w₂ * transferredEnergyObj inst (sessionIndicator M) -
        w₃ * mobilityCostObj inst (sessionIndicator M) +
        w₄ * suitabilityObj inst (sessionIndicator M) := by
  rw [ppoScalarizedReward_def, matchCountObj_sessionIndicator,
    transferredEnergyObj_sessionIndicator, mobilityCostObj_sessionIndicator,
    suitabilityObj_sessionIndicator]

end ScalarizedReward

/-! ### 4. Masked sequential PPO environment rollout (Section 4.8.3) -/

section PpoRollout

section PpoPolicyOrder
variable {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Total score-descending order with `sessionTieKey` tie-breaking for `ppoMaskedPolicy`. -/
def ppoPolicyLe (q : Session C S K T → ℝ) (a b : Session C S K T) : Prop :=
  toLex (OrderDual.toDual (q a), sessionTieKey a) ≤
    toLex (OrderDual.toDual (q b), sessionTieKey b)

/-- Transitivity of `ppoPolicyLe`. -/
instance instIsTransPpoPolicyLe (q : Session C S K T → ℝ) :
    IsTrans (Session C S K T) (ppoPolicyLe q) where trans _ _ _ h₁ h₂ := le_trans h₁ h₂

/-- Antisymmetry of `ppoPolicyLe`. -/
instance instAntisymmPpoPolicyLe (q : Session C S K T → ℝ) :
    Std.Antisymm (ppoPolicyLe q) where
  antisymm _ _ h₁ h₂ := by
    have h := le_antisymm h₁ h₂
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact sessionTieKey_injective h.2

/-- Totality of `ppoPolicyLe`. -/
instance instTotalPpoPolicyLe (q : Session C S K T → ℝ) :
    Std.Total (ppoPolicyLe q) where total _ _ := le_total _ _

/-- Deterministic greedy action-mask policy selecting the action in `valid` maximizing score `q`
with lexicographic tie-breaking by `sessionTieKey`. -/
noncomputable def ppoMaskedPolicy (q : Session C S K T → ℝ)
    (_M valid : Finset (Session C S K T)) : Option (Session C S K T) := by
  classical exact (valid.sort (ppoPolicyLe q)).head?

private lemma ppoMaskedPolicy_empty (q : Session C S K T → ℝ) (M : Finset (Session C S K T)) :
    ppoMaskedPolicy q M ∅ = none := by
  classical simp [ppoMaskedPolicy]

/-- On any nonempty mask `valid`, `ppoMaskedPolicy` selects a valid session. -/
lemma ppoMaskedPolicy_valid (q : Session C S K T → ℝ) (M : Finset (Session C S K T))
    {valid : Finset (Session C S K T)} (hne : valid.Nonempty) :
    ∃ s ∈ valid, ppoMaskedPolicy q M valid = some s := by
  classical
  rw [ppoMaskedPolicy]
  let l := valid.sort (ppoPolicyLe q)
  have hlne : l ≠ [] := List.ne_nil_of_length_pos
    (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hne)
  obtain ⟨s, tl, hcons⟩ := List.exists_cons_of_ne_nil hlne
  have hsMem : s ∈ l := by rw [hcons]; exact List.mem_cons_self
  refine ⟨s, (Finset.mem_sort (ppoPolicyLe q)).mp hsMem, ?_⟩
  change l.head? = some s; rw [hcons]; rfl

private lemma ppoMaskedPolicy_eq_some_of_strictMax (q : Session C S K T → ℝ)
    (M : Finset (Session C S K T)) {valid : Finset (Session C S K T)} {s : Session C S K T}
    (hs : s ∈ valid) (hmax : ∀ t ∈ valid, t ≠ s → q t < q s) :
    ppoMaskedPolicy q M valid = some s := by
  classical
  rw [ppoMaskedPolicy]
  let l := valid.sort (ppoPolicyLe q)
  have hlne : l ≠ [] := List.ne_nil_of_length_pos
    (by rw [Finset.length_sort]; exact Finset.card_pos.mpr ⟨s, hs⟩)
  obtain ⟨h, tl, hcons⟩ := List.exists_cons_of_ne_nil hlne
  have hh_l : h ∈ l := by rw [hcons]; exact List.mem_cons_self
  have hhead : h ∈ valid := (Finset.mem_sort (ppoPolicyLe q)).mp hh_l
  have hs_l : s ∈ h :: tl := by rw [← hcons]; exact (Finset.mem_sort (ppoPolicyLe q)).mpr hs
  have heq : h = s := by
    by_contra hne
    have hlt := hmax h hhead hne
    have hs_tl : s ∈ tl := (List.mem_cons.mp hs_l).resolve_left (Ne.symm hne)
    have hpw : (h :: tl).Pairwise (ppoPolicyLe q) := by
      rw [← hcons]; exact valid.pairwise_sort (ppoPolicyLe q)
    have hle : ppoPolicyLe q h s := (List.pairwise_cons.mp hpw).1 s hs_tl
    have hq : q s ≤ q h := (Prod.Lex.toLex_le_toLex'.mp hle).1
    linarith
  subst heq; change l.head? = some h; rw [hcons]; rfl

end PpoPolicyOrder

section PpoEnvRollout
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [DecidableEq C] [DecidableEq S] [DecidableEq K]

/-- Action mask `ppoValidActions inst M`: all candidate sessions in `feasibleUniverse inst` that
can be feasibly inserted into partial matching `M`. -/
noncomputable def ppoValidActions (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : Finset (Session C S K T) :=
  (feasibleUniverse inst).filter fun s ↦ canInsertSession inst M s = true
lemma ppoValidActions_def (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    ppoValidActions inst M =
      (feasibleUniverse inst).filter fun s ↦ canInsertSession inst M s = true := rfl

@[simp, grind =] lemma mem_ppoValidActions_iff (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) (s : Session C S K T) :
    s ∈ ppoValidActions inst M ↔
      s ∈ feasibleUniverse inst ∧ canInsertSession inst M s = true := by
  simp [ppoValidActions_def]

lemma ppoValidActions_insert_ssubset {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} {s : Session C S K T} (hs : s ∈ ppoValidActions inst M) :
    ppoValidActions inst (insert s M) ⊂ ppoValidActions inst M := by
  rw [Finset.ssubset_iff_of_subset fun t ht ↦ by
    obtain ⟨htU, htCan⟩ := (mem_ppoValidActions_iff inst (insert s M) t).mp ht
    exact (mem_ppoValidActions_iff inst M t).mpr
      ⟨htU, canInsertSession_of_subset (Finset.subset_insert s M) htCan⟩]
  refine ⟨s, hs, fun hs' ↦ ?_⟩
  exact notMem_of_canInsertSession ((mem_ppoValidActions_iff inst (insert s M) s).mp hs').2
    (Finset.mem_insert_self s M)

/-- Exact equivalence between an empty PPO action mask and `IsMaximalFeasible` (assuming `M` is
feasible). -/
theorem ppoValidActions_eq_empty_iff_isMaximalFeasible {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M) :
    ppoValidActions inst M = ∅ ↔ IsMaximalFeasible inst M := by
  rw [isMaximalFeasible_iff, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨hM, fun s hsU hsNot hins ↦ h s ?_⟩, fun h s hs ↦ ?_⟩
  · exact (mem_ppoValidActions_iff inst M s).mpr
      ⟨hsU, (insert_isSessionSetFeasible_iff_canInsertSession hM hsNot).mp hins⟩
  · obtain ⟨hsU, hsCan⟩ := (mem_ppoValidActions_iff inst M s).mp hs
    exact h.2 s hsU (notMem_of_canInsertSession hsCan)
      (insert_isSessionSetFeasible_of_canInsertSession hM hsCan)

/-- Recursive masked rollout of an arbitrary stochastic/deterministic PPO `policy` starting from
partial matching `M`, halting when `policy` emits `none` or leaves the action mask. -/
noncomputable def ppoRolloutAux (inst : TradingInstance C S K T)
    (policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T))
    (M : Finset (Session C S K T)) : Finset (Session C S K T) :=
  match policy M (ppoValidActions inst M) with
  | none => M
  | some s =>
    if s ∈ ppoValidActions inst M then
      ppoRolloutAux inst policy (insert s M)
    else M
termination_by (ppoValidActions inst M).card
decreasing_by exact Finset.card_lt_card (ppoValidActions_insert_ssubset (by assumption))

lemma ppoRolloutAux_none {inst : TradingInstance C S K T}
    {policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)}
    {M : Finset (Session C S K T)} (h : policy M (ppoValidActions inst M) = none) :
    ppoRolloutAux inst policy M = M := by
  rw [ppoRolloutAux, h]

lemma ppoRolloutAux_some {inst : TradingInstance C S K T}
    {policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)}
    {M : Finset (Session C S K T)} {s : Session C S K T}
    (h : policy M (ppoValidActions inst M) = some s) (hs : s ∈ ppoValidActions inst M) :
    ppoRolloutAux inst policy M = ppoRolloutAux inst policy (insert s M) := by
  rw [ppoRolloutAux, h]; simp [hs]

/-- Full masked PPO rollout starting from the empty session set `∅`. -/
noncomputable def ppoRollout (inst : TradingInstance C S K T)
    (policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)) :
    Finset (Session C S K T) := ppoRolloutAux inst policy ∅
lemma ppoRollout_def (inst : TradingInstance C S K T)
    (policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)) :
    ppoRollout inst policy = ppoRolloutAux inst policy ∅ := rfl

private lemma ppoRolloutAux_isSessionSetFeasible (inst : TradingInstance C S K T)
    (policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)) :
    ∀ n : ℕ, ∀ M : Finset (Session C S K T), (ppoValidActions inst M).card = n →
      IsSessionSetFeasible inst M → IsSessionSetFeasible inst (ppoRolloutAux inst policy M) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hn hM
    cases hp : policy M (ppoValidActions inst M) with
    | none => rw [ppoRolloutAux_none hp]; exact hM
    | some s =>
      by_cases hs : s ∈ ppoValidActions inst M
      · rw [ppoRolloutAux_some hp hs]
        exact ih (ppoValidActions inst (insert s M)).card
          (hn ▸ Finset.card_lt_card (ppoValidActions_insert_ssubset hs)) (insert s M) rfl
          (insert_isSessionSetFeasible_of_canInsertSession hM
            ((mem_ppoValidActions_iff inst M s).mp hs).2)
      · rw [ppoRolloutAux, hp]; simp only [hs, ↓reduceIte]; exact hM

/-- Unconditional combinatorial feasibility of `ppoRollout` for every policy. -/
theorem ppoRollout_isSessionSetFeasible (inst : TradingInstance C S K T)
    (policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)) :
    IsSessionSetFeasible inst (ppoRollout inst policy) :=
  ppoRolloutAux_isSessionSetFeasible inst policy _ ∅ rfl (IsSessionSetFeasible.empty inst)

/-- Unconditional MILP feasibility of `ppoRollout` for every policy. -/
theorem ppoRollout_isMilpFeasible (inst : TradingInstance C S K T)
    (policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)) :
    IsMilpFeasible inst (sessionIndicator (ppoRollout inst policy)) :=
  (isMilpFeasible_sessionIndicator_iff inst _).mpr (ppoRollout_isSessionSetFeasible inst policy)

private lemma ppoRolloutAux_isMaximalFeasible {inst : TradingInstance C S K T}
    {policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)}
    (hvalid : ∀ M valid, valid.Nonempty → ∃ s ∈ valid, policy M valid = some s) :
    ∀ n : ℕ, ∀ M : Finset (Session C S K T), (ppoValidActions inst M).card = n →
      IsSessionSetFeasible inst M → IsMaximalFeasible inst (ppoRolloutAux inst policy M) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hn hM
    by_cases hne : (ppoValidActions inst M).Nonempty
    · obtain ⟨s, hs, hp⟩ := hvalid M (ppoValidActions inst M) hne
      rw [ppoRolloutAux_some hp hs]
      exact ih (ppoValidActions inst (insert s M)).card
        (hn ▸ Finset.card_lt_card (ppoValidActions_insert_ssubset hs)) (insert s M) rfl
        (insert_isSessionSetFeasible_of_canInsertSession hM
          ((mem_ppoValidActions_iff inst M s).mp hs).2)
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      have hmax := (ppoValidActions_eq_empty_iff_isMaximalFeasible hM).mp hempty
      cases hp : policy M (ppoValidActions inst M) with
      | none => rw [ppoRolloutAux_none hp]; exact hmax
      | some s =>
        rw [ppoRolloutAux, hp]
        simp only [hempty, Finset.notMem_empty, ↓reduceIte]; exact hmax

/-- Whenever `policy` always selects a valid session on any nonempty action mask, `ppoRollout`
terminates in a maximal feasible matching (`IsMaximalFeasible`). -/
theorem ppoRollout_isMaximalFeasible (inst : TradingInstance C S K T)
    {policy : Finset (Session C S K T) → Finset (Session C S K T) → Option (Session C S K T)}
    (hvalid : ∀ M valid, valid.Nonempty → ∃ s ∈ valid, policy M valid = some s) :
    IsMaximalFeasible inst (ppoRollout inst policy) :=
  ppoRolloutAux_isMaximalFeasible hvalid _ ∅ rfl (IsSessionSetFeasible.empty inst)

end PpoEnvRollout

section PpoGreedyRollout
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Deterministic greedy PPO rollout maximizing per-step scalarized reward
`ppoStepReward inst w₁ w₂ w₃ w₄`. -/
noncomputable def ppoGreedyRollout (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ) :
    Finset (Session C S K T) :=
  ppoRollout inst (ppoMaskedPolicy (ppoStepReward inst w₁ w₂ w₃ w₄))

lemma ppoGreedyRollout_def (inst : TradingInstance C S K T) (w₁ w₂ w₃ w₄ : ℝ) :
    ppoGreedyRollout inst w₁ w₂ w₃ w₄ =
      ppoRollout inst (ppoMaskedPolicy (ppoStepReward inst w₁ w₂ w₃ w₄)) := rfl

/-- `ppoGreedyRollout` always produces a maximal feasible matching. -/
theorem ppoGreedyRollout_isMaximalFeasible (inst : TradingInstance C S K T)
    (w₁ w₂ w₃ w₄ : ℝ) : IsMaximalFeasible inst (ppoGreedyRollout inst w₁ w₂ w₃ w₄) :=
  ppoRollout_isMaximalFeasible inst (ppoMaskedPolicy_valid _)

/-- 3-partition-matroid `1 / 3` cardinality guarantee for `ppoGreedyRollout`: any feasible session
set `M'` has size at most `3` times that of `ppoGreedyRollout`. -/
theorem card_le_three_mul_card_of_ppoGreedyRollout (inst : TradingInstance C S K T)
    (w₁ w₂ w₃ w₄ : ℝ) {M' : Finset (Session C S K T)} (hM' : IsSessionSetFeasible inst M') :
    M'.card ≤ 3 * (ppoGreedyRollout inst w₁ w₂ w₃ w₄).card :=
  card_le_three_mul_card_of_isMaximalFeasible hM'
    (ppoGreedyRollout_isMaximalFeasible inst w₁ w₂ w₃ w₄)

end PpoGreedyRollout
end PpoRollout

/-! ### 5. Concrete PPO witness and Section 5.2 fragile-event blocking witness -/

section ConcreteWitnesses

/-- Concrete PPO baseline witness verifying clipped surrogate bounds, 2-step GAE recurrence and
telescoping, scalarized reward MILP equivalence, and `ppoGreedyRollout` maximality on
`baselinesExampleInstance`. -/
theorem ppoBaseline_witness :
    ppoClip (1 / 5) (3 / 2) = 6 / 5 ∧
      ppoClippedSurrogate (1 / 5) (3 / 2) 2 = 12 / 5 ∧
      ppoClip (1 / 5) (1 / 2) = 4 / 5 ∧
      ppoClippedSurrogate (1 / 5) (1 / 2) (-2) = -8 / 5 ∧
      let r : Fin 2 → ℝ := ![1, 2]
      let V : Fin 3 → ℝ := ![0, 1, 2]
      (gaeAdvantage (1 / 2) (1 / 2) r V 0 = 2 ∧
        gaeAdvantage (1 / 2) 1 r V 0 = 5 / 2) ∧
      let M := ppoGreedyRollout baselinesExampleInstance 1 1 24 2
      M = {⟨0, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩} ∧
        IsMaximalFeasible baselinesExampleInstance M ∧
        IsMilpFeasible baselinesExampleInstance (sessionIndicator M) ∧
        ppoScalarizedReward baselinesExampleInstance 1 1 24 2 M = 15 := by
  have hclip1 : ppoClip (1 / 5) (3 / 2) = 6 / 5 := by rw [ppoClip_def]; norm_num
  have hsur1 : ppoClippedSurrogate (1 / 5) (3 / 2) 2 = 12 / 5 := by
    rw [ppoClippedSurrogate_def, hclip1]; norm_num
  have hclip2 : ppoClip (1 / 5) (1 / 2) = 4 / 5 := by rw [ppoClip_def]; norm_num
  have hsur2 : ppoClippedSurrogate (1 / 5) (1 / 2) (-2) = -8 / 5 := by
    rw [ppoClippedSurrogate_def, hclip2]; norm_num
  refine ⟨hclip1, hsur1, hclip2, hsur2, ?_, ?_⟩
  · let r : Fin 2 → ℝ := ![1, 2]
    let V : Fin 3 → ℝ := ![0, 1, 2]
    have hg0 : gaeAdvantage (1 / 2) (1 / 2) r V 0 = 2 := by
      have ht0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      rw [ht0, gaeAdvantage_castSucc, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        gaeAdvantage_last, tdResidual_def, tdResidual_def]
      simp [r, V]; norm_num
    have hg1 : gaeAdvantage (1 / 2) 1 r V 0 = 5 / 2 := by
      rw [gaeAdvantage_lam_one]
      change (∑ k : Fin 2, (1 / 2 : ℝ) ^ k.1 * r ⟨k.1, by omega⟩) +
        (1 / 2 : ℝ) ^ 2 * V (Fin.last 2) - V 0 = 5 / 2
      rw [Fin.sum_univ_two]; simp [r, V]; norm_num
    exact ⟨hg0, hg1⟩
  · set M := ppoGreedyRollout baselinesExampleInstance 1 1 24 2
    set s00 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨0, 0, 0, 0⟩
    set s01 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨0, 1, 0, 0⟩
    set s10 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨1, 0, 0, 0⟩
    set s11 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨1, 1, 0, 0⟩
    have hUniv : feasibleUniverse baselinesExampleInstance = Finset.univ :=
      baselinesExampleInstance_feasibleUniverse
    have hrew : ppoStepReward baselinesExampleInstance 1 1 24 2 s00 = 12 ∧
        ppoStepReward baselinesExampleInstance 1 1 24 2 s01 = 10 ∧
        ppoStepReward baselinesExampleInstance 1 1 24 2 s10 = 7 ∧
        ppoStepReward baselinesExampleInstance 1 1 24 2 s11 = 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [ppoStepReward_def, baselinesExampleInstance_maxTransfer,
          baselinesExampleInstance_pairSuit, baselinesExampleInstance_sessionMobilityCost]
        simp [s00, s01, s10, s11]; norm_num
    have hVal0 : ppoValidActions baselinesExampleInstance ∅ = Finset.univ := by
      ext s; rw [mem_ppoValidActions_iff, hUniv, canInsertSession_eq_true_iff, hUniv]
      refine ⟨fun h ↦ h.1, fun _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun _ hm ↦ absurd hm (Finset.notMem_empty _),
        fun _ hm ↦ absurd hm (Finset.notMem_empty _), by simp⟩⟩
    have hPol0 : ppoMaskedPolicy (ppoStepReward baselinesExampleInstance 1 1 24 2) ∅
        (ppoValidActions baselinesExampleInstance ∅) = some s00 := by
      rw [hVal0]
      refine ppoMaskedPolicy_eq_some_of_strictMax _ ∅ (Finset.mem_univ s00) fun t _ hne ↦ ?_
      rcases t with ⟨i, j, k, t'⟩
      obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t' = 0 := Fin.eq_zero t'
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · change ppoStepReward _ _ _ _ _ s01 < _; linarith
      · change ppoStepReward _ _ _ _ _ s10 < _; linarith
      · change ppoStepReward _ _ _ _ _ s11 < _; linarith
    have hVal1 : ppoValidActions baselinesExampleInstance {s00} = {s11} := by
      ext t; rw [mem_ppoValidActions_iff, hUniv, canInsertSession_eq_true_iff, hUniv,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, hC, hP, _⟩
        rcases t with ⟨i, j, k, t'⟩
        obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t' = 0 := Fin.eq_zero t'
        fin_cases i <;> fin_cases j <;> first | rfl |
          exact absurd rfl (hC s00 (Finset.mem_singleton_self _)) |
          exact absurd rfl (hP s00 (Finset.mem_singleton_self _))
      · rintro rfl
        refine ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ (by decide),
          fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ (by decide), ?_⟩
        rw [rolloutSlotUsage_def, Finset.filter_singleton]
        split_ifs with h
        · simp
        · exact absurd ⟨rfl, rfl⟩ h
    have hPol1 : ppoMaskedPolicy (ppoStepReward baselinesExampleInstance 1 1 24 2) {s00}
        (ppoValidActions baselinesExampleInstance {s00}) = some s11 := by
      rw [hVal1]
      exact ppoMaskedPolicy_eq_some_of_strictMax _ {s00} (Finset.mem_singleton_self _)
        fun t ht hne ↦ absurd (Finset.mem_singleton.mp ht) hne
    have hVal2 : ppoValidActions baselinesExampleInstance {s11, s00} = ∅ := by
      ext t; rw [mem_ppoValidActions_iff, canInsertSession_eq_true_iff]
      simp only [Finset.notMem_empty, iff_false, not_and]; intro _ _ hC hP _
      rcases t with ⟨i, j, k, t'⟩
      obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t' = 0 := Fin.eq_zero t'
      fin_cases i <;> fin_cases j
      · exact hC s00 (by simp) rfl
      · exact hC s00 (by simp) rfl
      · exact hC s11 (by simp) rfl
      · exact hC s11 (by simp) rfl
    have hMEq : M = {s00, s11} := by
      dsimp only [M]
      rw [ppoGreedyRollout_def, ppoRollout_def,
        ppoRolloutAux_some hPol0 (hVal0 ▸ Finset.mem_univ _),
        show insert s00 ∅ = {s00} from rfl,
        ppoRolloutAux_some hPol1 (hVal1 ▸ Finset.mem_singleton_self _),
        ppoRolloutAux_none (hVal2 ▸ ppoMaskedPolicy_empty _ _), Finset.pair_comm]
    have hMax := ppoGreedyRollout_isMaximalFeasible baselinesExampleInstance 1 1 24 2
    have hMilp := (isMilpFeasible_sessionIndicator_iff baselinesExampleInstance _).mpr hMax.1
    have hRew : ppoScalarizedReward baselinesExampleInstance 1 1 24 2 M = 15 := by
      rw [ppoScalarizedReward_eq_sum, hMEq, Finset.sum_pair (by decide)]; linarith
    exact ⟨hMEq, hMax, hMilp, hRew⟩

/-- Concrete instance exhibiting opportunity-space asymmetry: flexible consumer `0` has `2`
feasible opportunities `{⟨0, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩}`, whereas fragile consumer `1` has only `1`
feasible opportunity `{⟨1, 0, 0, 0⟩}` due to tight waiting tolerance. -/
noncomputable def omegaAsymmetryInstance : TradingInstance (Fin 2) (Fin 2) (Fin 1) 1 where
  distC _ _ := 1; distS _ _ := 1
  arrC i _ := if i = 0 then 1 / 2 else 0
  arrS j _ := if j = 0 then 1 / 2 else 3 / 4
  waitC _ := 1 / 2; waitS _ := 1 / 2
  demandC i := if i = 0 then 20 else 15
  supplyS j := if j = 0 then 25 else 10
  chargeSpeed _ := 25; cap _ _ := 2; slotDur := 1
  distMaxC := 10; distMaxS := 10; rawScoreC _ _ := 0; rawScoreS _ _ := 0
  distNorm := 10; waitNorm := 1; weightDist := 1 / 2; weightWait := 1 / 2

private lemma omegaAsymmetry_mem_univ_iff (s : Session (Fin 2) (Fin 2) (Fin 1) 1) :
    s ∈ feasibleUniverse omegaAsymmetryInstance ↔
      s = ⟨0, 0, 0, 0⟩ ∨ s = ⟨0, 1, 0, 0⟩ ∨ s = ⟨1, 0, 0, 0⟩ := by
  rw [mem_feasibleUniverse_iff_bounds]; rcases s with ⟨i, j, k, t⟩
  obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t = 0 := Fin.eq_zero t
  fin_cases i <;> fin_cases j <;>
    simp [omegaAsymmetryInstance, TradingInstance.slotIndC_eq_one_iff,
      TradingInstance.slotIndS_eq_one_iff] <;> norm_num

/-- Concrete greedy blocking witness on `omegaAsymmetryInstance`: consumer `0` has `2` feasible
sessions and consumer `1` has only `1` (`fragile`), yet pure-energy greedy matching
(`wE = 1, wq = 0, wm = 0`) selects `{⟨0, 0, 0, 0⟩}` and leaves fragile consumer `1` unmatched
despite full aggregate feasibility `M* = {⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩}` matching both consumers with
higher energy (`25 > 20`). -/
theorem fragileEventGreedyBlocking_witness :
    let inst := omegaAsymmetryInstance
    let s00 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨0, 0, 0, 0⟩
    let s01 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨0, 1, 0, 0⟩
    let s10 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨1, 0, 0, 0⟩
    let Mopt : Finset (Session (Fin 2) (Fin 2) (Fin 1) 1) := {s01, s10}
    ((feasibleUniverse inst).filter fun s ↦ s.consumer = 0).card = 2 ∧
      ((feasibleUniverse inst).filter fun s ↦ s.consumer = 1).card = 1 ∧
      greedyMatch inst 1 0 0 = {s00} ∧
      (∀ s ∈ greedyMatch inst 1 0 0, s.consumer ≠ 1) ∧
      IsSessionSetFeasible inst Mopt ∧
      (greedyMatch inst 1 0 0).card < Mopt.card ∧
      sessionSetTransferredEnergy inst (greedyMatch inst 1 0 0) <
        sessionSetTransferredEnergy inst Mopt := by
  intro inst s00 s01 s10 Mopt
  have hUniv : feasibleUniverse inst = {s00, s01, s10} := by
    ext s; rw [omegaAsymmetry_mem_univ_iff]; simp [s00, s01, s10]
  have hf0 : ((feasibleUniverse inst).filter fun s ↦ s.consumer = 0) = {s00, s01} := by
    rw [hUniv]; decide
  have hf1 : ((feasibleUniverse inst).filter fun s ↦ s.consumer = 1) = {s10} := by
    rw [hUniv]; decide
  have hu : greedyUtility inst 1 0 0 s00 = 20 ∧ greedyUtility inst 1 0 0 s01 = 10 ∧
      greedyUtility inst 1 0 0 s10 = 15 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [greedyUtility_def, TradingInstance.maxTransfer_def, transferCap_def]
      simp [inst, omegaAsymmetryInstance, s00, s01, s10]; norm_num
  have hOrder : greedyOrder inst 1 0 0 = [s00, s10, s01] := by
    classical
    rw [greedyOrder_def, show feasibleUniverse inst = ([s00, s10, s01] : List _).toFinset from by
        rw [hUniv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false]; tauto,
      List.toFinset_sort (greedyLe inst 1 0 0) (by decide)]
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · rcases (by simpa using hx : x = s10 ∨ x = s01) with rfl | rfl <;>
        exact greedyLe_of_greedyUtility_lt (by linarith)
    · rw [List.mem_singleton.mp hx]; exact greedyLe_of_greedyUtility_lt (by linarith)
  have hGreedy : greedyMatch inst 1 0 0 = {s00} := by
    have hc0 : canInsertSession inst ∅ s00 = true := by
      rw [canInsertSession_eq_true_iff, hUniv]
      exact ⟨by simp, fun _ hm ↦ absurd hm (Finset.notMem_empty _),
        fun _ hm ↦ absurd hm (Finset.notMem_empty _), by simp [inst, omegaAsymmetryInstance]⟩
    have hc1 : canInsertSession inst {s00} s10 = false := by
      rw [canInsertSession_eq_false_iff]; exact Or.inr (Or.inr (Or.inl ⟨s00, by simp, rfl⟩))
    have hc2 : canInsertSession inst {s00} s01 = false := by
      rw [canInsertSession_eq_false_iff]; exact Or.inr (Or.inl ⟨s00, by simp, rfl⟩)
    rw [greedyMatch_def, hOrder, sequentialRollout_def, List.foldl_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd hc0 h), show insert s00 ∅ = {s00} from rfl,
      List.foldl_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hc1])), List.foldl_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hc2])), List.foldl_nil]
  have hMopt : IsSessionSetFeasible inst Mopt :=
    ⟨fun s hs ↦ by rw [hUniv]; rcases (by simpa [Mopt] using hs : s = s01 ∨ s = s10) with
        rfl | rfl <;> simp,
      fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide,
      fun k t ↦ by fin_cases k; fin_cases t; exact show _ ≤ 2 by decide⟩
  have hE1 : sessionSetTransferredEnergy inst {s00} = 20 := by
    rw [sessionSetTransferredEnergy_def, Finset.sum_singleton,
      TradingInstance.maxTransfer_def, transferCap_def]
    simp [inst, omegaAsymmetryInstance, s00]; norm_num
  have hE2 : sessionSetTransferredEnergy inst Mopt = 25 := by
    rw [sessionSetTransferredEnergy_def, Finset.sum_pair (by decide),
      TradingInstance.maxTransfer_def, TradingInstance.maxTransfer_def,
      transferCap_def, transferCap_def]
    simp [inst, omegaAsymmetryInstance, s01, s10]; norm_num
  refine ⟨by rw [hf0]; decide, by rw [hf1]; decide, hGreedy,
    fun s hs ↦ by rw [hGreedy, Finset.mem_singleton] at hs; subst hs; decide,
    hMopt, by rw [hGreedy]; decide, ?_⟩
  rw [hGreedy, hE1, hE2]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2609_10551
