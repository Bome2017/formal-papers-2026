module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.MomentumHitting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Momentum Hitting Theorem and Positive-`λ` Counterexample

Formalization of the sound balanced (`λ = 0`) version of `thm:main_momentum_hitting` and the
`λ = 1` (`κ = 1`) counterexample documenting Erratum E3
(`main_momentum_hitting_lambda_pos_counterexample`, `main_momentum_hitting_lambda_one_no_O_inv_n`).

## Main declarations

- `bgMoveKernel_zero_eq_balMoveKernel`, `directionalImbalanceSup_bgMoveKernel_zero_le`:
  equivalence between `bgMoveKernel` at `λ = 0` and canonical `balMoveKernel`, with
  `Δ ≤ (κ^2 - 1) / (κ^2 + 1) ≤ κ - 1`.
- `main_momentum_hitting_balanced`, `main_momentum_hitting_balanced_of_kappa`: sound `λ = 0`
  theorems yielding `Θ_c(n^2)` vs. `O_{c,c_χ}(n)` hitting times and `Ω_{c,c_χ}(n)` speedup.
- `main_momentum_hitting_lambda_pos_counterexample`,
  `main_momentum_hitting_lambda_one_no_O_inv_n`: Erratum E3 counterexample (`Δ = 1 / 5` for every
  `n ≥ 3` at `λ = 1` and `κ = 1`).

## Source correspondence (`arXiv:2606.28301v1`)

- `main/main_results.tex`: `\label{thm:main_momentum_hitting}` (`λ = 0` specialization and `λ = 1`
  Erratum E3 counterexample on `Bool`, showing `Δ ≥ 1 / 5` when `κ = 1` for every `n ≥ 3`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28301

/-! ### Main Hitting Theorem (`thm:main_momentum_hitting`) and Erratum E3 Counterexample -/

section MainTheoremAndErratum

/-- At `λ = 0` with canonical single-site depth coefficients `s_k = sCoeff n k 1` and terminal
anchoring, `bgMoveKernel` equals the canonical balanced AOAR-VGB kernel `balMoveKernel`. -/
theorem bgMoveKernel_zero_eq_balMoveKernel {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hanc : isTerminalAnchored vHat tau) (hn : 0 < n) (hZ : 0 < normConst piRef tau) :
    bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0 =
      balMoveKernel piRef vHat (fun k ↦ if k = 0 then 1 else (k : ℝ))
        (fun k ↦ if k = n then 1 else ((n - k : ℕ) : ℝ)) := by
  let beta : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (k : ℝ)
  let alpha : ℕ → ℝ := fun k ↦ if k = n then 1 else ((n - k : ℕ) : ℝ)
  have hbg := (bg_aoar_stationarity hpi htau hv hn hZ
    (fun k hk ↦ sCoeff_pos (n := n) (k := k) (r := 1) (by omega)) 0 le_rfl).2.1
  have hbeta : ∀ k, k < n → 0 < beta k := fun k _ ↦ by
    dsimp [beta]; split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)]
  have halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < alpha k := fun k _ _ ↦ by
    dsimp [alpha]; split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)]
  have hbal := (balanced_weighted_graph hpi hv hanc hn hZ zero_lt_one hbeta halpha le_rfl).2.1
  have hsg : ∀ k, k < n → sCoeff n k 1 = balDepthWeight beta alpha 1 (k + 1) := fun k hk ↦ by
    dsimp only [beta, alpha]
    rw [sCoeff_single, (canonical_balanced_aoar hpi htau hn hZ).1 (k + 1) (by omega) hk,
      Nat.add_sub_cancel]
  rw [hbg, bgEdgeWeight_zero_eq_balEdgeWeight piRef tau hanc hsg, hbal]

/-- Under `κ`-multiplicative accuracy, the `λ = 0` interior directional imbalance supremum
satisfies `Δ ≤ (κ^2 - 1) / (κ^2 + 1) ≤ κ - 1`. -/
theorem directionalImbalanceSup_bgMoveKernel_zero_le {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [MeasurableSpace (MaskedState n V)]
    [MeasurableSingletonClass (MaskedState n V)] {piRef tau : LeafSeq n V → ℝ}
    (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y) (hZ : 0 < normConst piRef tau)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    (hn : 0 < n) :
    directionalImbalanceSup (posSupport piRef tau)
        (bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0) ≤
      (kappa ^ 2 - 1) / (kappa ^ 2 + 1) ∧ (kappa ^ 2 - 1) / (kappa ^ 2 + 1) ≤ kappa - 1 := by
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc; have hk_ge1 : 1 ≤ kappa := hacc'.1
  rw [bgMoveKernel_zero_eq_balMoveKernel hpi htau (isKappaAccurate_nonneg hpi htau hacc)
    hacc'.2.2 hn hZ]
  refine ⟨directionalImbalanceSup_le _ (div_nonneg (by nlinarith) (by positivity))
    fun z hz hk1 hkn ↦ (balMoveKernel_kappa_ratio_bounds hpi htau hacc
      (fun k hk1 _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
      (fun k _ hkn ↦ ite_eq_right_iff.mpr fun h ↦ by omega) hz hk1 hkn).2.2.2.2.2.2.2.2.2.2,
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (kappa - 1)])⟩

/-- **Sound balanced (`λ = 0`) version of `thm:main_momentum_hitting`**: for `bgMoveKernel` at
`λ = 0` with `s_k = sCoeff n k 1`, `Δ ≤ min (c / n) (1 / 2)` and `1 - χ ≤ c_χ / n` imply
`E[T_n] = Θ_c(n^2)` and `E[T_n^{Mo}] = O_{c, c_χ}(n)` with speedup `Ω_{c, c_χ}(n)`. -/
theorem main_momentum_hitting_balanced {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) {chi c c_chi : ℝ}
    (hc : 0 < c) (hc_chi : 0 ≤ c_chi) (hDelta_c : directionalImbalanceSup (posSupport piRef tau)
      (bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0) ≤ c / (n : ℝ))
    (hDelta_half : directionalImbalanceSup (posSupport piRef tau)
      (bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0) ≤ 1 / 2)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hchi_c : 1 - chi ≤ c_chi / (n : ℝ)) :
    let K := bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0
    IsMarkovKernel K ∧ IsMarkovKernel (flowCancelledKernel K chi) ∧
      ∀ [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)],
        ((1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤ (meanLeafHittingTime K
            (rootState n V)).toReal ∧ (meanLeafHittingTime K (rootState n V)).toReal ≤
            4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧ meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
        ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
            9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
          liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
        1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal ∧
        (Real.exp (-4 * c) / (18 * Real.exp (2 * (c_chi + 2 * c)))) * (n : ℝ) ≤
          (meanLeafHittingTime K (rootState n V)).toReal / (liftedMeanLeafHittingTime
            (flowCancelledKernel K chi) (rootState n V, .down)).toReal := by
  intro K; have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hv := isKappaAccurate_nonneg hpi htau hacc
  have hKeq : K = balMoveKernel piRef vHat (fun k ↦ if k = 0 then 1 else (k : ℝ))
      (fun k ↦ if k = n then 1 else ((n - k : ℕ) : ℝ)) :=
    bgMoveKernel_zero_eq_balMoveKernel hpi htau hv hacc'.2.2 hn hZ
  have hbeta : ∀ k, k < n → 0 < (if k = 0 then (1 : ℝ) else (k : ℝ)) := fun k _ ↦ by
    split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)]
  have halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < (if k = n then (1 : ℝ) else ((n - k : ℕ) : ℝ)) :=
    fun k hk1 hkn ↦ by split_ifs <;> [exact zero_lt_one; exact Nat.cast_pos.mpr (by omega)]
  have hMK : IsMarkovKernel K := by
    rw [hKeq]; exact isMarkovKernel_balMoveKernel hpi hv hacc'.2.2 hn hZ hbeta halpha
  have hbal := @balMoveKernel_posSupport_closed_and_unit n V _ _ _ _ piRef tau hpi htau hZ vHat
    kappa hacc hn _ _ hbeta halpha (by rwa [← hKeq]) chi
  rw [← hKeq] at hbal
  refine ⟨hMK, hbal.2.2.2.2,
    fun [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)] ↦ ?_⟩
  exact robust_depth_axis_speedup hn (posSupport piRef tau : Set (MaskedState n V)) K hbal.1
    hbal.2.1 hbal.2.2.2.1 hc hc_chi (directionalImbalanceSup_nonneg (posSupport piRef tau) K)
    hDelta_c hDelta_half hchi0 hchi1 hchi_c
    fun z hz hk1 hkn ↦ le_directionalImbalanceSup K hz hk1 hkn

/-- Multiplicative accuracy implication (`κ ≤ 1 + c₀ / n` implies `Δ ≤ c₀ / n` and `Θ(n^2)` vs.
`O(n)` speedup) for `bgMoveKernel` at `λ = 0`. -/
theorem main_momentum_hitting_balanced_of_kappa {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) {chi c₀ c_chi : ℝ}
    (hc₀ : 0 < c₀) (hc_chi : 0 ≤ c_chi) (hn2c : 2 * c₀ ≤ (n : ℝ))
    (hkap_add : kappa ≤ 1 + c₀ / (n : ℝ)) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ)) :
    let K := bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0
    directionalImbalanceSup (posSupport piRef tau) K ≤ c₀ / (n : ℝ) ∧
      IsMarkovKernel K ∧ IsMarkovKernel (flowCancelledKernel K chi) ∧
      ∀ [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)],
        ((1 / 2 : ℝ) * Real.exp (-4 * c₀) * (n : ℝ) ^ 2 ≤ (meanLeafHittingTime K
            (rootState n V)).toReal ∧ (meanLeafHittingTime K (rootState n V)).toReal ≤
            4 * Real.exp (4 * c₀) * (n : ℝ) ^ 2 ∧ meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
        ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
            9 * Real.exp (2 * (c_chi + 2 * c₀)) * (n : ℝ) ∧
          liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
        1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal ∧
        (Real.exp (-4 * c₀) / (18 * Real.exp (2 * (c_chi + 2 * c₀)))) * (n : ℝ) ≤
          (meanLeafHittingTime K (rootState n V)).toReal / (liftedMeanLeafHittingTime
            (flowCancelledKernel K chi) (rootState n V, .down)).toReal := by
  have hsup := directionalImbalanceSup_bgMoveKernel_zero_le hpi htau hZ hacc hn
  have hDelta_c : directionalImbalanceSup (posSupport piRef tau)
      (bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0) ≤ c₀ / (n : ℝ) :=
    hsup.1.trans (hsup.2.trans (by linarith))
  have hDelta_half : directionalImbalanceSup (posSupport piRef tau)
      (bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0) ≤ 1 / 2 :=
    hDelta_c.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith))
  exact ⟨hDelta_c, main_momentum_hitting_balanced hpi htau hZ hacc hn hc₀ hc_chi hDelta_c
    hDelta_half hchi0 hchi1 hchi_c⟩

/-- **Erratum E3 (`thm:main_momentum_hitting` with `λ = 1` and `κ = 1`)**: for every `n ≥ 3`
and `V = Bool`, with uniform reference `piRef`, positive reward `tau ∈ {1, 3}`, exact verifier
`vHat = V*` (so `κ = 1`, i.e., `κ = 1 + 0 / n`, and `1 ≤ vHat z ≤ 3` on `reachableStates piRef`),
and `s_k = sCoeff n k 1`, the interior state `z₀` with `z₀ 0 = some true`, `z₀ 1 = some false`,
and `none` elsewhere lies in `posSupport piRef tau` at depth `2`, has `r_0*(z₀) = 1`,
`r_1*(z₀) = 2`, `fwdMass = 2 / 5`, `bwdMass = 3 / 5`, and forces
`1 / 5 ≤ directionalImbalanceSup (posSupport piRef tau) (bgMoveKernel piRef tau vHat s 1)`. -/
theorem main_momentum_hitting_lambda_pos_counterexample {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (MaskedState n Bool)] [MeasurableSingletonClass (MaskedState n Bool)] :
    let piRef : LeafSeq n Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq n Bool) : ℝ))⁻¹
    let tau : LeafSeq n Bool → ℝ := fun y ↦ if y ⟨1, by omega⟩ = true then 3 else 1
    let vHat : MaskedState n Bool → ℝ := idealValue piRef tau
    let s : ℕ → ℝ := fun k ↦ sCoeff n k 1
    let z₀ : MaskedState n Bool :=
      fun i : Fin n ↦ if i.1 = 0 then some true else if i.1 = 1 then some false else none
    (∀ y, 0 < piRef y) ∧ (∑ y : LeafSeq n Bool, piRef y = 1) ∧
      (∀ y, 1 ≤ tau y ∧ tau y ≤ 3) ∧ 0 < normConst piRef tau ∧
      isKappaAccurate piRef tau vHat 1 ∧
      (∀ z ∈ reachableStates piRef, 1 ≤ vHat z ∧ vHat z ≤ 3) ∧
      IsMarkovKernel (bgMoveKernel piRef tau vHat s 1) ∧ z₀ ∈ posSupport piRef tau ∧
      depth z₀ = 2 ∧ 1 ≤ depth z₀ ∧ depth z₀ ≤ n - 1 ∧
      parentValueRatio piRef tau z₀ ⟨0, by omega⟩ = 1 ∧
      parentValueRatio piRef tau z₀ ⟨1, by omega⟩ = 2 ∧
      fwdMass (bgMoveKernel piRef tau vHat s 1) z₀ = 2 / 5 ∧
      bwdMass (bgMoveKernel piRef tau vHat s 1) z₀ = 3 / 5 ∧
      |fwdMass (bgMoveKernel piRef tau vHat s 1) z₀ -
          bwdMass (bgMoveKernel piRef tau vHat s 1) z₀| = 1 / 5 ∧
      1 / 5 ≤ directionalImbalanceSup (posSupport piRef tau)
        (bgMoveKernel piRef tau vHat s 1) := by
  intro piRef tau vHat s z₀
  have hcard_pos : (0 : ℝ) < Fintype.card (LeafSeq n Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hpi_pos : ∀ y, 0 < piRef y := fun _ ↦ inv_pos.mpr hcard_pos
  have hpi_nn : ∀ y, 0 ≤ piRef y := fun y ↦ (hpi_pos y).le
  have hpi_sum : ∑ y : LeafSeq n Bool, piRef y = 1 := by
    simp only [piRef, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have htau_bd : ∀ y, 1 ≤ tau y ∧ tau y ≤ 3 := fun y ↦ by dsimp [tau]; split_ifs <;> norm_num
  have htau_nn : ∀ y, 0 ≤ tau y := fun y ↦ by linarith [(htau_bd y).1]
  have hZ_pos : 0 < normConst piRef tau := by
    have : 1 ≤ normConst piRef tau := by
      rw [← hpi_sum, normConst_def]
      exact sum_le_sum fun y _ ↦ by nlinarith [(htau_bd y).1, hpi_nn y]
    linarith
  have hacc : isKappaAccurate piRef tau vHat 1 :=
    (isKappaAccurate_def _ _ _ _).mpr ⟨le_rfl, fun z _ _ ↦ by simp [vHat],
      isTerminalAnchored_idealValue hpi_pos⟩
  have hv_bd : ∀ z ∈ reachableStates piRef, 1 ≤ vHat z ∧ vHat z ≤ 3 := fun z hz ↦ by
    have hM := mem_reachableStates_iff.mp hz
    have hlo : refMass piRef z ≤ tiltedMass piRef tau z := by
      rw [refMass_def, tiltedMass_def]; exact sum_le_sum fun y _ ↦ by
        nlinarith [(htau_bd y).1, hpi_nn y]
    have hhi : tiltedMass piRef tau z ≤ 3 * refMass piRef z := by
      rw [refMass_def, tiltedMass_def, mul_sum]; exact sum_le_sum fun y _ ↦ by
        nlinarith [(htau_bd y).2, hpi_nn y]
    dsimp only [vHat]; rw [idealValue_eq_div hM.ne']
    exact ⟨(one_le_div hM).mpr hlo, (div_le_iff₀ hM).mpr hhi⟩
  have hMK : IsMarkovKernel (bgMoveKernel piRef tau vHat s 1) := by
    rw [(bg_aoar_stationarity hpi_nn htau_nn (fun z hz ↦ by linarith [(hv_bd z hz).1]) (by omega)
      hZ_pos (fun k hk ↦ sCoeff_pos (n := n) (k := k) (r := 1) (by omega)) 1 zero_le_one).2.1]
    infer_instance
  let y₀ : LeafSeq n Bool := fun i ↦ if i.1 = 0 then true else false
  have hy₀_mem : y₀ ∈ compatCompletions z₀ := by
    rw [mem_compatCompletions_iff]; intro i a ha; dsimp [z₀] at ha
    split_ifs at ha with h0 h1 <;> simp only [Option.some.injEq] at ha <;> simp [y₀, *]
  have hz₀_reach : z₀ ∈ reachableStates piRef := by
    rw [mem_reachableStates_iff, refMass_def]
    exact lt_of_lt_of_le (hpi_pos y₀) (single_le_sum (fun y _ ↦ hpi_nn y) hy₀_mem)
  have hz₀_pos : z₀ ∈ posSupport piRef tau :=
    mem_posSupport_iff.mpr ⟨hz₀_reach, lt_of_lt_of_le (mem_reachableStates_iff.mp hz₀_reach) (by
      rw [refMass_def, tiltedMass_def]; exact sum_le_sum fun y _ ↦ by
        nlinarith [hpi_nn y, (htau_bd y).1])⟩
  have hrev_eq : revealedSet z₀ = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp only [mem_revealedSet_iff, mem_insert, mem_singleton, Fin.ext_iff, z₀]
    by_cases h0 : i.1 = 0 <;> [simp [h0]; by_cases h1 : i.1 = 1 <;> simp [h0, h1]]
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hdepth : depth z₀ = 2 := by rw [depth_def, hrev_eq, card_pair hne01]
  have hideal_false : ∀ z ∈ reachableStates piRef, z ⟨1, by omega⟩ = some false →
      idealValue piRef tau z = 1 := fun z hz h1 ↦ by
    have hzM := (mem_reachableStates_iff.mp hz).ne'
    have hU : tiltedMass piRef tau z = refMass piRef z := by
      rw [tiltedMass_def, refMass_def]; exact sum_congr rfl fun y hy ↦ by
        simp [tau, (mem_compatCompletions_iff.mp hy) ⟨1, by omega⟩ false h1]
    rw [idealValue_eq_div hzM, hU, div_self hzM]
  have hVz₀ : idealValue piRef tau z₀ = 1 := hideal_false z₀ hz₀_reach (by simp [z₀])
  have hVz₁ : idealValue piRef tau (remaskSite z₀ ⟨0, by omega⟩) = 1 :=
    hideal_false _ (remaskSite_mem_reachableStates hpi_nn hz₀_reach ⟨0, by omega⟩)
      (by rw [remaskSite_apply_of_ne _ hne01.symm]; simp [z₀])
  have hz₂_reach := remaskSite_mem_reachableStates hpi_nn hz₀_reach ⟨1, by omega⟩
  have hVz₂ : idealValue piRef tau (remaskSite z₀ ⟨1, by omega⟩) = 2 := by
    let z₂ := remaskSite z₀ ⟨1, by omega⟩
    let flip1 (y : LeafSeq n Bool) (i : Fin n) : Bool := if i = ⟨1, by omega⟩ then !y i else y i
    have hflip_inv (y) : flip1 (flip1 y) = y := by
      ext i; by_cases hi : i = ⟨1, by omega⟩ <;> simp [flip1, hi]
    have hflip_mem (y) (hy : y ∈ compatCompletions z₂) : flip1 y ∈ compatCompletions z₂ := by
      rw [mem_compatCompletions_iff] at hy ⊢; intro i a ha; by_cases hi : i = ⟨1, by omega⟩
      · subst hi; simp [z₂] at ha
      · simp only [flip1, hi, ↓reduceIte]; exact hy i a ha
    have hflip_sum : ∑ y ∈ compatCompletions z₂, piRef (flip1 y) * tau (flip1 y) =
        tiltedMass piRef tau z₂ := by
      rw [tiltedMass_def]; exact sum_bij (fun y _ ↦ flip1 y) (fun y hy ↦ hflip_mem y hy)
        (fun _ _ _ _ h ↦ by have := congrArg flip1 h; rwa [hflip_inv, hflip_inv] at this)
        (fun y hy ↦ ⟨flip1 y, hflip_mem y hy, hflip_inv y⟩) (fun _ _ ↦ rfl)
    have hdouble : 2 * tiltedMass piRef tau z₂ = 4 * refMass piRef z₂ := by
      calc 2 * tiltedMass piRef tau z₂
          = tiltedMass piRef tau z₂ + tiltedMass piRef tau z₂ := two_mul _
        _ = ∑ y ∈ compatCompletions z₂, (piRef y * tau y + piRef (flip1 y) * tau (flip1 y)) := by
            nth_rw 2 [← hflip_sum]; rw [tiltedMass_def, ← sum_add_distrib]
        _ = 4 * refMass piRef z₂ := by
            rw [refMass_def, mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
            have htau_sum : tau y + tau (flip1 y) = 4 := by
              dsimp only [tau, flip1]; simp only [↓reduceIte]; cases y ⟨1, by omega⟩ <;> norm_num
            rw [show piRef (flip1 y) = piRef y from rfl]; linear_combination piRef y * htau_sum
    have hzM := (mem_reachableStates_iff.mp hz₂_reach).ne'
    rw [idealValue_eq_div hzM]; field_simp [hzM]; linarith
  have hr₀ : parentValueRatio piRef tau z₀ ⟨0, by omega⟩ = 1 := by
    rw [parentValueRatio_def, hVz₀, hVz₁, div_one]
  have hr₁ : parentValueRatio piRef tau z₀ ⟨1, by omega⟩ = 2 := by
    rw [parentValueRatio_def, hVz₀, hVz₂, div_one]
  have hRsum : ∑ i ∈ revealedSet z₀, parentValueRatio piRef tau z₀ i ^ (1 : ℝ) = 3 := by
    rw [hrev_eq, sum_pair hne01, hr₀, hr₁, Real.rpow_one, Real.rpow_one]; norm_num
  have hs1_pos : 0 < s 1 := sCoeff_pos (by omega)
  have hwt_ratio : bgFwdWeight piRef tau vHat s 1 z₀ = 2 * s 1 ∧
      bgBwdWeight piRef tau vHat s 1 z₀ = 3 * s 1 := by
    change bgFwdWeight piRef tau (idealValue piRef tau) s 1 z₀ = 2 * s 1 ∧
      bgBwdWeight piRef tau (idealValue piRef tau) s 1 z₀ = 3 * s 1
    rcases eq_or_lt_of_le hn with rfl | hn4
    · obtain ⟨hf, hb⟩ := bg_leaf_boundary_directional_masses hpi_nn htau_nn (by omega) s 1
        hz₀_reach (by rw [hdepth])
      have hs2_eq : s (3 - 1) = 1 := by dsimp [s]; rw [sCoeff_def]; norm_num
      have hs1_eq : s (3 - 2) = 1 / 2 := by dsimp [s]; rw [sCoeff_def]; norm_num
      have hsum_v : ∑ i ∈ revealedSet z₀,
          idealValue piRef tau (remaskSite z₀ i) ^ (1 : ℝ) = 3 := by
        rw [hrev_eq, sum_pair hne01, hVz₁, hVz₂, Real.rpow_one, Real.rpow_one]; norm_num
      rw [hVz₀, hs2_eq, mul_one] at hf; rw [hVz₀, hs1_eq, hsum_v, mul_one] at hb
      have hs1_val : s 1 = 1 / 2 := by simpa using hs1_eq
      rw [hf, hb, hs1_val]; constructor <;> norm_num
    · obtain ⟨hf, hb, _, _⟩ := bg_aoar_directional_masses hpi_nn htau_nn s 1 hz₀_reach
        (by omega) (by omega) (by rw [hVz₀]; exact zero_lt_one)
        (sCoeff_pos (by omega)) (sCoeff_pos (by omega))
      rw [hdepth, hVz₀, Real.one_rpow, mul_one] at hf
      rw [hdepth, hVz₀, Real.one_rpow, mul_one, hRsum] at hb
      have hanch := bg_sCoeff_single_anchor (m := n) (k := 2) (by omega) (by omega)
      change s 2 * ((n - 2 : ℕ) : ℝ) = (2 : ℝ) * s 1 at hanch
      rw [hanch] at hf; exact ⟨hf, by rw [hb, show (2 - 1 : ℕ) = 1 from rfl, mul_comm]⟩
  have hw_nn : ∀ u ∈ aoarNeighbors piRef z₀, 0 ≤ bgLocalWeight piRef tau vHat s 1 z₀ u := by
    intro u _; simp only [bgLocalWeight_def, hz₀_reach, ↓reduceIte]
    have hs := fun k ↦ sCoeff_nonneg n k 1; have hi := idealValue_nonneg hpi_nn htau_nn
    have hM := refMass_nonneg hpi_nn
    split_ifs
    · exact mul_nonneg (mul_nonneg (hs _) (div_nonneg (hM _) (hM _))) (hi _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hs _) (Real.rpow_nonneg (hi _) _))
        (div_nonneg (hM _) (hM _))) (hi _)
    · exact mul_nonneg (hs _) (hi _)
    · exact mul_nonneg (mul_nonneg (hs _) (hi _)) (Real.rpow_nonneg (hi _) _)
    · exact le_rfl
  have hsum_c : ∑ c ∈ aoarChildren piRef z₀, bgLocalWeight piRef tau vHat s 1 z₀ c = 2 * s 1 := by
    rw [← bgFwdWeight_def, hwt_ratio.1]
  have hsum_p : ∑ p ∈ aoarParents z₀, bgLocalWeight piRef tau vHat s 1 z₀ p = 3 * s 1 := by
    rw [← bgBwdWeight_def, hwt_ratio.2]
  have hdir := fwdMass_bwdMass_of_aoar_moveKernel (bgTotalWeight piRef tau vHat s 1)
    (fun z' ↦ bgTotalWeight_def piRef tau vHat s 1 z')
    (bgMoveKernel piRef tau vHat s 1) (bgMoveKernel_def piRef tau vHat s 1)
    hz₀_reach hw_nn (by rw [hsum_c, hsum_p]; linarith)
  rw [hsum_c, hsum_p] at hdir
  have hfwd_val : fwdMass (bgMoveKernel piRef tau vHat s 1) z₀ = 2 / 5 := by
    rw [hdir.1]; field_simp [hs1_pos.ne']; ring
  have hbwd_val : bwdMass (bgMoveKernel piRef tau vHat s 1) z₀ = 3 / 5 := by
    rw [hdir.2]; field_simp [hs1_pos.ne']; ring
  have habs_val : |fwdMass (bgMoveKernel piRef tau vHat s 1) z₀ -
      bwdMass (bgMoveKernel piRef tau vHat s 1) z₀| = 1 / 5 := by
    rw [hfwd_val, hbwd_val]; norm_num
  exact ⟨hpi_pos, hpi_sum, htau_bd, hZ_pos, hacc, hv_bd, hMK, hz₀_pos, hdepth, by omega, by omega,
    hr₀, hr₁, hfwd_val, hbwd_val, habs_val,
    habs_val ▸ le_directionalImbalanceSup _ hz₀_pos (by omega) (by omega)⟩

/-- Standalone universal negation of Erratum E3: there is no `C > 0` such that `Δ ≤ C / n`
holds uniformly for all `n ≥ 3` under `bgMoveKernel` with `λ = 1` and `κ = 1`
(even under `ass:main_geometric_aoar_regular`, i.e., `1 ≤ vHat ≤ 3` on `posSupport`). -/
theorem main_momentum_hitting_lambda_one_no_O_inv_n :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V]
        [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
        (piRef tau : LeafSeq n V → ℝ) (vHat : MaskedState n V → ℝ),
        (∀ y, 0 ≤ piRef y) → (∑ y : LeafSeq n V, piRef y = 1) →
        (∀ y, 0 ≤ tau y) → 0 < normConst piRef tau → isKappaAccurate piRef tau vHat 1 →
        (∃ m M : ℝ, 0 < m ∧ ∀ z ∈ posSupport piRef tau, ¬ isLeaf z → m ≤ vHat z ∧ vHat z ≤ M) →
        directionalImbalanceSup (posSupport piRef tau)
          (bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 1) ≤ C / (n : ℝ) := by
  rintro ⟨C, hC, hforall⟩
  let n : ℕ := max 3 (Nat.ceil (5 * C) + 1); have hn3 : 3 ≤ n := le_max_left 3 _
  have hn_gt : 5 * C < (n : ℝ) := by
    have h1 : ((Nat.ceil (5 * C) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right 3 _)
    have h2 : 5 * C ≤ (Nat.ceil (5 * C) : ℝ) := Nat.le_ceil (5 * C)
    rw [Nat.cast_add, Nat.cast_one] at h1; linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let piRef : LeafSeq n Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq n Bool) : ℝ))⁻¹
  let tau : LeafSeq n Bool → ℝ := fun y ↦ if y ⟨1, by omega⟩ = true then 3 else 1
  let vHat : MaskedState n Bool → ℝ := idealValue piRef tau
  obtain ⟨hpi_pos, hpi_sum, _, hZ_pos, hacc, hv_bd, _, _, _, _, _, _, _, _, _, _, hsup⟩ :=
    @main_momentum_hitting_lambda_pos_counterexample n hn3 ⊤
      (@MeasurableSingletonClass.mk (MaskedState n Bool) ⊤ fun _ ↦ trivial)
  have hbd := @hforall n hn3 Bool _ _ ⊤
    (@MeasurableSingletonClass.mk (MaskedState n Bool) ⊤ fun _ ↦ trivial) piRef tau vHat
    (fun y ↦ (hpi_pos y).le) hpi_sum (fun y ↦ by dsimp [tau]; split_ifs <;> norm_num)
    hZ_pos hacc ⟨1, 3, zero_lt_one, fun z hz _ ↦ hv_bd z (posSupport_subset_reachableStates hz)⟩
  have hlt : C / (n : ℝ) < 1 / 5 := (div_lt_iff₀ hn_pos).mpr (by linarith); linarith

/-- Joint non-vacuity of `main_momentum_hitting_balanced_of_kappa` on a genuine non-degenerate
instance (`2 ≤ n`, `V = Bool`, non-constant `tau`, imperfect non-leaf verifier `vHat ≠ V*`,
`1 < κ = 1 + 1 / n`, and `0 < χ = 1 - 1 / n < 1`). -/
theorem nonvacuity_main_momentum_hitting {n : ℕ} (hn : 2 ≤ n) :
    let _ : MeasurableSpace (MaskedState n Bool) := ⊤
    let _ : MeasurableSingletonClass (MaskedState n Bool) := ⟨fun _ ↦ trivial⟩
    let piRef : LeafSeq n Bool → ℝ := fun _ ↦ ((Fintype.card (LeafSeq n Bool) : ℝ))⁻¹
    let tau : LeafSeq n Bool → ℝ := fun y ↦ if y ⟨0, by omega⟩ = true then 2 else 1 / 2
    let vHat : MaskedState n Bool → ℝ := fun z ↦
      if isLeaf z then idealValue piRef tau z
      else (1 + 1 / (2 * (n : ℝ))) * idealValue piRef tau z
    let kappa : ℝ := 1 + 1 / (n : ℝ)
    let chi : ℝ := 1 - 1 / (n : ℝ)
    let K := bgMoveKernel piRef tau vHat (fun k ↦ sCoeff n k 1) 0
    (∀ y, 0 < piRef y) ∧ (∑ y : LeafSeq n Bool, piRef y = 1) ∧
      (∀ y, 0 < tau y) ∧ tau (fun _ ↦ true) ≠ tau (fun _ ↦ false) ∧
      vHat (rootState n Bool) ≠ idealValue piRef tau (rootState n Bool) ∧
      0 < normConst piRef tau ∧ 1 < kappa ∧ 0 < chi ∧ chi < 1 ∧
      isKappaAccurate piRef tau vHat kappa ∧
      directionalImbalanceSup (posSupport piRef tau) K ≤ 1 / (n : ℝ) ∧
      IsMarkovKernel K ∧ IsMarkovKernel (flowCancelledKernel K chi) ∧
      ∀ [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)],
        ((1 / 2 : ℝ) * Real.exp (-4) * (n : ℝ) ^ 2 ≤ (meanLeafHittingTime K
            (rootState n Bool)).toReal ∧ (meanLeafHittingTime K (rootState n Bool)).toReal ≤
            4 * Real.exp 4 * (n : ℝ) ^ 2 ∧ meanLeafHittingTime K (rootState n Bool) ≠ ⊤) ∧
        ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n Bool, .down)).toReal ≤
            9 * Real.exp 6 * (n : ℝ) ∧
          liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n Bool, .down) ≠ ⊤) ∧
        (Real.exp (-4) / (18 * Real.exp 6)) * (n : ℝ) ≤
          (meanLeafHittingTime K (rootState n Bool)).toReal /
            (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
              (rootState n Bool, .down)).toReal := by
  intro _ _ piRef tau vHat kappa chi K
  have hcard : (0 : ℝ) < Fintype.card (LeafSeq n Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hpi_pos : ∀ y, 0 < piRef y := fun _ ↦ inv_pos.mpr hcard
  have hpi_nn : ∀ y, 0 ≤ piRef y := fun y ↦ (hpi_pos y).le
  have hpi_sum : ∑ y : LeafSeq n Bool, piRef y = 1 := by
    simp only [piRef, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have htau_bd : ∀ y, 1 / 2 ≤ tau y ∧ tau y ≤ 2 := fun y ↦ by dsimp [tau]; split_ifs <;> norm_num
  have htau_pos : ∀ y, 0 < tau y := fun y ↦ by linarith [(htau_bd y).1]
  have htau_nn : ∀ y, 0 ≤ tau y := fun y ↦ (htau_pos y).le
  have htau_ne : tau (fun _ ↦ true) ≠ tau (fun _ ↦ false) := by dsimp [tau]; norm_num
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hZ : 0 < normConst piRef tau := by
    have hge : 1 / 2 ≤ normConst piRef tau := by
      rw [normConst_def, ← mul_one (1 / 2 : ℝ), ← hpi_sum, mul_sum]
      exact sum_le_sum fun y _ ↦ by nlinarith [(htau_bd y).1, hpi_nn y]
    linarith
  have hroot_r : rootState n Bool ∈ reachableStates piRef :=
    (mem_posSupport_iff.mp (rootState_mem_posSupport hpi_nn htau_nn hZ)).1
  have hroot_nl : ¬ isLeaf (rootState n Bool) :=
    not_isLeaf_iff_depth_lt.mpr (by rw [depth_rootState]; omega)
  have hVroot_pos : 0 < idealValue piRef tau (rootState n Bool) := by
    have hM := mem_reachableStates_iff.mp hroot_r
    have hlo : (1 / 2) * refMass piRef (rootState n Bool) ≤
        tiltedMass piRef tau (rootState n Bool) := by
      rw [refMass_def, tiltedMass_def, mul_sum]
      exact sum_le_sum fun y _ ↦ by nlinarith [(htau_bd y).1, hpi_nn y]
    rw [idealValue_eq_div hM.ne']
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ((le_div_iff₀ hM).mpr (by linarith))
  have hv_root_ne : vHat (rootState n Bool) ≠ idealValue piRef tau (rootState n Bool) := by
    dsimp only [vHat]; simp only [hroot_nl, ↓reduceIte]
    have hstep : 0 < 1 / (2 * (n : ℝ)) := by positivity
    nlinarith
  have hk_gt1 : 1 < kappa := by dsimp [kappa]; linarith [div_pos one_pos hn_pos]
  have ha_ge1 : 1 ≤ 1 + 1 / (2 * (n : ℝ)) := le_add_of_nonneg_right (by positivity)
  have ha_le_k : 1 + 1 / (2 * (n : ℝ)) ≤ kappa := by
    dsimp [kappa]; gcongr; linarith
  have hacc : isKappaAccurate piRef tau vHat kappa := by
    refine (isKappaAccurate_def _ _ _ _).mpr ⟨hk_gt1.le, fun z _ hnl ↦ ?_,
      (isTerminalAnchored_def _ _).mpr fun y ↦ ?_⟩
    · dsimp only [vHat]; simp only [hnl, ↓reduceIte]
      have hVnn : 0 ≤ idealValue piRef tau z := idealValue_nonneg hpi_nn htau_nn z
      have hinv_le1 : kappa⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_gt1.le
      exact ⟨mul_le_mul_of_nonneg_right (hinv_le1.trans ha_ge1) hVnn,
        mul_le_mul_of_nonneg_right ha_le_k hVnn⟩
    · dsimp only [vHat]; simp only [isLeaf_embedLeaf, ↓reduceIte]
      exact idealValue_embedLeaf_of_pos (hpi_pos y)
  have hinv_le_half : 1 / (n : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hn2_real
  have hchi_pos : 0 < chi := by dsimp [chi]; linarith
  have hchi_lt1 : chi < 1 := by dsimp [chi]; linarith [div_pos one_pos hn_pos]
  have hres := main_momentum_hitting_balanced_of_kappa hpi_nn htau_nn hZ hacc (by omega)
    (c₀ := 1) (c_chi := 1) one_pos zero_le_one (by linarith) le_rfl hchi_pos.le hchi_lt1.le
    (by dsimp [chi]; ring_nf; exact le_rfl)
  refine ⟨hpi_pos, hpi_sum, htau_pos, htau_ne, hv_root_ne, hZ, hk_gt1, hchi_pos, hchi_lt1,
    hacc, hres.1, hres.2.1, hres.2.2.1, fun [IsMarkovKernel K]
      [IsMarkovKernel (flowCancelledKernel K chi)] ↦ ?_⟩
  have hhit := hres.2.2.2
  norm_num at hhit
  exact ⟨hhit.1, hhit.2.1, hhit.2.2.2⟩

end MainTheoremAndErratum

end Papers.arxiv_2606_28301
