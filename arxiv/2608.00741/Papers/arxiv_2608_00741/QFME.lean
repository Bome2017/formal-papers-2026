module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.MeanEstimation

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ℓ₁ Quantum Feasible Mean Estimation (Algorithm 1, Theorem 3.1)

This module formalizes Section 3.1 (`Upper Bound`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for
Testing Similar Means"* (`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- **Algorithm 1 (`ℓ_1 QFME`) & Theorem 3.1 (`thm:l1qeme`, `l1_quantum_feasible_mean_estimation`)**:
  using `O(log(1/δ) / β)` queries to `O_A`, outputs `e, f` satisfying
  `μ(D_i) ≤ e ≤ μ_β^>(D_i)` and `μ_β^<(D_i) ≤ f ≤ μ(D_i)` with failure probability at most `δ`
  (using sharpened QME precision `β / 8`; see `l1qfme_literal_beta_counterexample` and
  `README.md` `## Formalization Notes`).
- **Algorithm 2 (`QTSM`) & Theorem 3.2 (`thm: upper bound of Oracle A`,
  `query_access_upper_bound`)**: a quantum query-access tester for `γ`-similar means with
  proximity parameter `ε` achieving query complexity `Õ(1 / ε)`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Reindexing Quantum Oracle Circuits -/

/-- Reindexing the oracle space `S₁ ≃ S₂` transports any `QuantumOracleCircuit S₁ W` to a
`QuantumOracleCircuit S₂ W` with identical query count and pushed-forward output distribution
under oracle conjugation. -/
theorem QuantumOracleCircuit.exists_reindex {S₁ S₂ W : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype W]
    (e : S₁ ≃ S₂) (C : QuantumOracleCircuit S₁ W) :
    ∃ C' : QuantumOracleCircuit S₂ W,
      C'.queries = C.queries ∧
      ∀ U₂ : EuclideanSpace ℂ S₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ S₂,
        let U₁ := (reindexUnitary e).trans (U₂.trans (reindexUnitary e.symm))
        C'.outputDist U₂ = (C.outputDist U₁).map (fun p ↦ (e p.1, p.2.1, p.2.2)) := by
  classical
  let eW : (S₁ × OracleMode × W) ≃ (S₂ × OracleMode × W) :=
    { toFun := fun ⟨s, m, w⟩ ↦ (e s, m, w)
      invFun := fun ⟨s, m, w⟩ ↦ (e.symm s, m, w)
      left_inv := fun ⟨s, m, w⟩ ↦ by simp
      right_inv := fun ⟨s, m, w⟩ ↦ by simp }
  let liftV (V : EuclideanSpace ℂ (S₁ × OracleMode × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S₁ × OracleMode × W)) :
      EuclideanSpace ℂ (S₂ × OracleMode × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S₂ × OracleMode × W) :=
    (reindexUnitary eW.symm).trans (V.trans (reindexUnitary eW))
  let C' : QuantumOracleCircuit S₂ W :=
    { queries := C.queries
      init := reindexUnitary eW C.init
      init_norm := by rw [LinearIsometryEquiv.norm_map, C.init_norm]
      step := fun idx ↦ liftV (C.step idx)
      final := liftV C.final }
  refine ⟨C', rfl, fun U₂ ↦ ?_⟩
  set U₁ := (reindexUnitary e).trans (U₂.trans (reindexUnitary e.symm))
  have horacle : ∀ ψ : EuclideanSpace ℂ (S₁ × OracleMode × W),
      oracleCall U₂ (reindexUnitary eW ψ) = reindexUnitary eW (oracleCall U₁ ψ) := by
    intro ψ
    have hbasis : ∀ (s : S₁) (m : OracleMode) (w : W),
        oracleCall U₂ (reindexUnitary eW (ket (s, m, w))) =
          reindexUnitary eW (oracleCall U₁ (ket (s, m, w))) := by
      intro s m w
      have hket : reindexUnitary eW (ket (s, m, w)) = prodState (ket (e s)) (ket (m, w)) := by
        ext ⟨s', m', w'⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eW, Equiv.coe_fn_symm_mk,
          Prod.mk.injEq]
        have heq : e.symm s' = s ↔ s' = e s := e.symm_apply_eq
        by_cases h1 : s' = e s <;> by_cases h2 : m' = m <;> by_cases h3 : w' = w <;>
          simp [heq, h1, h2, h3]
      have hket1 : ket (s, m, w) = prodState (ket s) (ket (m, w)) := (prodState_ket _ _).symm
      rw [hket, oracleCall_prodState_ket, hket1, oracleCall_prodState_ket]
      have hre_ket : reindexUnitary e (ket s) = ket (e s) := by
        ext s'; simp [reindexUnitary_apply, ket_apply, e.symm_apply_eq]
      have hre_prod : ∀ v : EuclideanSpace ℂ S₁,
          reindexUnitary eW (prodState v (ket (m, w))) =
            prodState (reindexUnitary e v) (ket (m, w)) := fun v ↦ by
        ext ⟨s', m', w'⟩; simp [reindexUnitary_apply, prodState_apply, eW]
      rw [hre_prod]
      cases m
      · simp [hre_ket]
      · simp only [U₁, LinearIsometryEquiv.trans_apply, hre_ket]
        have hinv : reindexUnitary e (reindexUnitary e.symm (U₂ (ket (e s)))) = U₂ (ket (e s)) := by
          ext s'; simp [reindexUnitary_apply]
        rw [hinv]
      · have hsymm : U₁.symm (ket s) = reindexUnitary e.symm (U₂.symm (ket (e s))) := by
          rw [LinearIsometryEquiv.symm_apply_eq]
          simp only [U₁, LinearIsometryEquiv.trans_apply]
          have h1 : reindexUnitary e (reindexUnitary e.symm (U₂.symm (ket (e s)))) =
              U₂.symm (ket (e s)) := by
            ext s'; simp [reindexUnitary_apply]
          rw [h1, U₂.apply_symm_apply]
          ext s'; simp [reindexUnitary_apply, ket_apply]
        have hinv : reindexUnitary e (reindexUnitary e.symm (U₂.symm (ket (e s)))) =
            U₂.symm (ket (e s)) := by
          ext s'; simp [reindexUnitary_apply]
        rw [hsymm, hinv]
    conv_lhs => rw [← sum_smul_ket ψ]
    conv_rhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ⟨s, m, w⟩ _ ↦ by rw [hbasis s m w]
  have hpref : ∀ (t : ℕ) (ht : t ≤ C.queries),
      C'.runPrefix U₂ t ht = reindexUnitary eW (C.runPrefix U₁ t ht) := by
    intro t
    induction t with
    | zero => intro _; rw [QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
    | succ t ih =>
      intro ht
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ,
        ih (Nat.le_of_succ_le ht)]
      change oracleCall U₂ (liftV (C.step ⟨t, ht⟩) (reindexUnitary eW (C.runPrefix U₁ t _))) = _
      simp only [liftV, LinearIsometryEquiv.trans_apply]
      have hcancel : reindexUnitary eW.symm (reindexUnitary eW (C.runPrefix U₁ t
          (Nat.le_of_succ_le ht))) = C.runPrefix U₁ t (Nat.le_of_succ_le ht) := by
        ext p; simp [reindexUnitary_apply]
      rw [hcancel, horacle]
  have hrun : C'.run U₂ = reindexUnitary eW (C.run U₁) := by
    rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq, hpref C.queries le_rfl]
    change liftV C.final (reindexUnitary eW (C.runPrefix U₁ C.queries le_rfl)) = _
    simp only [liftV, LinearIsometryEquiv.trans_apply]
    have hcancel : reindexUnitary eW.symm (reindexUnitary eW (C.runPrefix U₁ C.queries le_rfl)) =
        C.runPrefix U₁ C.queries le_rfl := by ext p; simp [reindexUnitary_apply]
    rw [hcancel]
  ext ⟨s₂, m, w⟩
  rw [QuantumOracleCircuit.outputDist_apply, hrun, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm s₂, m, w)]
  · simp [QuantumOracleCircuit.outputDist_apply, reindexUnitary_apply, eW]
  · intro p _ hp
    have hne : (s₂, m, w) ≠ (e p.1, p.2.1, p.2.2) := by
      intro hEq; apply hp
      rcases p with ⟨s₁, m', w'⟩
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨hs, rfl, rfl⟩
      simp [hs]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Algorithm 1 Core: Upper Extremal Mean Estimator (`l1QFME_upper`) -/

/-- Exact discrete `p`-quantile on `Fin (n + 1)`: the smallest `j` with `Pr_D[k ≤ j] ≥ p`. -/
private noncomputable def distQuantile {n : ℕ} (D : PMF (Fin (n + 1))) (p : ℝ)
    (hp : p ≤ 1) : Fin (n + 1) := by
  classical
  have hex : ∃ j : Fin (n + 1), p ≤ (D.toOuterMeasure {k | k ≤ j}).toReal := by
    refine ⟨Fin.last n, ?_⟩
    have h1 : (D.toOuterMeasure {k : Fin (n + 1) | k ≤ Fin.last n}).toReal = 1 := by
      have hset : {k : Fin (n + 1) | k ≤ Fin.last n} = Set.univ :=
        Set.eq_univ_of_forall Fin.le_last
      rw [hset, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp [Cslib.Probability.PMF.sum_toReal]
    linarith
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j ↦ p ≤ (D.toOuterMeasure {k | k ≤ j}).toReal
  have hSne : S.Nonempty := by
    rcases hex with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  exact S.min' hSne

private theorem distQuantile_ge {n : ℕ} (D : PMF (Fin (n + 1))) {p : ℝ} (hp : p ≤ 1) :
    p ≤ (D.toOuterMeasure {k | k ≤ distQuantile D p hp}).toReal := by
  classical
  dsimp only [distQuantile]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun j : Fin (n + 1) ↦ p ≤ (D.toOuterMeasure {k | k ≤ j}).toReal) _)).2

private theorem distQuantile_strict_lt {n : ℕ} (D : PMF (Fin (n + 1))) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (D.toOuterMeasure {k | k < distQuantile D p hp1}).toReal < p := by
  classical
  set q := distQuantile D p hp1
  by_cases hq0 : q.1 = 0
  · have hz : (D.toOuterMeasure {k | k < q}).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : ¬ (k < q) := fun h ↦ by
        have : k.1 < q.1 := h; omega
      simp [this]
    linarith
  · let q' : Fin (n + 1) := ⟨q.1 - 1, by omega⟩
    have hlt : q' < q := by change q.1 - 1 < q.1; omega
    have hnotmem : ¬ (p ≤ (D.toOuterMeasure {k | k ≤ q'}).toReal) := by
      intro hle
      have hge : q ≤ q' := by
        dsimp only [q, distQuantile]
        exact Finset.min'_le _ q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      exact not_le.mpr hlt hge
    have hset : {k : Fin (n + 1) | k < q} = {k : Fin (n + 1) | k ≤ q'} := by
      ext k; simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.le_def, q']; omega
    rw [hset]
    exact not_le.mp hnotmem

/-- Deterministic margin lemma for Algorithm 1: given `a : Fin (n + 1)` with
`Pr_D[j < a] ≤ β / 3`, `Pr_D[j ≤ a] ≥ β / 8`, and `p̃ ∈ [0, 1]` with `|p̃ - D(a)| ≤ β / 9`,
the clipped random variable `Y` satisfies:
1. `a ≤ Y j ≤ n` for all `j` (hence Popoviciu `rvStd D Y ≤ (n - a) / 2`),
2. `distMean D + (n - a) * β / 16 ≤ rvMean D Y`, and
3. `rvMean D Y ≤ upperExtremalMean D β - (n - a) * β / 16`. -/
private theorem l1qfme_upper_margins {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (a : Fin (n + 1)) (pHat : ℝ)
    (hlt : (D.toOuterMeasure {j | j < a}).toReal ≤ β / 3)
    (hle : β / 8 ≤ (D.toOuterMeasure {j | j ≤ a}).toReal)
    (hpHat : |pHat - (D a).toReal| ≤ β / 9) :
    let a' : ℝ := ((a.1 : ℝ) + (n : ℝ)) / 2
    let α : ℝ := if pHat ≤ β / 4 then 1 else β / (4 * pHat)
    let a'' : ℝ := α * a' + (1 - α) * (a.1 : ℝ)
    let Y : Fin (n + 1) → ℝ := fun j ↦ if j < a then a' else if j = a then a'' else (j.1 : ℝ)
    (∀ j, (a.1 : ℝ) ≤ Y j ∧ Y j ≤ (n : ℝ)) ∧
    distMean D + ((n : ℝ) - (a.1 : ℝ)) * β / 16 ≤ rvMean D Y ∧
    rvMean D Y ≤ upperExtremalMean D β - ((n : ℝ) - (a.1 : ℝ)) * β / 16 := by
  classical
  intro a' α a'' Y
  have han : (a.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.2)
  have hα_bounds : 0 < α ∧ α ≤ 1 := by
    dsimp [α]; split_ifs with h
    · exact ⟨zero_lt_one, le_rfl⟩
    · push Not at h
      have hp_pos : 0 < pHat := by linarith
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have ha'_bounds : (a.1 : ℝ) ≤ a' ∧ a' ≤ (n : ℝ) := by dsimp [a']; constructor <;> linarith
  have ha''_bounds : (a.1 : ℝ) ≤ a'' ∧ a'' ≤ (n : ℝ) := by
    dsimp [a'']; constructor <;> nlinarith [hα_bounds.1, hα_bounds.2, ha'_bounds.1, ha'_bounds.2]
  have hY_range : ∀ j : Fin (n + 1), (a.1 : ℝ) ≤ Y j ∧ Y j ≤ (n : ℝ) := fun j ↦ by
    dsimp [Y]
    split_ifs with h1 h2
    · exact ha'_bounds
    · exact ha''_bounds
    · have hjgt : a < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      exact ⟨Nat.cast_le.mpr hjgt.le, Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)⟩
  set u : ℝ := (D.toOuterMeasure {j | j < a}).toReal
  set pa : ℝ := (D a).toReal
  have hu_eq : u = ∑ j : Fin (n + 1), if j < a then (D j).toReal else 0 := by
    rw [show u = (D.toOuterMeasure {j | j < a}).toReal from rfl,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun j _ ↦ by by_cases h : j < a <;> simp [h]
  have hle_eq : (D.toOuterMeasure {j | j ≤ a}).toReal = u + pa := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, hu_eq]
    have hpa : pa = ∑ j : Fin (n + 1), if j = a then (D j).toReal else 0 := by
      rw [Finset.sum_eq_single a]
      · simp [pa]
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpa, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j < a
    · have hne : j ≠ a := ne_of_lt h1
      simp [h1, h1.le, hne]
    · by_cases h2 : j = a
      · subst h2; simp
      · have hnot : ¬ (j ≤ a) := fun hc ↦ h1 (lt_of_le_of_ne hc h2)
        simp [h1, h2, hnot]
  have hu_nn : 0 ≤ u := ENNReal.toReal_nonneg
  have hpa_nn : 0 ≤ pa := ENNReal.toReal_nonneg
  have habs_p := abs_le.mp hpHat
  -- Bounds on moved mass `M := u + α * pa`: `β / 8 ≤ M` and `M ≤ 25 * β / 36`
  have hαpa_bounds : β / 8 ≤ u + α * pa ∧ u + α * pa ≤ 25 * β / 36 := by
    dsimp [α]
    split_ifs with h
    · rw [one_mul]
      exact ⟨by linarith, by linarith⟩
    · push Not at h
      have hpHat_pos : 0 < pHat := by linarith
      have hlo : (5 / 36 : ℝ) * β ≤ (β / (4 * pHat)) * pa := by
        have hpa_lo : pHat - β / 9 ≤ pa := by linarith
        have hratio : 5 / 9 ≤ pa / pHat := by
          rw [le_div_iff₀ hpHat_pos]; linarith
        calc (5 / 36 : ℝ) * β = (β / 4) * (5 / 9) := by ring
          _ ≤ (β / 4) * (pa / pHat) := mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (β / (4 * pHat)) * pa := by field_simp
      have hhi : (β / (4 * pHat)) * pa ≤ 13 * β / 36 := by
        have hpa_hi : pa ≤ pHat + β / 9 := by linarith
        have hratio : pa / pHat ≤ 13 / 9 := by
          rw [div_le_iff₀ hpHat_pos]; linarith
        calc (β / (4 * pHat)) * pa = (β / 4) * (pa / pHat) := by field_simp
          _ ≤ (β / 4) * (13 / 9) := mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 13 * β / 36 := by ring
      exact ⟨by linarith, by linarith⟩
  -- Lower bound: `rvMean D Y - distMean D ≥ (u + α * pa) * (n - a) / 2 ≥ (n - a) * β / 16`
  have hlow : distMean D + ((n : ℝ) - (a.1 : ℝ)) * β / 16 ≤ rvMean D Y := by
    have hdiff : rvMean D Y - distMean D =
        ∑ j : Fin (n + 1), (D j).toReal * (Y j - (j.1 : ℝ)) := by
      rw [rvMean_eq, distMean_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hge_sum : (u + α * pa) * (((n : ℝ) - (a.1 : ℝ)) / 2) ≤
        ∑ j : Fin (n + 1), (D j).toReal * (Y j - (j.1 : ℝ)) := by
      have hterm : ∀ j : Fin (n + 1),
          (if j < a then (D j).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2)
           else if j = a then α * (D a).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2) else 0) ≤
            (D j).toReal * (Y j - (j.1 : ℝ)) := fun j ↦ by
        dsimp [Y]
        split_ifs with h1 h2
        · have hjlt : (j.1 : ℝ) < (a.1 : ℝ) := Nat.cast_lt.mpr h1
          have h1' : ((n : ℝ) - (a.1 : ℝ)) / 2 ≤ a' - (j.1 : ℝ) := by dsimp [a']; linarith
          exact mul_le_mul_of_nonneg_left h1' ENNReal.toReal_nonneg
        · subst h2
          have h2' : a'' - (j.1 : ℝ) = α * (((n : ℝ) - (j.1 : ℝ)) / 2) := by
            dsimp [a'', a']; ring
          rw [h2']; linarith
        · simp
      have hsum_lhs : ∑ j : Fin (n + 1),
            (if j < a then (D j).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2)
             else if j = a then α * (D a).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2) else 0) =
          (u + α * pa) * (((n : ℝ) - (a.1 : ℝ)) / 2) := by
        have hsplit : ∀ j : Fin (n + 1),
            (if j < a then (D j).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2)
             else if j = a then α * (D a).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2) else 0) =
            (if j < a then (D j).toReal else 0) * (((n : ℝ) - (a.1 : ℝ)) / 2) +
            (if j = a then α * (D a).toReal * (((n : ℝ) - (a.1 : ℝ)) / 2) else 0) := fun j ↦ by
          by_cases h1 : j < a
          · have hne : j ≠ a := ne_of_lt h1; simp [h1, hne]
          · by_cases h2 : j = a <;> simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← hu_eq]
        rw [Finset.sum_eq_single a]
        · simp [pa]; ring
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hsum_lhs]
      exact Finset.sum_le_sum fun j _ ↦ hterm j
    nlinarith [hαpa_bounds.1]
  -- Upper bound: build `D**` moving ALL of `{j < a}` plus `c * pa` from `a` to `Fin.last n`
  -- with total moved mass `w = min (β / 2) (u + pa)` (so `‖D** - D‖_1 ≤ 2 w ≤ β`).
  have hup : rvMean D Y ≤ upperExtremalMean D β - ((n : ℝ) - (a.1 : ℝ)) * β / 16 := by
    let w_tot : ℝ := min (β / 2) (u + pa)
    let m_a : ℝ := w_tot - u
    have hm_a_bounds : 0 ≤ m_a ∧ m_a ≤ pa := by
      dsimp [m_a, w_tot]
      constructor
      · exact sub_nonneg.mpr (le_min (by linarith) (by linarith))
      · linarith [min_le_right (β / 2) (u + pa)]
    let wt (j : Fin (n + 1)) : ℝ :=
      (if j < a then 0 else if j = a then pa - m_a else (D j).toReal) +
        (if j = Fin.last n then w_tot else 0)
    have hwt_nn : ∀ j, 0 ≤ wt j := fun j ↦ by
      dsimp [wt]
      have h1 : 0 ≤ (if j < a then 0 else if j = a then pa - m_a else (D j).toReal) := by
        split_ifs <;> [exact le_rfl; linarith [hm_a_bounds.2]; exact ENNReal.toReal_nonneg]
      have h2 : 0 ≤ (if j = Fin.last n then w_tot else 0) := by
        split_ifs <;> [exact le_min (by positivity) (by linarith); exact le_rfl]
      linarith
    have hwt_sum : ∑ j : Fin (n + 1), wt j = 1 := by
      simp only [wt, Finset.sum_add_distrib]
      have hlast : ∑ j : Fin (n + 1), (if j = Fin.last n then w_tot else 0) = w_tot := by
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbase : ∑ j : Fin (n + 1),
            (if j < a then 0 else if j = a then pa - m_a else (D j).toReal) = 1 - w_tot := by
        have hrew : ∀ j : Fin (n + 1),
            (if j < a then 0 else if j = a then pa - m_a else (D j).toReal) =
            (D j).toReal - (if j < a then (D j).toReal else 0) - (if j = a then m_a else 0) :=
          fun j ↦ by
            by_cases h1 : j < a
            · have hne : j ≠ a := ne_of_lt h1; simp [h1, hne]
            · by_cases h2 : j = a
              · subst h2; simp [pa]
              · simp [h1, h2]
        simp_rw [hrew, Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal D, ← hu_eq]
        rw [Finset.sum_eq_single a]
        · simp [m_a]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hbase, hlast]; ring
    let Dstar : PMF (Fin (n + 1)) := pmfOfWeights wt hwt_nn hwt_sum
    have hl1_le : l1Dist Dstar D ≤ β := by
      rw [l1Dist_eq]
      have hterm : ∀ j : Fin (n + 1),
          |(Dstar j).toReal - (D j).toReal| ≤
            (if j < a then (D j).toReal else 0) + (if j = a then m_a else 0) +
              (if j = Fin.last n then w_tot else 0) := fun j ↦ by
        rw [pmfOfWeights_toReal]
        dsimp [wt]
        have heq : (if j < a then 0 else if j = a then pa - m_a else (D j).toReal) +
              (if j = Fin.last n then w_tot else 0) - (D j).toReal =
            (if j = Fin.last n then w_tot else 0) -
              ((if j < a then (D j).toReal else 0) + (if j = a then m_a else 0)) := by
          by_cases h1 : j < a
          · have hne : j ≠ a := ne_of_lt h1; simp [h1, hne]
          · by_cases h2 : j = a
            · subst h2; simp [pa]; ring
            · simp [h1, h2]
        rw [heq]
        have hA : 0 ≤ (if j = Fin.last n then w_tot else 0) := by
          split_ifs <;> [exact le_min (by positivity) (by linarith); exact le_rfl]
        have hB : 0 ≤ (if j < a then (D j).toReal else 0) + (if j = a then m_a else 0) :=
          add_nonneg (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (by split_ifs <;> [exact hm_a_bounds.1; exact le_rfl])
        have habs := abs_sub (if j = Fin.last n then w_tot else 0)
          ((if j < a then (D j).toReal else 0) + (if j = a then m_a else 0))
        rw [abs_of_nonneg hA, abs_of_nonneg hB] at habs
        linarith
      calc ∑ j : Fin (n + 1), |(Dstar j).toReal - (D j).toReal|
          ≤ ∑ j : Fin (n + 1), ((if j < a then (D j).toReal else 0) +
              (if j = a then m_a else 0) + (if j = Fin.last n then w_tot else 0)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = u + m_a + w_tot := by
            simp only [Finset.sum_add_distrib, ← hu_eq]
            congr 1
            · congr 1
              rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_single (Fin.last n)]
              · simp
              · intro j _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = 2 * w_tot := by dsimp [m_a]; ring
        _ ≤ β := by linarith [min_le_left (β / 2) (u + pa)]
    have hmean_star_le : distMean Dstar ≤ upperExtremalMean D β :=
      distMean_le_upperExtremalMean_of_l1Dist_le hl1_le
    -- Exact difference `distMean Dstar - rvMean D Y = (w_tot - (u + α * pa) / 2) * (n - a)`
    have hmean_diff : distMean Dstar - rvMean D Y =
        (w_tot - (u + α * pa) / 2) * ((n : ℝ) - (a.1 : ℝ)) := by
      rw [distMean_eq, rvMean_eq]
      dsimp only [Dstar]
      simp_rw [pmfOfWeights_toReal]
      have hstar_sum : ∑ j : Fin (n + 1), (j.1 : ℝ) * wt j =
          (∑ j : Fin (n + 1), if a < j then (j.1 : ℝ) * (D j).toReal else 0) +
            (a.1 : ℝ) * (pa - m_a) + (n : ℝ) * w_tot := by
        simp only [wt, mul_add, Finset.sum_add_distrib]
        congr 1
        · have hsplit : ∀ j : Fin (n + 1),
              (j.1 : ℝ) * (if j < a then 0 else if j = a then pa - m_a else (D j).toReal) =
              (if a < j then (j.1 : ℝ) * (D j).toReal else 0) +
                (if j = a then (a.1 : ℝ) * (pa - m_a) else 0) := fun j ↦ by
            by_cases h1 : j < a
            · have hne : j ≠ a := ne_of_lt h1
              have hnotgt : ¬ (a < j) := not_lt.mpr h1.le
              simp [h1, hne, hnotgt]
            · by_cases h2 : j = a
              · subst h2; simp
              · have hgt : a < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
                simp [h1, h2, hgt]
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (Fin.last n)]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hY_sum : ∑ j : Fin (n + 1), (D j).toReal * Y j =
          (∑ j : Fin (n + 1), if a < j then (j.1 : ℝ) * (D j).toReal else 0) +
            u * a' + pa * a'' := by
        have hsplit : ∀ j : Fin (n + 1),
            (D j).toReal * Y j =
            (if a < j then (j.1 : ℝ) * (D j).toReal else 0) +
            (if j < a then (D j).toReal else 0) * a' +
            (if j = a then pa * a'' else 0) := fun j ↦ by
          dsimp [Y]
          by_cases h1 : j < a
          · have hne : j ≠ a := ne_of_lt h1
            have hnotgt : ¬ (a < j) := not_lt.mpr h1.le
            simp [h1, hne, hnotgt]
          · by_cases h2 : j = a
            · subst h2; simp [pa]
            · have hgt : a < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
              simp [h1, h2, hgt]; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← hu_eq]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hstar_sum, hY_sum]
      dsimp [m_a, a'', a']
      ring
    have hcoeff_ge : β / 16 ≤ w_tot - (u + α * pa) / 2 := by
      dsimp [w_tot]
      rcases le_total (β / 2) (u + pa) with h | h
      · rw [min_eq_left h]; linarith [hαpa_bounds.2]
      · rw [min_eq_right h]
        have : α * pa ≤ pa := mul_le_of_le_one_left hpa_nn hα_bounds.2
        linarith
    have hdiff_ge : ((n : ℝ) - (a.1 : ℝ)) * β / 16 ≤ distMean Dstar - rvMean D Y := by
      rw [hmean_diff]; nlinarith
    linarith
  exact ⟨hY_range, hlow, hup⟩

/-- Core upper-extremal feasible mean estimator (`l1QFME_upper`) on a purified oracle for a single
distribution `D : PMF (Fin (n + 1))`. -/
private theorem l1qfme_upper_core {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (init : Fin (n + 1) × G) {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Fin (n + 1) × G) W)
      (est : (Fin (n + 1) × G) × OracleMode × W → ℝ),
      (C.queries : ℝ) ≤ 3000000000000000 * (Real.log (1 / δ) + 1) / β ∧
      ∀ (D : PMF (Fin (n + 1)))
        (U : EuclideanSpace ℂ (Fin (n + 1) × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1) × G)),
        IsPurifiedOracle D init U →
        ((C.outputDist U).toOuterMeasure
          {z | ¬ (distMean D ≤ est z ∧ est z ≤ upperExtremalMean D β)}).toReal ≤ δ / 2 := by
  classical
  have : Nonempty (Fin (n + 1) × G) := ⟨init⟩
  have hlog12_ge : 2 ≤ Real.log (12 / δ) := by
    have h12 : Real.exp 2 < 12 / δ := by
      have hinv : (2 / 3 : ℝ) ≤ (Real.exp (1 / 3))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      have he13 : Real.exp (1 / 3) ≤ 3 / 2 := by
        have hpos := Real.exp_pos (1 / 3 : ℝ)
        have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hinv hpos.le
          rwa [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      have he2 : Real.exp 2 < 12 := by
        have hpow : Real.exp 2 = (Real.exp (1 / 3)) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hle : (Real.exp (1 / 3)) ^ 6 ≤ (3 / 2 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos _).le he13 6
        linarith [show (3 / 2 : ℝ) ^ 6 < 12 by norm_num]
      have hgt : (12 : ℝ) < 12 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
      linarith
    exact ((Real.lt_log_iff_exp_lt (by positivity)).mpr h12).le
  -- Step A: draw `d = 100 * (⌈log(12/δ) / β⌉ + 1)` classical samples via `sampleOnceCircuit`
  let d : ℕ := 100 * (Nat.ceil (Real.log (12 / δ) / β) + 1)
  have hd_ge : 100 * Real.log (12 / δ) / β ≤ (d : ℝ) := by
    have := Nat.le_ceil (Real.log (12 / δ) / β)
    have h100 : 100 * (Real.log (12 / δ) / β) = 100 * Real.log (12 / δ) / β := by ring
    dsimp [d]; push_cast; linarith
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  let k_rank : ℕ := Nat.floor (β * (d : ℝ) / 4)
  have hk_lt_d : k_rank < d := by
    have hle : (k_rank : ℝ) ≤ β * (d : ℝ) / 4 := Nat.floor_le (by positivity)
    have hlt : (k_rank : ℝ) < (d : ℝ) := by
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      nlinarith
    exact Nat.cast_lt.mp hlt
  let C_samp : QuantumOracleCircuit (Fin (n + 1) × G) Unit :=
    { queries := 1
      init := ket (init, OracleMode.fwd, ())
      init_norm := norm_ket _
      step := fun _ ↦ LinearIsometryEquiv.refl ℂ _
      final := LinearIsometryEquiv.refl ℂ _ }
  have hCsamp_map : ∀ (D : PMF (Fin (n + 1))) (U : _),
      IsPurifiedOracle D init U → (C_samp.outputDist U).map (fun x ↦ x.1.1) = D := by
    intro D U hU
    rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
    have hrun : C_samp.run U = prodState (U (ket init)) (ket (OracleMode.fwd, ())) := by
      rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.runPrefix_succ,
        QuantumOracleCircuit.runPrefix_zero]
      change oracleCall U (ket (init, OracleMode.fwd, ())) = _
      rw [← prodState_ket, oracleCall_prodState_ket]
    have hcoord : ∀ j g, (U (ket init)).ofLp (j, g) =
        ((Real.sqrt (D j).toReal : ℝ) : ℂ) * (φ j).ofLp g := fun j g ↦ by
      rw [hU_eq, ofLp_sum, Finset.sum_eq_single j]
      · simp [prodState_apply, ket_apply]
      · intro j' _ hne; simp [prodState_apply, ket_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext j
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [Fintype.sum_unique, ite_true]
      have hsum_m : ∀ g : G, ∑ m : OracleMode, C_samp.outputDist U ((j, g), m, ()) =
          ENNReal.ofReal ((D j).toReal * ‖(φ j).ofLp g‖ ^ 2) := fun g ↦ by
        rw [Finset.sum_eq_single OracleMode.fwd]
        · rw [QuantumOracleCircuit.outputDist_apply, hrun, prodState_apply, ket_apply,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hcoord j g, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
        · intro m _ hm
          rw [QuantumOracleCircuit.outputDist_apply, hrun, prodState_apply, ket_apply]
          simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsum_m, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (sq_nonneg _)), ← Finset.mul_sum]
      have hφ1 := congrArg (· ^ 2) (hφ_norm j)
      rw [EuclideanSpace.norm_sq_eq, one_pow] at hφ1
      rw [hφ1, mul_one, ENNReal.ofReal_toReal (PMF.apply_ne_top D j)]
    · intro j' _ hne
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨W₁, hF₁, C₁, out₁, hq₁, hout₁⟩ := QuantumOracleCircuit.exists_replicate C_samp d
  let _ : Fintype W₁ := hF₁
  let a_of (x₁ : (Fin (n + 1) × G) × OracleMode × W₁) : Fin (n + 1) :=
    let J : Fin d → Fin (n + 1) := fun ℓ ↦ (out₁ x₁ ℓ).1.1
    J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)
  -- Chernoff quantile guarantee for Stage A: failure probability `≤ δ / 6`
  have hfail_A : ∀ (D : PMF (Fin (n + 1))) (U : _), IsPurifiedOracle D init U →
      ((C₁.outputDist U).toOuterMeasure
        {x₁ | ¬ ((D.toOuterMeasure {j | j < a_of x₁}).toReal ≤ β / 3 ∧
          β / 8 ≤ (D.toOuterMeasure {j | j ≤ a_of x₁}).toReal)}).toReal ≤ δ / 6 := by
    intro D U hU
    set q_hi := distQuantile D (β / 3) (by linarith)
    set q_lo := distQuantile D (β / 8) (by linarith)
    have hmap_iid : (C₁.outputDist U).map (fun x₁ ℓ ↦ (out₁ x₁ ℓ).1.1) =
        Cslib.Probability.PMF.pi (fun _ : Fin d ↦ D) := by
      rw [← Cslib.Probability.PMF.iid_eq_pi, ← hCsamp_map D U hU,
        Cslib.Probability.PMF.iid_map, ← hout₁ U, PMF.map_comp]
      rfl
    -- Event 1: `∑ ℓ, 1[J ℓ ≤ q_hi] ≤ k_rank` has prob `≤ δ / 12`
    let s1 : Fin d → Fin (n + 1) → ℝ := fun _ j ↦ if j ≤ q_hi then 1 else 0
    have hμ1 : (d : ℝ) * (β / 3) ≤ ∑ ℓ : Fin d, ∑ j : Fin (n + 1), (D j).toReal * s1 ℓ j := by
      have hinner : ∑ j : Fin (n + 1), (D j).toReal * (if j ≤ q_hi then (1 : ℝ) else 0) =
          (D.toOuterMeasure {j | j ≤ q_hi}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun j _ ↦ by by_cases h : j ≤ q_hi <;> simp [h]
      simp only [s1, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (distQuantile_ge D (by linarith)) (Nat.cast_nonneg d)
    have hch1 := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin d ↦ D) s1
      (fun _ j _ ↦ by dsimp [s1]; split_ifs <;> simp) hμ1 (δ := 1 / 4) (by norm_num)
    have hexp1 : Real.exp (-((1 / 4 : ℝ) ^ 2 * ((d : ℝ) * (β / 3)) / 2)) ≤ δ / 12 := by
      have harg : Real.log (12 / δ) ≤ (1 / 4 : ℝ) ^ 2 * ((d : ℝ) * (β / 3)) / 2 := by
        have hdb : 100 * Real.log (12 / δ) ≤ (d : ℝ) * β := (div_le_iff₀ hβ0).mp hd_ge
        linarith
      calc Real.exp (-((1 / 4 : ℝ) ^ 2 * ((d : ℝ) * (β / 3)) / 2))
          ≤ Real.exp (-(Real.log (12 / δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 12 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    -- Event 2: `∑ ℓ, 1[J ℓ < q_lo] ≥ k_rank + 1` has prob `≤ δ / 12`
    let s2 : Fin d → Fin (n + 1) → ℝ := fun _ j ↦ if j < q_lo then 1 else 0
    have hμ2 : ∑ ℓ : Fin d, ∑ j : Fin (n + 1), (D j).toReal * s2 ℓ j ≤ (d : ℝ) * (β / 8) := by
      have hinner : ∑ j : Fin (n + 1), (D j).toReal * (if j < q_lo then (1 : ℝ) else 0) =
          (D.toOuterMeasure {j | j < q_lo}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun j _ ↦ by by_cases h : j < q_lo <;> simp [h]
      simp only [s2, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (distQuantile_strict_lt D (by linarith) (by linarith)).le (Nat.cast_nonneg d)
    have hch2 := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin d ↦ D) s2
      (fun _ j _ ↦ by dsimp [s2]; split_ifs <;> simp) hμ2 (δ := 1) (by norm_num) (by norm_num)
    have hexp2 : Real.exp (-((1 : ℝ) ^ 2 * ((d : ℝ) * (β / 8)) / 3)) ≤ δ / 12 := by
      have harg : Real.log (12 / δ) ≤ (1 : ℝ) ^ 2 * ((d : ℝ) * (β / 8)) / 3 := by
        have hdb : 100 * Real.log (12 / δ) ≤ (d : ℝ) * β := (div_le_iff₀ hβ0).mp hd_ge
        linarith
      calc Real.exp (-((1 : ℝ) ^ 2 * ((d : ℝ) * (β / 8)) / 3))
          ≤ Real.exp (-(Real.log (12 / δ))) := Real.exp_le_exp.mpr (by linarith)
        _ = δ / 12 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    -- Show that outside Event 1 ∪ Event 2, `q_lo ≤ a_of x₁ ≤ q_hi`!
    have hgood_imp : ∀ J : Fin d → Fin (n + 1),
        ¬ (∑ ℓ : Fin d, s1 ℓ (J ℓ) ≤ (1 - 1 / 4 : ℝ) * ((d : ℝ) * (β / 3))) →
        ¬ ((1 + 1 : ℝ) * ((d : ℝ) * (β / 8)) ≤ ∑ ℓ : Fin d, s2 ℓ (J ℓ)) →
        (D.toOuterMeasure {j | j < J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal ≤ β / 3 ∧
        β / 8 ≤ (D.toOuterMeasure {j | j ≤ J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal := by
      intro J h1 h2
      push Not at h1 h2
      have hmono := Tuple.monotone_sort J
      set σ := Tuple.sort J
      set a := J (σ ⟨k_rank, hk_lt_d⟩)
      have ha_le : a ≤ q_hi := by
        by_contra hgt; push Not at hgt
        -- Every `r ≥ k_rank` has `J (σ r) ≥ a > q_hi`, so at most `k_rank` indices satisfy `≤ q_hi`
        have hcard : (Finset.univ.filter fun ℓ : Fin d ↦ J ℓ ≤ q_hi).card ≤ k_rank := by
          have hbij : (Finset.univ.filter fun ℓ : Fin d ↦ J ℓ ≤ q_hi).card =
              (Finset.univ.filter fun r : Fin d ↦ J (σ r) ≤ q_hi).card :=
            Finset.card_bij (fun ℓ _ ↦ σ.symm ℓ)
              (fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hℓ).2⟩)
              (fun _ _ _ _ h ↦ σ.symm.injective h)
              (fun r hr ↦ ⟨σ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hr).2⟩, σ.symm_apply_apply r⟩)
          rw [hbij]
          have hsub : (Finset.univ.filter fun r : Fin d ↦ J (σ r) ≤ q_hi) ⊆
              Finset.univ.image (fun j : Fin k_rank ↦ (⟨j.1, by omega⟩ : Fin d)) := by
            intro r hr
            have hrlt : r.1 < k_rank := by
              by_contra hge; push Not at hge
              have : a ≤ J (σ r) := hmono (show (⟨k_rank, hk_lt_d⟩ : Fin d) ≤ r from hge)
              exact not_le.mpr hgt (this.trans (Finset.mem_filter.mp hr).2)
            exact Finset.mem_image.mpr ⟨⟨r.1, hrlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hsum_eq : ∑ ℓ : Fin d, s1 ℓ (J ℓ) =
            ((Finset.univ.filter fun ℓ : Fin d ↦ J ℓ ≤ q_hi).card : ℝ) := by
          simp [s1, Finset.sum_boole]
        have hkr : (k_rank : ℝ) ≤ β * (d : ℝ) / 4 := Nat.floor_le (by positivity)
        have hcardR : ((Finset.univ.filter fun ℓ : Fin d ↦ J ℓ ≤ q_hi).card : ℝ) ≤ k_rank :=
          Nat.cast_le.mpr hcard
        linarith
      have hlo_le : q_lo ≤ a := by
        by_contra hlt; push Not at hlt
        -- Every `r ≤ k_rank` has `J (σ r) ≤ a < q_lo`, so at least `k_rank + 1` indices satisfy `<
        -- q_lo`
        have hcard : k_rank + 1 ≤ (Finset.univ.filter fun ℓ : Fin d ↦ J ℓ < q_lo).card := by
          have hbij : (Finset.univ.filter fun ℓ : Fin d ↦ J ℓ < q_lo).card =
              (Finset.univ.filter fun r : Fin d ↦ J (σ r) < q_lo).card :=
            Finset.card_bij (fun ℓ _ ↦ σ.symm ℓ)
              (fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa using (Finset.mem_filter.mp hℓ).2⟩)
              (fun _ _ _ _ h ↦ σ.symm.injective h)
              (fun r hr ↦ ⟨σ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hr).2⟩, σ.symm_apply_apply r⟩)
          rw [hbij]
          let S_lo : Finset (Fin d) :=
            Finset.univ.image (fun j : Fin (k_rank + 1) ↦ (⟨j.1, by omega⟩ : Fin d))
          have hsub : S_lo ⊆ Finset.univ.filter fun r : Fin d ↦ J (σ r) < q_lo := by
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt ?_ hlt⟩
            exact hmono (show (⟨j.1, by omega⟩ : Fin d) ≤ ⟨k_rank, hk_lt_d⟩ by
              change j.1 ≤ k_rank; omega)
          have hcard_S : S_lo.card = k_rank + 1 := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro i₁ i₂ hab
              exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) hab)
          rw [← hcard_S]; exact Finset.card_le_card hsub
        have hsum_eq : ∑ ℓ : Fin d, s2 ℓ (J ℓ) =
            ((Finset.univ.filter fun ℓ : Fin d ↦ J ℓ < q_lo).card : ℝ) := by
          simp [s2, Finset.sum_boole]
        have hkr : β * (d : ℝ) / 4 < (k_rank : ℝ) + 1 := Nat.lt_floor_add_one _
        have hcardR : ((k_rank + 1 : ℕ) : ℝ) ≤
            ((Finset.univ.filter fun ℓ : Fin d ↦ J ℓ < q_lo).card : ℝ) := Nat.cast_le.mpr hcard
        push_cast at hcardR
        linarith
      constructor
      · exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono D fun j hj ↦
          lt_of_lt_of_le hj ha_le).trans (distQuantile_strict_lt D (by linarith) (by linarith)).le
      · exact (distQuantile_ge D (by linarith)).trans
          (Cslib.Probability.PMF.toOuterMeasure_toReal_mono D fun j hj ↦ hj.trans hlo_le)
    -- Push forward along `x₁ ↦ (fun ℓ ↦ (out₁ x₁ ℓ).1.1)` and apply union bound
    have hpush : ((C₁.outputDist U).toOuterMeasure
        {x₁ | ¬ ((D.toOuterMeasure {j | j < a_of x₁}).toReal ≤ β / 3 ∧
          β / 8 ≤ (D.toOuterMeasure {j | j ≤ a_of x₁}).toReal)}).toReal =
        ((Cslib.Probability.PMF.pi (fun _ : Fin d ↦ D)).toOuterMeasure
          {J | ¬ ((D.toOuterMeasure {j | j < J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal ≤ β / 3 ∧
            β / 8 ≤ (D.toOuterMeasure {j | j ≤
              J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal)}).toReal := by
      rw [← hmap_iid, pmf_map_toOuterMeasure_toReal]; rfl
    rw [hpush]
    have hunion : ((Cslib.Probability.PMF.pi (fun _ : Fin d ↦ D)).toOuterMeasure
          {J | ¬ ((D.toOuterMeasure {j | j < J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal ≤ β / 3 ∧
            β / 8 ≤ (D.toOuterMeasure {j | j ≤
              J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal)}).toReal ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin d ↦ D)).toOuterMeasure
          {J | ∑ ℓ, s1 ℓ (J ℓ) ≤ (1 - 1 / 4 : ℝ) * ((d : ℝ) * (β / 3))}).toReal +
        ((Cslib.Probability.PMF.pi (fun _ : Fin d ↦ D)).toOuterMeasure
          {J | (1 + 1 : ℝ) * ((d : ℝ) * (β / 8)) ≤ ∑ ℓ, s2 ℓ (J ℓ)}).toReal := by
      set A : Set (Fin d → Fin (n + 1)) :=
        {J | ∑ ℓ, s1 ℓ (J ℓ) ≤ (1 - 1 / 4 : ℝ) * ((d : ℝ) * (β / 3))}
      set B : Set (Fin d → Fin (n + 1)) :=
        {J | (1 + 1 : ℝ) * ((d : ℝ) * (β / 8)) ≤ ∑ ℓ, s2 ℓ (J ℓ)}
      have hinc : {J : Fin d → Fin (n + 1) |
            ¬ ((D.toOuterMeasure {j | j < J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal ≤ β / 3 ∧
              β / 8 ≤ (D.toOuterMeasure {j | j ≤
                J (Tuple.sort J ⟨k_rank, hk_lt_d⟩)}).toReal)} ⊆ A ∪ B := by
        intro J hJ
        by_contra hAB
        simp only [Set.mem_union, not_or] at hAB
        exact hJ (hgood_imp J hAB.1 hAB.2)
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hinc).trans ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun J _ ↦ ?_
      by_cases h1 : J ∈ A <;> by_cases h2 : J ∈ B
      · simp only [Set.mem_union, h1, h2, or_self, ite_true]
        linarith [ENNReal.toReal_nonneg (a := Cslib.Probability.PMF.pi (fun _ : Fin d ↦ D) J)]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    linarith [hch1.trans hexp1, hch2.trans hexp2]
  -- Steps B & C per `x₁`: QAE for `p(a)` (`t = ⌈6/β⌉`, `δ/6`), then QME for `Y` (`β/8`, `δ/6`)
  let t_qae : ℕ := Nat.ceil (6 / β)
  have ht_qae : 1 ≤ t_qae := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let T_B : ℕ := 32 * t_qae * (Nat.ceil (9 * Real.log (1 / (δ / 6))) + 1)
  let T_C : ℕ := Nat.ceil (120000000000000 * (Real.log (1 / (δ / 6)) + 1) / (β / 8))
  have hstageBC : ∀ x₁ : (Fin (n + 1) × G) × OracleMode × W₁,
      ∃ (W₂₃ : Type) (_ : Fintype W₂₃)
        (C₂₃ : QuantumOracleCircuit (Fin (n + 1) × G) W₂₃)
        (est₂₃ : (Fin (n + 1) × G) × OracleMode × W₂₃ → ℝ),
        C₂₃.queries ≤ T_B + T_C ∧
        ∀ (D : PMF (Fin (n + 1))) (U : _), IsPurifiedOracle D init U →
          (D.toOuterMeasure {j | j < a_of x₁}).toReal ≤ β / 3 →
          β / 8 ≤ (D.toOuterMeasure {j | j ≤ a_of x₁}).toReal →
          ((C₂₃.outputDist U).toOuterMeasure
            {z | ¬ (distMean D ≤ est₂₃ z ∧ est₂₃ z ≤ upperExtremalMean D β)}).toReal ≤ δ / 3 := by
    intro x₁
    let a := a_of x₁
    let Pa : EuclideanSpace ℂ (Fin (n + 1) × G) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1) × G) :=
      predProj (fun x : Fin (n + 1) × G ↦ decide (x.1 = a))
    have hPa : IsOrthogonalProj Pa := isOrthogonalProj_predProj _
    obtain ⟨W₂, hF₂, _, C₂, pHat_est, hq₂, _, hqae⟩ :=
      quantum_amplitude_estimation init Pa hPa t_qae ht_qae
        (δ := δ / 6) (by positivity) (by linarith)
    let _ : Fintype W₂ := hF₂
    have hfail_B : ∀ (D : PMF (Fin (n + 1))) (U : _), IsPurifiedOracle D init U →
        ((C₂.outputDist U).toOuterMeasure
          {x₂ | ¬ (|pHat_est x₂ - (D a).toReal| ≤ β / 9)}).toReal ≤ δ / 6 := by
      intro D U hU
      rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
      have hamp : ‖Pa (U (ket init))‖ ^ 2 = (D a).toReal := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · have hcoord : ∀ g : G, (Pa (U (ket init))).ofLp (a, g) =
              ((Real.sqrt (D a).toReal : ℝ) : ℂ) * (φ a).ofLp g := fun g ↦ by
            simp only [Pa, predProj_apply, hU_eq, ofLp_sum]
            rw [Finset.sum_eq_single a]
            · simp [prodState_apply, ket_apply]
            · intro j _ hne; simp [prodState_apply, ket_apply, hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 := congrArg (· ^ 2) (hφ_norm a)
          rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
          calc ∑ g : G, ‖(Pa (U (ket init))).ofLp (a, g)‖ ^ 2
              = ∑ g : G, (D a).toReal * ‖(φ a).ofLp g‖ ^ 2 := by
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                rw [hcoord g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
                  Real.sq_sqrt ENNReal.toReal_nonneg]
            _ = (D a).toReal * ∑ g : G, ‖(φ a).ofLp g‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ = (D a).toReal := by rw [h1, mul_one]
        · intro j _ hne
          exact Finset.sum_eq_zero fun g _ ↦ by simp [Pa, predProj_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hqU := hqae U
      dsimp only at hqU
      rw [hamp] at hqU
      have hΔ : Real.sqrt ((D a).toReal * (1 - (D a).toReal)) / (t_qae : ℝ) +
          1 / (t_qae : ℝ) ^ 2 ≤ β / 9 := by
        have ht_ge : 6 / β ≤ (t_qae : ℝ) := Nat.le_ceil _
        have ht_pos : (0 : ℝ) < t_qae := Nat.cast_pos.mpr (by omega)
        have hsqrt_le : Real.sqrt ((D a).toReal * (1 - (D a).toReal)) ≤ 1 / 2 := by
          have hsq : (D a).toReal * (1 - (D a).toReal) ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((D a).toReal - 1 / 2)]
          calc Real.sqrt ((D a).toReal * (1 - (D a).toReal))
              ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 / 2 := Real.sqrt_sq (by norm_num)
        have h1 : Real.sqrt ((D a).toReal * (1 - (D a).toReal)) / (t_qae : ℝ) ≤ β / 12 := by
          calc Real.sqrt ((D a).toReal * (1 - (D a).toReal)) / (t_qae : ℝ)
              ≤ (1 / 2) / (6 / β) := div_le_div₀ (by norm_num) hsqrt_le (by positivity) ht_ge
            _ = β / 12 := by field_simp; ring
        have h2 : 1 / (t_qae : ℝ) ^ 2 ≤ β / 36 := by
          have hsq : (6 / β) ^ 2 ≤ (t_qae : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge 2
          calc 1 / (t_qae : ℝ) ^ 2 ≤ 1 / (6 / β) ^ 2 :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
            _ = β ^ 2 / 36 := by field_simp; ring
            _ ≤ β / 36 := by nlinarith
        linarith
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (C₂.outputDist U)
        {x₂ | |pHat_est x₂ - (D a).toReal| ≤
          Real.sqrt ((D a).toReal * (1 - (D a).toReal)) / (t_qae : ℝ) + 1 / (t_qae : ℝ) ^ 2}
      have hmono : ((C₂.outputDist U).toOuterMeasure
          {x₂ | ¬ (|pHat_est x₂ - (D a).toReal| ≤ β / 9)}).toReal ≤
          ((C₂.outputDist U).toOuterMeasure
            ({x₂ | |pHat_est x₂ - (D a).toReal| ≤
              Real.sqrt ((D a).toReal * (1 - (D a).toReal)) / (t_qae : ℝ) +
                1 / (t_qae : ℝ) ^ 2})ᶜ).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun x₂ hx₂ hgood ↦
          hx₂ (hgood.trans hΔ)
      linarith
    -- Stage C: for each `x₂`, define `Y` and run `quantum_mean_estimation` with tolerance `β / 8`
    have hstageC : ∀ x₂ : (Fin (n + 1) × G) × OracleMode × W₂,
        ∃ (W₃ : Type) (_ : Fintype W₃)
          (C₃ : QuantumOracleCircuit (Fin (n + 1) × G) W₃)
          (est₃ : (Fin (n + 1) × G) × OracleMode × W₃ → ℝ),
          C₃.queries ≤ T_C ∧
          ∀ (D : PMF (Fin (n + 1))) (U : _), IsPurifiedOracle D init U →
            (D.toOuterMeasure {j | j < a}).toReal ≤ β / 3 →
            β / 8 ≤ (D.toOuterMeasure {j | j ≤ a}).toReal →
            |pHat_est x₂ - (D a).toReal| ≤ β / 9 →
            ((C₃.outputDist U).toOuterMeasure
              {x₃ | ¬ (distMean D ≤ est₃ x₃ ∧ est₃ x₃ ≤ upperExtremalMean D β)}).toReal ≤
              δ / 6 := by
      intro x₂
      let a' : ℝ := ((a.1 : ℝ) + (n : ℝ)) / 2
      let α : ℝ := if pHat_est x₂ ≤ β / 4 then 1 else β / (4 * pHat_est x₂)
      let a'' : ℝ := α * a' + (1 - α) * (a.1 : ℝ)
      let Y : Fin (n + 1) → ℝ := fun j ↦ if j < a then a' else if j = a then a'' else (j.1 : ℝ)
      obtain ⟨W₃, hF₃, _, C₃, est₃, hq₃, hqme⟩ :=
        quantum_mean_estimation init Y (ε := β / 8) (δ := δ / 6)
          (by linarith) (by linarith) (by positivity) (by linarith)
      refine ⟨W₃, hF₃, C₃, est₃, Nat.cast_le.mp (hq₃.trans (Nat.le_ceil _)),
        fun D U hU hlt hle hpHat ↦ ?_⟩
      obtain ⟨hY_rng, hlow, hup⟩ :=
        l1qfme_upper_margins D hβ0 hβ1 a (pHat_est x₂) hlt hle hpHat
      have hstd : rvStd D Y ≤ ((n : ℝ) - (a.1 : ℝ)) / 2 := rvStd_le_half_range D Y hY_rng
      have herr_le : rvStd D Y * (β / 8) / 2 ≤ ((n : ℝ) - (a.1 : ℝ)) * β / 16 := by
        have han : (a.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp a.2)
        have hnn : 0 ≤ ((n : ℝ) - (a.1 : ℝ)) * β := mul_nonneg (by linarith) hβ0.le
        calc rvStd D Y * (β / 8) / 2
            ≤ (((n : ℝ) - (a.1 : ℝ)) / 2) * (β / 8) / 2 := by gcongr
          _ = ((n : ℝ) - (a.1 : ℝ)) * β / 32 := by ring
          _ ≤ ((n : ℝ) - (a.1 : ℝ)) * β / 16 := by linarith
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (C₃.outputDist U) ?_).trans
        (hqme D U hU)
      intro x₃ hx₃
      by_contra hle_err
      change ¬ (rvStd D Y * (β / 8) / 2 < |est₃ x₃ - rvMean D Y|) at hle_err
      push Not at hle_err
      have habs := abs_le.mp hle_err
      exact hx₃ ⟨by linarith, by linarith⟩
    choose W₃fam hF₃fam C₃fam est₃fam hq₃le hprob₃ using hstageC
    let _ : ∀ x₂, Fintype (W₃fam x₂) := hF₃fam
    obtain ⟨W₂₃, hF₂₃, C₂₃, out₂₃, hq₂₃, hout₂₃⟩ :=
      QuantumOracleCircuit.exists_seq_var C₂ T_C W₃fam C₃fam hq₃le
    refine ⟨W₂₃, hF₂₃, C₂₃, fun z ↦ est₃fam (out₂₃ z).1 (out₂₃ z).2, by rw [hq₂₃]; omega,
      fun D U hU hlt hle ↦ ?_⟩
    let Good₂ (x₂ : (Fin (n + 1) × G) × OracleMode × W₂) : Prop :=
      |pHat_est x₂ - (D a).toReal| ≤ β / 9
    let Bad₃ (w : Σ x₂ : (Fin (n + 1) × G) × OracleMode × W₂,
        (Fin (n + 1) × G) × OracleMode × W₃fam x₂) : Prop :=
      ¬ (distMean D ≤ est₃fam w.1 w.2 ∧ est₃fam w.1 w.2 ≤ upperExtremalMean D β)
    have hpush : ((C₂₃.outputDist U).toOuterMeasure
        {z | ¬ (distMean D ≤ est₃fam (out₂₃ z).1 (out₂₃ z).2 ∧
          est₃fam (out₂₃ z).1 (out₂₃ z).2 ≤ upperExtremalMean D β)}).toReal =
        (((C₂₃.outputDist U).map out₂₃).toOuterMeasure {w | Bad₃ w}).toReal := by
      rw [pmf_map_toOuterMeasure_toReal]; rfl
    rw [hpush, hout₂₃ U]
    have hcomb := pmf_sigmaBind_bad_le (C₂.outputDist U) (fun x₂ ↦ (C₃fam x₂).outputDist U)
      Good₂ Bad₃ (by positivity) (hfail_B D U hU) fun x₂ hg2 ↦ hprob₃ x₂ D U hU hlt hle hg2
    linarith
  choose W₂₃fam hF₂₃fam C₂₃fam est₂₃fam hq₂₃le hprob₂₃ using hstageBC
  let _ : ∀ x₁, Fintype (W₂₃fam x₁) := hF₂₃fam
  obtain ⟨Wtot, hFtot, Ctot, outtot, hqtot, houttot⟩ :=
    QuantumOracleCircuit.exists_seq_var C₁ (T_B + T_C) W₂₃fam C₂₃fam hq₂₃le
  -- Total query bound `≤ 3 * 10^15 * (log(1/δ) + 1) / β`
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have he_gt : (2.7 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
    have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 65 / 24 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hlog6 : Real.log (1 / (δ / 6)) ≤ Real.log (1 / δ) + 2 := by
    rw [show 1 / (δ / 6) = 6 * (1 / δ) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    have h6 : Real.log 6 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    linarith
  have hlog12 : Real.log (12 / δ) ≤ Real.log (1 / δ) + 3 := by
    rw [show 12 / δ = 12 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h12 : Real.log 12 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    linarith
  have hq_ub : (Ctot.queries : ℝ) ≤ 3000000000000000 * (Real.log (1 / δ) + 1) / β := by
    rw [hqtot, hq₁, show C_samp.queries = 1 from rfl, mul_one]
    have h1β : (1 : ℝ) ≤ 1 / β := (one_le_div hβ0).mpr hβ1.le
    have hd_ub : (d : ℝ) ≤ 500 * (Real.log (1 / δ) + 1) / β := by
      have hceil : (Nat.ceil (Real.log (12 / δ) / β) : ℝ) < Real.log (12 / δ) / β + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hdiv : Real.log (12 / δ) / β ≤ (Real.log (1 / δ) + 3) / β :=
        div_le_div_of_nonneg_right hlog12 hβ0.le
      dsimp [d]; push_cast
      have h3 : (Real.log (1 / δ) + 3) / β + 2 ≤ 5 * (Real.log (1 / δ) + 1) / β := by
        rw [div_add' _ _ _ hβ0.ne', div_le_div_iff_of_pos_right hβ0]; nlinarith
      have hr : 100 * (5 * (Real.log (1 / δ) + 1) / β) = 500 * (Real.log (1 / δ) + 1) / β := by
        ring
      linarith
    have hTB_ub : (T_B : ℝ) ≤ 7000 * (Real.log (1 / δ) + 1) / β := by
      have ht_ub : (t_qae : ℝ) ≤ 7 / β := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 6 / β by positivity)
        have h67 : 6 / β + 1 / β = 7 / β := by ring
        dsimp [t_qae]; linarith
      have hlog_ub : (Nat.ceil (9 * Real.log (1 / (δ / 6))) + 1 : ℝ) ≤
          29 * (Real.log (1 / δ) + 1) := by
        have h1 : (Nat.ceil (9 * Real.log (1 / (δ / 6))) : ℝ) <
            9 * Real.log (1 / (δ / 6)) + 1 :=
          Nat.ceil_lt_add_one (by
            have : (1 : ℝ) ≤ 1 / (δ / 6) := (one_le_div (by positivity)).mpr (by linarith)
            linarith [Real.log_nonneg this])
        linarith
      dsimp [T_B]; push_cast
      have hmul : 32 * (t_qae : ℝ) * ((Nat.ceil (9 * Real.log (1 / (δ / 6))) : ℝ) + 1) ≤
          32 * (7 / β) * (29 * (Real.log (1 / δ) + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_ub (by norm_num)) hlog_ub (by positivity)
          (by positivity)
      have hr : 32 * (7 / β) * (29 * (Real.log (1 / δ) + 1)) =
          6496 * (Real.log (1 / δ) + 1) / β := by ring
      have hr2 : 7000 * (Real.log (1 / δ) + 1) / β - 6496 * (Real.log (1 / δ) + 1) / β =
          504 * ((Real.log (1 / δ) + 1) / β) := by ring
      have hnn : 0 ≤ (Real.log (1 / δ) + 1) / β := by positivity
      linarith
    have hTC_ub : (T_C : ℝ) ≤ 2900000000000000 * (Real.log (1 / δ) + 1) / β := by
      have h1 : (T_C : ℝ) < 120000000000000 * (Real.log (1 / (δ / 6)) + 1) / (β / 8) + 1 :=
        Nat.ceil_lt_add_one (by
          have : (1 : ℝ) ≤ 1 / (δ / 6) := (one_le_div (by positivity)).mpr (by linarith)
          have := Real.log_nonneg this
          positivity)
      have h2 : 120000000000000 * (Real.log (1 / (δ / 6)) + 1) / (β / 8) ≤
          960000000000000 * (Real.log (1 / δ) + 3) / β := by
        rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hβ0]; linarith
      have h3 : (Real.log (1 / δ) + 3) / β ≤ 3 * (Real.log (1 / δ) + 1) / β := by
        rw [div_le_div_iff_of_pos_right hβ0]; linarith
      have h4 : (1 : ℝ) ≤ (Real.log (1 / δ) + 1) / β := by
        rw [le_div_iff₀ hβ0]; linarith
      have hr1 : 960000000000000 * (Real.log (1 / δ) + 3) / β =
          960000000000000 * ((Real.log (1 / δ) + 3) / β) := by ring
      have hr2 : 960000000000000 * (3 * (Real.log (1 / δ) + 1) / β) + (Real.log (1 / δ) + 1) / β =
          2880000000000001 * ((Real.log (1 / δ) + 1) / β) := by ring
      have hr3 : 2900000000000000 * (Real.log (1 / δ) + 1) / β =
          2900000000000000 * ((Real.log (1 / δ) + 1) / β) := by ring
      have hnn : 0 ≤ (Real.log (1 / δ) + 1) / β := by positivity
      linarith
    push_cast
    have hrsum : 500 * (Real.log (1 / δ) + 1) / β + 7000 * (Real.log (1 / δ) + 1) / β +
        2900000000000000 * (Real.log (1 / δ) + 1) / β =
        2900000000007500 * ((Real.log (1 / δ) + 1) / β) := by ring
    have hrtot : 3000000000000000 * (Real.log (1 / δ) + 1) / β =
        3000000000000000 * ((Real.log (1 / δ) + 1) / β) := by ring
    have hnn : 0 ≤ (Real.log (1 / δ) + 1) / β := by positivity
    linarith
  refine ⟨Wtot, hFtot, Classical.decEq Wtot, Ctot, fun z ↦ est₂₃fam (outtot z).1 (outtot z).2,
    hq_ub, fun D U hU ↦ ?_⟩
  let Good₁ (x₁ : (Fin (n + 1) × G) × OracleMode × W₁) : Prop :=
    (D.toOuterMeasure {j | j < a_of x₁}).toReal ≤ β / 3 ∧
    β / 8 ≤ (D.toOuterMeasure {j | j ≤ a_of x₁}).toReal
  let Bad (w : Σ x₁ : (Fin (n + 1) × G) × OracleMode × W₁,
      (Fin (n + 1) × G) × OracleMode × W₂₃fam x₁) : Prop :=
    ¬ (distMean D ≤ est₂₃fam w.1 w.2 ∧ est₂₃fam w.1 w.2 ≤ upperExtremalMean D β)
  have hpush : ((Ctot.outputDist U).toOuterMeasure
      {z | ¬ (distMean D ≤ est₂₃fam (outtot z).1 (outtot z).2 ∧
        est₂₃fam (outtot z).1 (outtot z).2 ≤ upperExtremalMean D β)}).toReal =
      (((Ctot.outputDist U).map outtot).toOuterMeasure {w | Bad w}).toReal := by
    rw [pmf_map_toOuterMeasure_toReal]; rfl
  rw [hpush, houttot U]
  have hcomb := pmf_sigmaBind_bad_le (C₁.outputDist U) (fun x₁ ↦ (C₂₃fam x₁).outputDist U)
    Good₁ Bad (by positivity) (hfail_A D U hU) fun x₁ hg ↦ hprob₂₃ x₁ D U hU hg.1 hg.2
  linarith

/-! ### Theorem 3.1 (`thm:l1qeme`) and Formalization Note Counterexample -/

/-- Mirror identity `lowerExtremalMean D β = n - upperExtremalMean (revDist D) β` for `0 ≤ β`. -/
private theorem lowerExtremalMean_eq_sub_upper {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 ≤ β) :
    lowerExtremalMean D β = (n : ℝ) - upperExtremalMean (revDist D) β := by
  have h1 := lowerExtremalMean_eq_sInf D hβ0
  have h2 := upperExtremalMean_eq_sSup (revDist D) hβ0
  let S : Set ℝ := { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' D ≤ β ∧ distMean D' = z }
  let S' : Set ℝ :=
    { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' (revDist D) ≤ β ∧ distMean D' = z }
  have hSne : S.Nonempty := ⟨distMean D, D, by simpa using hβ0, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro z ⟨D', _, rfl⟩; exact distMean_nonneg D'⟩
  have hS'ne : S'.Nonempty := ⟨distMean (revDist D), revDist D, by simpa using hβ0, rfl⟩
  have hS'bdd : BddAbove S' := ⟨n, by rintro z ⟨D', _, rfl⟩; exact distMean_le D'⟩
  rw [h1, h2]
  apply le_antisymm
  · have hle : sSup S' ≤ (n : ℝ) - sInf S := by
      apply csSup_le hS'ne
      rintro z ⟨D', hdist, rfl⟩
      have hmem : (n : ℝ) - distMean D' ∈ S := by
        refine ⟨revDist D', ?_, distMean_revDist D'⟩
        have hr := l1Dist_revDist D' (revDist D)
        rw [revDist_revDist] at hr; rwa [hr]
      linarith [csInf_le hSbdd hmem]
    linarith
  · apply le_csInf hSne
    rintro z ⟨D', hdist, rfl⟩
    have hmem : (n : ℝ) - distMean D' ∈ S' :=
      ⟨revDist D', by rwa [l1Dist_revDist], distMean_revDist D'⟩
    linarith [le_csSup hS'bdd hmem]

/-- **Theorem 3.1 (Algorithm 1, `ℓ_1`QFME, `thm:l1qeme`)** of `arXiv:2608.00741`:
given `i : Fin m`, `β, δ ∈ (0, 1)`, and quantum query access `O_A` to `𝒟`, there exists a quantum
algorithm using `O(log(1 / δ) / β)` queries to `O_A` and `O_A†` that outputs `(e, f)` satisfying
`μ(D_i) ≤ e ≤ μ_β^>(D_i)` and `μ_β^<(D_i) ≤ f ≤ μ(D_i)` with failure probability at most `δ`. -/
theorem l1_quantum_feasible_mean_estimation {m n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (g₀ : G) (i : Fin m) {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
      (outEF : (Fin m × Fin (n + 1) × G) × OracleMode × W → ℝ × ℝ),
      (C.queries : ℝ) ≤ 6000000000000000 * (Real.log (1 / δ) + 1) / β ∧
      ∀ (𝒟 : Fin m → PMF (Fin (n + 1))) (O_A : _),
        IsQuantumQueryAccess 𝒟 g₀ O_A →
        ((C.outputDist O_A).toOuterMeasure
          {z | ¬ (distMean (𝒟 i) ≤ (outEF z).1 ∧ (outEF z).1 ≤ upperExtremalMean (𝒟 i) β ∧
            lowerExtremalMean (𝒟 i) β ≤ (outEF z).2 ∧ (outEF z).2 ≤ distMean (𝒟 i))}).toReal ≤
          δ := by
  classical
  -- Coordinate equivalences exposing `𝒟 i` and `revDist (𝒟 i)` as purified oracles
  let eFwd : (Fin (n + 1) × (Fin m × G)) ≃ (Fin m × Fin (n + 1) × G) :=
    { toFun := fun ⟨j, i', g⟩ ↦ (i', j, g)
      invFun := fun ⟨i', j, g⟩ ↦ (j, i', g)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eRev : (Fin (n + 1) × (Fin m × G)) ≃ (Fin m × Fin (n + 1) × G) :=
    { toFun := fun ⟨j, i', g⟩ ↦ (i', j.rev, g)
      invFun := fun ⟨i', j, g⟩ ↦ (j.rev, i', g)
      left_inv := fun ⟨j, i', g⟩ ↦ by simp
      right_inv := fun ⟨i', j, g⟩ ↦ by simp }
  obtain ⟨We, hFe, hDe, Ce_raw, est_e_raw, hqe_ub, hprobe⟩ :=
    l1qfme_upper_core ((0 : Fin (n + 1)), (i, g₀)) hβ0 hβ1 hδ0 hδ1
  obtain ⟨Wf, hFf, hDf, Cf_raw, est_f_raw, hqf_ub, hprobf⟩ :=
    l1qfme_upper_core (Fin.last n, (i, g₀)) hβ0 hβ1 hδ0 hδ1
  let _ : Fintype We := hFe
  let _ : DecidableEq We := hDe
  let _ : Fintype Wf := hFf
  let _ : DecidableEq Wf := hDf
  obtain ⟨Ce, hqe, houte⟩ := QuantumOracleCircuit.exists_reindex eFwd Ce_raw
  obtain ⟨Cf, hqf, houtf⟩ := QuantumOracleCircuit.exists_reindex eRev Cf_raw
  let est_e : (Fin m × Fin (n + 1) × G) × OracleMode × We → ℝ := fun z ↦
    est_e_raw (eFwd.symm z.1, z.2.1, z.2.2)
  let est_f : (Fin m × Fin (n + 1) × G) × OracleMode × Wf → ℝ := fun z ↦
    (n : ℝ) - est_f_raw (eRev.symm z.1, z.2.1, z.2.2)
  obtain ⟨Wtot, hFtot, Ctot, outtot, hqtot, houttot⟩ :=
    QuantumOracleCircuit.exists_seq_var Ce Cf.queries (fun _ ↦ Wf) (fun _ ↦ Cf) (fun _ ↦ le_rfl)
  let outEF : (Fin m × Fin (n + 1) × G) × OracleMode × Wtot → ℝ × ℝ := fun z ↦
    (est_e (outtot z).1, est_f (outtot z).2)
  have hq_tot : (Ctot.queries : ℝ) ≤ 6000000000000000 * (Real.log (1 / δ) + 1) / β := by
    rw [hqtot, hqe, hqf]; push_cast
    have h6000 : 3000000000000000 * (Real.log (1 / δ) + 1) / β +
        3000000000000000 * (Real.log (1 / δ) + 1) / β =
        6000000000000000 * (Real.log (1 / δ) + 1) / β := by ring
    linarith
  refine ⟨Wtot, hFtot, Classical.decEq Wtot, Ctot, outEF, hq_tot, fun 𝒟 O_A hOA ↦ ?_⟩
  rcases isQuantumQueryAccess_iff.mp hOA with ⟨φ, hφ_norm, _, hOA_eq⟩
  -- Verify purified oracle property for `U_fwd` and `U_rev`
  let U_fwd := (reindexUnitary eFwd).trans (O_A.trans (reindexUnitary eFwd.symm))
  let U_rev := (reindexUnitary eRev).trans (O_A.trans (reindexUnitary eRev.symm))
  have hU_fwd : IsPurifiedOracle (𝒟 i) ((0 : Fin (n + 1)), (i, g₀)) U_fwd := by
    rw [isPurifiedOracle_iff]
    refine ⟨fun j ↦ prodState (ket i) (φ i j), fun j ↦ by
      rw [norm_prodState, norm_ket, hφ_norm i j, mul_one], ?_⟩
    simp only [U_fwd, LinearIsometryEquiv.trans_apply]
    have hket : reindexUnitary eFwd (ket ((0 : Fin (n + 1)), (i, g₀))) =
        ket (i, (0 : Fin (n + 1)), g₀) := by
      ext ⟨i', j', g'⟩
      simp only [reindexUnitary_apply, ket_apply, eFwd, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
      by_cases h1 : i' = i <;> by_cases h2 : j' = 0 <;> by_cases h3 : g' = g₀ <;>
        simp [h1, h2, h3]
    rw [hket, hOA_eq i, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; congr 1
    ext ⟨j', i', g'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eFwd, Equiv.symm_symm,
      Equiv.coe_fn_mk]
    ring
  have hU_rev : IsPurifiedOracle (revDist (𝒟 i)) (Fin.last n, (i, g₀)) U_rev := by
    rw [isPurifiedOracle_iff]
    refine ⟨fun k ↦ prodState (ket i) (φ i k.rev), fun k ↦ by
      rw [norm_prodState, norm_ket, hφ_norm i k.rev, mul_one], ?_⟩
    simp only [U_rev, LinearIsometryEquiv.trans_apply]
    have hket : reindexUnitary eRev (ket (Fin.last n, (i, g₀))) =
        ket (i, (0 : Fin (n + 1)), g₀) := by
      ext ⟨i', j', g'⟩
      simp only [reindexUnitary_apply, ket_apply, eRev, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
      have hrev0 : j'.rev = Fin.last n ↔ j' = 0 := by
        constructor
        · intro h; have := congrArg Fin.rev h; simpa using this
        · rintro rfl; simp
      by_cases h1 : i' = i <;> by_cases h2 : j' = 0 <;> by_cases h3 : g' = g₀ <;>
        simp [hrev0, h1, h2, h3]
    rw [hket, hOA_eq i, map_sum]
    rw [← Fintype.sum_equiv Fin.revPerm _ (fun k ↦ ((Real.sqrt (revDist (𝒟 i) k).toReal : ℝ) : ℂ) •
        prodState (ket k) (prodState (ket i) (φ i k.rev)))]
    intro j
    simp only [Fin.revPerm_apply, revDist_apply, Fin.rev_rev, map_smul]
    congr 1
    ext ⟨k', i', g'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eRev, Equiv.symm_symm,
      Equiv.coe_fn_mk]
    have hiff : k'.rev = j ↔ k' = j.rev := by
      constructor
      · intro h; rw [← h, Fin.rev_rev]
      · rintro rfl; exact Fin.rev_rev j
    by_cases hk : k' = j.rev <;> simp [hiff, hk]
  have hfail_e : ((Ce.outputDist O_A).toOuterMeasure
      {x₁ | ¬ (distMean (𝒟 i) ≤ est_e x₁ ∧ est_e x₁ ≤ upperExtremalMean (𝒟 i) β)}).toReal ≤
      δ / 2 := by
    rw [houte O_A, pmf_map_toOuterMeasure_toReal]
    convert hprobe (𝒟 i) U_fwd hU_fwd using 3
    ext ⟨s, m, w⟩
    simp [est_e]
  have hfail_f : ((Cf.outputDist O_A).toOuterMeasure
      {x₂ | ¬ (lowerExtremalMean (𝒟 i) β ≤ est_f x₂ ∧ est_f x₂ ≤ distMean (𝒟 i))}).toReal ≤
      δ / 2 := by
    rw [houtf O_A, pmf_map_toOuterMeasure_toReal]
    have hrev_le := hprobf (revDist (𝒟 i)) U_rev hU_rev
    convert hrev_le using 3
    ext ⟨s, m, w⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, est_f, Equiv.symm_apply_apply,
      distMean_revDist, lowerExtremalMean_eq_sub_upper (𝒟 i) hβ0.le]
    constructor <;> intro h h' <;> apply h <;> exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  let Good₁ (x₁ : (Fin m × Fin (n + 1) × G) × OracleMode × We) : Prop :=
    distMean (𝒟 i) ≤ est_e x₁ ∧ est_e x₁ ≤ upperExtremalMean (𝒟 i) β
  let Bad (w : Σ _ : (Fin m × Fin (n + 1) × G) × OracleMode × We,
      (Fin m × Fin (n + 1) × G) × OracleMode × Wf) : Prop :=
    ¬ (distMean (𝒟 i) ≤ est_e w.1 ∧ est_e w.1 ≤ upperExtremalMean (𝒟 i) β ∧
      lowerExtremalMean (𝒟 i) β ≤ est_f w.2 ∧ est_f w.2 ≤ distMean (𝒟 i))
  have hpush : ((Ctot.outputDist O_A).toOuterMeasure
      {z | ¬ (distMean (𝒟 i) ≤ (outEF z).1 ∧ (outEF z).1 ≤ upperExtremalMean (𝒟 i) β ∧
        lowerExtremalMean (𝒟 i) β ≤ (outEF z).2 ∧ (outEF z).2 ≤ distMean (𝒟 i))}).toReal =
      (((Ctot.outputDist O_A).map outtot).toOuterMeasure {w | Bad w}).toReal := by
    rw [pmf_map_toOuterMeasure_toReal]; rfl
  rw [hpush, houttot O_A]
  have hcomb := pmf_sigmaBind_bad_le (Ce.outputDist O_A) (fun _ ↦ Cf.outputDist O_A)
    Good₁ Bad (by positivity : (0 : ℝ) ≤ δ / 2) hfail_e fun x₁ hg1 ↦ by
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (Cf.outputDist O_A) ?_).trans hfail_f
      intro x₂ hx₂ hgood2
      exact hx₂ ⟨hg1.1, hg1.2, hgood2.1, hgood2.2⟩
  linarith

/-- **Formalization Note witness** for Algorithm 1 Step 12 / Theorem 3.1 (`main.tex:310, 386`):
on the two-point distribution `D = (1/2) δ_0 + (1/2) δ_n` (`n ≥ 1`, `β ∈ (0, 1)`) with quantile
`a = 0` and exact `p̃(0) = 1/2 > β / 4`, the clipped variable `Y` of Algorithm 1 satisfies
`μ(Y) - μ(D) = β * n / 8`, whereas the literal Step-12 QME error budget `σ(Y) * β` satisfies
`μ(Y) - μ(D) < σ(Y) * β` (so calling `QME` with literal tolerance `β` does not guarantee
`μ(D) ≤ e`). -/
theorem l1qfme_literal_beta_counterexample {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let D : PMF (Fin (n + 1)) :=
      convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) (1 / 2) (by norm_num) (by norm_num)
    let a' : ℝ := (n : ℝ) / 2
    let a'' : ℝ := (β / 2) * a'
    let Y : Fin (n + 1) → ℝ := fun j ↦ if j = 0 then a'' else (j.1 : ℝ)
    rvMean D Y - distMean D = β * (n : ℝ) / 8 ∧
    rvMean D Y - distMean D < rvStd D Y * β := by
  intro D a' a'' Y
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hn0 : n ≠ 0 := by omega
  have hD_apply : ∀ j : Fin (n + 1), (D j).toReal =
      (if j = 0 then (1 / 2 : ℝ) else 0) + (if j = Fin.last n then (1 / 2 : ℝ) else 0) := fun j ↦ by
    rw [convexCombPMF_toReal]
    by_cases h0 : j = 0 <;> by_cases hn' : j = Fin.last n
    · exact absurd (h0.symm.trans hn') hne
    · simp [h0, PMF.pure_apply, hn0]; ring
    · simp [hn', PMF.pure_apply, hn0]
    · simp [h0, hn', PMF.pure_apply]
  have hμD : distMean D = (n : ℝ) / 2 := by
    rw [distMean_convexCombPMF, distMean_pure, distMean_pure]; simp; ring
  have hμY : rvMean D Y = (n : ℝ) / 2 + β * (n : ℝ) / 8 := by
    rw [rvMean_eq]
    simp_rw [hD_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin (n + 1), (if j = 0 then (1 / 2 : ℝ) else 0) * Y j =
        (1 / 2 : ℝ) * a'' := by
      rw [Finset.sum_eq_single 0]
      · simp [Y]
      · intro j _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ j : Fin (n + 1), (if j = Fin.last n then (1 / 2 : ℝ) else 0) * Y j =
        (1 / 2 : ℝ) * (n : ℝ) := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [Y, hne.symm]
      · intro j _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; dsimp [a'', a']; ring
  have hvarY : rvVar D Y = ((n : ℝ) / 2 * (1 - β / 4)) ^ 2 := by
    rw [rvVar_eq]
    simp_rw [hD_apply, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin (n + 1), (if j = 0 then (1 / 2 : ℝ) else 0) * (Y j - rvMean D Y) ^ 2 =
        (1 / 2 : ℝ) * (a'' - rvMean D Y) ^ 2 := by
      rw [Finset.sum_eq_single 0]
      · simp [Y]
      · intro j _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ j : Fin (n + 1),
          (if j = Fin.last n then (1 / 2 : ℝ) else 0) * (Y j - rvMean D Y) ^ 2 =
        (1 / 2 : ℝ) * ((n : ℝ) - rvMean D Y) ^ 2 := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp [Y, hne.symm]
      · intro j _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, hμY]; dsimp [a'', a']; ring
  have hstdY : rvStd D Y = (n : ℝ) / 2 * (1 - β / 4) := by
    rw [rvStd_eq, hvarY, Real.sqrt_sq (by nlinarith)]
  refine ⟨by linarith, ?_⟩
  rw [hμY, hμD, hstdY]
  have hdiff : (n : ℝ) / 2 * (1 - β / 4) * β - (β * (n : ℝ) / 8) =
      (n : ℝ) * β * (3 - β) / 8 := by ring
  have hpos : 0 < (n : ℝ) * β * (3 - β) / 8 := by
    have : 0 < 3 - β := by linarith
    positivity
  linarith

end Papers.arxiv_2608_00741
