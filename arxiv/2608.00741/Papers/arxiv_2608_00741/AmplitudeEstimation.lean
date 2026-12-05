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

public import Papers.arxiv_2608_00741.PhaseEstimation

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Estimation (Lemma 2.4)

This module proves **Lemma 2.4** (`lem: amplitude estimation`, Theorem 12 of BHMT 2002) of
Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`),
unconditionally under standard Lean axioms, building on the inverse QFT, Dirichlet kernel, and
median-boosting combinator in `PhaseEstimation.lean`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-- Trigonometric accuracy bound for QAE: if `φ` is within `Δ` of `±θ` modulo `π`,
then `|sin²(φ) - sin²(θ)| ≤ 2 sin θ cos θ * Δ + Δ²`. -/
private theorem abs_sin_sq_sub_le_of_dist {θ Δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    {φ : ℝ} (hΔ : 0 ≤ Δ)
    (hdist : |φ - θ| ≤ Δ ∨ |φ - θ + Real.pi| ≤ Δ ∨ |φ - θ - Real.pi| ≤ Δ ∨
      |φ + θ| ≤ Δ ∨ |φ + θ - Real.pi| ≤ Δ ∨ |φ + θ + Real.pi| ≤ Δ) :
    |(Real.sin φ) ^ 2 - (Real.sin θ) ^ 2| ≤
      2 * (Real.sin θ * Real.cos θ) * Δ + Δ ^ 2 := by
  have hshift : ∃ δ : ℝ, |δ| ≤ Δ ∧ (Real.sin φ) ^ 2 = (Real.sin (θ + δ)) ^ 2 := by
    rcases hdist with h | h | h | h | h | h
    · exact ⟨φ - θ, h, by ring_nf⟩
    · refine ⟨φ - θ + Real.pi, h, ?_⟩
      rw [show θ + (φ - θ + Real.pi) = φ + Real.pi by ring, Real.sin_add_pi, neg_sq]
    · refine ⟨φ - θ - Real.pi, h, ?_⟩
      rw [show θ + (φ - θ - Real.pi) = φ - Real.pi by ring, Real.sin_sub_pi, neg_sq]
    · refine ⟨-(φ + θ), by rwa [abs_neg], ?_⟩
      rw [show θ + -(φ + θ) = -φ by ring, Real.sin_neg, neg_sq]
    · refine ⟨-(φ + θ - Real.pi), by rwa [abs_neg], ?_⟩
      rw [show θ + -(φ + θ - Real.pi) = Real.pi - φ by ring, Real.sin_pi_sub]
    · refine ⟨-(φ + θ + Real.pi), by rwa [abs_neg], ?_⟩
      rw [show θ + -(φ + θ + Real.pi) = -(φ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi,
        neg_neg]
  rcases hshift with ⟨δ, hδ, hsin_eq⟩
  rw [hsin_eq]
  have hid : (Real.sin (θ + δ)) ^ 2 - (Real.sin θ) ^ 2 =
      2 * (Real.sin θ * Real.cos θ) * (Real.sin δ * Real.cos δ) +
        ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * (Real.sin δ) ^ 2 := by
    rw [Real.sin_add]
    have hsc := Real.sin_sq_add_cos_sq δ
    nlinarith [sq (Real.sin θ), sq (Real.cos θ), sq (Real.sin δ), sq (Real.cos δ)]
  rw [hid]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have h1 : |Real.sin δ| ≤ Δ := (Real.abs_sin_le_abs).trans hδ
  have h2 : |Real.cos δ| ≤ 1 := Real.abs_cos_le_one δ
  have h3 : |(Real.cos θ) ^ 2 - (Real.sin θ) ^ 2| ≤ 1 := by
    rw [abs_le]
    have hsc := Real.sin_sq_add_cos_sq θ
    constructor <;> nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  calc |2 * (Real.sin θ * Real.cos θ) * (Real.sin δ * Real.cos δ) +
          ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * (Real.sin δ) ^ 2|
      ≤ |2 * (Real.sin θ * Real.cos θ) * (Real.sin δ * Real.cos δ)| +
          |((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * (Real.sin δ) ^ 2| := abs_add_le _ _
    _ = 2 * (Real.sin θ * Real.cos θ) * (|Real.sin δ| * |Real.cos δ|) +
          |(Real.cos θ) ^ 2 - (Real.sin θ) ^ 2| * |Real.sin δ| ^ 2 := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hsin_nn, abs_of_nonneg hcos_nn,
          show |(2 : ℝ)| = 2 by norm_num]
    _ ≤ 2 * (Real.sin θ * Real.cos θ) * (Δ * 1) + 1 * Δ ^ 2 := by
        have h12 : |Real.sin δ| * |Real.cos δ| ≤ Δ * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) hΔ
        have h1sq : |Real.sin δ| ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have ht1 : 2 * (Real.sin θ * Real.cos θ) * (|Real.sin δ| * |Real.cos δ|) ≤
            2 * (Real.sin θ * Real.cos θ) * (Δ * 1) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
        have ht2 : |(Real.cos θ) ^ 2 - (Real.sin θ) ^ 2| * |Real.sin δ| ^ 2 ≤ 1 * Δ ^ 2 :=
          mul_le_mul h3 h1sq (sq_nonneg _) zero_le_one
        linarith
    _ = 2 * (Real.sin θ * Real.cos θ) * Δ + Δ ^ 2 := by ring

/-! ### Lemma 2.4: Quantum Amplitude Estimation (BHMT Theorem 12) -/

/-- Helper schedule for the `OracleMode` register in `qaeSingleCircuit`. -/
private def qaeModeAfter {M : ℕ} (t : ℕ) (j : Fin M) : OracleMode :=
  if t = 0 then .id
  else if t = 1 then .fwd
  else if t % 2 = 0 then (if (t - 2) / 2 < j.1 then .inv else .id)
  else (if (t - 3) / 2 < j.1 then .fwd else .id)

/-- Single-shot QAE circuit on precision register `Fin M` (`2 ≤ M`) using `2 * (M - 1) + 1` calls
to `U` and `U†`. -/
noncomputable def qaeSingleCircuit {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (M : ℕ) (hM : 2 ≤ M) : QuantumOracleCircuit S (Fin M) := by
  have : NeZero M := ⟨by omega⟩
  let eJ : (S × OracleMode × Fin M) ≃ (Fin M × (S × OracleMode)) :=
    { toFun := fun ⟨s, m, j⟩ ↦ (j, (s, m))
      invFun := fun ⟨j, s, m⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let liftJ (V : Fin M → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S))
      (W : Fin M → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    (reindexUnitary eJ).trans
      ((ctrlUnitary fun j ↦ tensorUnitary (V j) (W j)).trans (reindexUnitary eJ.symm))
  let eFin : (S × OracleMode × Fin M) ≃ ((S × OracleMode) × Fin M) :=
    { toFun := fun ⟨s, m, j⟩ ↦ ((s, m), j)
      invFun := fun ⟨⟨s, m⟩, j⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let applyInvQFT : EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    (reindexUnitary eFin).trans
      ((tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)).trans (reindexUnitary eFin.symm))
  let initVec : EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) • ket (s₀, OracleMode.id, j)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hinit_norm : ‖initVec‖ = 1 := by
    have hcoord : ∀ s m j, initVec.ofLp (s, m, j) =
        if s = s₀ ∧ m = OracleMode.id then ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) else 0 := by
      intro s m j
      simp only [initVec, ofLp_sum]
      rw [Finset.sum_eq_single j]
      · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, and_true]
        by_cases h : s = s₀ ∧ m = OracleMode.id <;> simp [h]
      · intro j' _ hj'; simp [ket_apply, hj'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ p : S × OracleMode × Fin M, ‖initVec.ofLp p‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s₀]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single OracleMode.id]
        · calc ∑ j : Fin M, ‖initVec.ofLp (s₀, OracleMode.id, j)‖ ^ 2
              = ∑ _j : Fin M, (1 / (M : ℝ)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hcoord]
                simp [Real.sq_sqrt hMpos.le]
            _ = 1 := by simp [hMpos.ne']
        · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by rw [hcoord]; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs; exact Finset.sum_eq_zero fun p _ ↦ by rw [hcoord]; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  let stepFn : Fin (2 * (M - 1) + 1) →
      (EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Fin M)) := fun k ↦
    if k.1 = 0 then
      liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
        (fun j ↦ modeSwap (qaeModeAfter 0 j) (qaeModeAfter 1 j))
    else if k.1 % 2 = 1 then
      let r := (k.1 - 1) / 2
      liftJ (fun j ↦ if r < j.1 then projRefl P hP else LinearIsometryEquiv.refl ℂ _)
        (fun j ↦ modeSwap (qaeModeAfter k.1 j) (qaeModeAfter (k.1 + 1) j))
    else
      let r := (k.1 - 2) / 2
      liftJ (fun j ↦ if r < j.1 then stateRefl (ket s₀) (norm_ket s₀)
          else LinearIsometryEquiv.refl ℂ _)
        (fun j ↦ modeSwap (qaeModeAfter k.1 j) (qaeModeAfter (k.1 + 1) j))
  let resetMode : EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun j ↦ modeSwap (qaeModeAfter (2 * (M - 1) + 1) j) OracleMode.id)
  exact
    { queries := 2 * (M - 1) + 1
      init := initVec
      init_norm := hinit_norm
      step := stepFn
      final := resetMode.trans applyInvQFT }

/-- Query count of `qaeSingleCircuit` is `2 * (M - 1) + 1`. -/
theorem qaeSingleCircuit_queries {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (M : ℕ) (hM : 2 ≤ M) :
    (qaeSingleCircuit s₀ P hP M hM).queries = 2 * (M - 1) + 1 := by
  rfl

/-- Exact output state of `qaeSingleCircuit`: measuring the `Fin M` register yields outcome `y` with
probability `‖(1/M) ∑ j, exp(-2π i j y / M) • Q^j (U |s₀⟩)‖²`. -/
theorem qaeSingleCircuit_run {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (M : ℕ) (hM : 2 ≤ M) (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    (qaeSingleCircuit s₀ P hP M hM).run U =
      ∑ y : Fin M,
        prodState
          (((1 / (M : ℝ) : ℝ) : ℂ) •
            ∑ j : Fin M,
              Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) •
                ((groverIterate U s₀ P hP)^[j.1] (U (ket s₀))))
          (ket (OracleMode.id, y)) := by
  have : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let eJ : (S × OracleMode × Fin M) ≃ (Fin M × (S × OracleMode)) :=
    { toFun := fun ⟨s, m, j⟩ ↦ (j, (s, m))
      invFun := fun ⟨j, s, m⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let liftJ (V : Fin M → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S))
      (W : Fin M → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    (reindexUnitary eJ).trans
      ((ctrlUnitary fun j ↦ tensorUnitary (V j) (W j)).trans (reindexUnitary eJ.symm))
  have hliftJ : ∀ (V : Fin M → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S))
      (W : Fin M → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode))
      (φ : EuclideanSpace ℂ S) (m : OracleMode) (j : Fin M),
      liftJ V W (prodState φ (ket (m, j))) =
        prodState (V j φ) (prodState (W j (ket m)) (ket j)) := by
    intro V W φ m j
    simp only [liftJ, LinearIsometryEquiv.trans_apply]
    have h1 : reindexUnitary eJ (prodState φ (ket (m, j))) =
        prodState (ket j) (prodState φ (ket m)) := by
      ext ⟨j', s', m'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eJ, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hj : j' = j <;> by_cases hm : m' = m <;> simp [hj, hm]
    rw [h1, ctrlUnitary_prodState_ket, tensorUnitary_prodState]
    ext ⟨s', m', j'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eJ, Equiv.symm_symm,
      Equiv.coe_fn_mk]
    ring
  have hq : (qaeSingleCircuit s₀ P hP M hM).queries = 2 * (M - 1) + 1 := rfl
  have hloop : ∀ (r : ℕ) (hr : r ≤ M - 1),
      (qaeSingleCircuit s₀ P hP M hM).runPrefix U (2 * r + 1) (by rw [hq]; omega) =
        ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
          prodState ((groverIterate U s₀ P hP)^[min r j.1] (U (ket s₀)))
            (ket (qaeModeAfter (2 * r + 1) j, j)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp only [Nat.mul_zero, zero_add, Nat.zero_min, Function.iterate_zero_apply]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_zero]
      have hst : (qaeSingleCircuit s₀ P hP M hM).step ⟨0, by rw [hq]; omega⟩ =
          liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
            (fun j ↦ modeSwap (qaeModeAfter 0 j) (qaeModeAfter 1 j)) := by
        simp [qaeSingleCircuit, liftJ, eJ]
      rw [hst]
      change oracleCall U (liftJ _ _
        (∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) • ket (s₀, OracleMode.id, j))) = _
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hk : ket (s₀, OracleMode.id, j) = prodState (ket s₀) (ket (OracleMode.id, j)) :=
        (prodState_ket _ _).symm
      rw [hk, hliftJ, LinearIsometryEquiv.coe_refl, id_eq]
      have hm0 : qaeModeAfter 0 j = OracleMode.id := rfl
      have hm1 : qaeModeAfter 1 j = OracleMode.fwd := rfl
      rw [hm0, modeSwap_ket, hm1, prodState_ket, oracleCall_prodState_ket]
    | succ r ih =>
      intro hr
      have hr' : r ≤ M - 1 := by omega
      have hstep_eq : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by ring
      rw [(qaeSingleCircuit s₀ P hP M hM).runPrefix_congr U hstep_eq (by rw [hq]; omega)
        (by rw [hq]; omega)]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ]
      rw [ih hr']
      have hst1 : (qaeSingleCircuit s₀ P hP M hM).step ⟨2 * r + 1, by rw [hq]; omega⟩ =
          liftJ (fun j ↦ if r < j.1 then projRefl P hP else LinearIsometryEquiv.refl ℂ _)
            (fun j ↦ modeSwap (qaeModeAfter (2 * r + 1) j) (qaeModeAfter (2 * r + 2) j)) := by
        have h2 : (2 * r + 1) % 2 = 1 := by omega
        simp [qaeSingleCircuit, liftJ, eJ, h2]
      have hst2 : (qaeSingleCircuit s₀ P hP M hM).step ⟨2 * r + 1 + 1, by rw [hq]; omega⟩ =
          liftJ (fun j ↦ if r < j.1 then stateRefl (ket s₀) (norm_ket s₀)
              else LinearIsometryEquiv.refl ℂ _)
            (fun j ↦ modeSwap (qaeModeAfter (2 * r + 2) j) (qaeModeAfter (2 * r + 3) j)) := by
        have h2 : (2 * r + 1 + 1) % 2 ≠ 1 := by omega
        simp [qaeSingleCircuit, liftJ, eJ, h2]
      rw [hst1, hst2]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [hliftJ, modeSwap_ket, prodState_ket, oracleCall_prodState_ket,
        hliftJ, modeSwap_ket, prodState_ket, oracleCall_prodState_ket]
      have hm2 : qaeModeAfter (2 * r + 2) j =
          if r < j.1 then OracleMode.inv else OracleMode.id := by
        simp [qaeModeAfter, show 2 * r + 2 ≠ 1 by omega, show (2 * r + 2) % 2 = 0 by omega]
      have hm3 : qaeModeAfter (2 * r + 3) j =
          if r < j.1 then OracleMode.fwd else OracleMode.id := by
        simp [qaeModeAfter, show 2 * r + 3 ≠ 1 by omega]
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring]
      by_cases hlt : r < j.1
      · simp only [hlt, ite_true, hm2, hm3]
        have hmin1 : min r j.1 = r := Nat.min_eq_left hlt.le
        have hmin2 : min (r + 1) j.1 = r + 1 := Nat.min_eq_left hlt
        rw [hmin1, hmin2, Function.iterate_succ_apply', groverIterate_eq_comp]
      · simp only [hlt, ite_false, hm2, hm3, LinearIsometryEquiv.coe_refl, id_eq]
        have hmin1 : min r j.1 = j.1 := Nat.min_eq_right (by omega)
        have hmin2 : min (r + 1) j.1 = j.1 := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
  rw [QuantumOracleCircuit.run_eq]
  have hpref := hloop (M - 1) le_rfl
  let eFin : (S × OracleMode × Fin M) ≃ ((S × OracleMode) × Fin M) :=
    { toFun := fun ⟨s, m, j⟩ ↦ ((s, m), j)
      invFun := fun ⟨⟨s, m⟩, j⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  change ((liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun j ↦ modeSwap (qaeModeAfter (2 * (M - 1) + 1) j) OracleMode.id)).trans
    ((reindexUnitary eFin).trans
      ((tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)).trans
        (reindexUnitary eFin.symm))))
    ((qaeSingleCircuit s₀ P hP M hM).runPrefix U (2 * (M - 1) + 1) le_rfl) = _
  rw [hpref, LinearIsometryEquiv.trans_apply]
  have hreset : liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun j ↦ modeSwap (qaeModeAfter (2 * (M - 1) + 1) j) OracleMode.id)
      (∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
        prodState ((groverIterate U s₀ P hP)^[min (M - 1) j.1] (U (ket s₀)))
          (ket (qaeModeAfter (2 * (M - 1) + 1) j, j))) =
      ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
        prodState ((groverIterate U s₀ P hP)^[j.1] (U (ket s₀))) (ket (OracleMode.id, j)) := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hliftJ, LinearIsometryEquiv.coe_refl, id_eq, modeSwap_ket, prodState_ket,
      Nat.min_eq_right (by omega : j.1 ≤ M - 1)]
  rw [hreset]
  ext ⟨s, m, y⟩
  simp only [LinearIsometryEquiv.trans_apply, map_sum, map_smul, ofLp_sum, ofLp_smul]
  have hterm : ∀ j : Fin M,
      ((reindexUnitary eFin.symm)
        (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)
          (reindexUnitary eFin
            (prodState ((groverIterate U s₀ P hP)^[j.1] (U (ket s₀)))
              (ket (OracleMode.id, j)))))).ofLp (s, m, y) =
      (((groverIterate U s₀ P hP)^[j.1] (U (ket s₀))).ofLp s * (ket OracleMode.id).ofLp m) *
        (invQFT M (ket j)).ofLp y := by
    intro j
    have hre : reindexUnitary eFin
        (prodState ((groverIterate U s₀ P hP)^[j.1] (U (ket s₀))) (ket (OracleMode.id, j))) =
        prodState (prodState ((groverIterate U s₀ P hP)^[j.1] (U (ket s₀))) (ket OracleMode.id))
          (ket j) := by
      ext ⟨⟨s', m'⟩, j'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eFin, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hm : m' = OracleMode.id <;> by_cases hj : j' = j <;> simp [hm, hj]
    rw [hre, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
    simp [reindexUnitary_apply, prodState_apply, eFin]
  simp_rw [hterm, invQFT_ket]
  symm
  rw [Finset.sum_eq_single y]
  · simp only [prodState_apply, ket_apply, Prod.mk.injEq, and_true, ofLp_smul, ofLp_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
        ((1 / (M : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hMpos.le]
    by_cases hm : m = OracleMode.id
    · simp only [hm, ite_true, mul_one]
      linear_combination -(Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        Complex.I)) * ((groverIterate U s₀ P hP)^[j.1] (U (ket s₀))).ofLp s) * hc
    · simp [hm]
  · intro y' _ hy'; simp [prodState_apply, ket_apply, hy'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-shot QAE estimate `sin²(π y / M)` from measurement outcome `y : Fin M`. -/
noncomputable def qaeEstimate (M : ℕ) (y : Fin M) : ℝ :=
  (Real.sin (Real.pi * (y : ℝ) / (M : ℝ))) ^ 2

/-- Single-shot QAE succeeds with probability at least `2 / 3` whenever `M ≥ 2π t` (`t ≥ 1`). -/
theorem qaeSingleCircuit_prob_ge_two_thirds {S : Type*} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (t : ℕ) (ht : 1 ≤ t) (M : ℕ) (hMt : 2 * Real.pi * (t : ℝ) ≤ (M : ℝ))
    (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) :
    have hM : 2 ≤ M := by
      have : (6 : ℝ) < M := by
        have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
        nlinarith [Real.pi_gt_three]
      have : (2 : ℝ) < M := by linarith
      exact (Nat.cast_lt.mp this).le
    let a : ℝ := ‖P (U (ket s₀))‖ ^ 2
    (2 / 3 : ℝ) ≤
      (((qaeSingleCircuit s₀ P hP M hM).outputDist U).toOuterMeasure
        {z | |qaeEstimate M z.2.2 - a| ≤
          Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2}).toReal := by
  classical
  intro hM a
  have : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  set ψ := U (ket s₀)
  have hψ_norm : ‖ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_ket]
  have ha0 : 0 ≤ a := sq_nonneg _
  have ha1 : a ≤ 1 := by
    have hpyth := norm_sq_proj_add_compl hP ψ
    rw [hψ_norm, one_pow] at hpyth
    linarith [sq_nonneg ‖ψ - P ψ‖]
  set Q := groverIterate U s₀ P hP
  let v (y : Fin M) : EuclideanSpace ℂ S :=
    ((1 / (M : ℝ) : ℝ) : ℂ) •
      ∑ j : Fin M,
        Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) •
          (Q^[j.1] ψ)
  have hprob_y : ∀ y : Fin M,
      ∑ s : S, ∑ m : OracleMode,
        ((qaeSingleCircuit s₀ P hP M hM).outputDist U (s, m, y)).toReal = ‖v y‖ ^ 2 := by
    intro y
    have hrun := qaeSingleCircuit_run s₀ P hP M hM U
    have hcoord : ∀ s m, ((qaeSingleCircuit s₀ P hP M hM).run U).ofLp (s, m, y) =
        if m = OracleMode.id then (v y).ofLp s else 0 := by
      intro s m
      rw [hrun, ofLp_sum, Finset.sum_eq_single y]
      · simp only [prodState_apply, ket_apply, Prod.mk.injEq, and_true]
        by_cases hm : m = OracleMode.id
        · simp only [hm, ite_true, mul_one]; rfl
        · simp [hm]
      · intro y' _ hy'; simp [prodState_apply, ket_apply, hy'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single OracleMode.id]
    · rw [QuantumOracleCircuit.outputDist_apply, hcoord s OracleMode.id]
      simp
    · intro m _ hm
      rw [QuantumOracleCircuit.outputDist_apply, hcoord s m]
      simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  let accY (y : Fin M) : Prop :=
    |qaeEstimate M y - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2
  have htotal : (((qaeSingleCircuit s₀ P hP M hM).outputDist U).toOuterMeasure
      {z | accY z.2.2}).toReal = ∑ y : Fin M, if accY y then ‖v y‖ ^ 2 else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc ∑ s : S, ∑ m : OracleMode, ∑ y : Fin M,
          (if accY y then ((qaeSingleCircuit s₀ P hP M hM).outputDist U (s, m, y)).toReal else 0)
        = ∑ y : Fin M, ∑ s : S, ∑ m : OracleMode,
          (if accY y then ((qaeSingleCircuit s₀ P hP M hM).outputDist U (s, m,
            y)).toReal else 0) := by
          conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ y : Fin M, if accY y then ‖v y‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : accY y
          · simp only [hy, ite_true]; exact hprob_y y
          · simp [hy]
  rw [htotal]
  set θ : ℝ := Real.arcsin (Real.sqrt a)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ = Real.sqrt a := Real.sin_arcsin (by linarith [Real.sqrt_nonneg a])
    (Real.sqrt_le_one.mpr ha1)
  have hcosθ : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha0]
  have hsinθ_sq : (Real.sin θ) ^ 2 = a := by rw [hsinθ, Real.sq_sqrt ha0]
  set ω : ℝ := θ / Real.pi
  have hω0 : 0 ≤ ω := by positivity
  have hω1 : ω ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith
  have hgood_imp_acc : ∀ y : Fin M,
      (|(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨
        |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ) ∨
        |(y : ℝ) / M - (1 - ω)| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - (1 - ω) + 1| ≤ 1 / (M : ℝ) ∨
        |(y : ℝ) / M - (1 - ω) - 1| ≤ 1 / (M : ℝ)) →
      accY y := by
    intro y hy
    have hΔ : Real.pi / (M : ℝ) ≤ 1 / (2 * (t : ℝ)) := by
      rw [div_le_div_iff₀ hMpos (by positivity)]; linarith
    have hdist : |Real.pi * (y : ℝ) / M - θ| ≤ Real.pi / M ∨
        |Real.pi * (y : ℝ) / M - θ + Real.pi| ≤ Real.pi / M ∨
        |Real.pi * (y : ℝ) / M - θ - Real.pi| ≤ Real.pi / M ∨
        |Real.pi * (y : ℝ) / M + θ| ≤ Real.pi / M ∨
        |Real.pi * (y : ℝ) / M + θ - Real.pi| ≤ Real.pi / M ∨
        |Real.pi * (y : ℝ) / M + θ + Real.pi| ≤ Real.pi / M := by
      have hscale : ∀ x : ℝ, |x| ≤ 1 / (M : ℝ) → |Real.pi * x| ≤ Real.pi / (M : ℝ) := fun x hx ↦ by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        calc Real.pi * |x| ≤ Real.pi * (1 / (M : ℝ)) := by gcongr
          _ = Real.pi / (M : ℝ) := by ring
      have hθw : θ = Real.pi * ω := by simp only [ω]; field_simp
      rcases hy with h | h | h | h | h | h
      · left; simpa [hθw, mul_sub, mul_div_assoc] using hscale _ h
      · right; left; simpa [hθw, mul_add, mul_sub, mul_div_assoc] using hscale _ h
      · right; right; left; simpa [hθw, mul_sub, mul_div_assoc] using hscale _ h
      · right; right; right; right; left
        have hs := hscale _ h
        have hrw : Real.pi * ((y : ℝ) / M - (1 - ω)) = Real.pi * (y : ℝ) / M + θ - Real.pi := by
          rw [hθw]; ring
        rwa [hrw] at hs
      · right; right; right; left
        have hs := hscale _ h
        have hrw : Real.pi * ((y : ℝ) / M - (1 - ω) + 1) = Real.pi * (y : ℝ) / M + θ := by
          rw [hθw]; ring
        rwa [hrw] at hs
      · exfalso
        have hyM : (y : ℝ) / M < 1 := (div_lt_one hMpos).mpr (Nat.cast_lt.mpr y.2)
        have hM2 : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
        have h1M : 1 / (M : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hMpos (by positivity)]; linarith
        have habs := neg_le_of_abs_le h
        linarith
    have htrig := abs_sin_sq_sub_le_of_dist hθ0 hθ1 (by positivity : (0 : ℝ) ≤ Real.pi / M) hdist
    simp only [accY, qaeEstimate]
    have hprod : Real.sin θ * Real.cos θ = Real.sqrt (a * (1 - a)) := by
      rw [hsinθ, hcosθ, ← Real.sqrt_mul ha0]
    rw [hsinθ_sq, hprod] at htrig
    have hbound1 : 2 * Real.sqrt (a * (1 - a)) * (Real.pi / M) ≤
        Real.sqrt (a * (1 - a)) / (t : ℝ) := by
      calc 2 * Real.sqrt (a * (1 - a)) * (Real.pi / M)
          ≤ 2 * Real.sqrt (a * (1 - a)) * (1 / (2 * (t : ℝ))) := by gcongr
        _ = Real.sqrt (a * (1 - a)) / (t : ℝ) := by ring
    have hbound2 : (Real.pi / M) ^ 2 ≤ 1 / (t : ℝ) ^ 2 := by
      calc (Real.pi / M) ^ 2 ≤ (1 / (2 * (t : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hΔ 2
        _ = 1 / (4 * (t : ℝ) ^ 2) := by ring
        _ ≤ 1 / (t : ℝ) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    linarith
  by_cases ha_zero : a = 0
  · have hPψ : P ψ = 0 := by
      have : ‖P ψ‖ ^ 2 = 0 := ha_zero
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hQψ : ∀ k : ℕ, Q^[k] ψ = ψ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, groverIterate_apply, projRefl_of_zero hP hPψ,
          inner_self_eq_one_of_unit hψ_norm]
        module
    have hv0 : ‖v ⟨0, by omega⟩‖ ^ 2 = 1 := by
      simp only [v, hQψ, Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        show ((1 / (M : ℝ) : ℝ) : ℂ) * (M : ℂ) = 1 by
          push_cast; exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
        one_smul, hψ_norm, one_pow]
    have hacc0 : accY ⟨0, by omega⟩ := by
      simp only [accY, qaeEstimate, ha_zero, Nat.cast_zero, mul_zero, zero_div,
        Real.sin_zero, zero_pow two_ne_zero, sub_self, abs_zero]
      positivity
    calc (2 / 3 : ℝ) ≤ ‖v ⟨0, by omega⟩‖ ^ 2 := by linarith
      _ = if accY ⟨0, by omega⟩ then ‖v ⟨0, by omega⟩‖ ^ 2 else 0 := by
          simp only [hacc0, ite_true]
      _ ≤ ∑ y : Fin M, if accY y then ‖v y‖ ^ 2 else 0 :=
        Finset.single_le_sum (f := fun y : Fin M ↦ if accY y then ‖v y‖ ^ 2 else 0)
          (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ _)
  · by_cases ha_one : a = 1
    · have hPψ : P ψ = ψ := by
        have hpyth := norm_sq_proj_add_compl hP ψ
        rw [hψ_norm, one_pow] at hpyth
        have h0 : ‖ψ - P ψ‖ ^ 2 = 0 := by linarith
        exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
      have hQψ : ∀ k : ℕ, Q^[k] ψ =
          Complex.exp (((2 * Real.pi * (k : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) • ψ :=
        fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, map_smul, groverIterate_apply,
              projRefl_of_fixed hP hPψ, inner_neg_right, inner_self_eq_one_of_unit hψ_norm]
            have hneg : (2 : ℂ) • ((-1 : ℂ) • ψ) - -ψ = (-1 : ℂ) • ψ := by module
            rw [hneg, smul_smul]
            congr 1
            have hexp : Complex.exp (((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) *
                  Complex.I) =
                Complex.exp (((2 * Real.pi * (k : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((Real.pi : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp, Complex.exp_pi_mul_I]
      have hω_half : ω = 1 / 2 := by
        simp only [ω, θ, ha_one, Real.sqrt_one, Real.arcsin_one]; field_simp
      have hv_eq : ∀ y : Fin M, ‖v y‖ ^ 2 =
          ‖((1 / (M : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin M,
              Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                Complex.I)‖ ^ 2 := fun y ↦ by
        have hvs : v y = (((1 / (M : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin M,
              Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                Complex.I)) • ψ := by
          simp only [v, hQψ, hω_half, smul_smul, ← Finset.sum_smul]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hvs, norm_smul, hψ_norm, mul_one]
      have hkern := qpe_kernel_good_sum_ge_two_thirds hM hω0 (by linarith)
      calc (2 / 3 : ℝ)
          ≤ ∑ y : Fin M,
              if (|(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨
                  |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ))
              then ‖v y‖ ^ 2 else 0 := by simpa only [hv_eq] using hkern
        _ ≤ ∑ y : Fin M, if accY y then ‖v y‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            by_cases hy : |(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨
                |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ)
            · have hacc : accY y := hgood_imp_acc y (by
                rcases hy with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h)))
              simp only [hy, hacc, ite_true]; exact le_rfl
            · simp only [hy, ite_false]; split_ifs <;> positivity
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      have h1a_pos : 0 < 1 - a := by
        have : a < 1 := lt_of_le_of_ne ha1 ha_one; linarith
      set ψ₀ : EuclideanSpace ℂ S := (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • P ψ
      set ψ₁ : EuclideanSpace ℂ S := (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) • (ψ - P ψ)
      have hψ₀_norm : ‖ψ₀‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (Real.sqrt_pos.mpr ha_pos)]
        have : ‖P ψ‖ = Real.sqrt a := (Real.sqrt_sq (norm_nonneg (P ψ))).symm
        rw [this, inv_mul_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne']
      have hψ₁_norm : ‖ψ₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (Real.sqrt_pos.mpr h1a_pos)]
        have hpyth := norm_sq_proj_add_compl hP ψ
        rw [hψ_norm, one_pow] at hpyth
        have hnorm1 : ‖ψ - P ψ‖ = Real.sqrt (1 - a) := by
          rw [show 1 - a = ‖ψ - P ψ‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
        rw [hnorm1, inv_mul_cancel₀ (Real.sqrt_pos.mpr h1a_pos).ne']
      have hP0 : P ψ₀ = ψ₀ := by simp only [ψ₀, map_smul, isOrthogonalProj_idem hP]
      have hP1 : P ψ₁ = 0 := by
        simp only [ψ₁, map_smul, map_sub, isOrthogonalProj_idem hP, sub_self, smul_zero]
      have hψ_decomp : ψ = (Real.sin θ : ℂ) • ψ₀ + (Real.cos θ : ℂ) • ψ₁ := by
        rw [hsinθ, hcosθ]
        simp only [ψ₀, ψ₁, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne',
          mul_inv_cancel₀ (Real.sqrt_pos.mpr h1a_pos).ne', Complex.ofReal_one, one_smul,
          add_sub_cancel]
      have horth01 : inner ℂ ψ₀ ψ₁ = 0 := by
        rw [← hP0, isOrthogonalProj_selfAdj hP, hP1, inner_zero_right]
      have horth10 : inner ℂ ψ₁ ψ₀ = 0 := by rw [← inner_conj_symm, horth01, map_zero]
      set vp : EuclideanSpace ℂ S := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ψ₁ - Complex.I • ψ₀)
      set vm : EuclideanSpace ℂ S := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ψ₁ + Complex.I • ψ₀)
      have hIψ₀ : ‖Complex.I • ψ₀‖ = 1 := by
        rw [norm_smul, Complex.norm_I, hψ₀_norm, one_mul]
      have hvp_norm : ‖vp‖ = 1 := by
        have hi : inner ℂ ψ₁ (-(Complex.I • ψ₀)) = 0 := by
          rw [inner_neg_right, inner_smul_right, horth10, mul_zero, neg_zero]
        have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ψ₁ (-(Complex.I • ψ₀)) hi
        rw [← sub_eq_add_neg, norm_neg, hIψ₀, hψ₁_norm] at hsq
        have hn : ‖ψ₁ - Complex.I • ψ₀‖ = Real.sqrt 2 := by
          have : ‖ψ₁ - Complex.I • ψ₀‖ ^ 2 = 2 := by nlinarith
          rw [← this, Real.sqrt_sq (norm_nonneg _)]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hn]
        field_simp
      have hvm_norm : ‖vm‖ = 1 := by
        have hi : inner ℂ ψ₁ (Complex.I • ψ₀) = 0 := by
          rw [inner_smul_right, horth10, mul_zero]
        have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ψ₁ (Complex.I • ψ₀) hi
        rw [hIψ₀, hψ₁_norm] at hsq
        have hn : ‖ψ₁ + Complex.I • ψ₀‖ = Real.sqrt 2 := by
          have : ‖ψ₁ + Complex.I • ψ₀‖ ^ 2 = 2 := by nlinarith
          rw [← this, Real.sqrt_sq (norm_nonneg _)]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hn]
        field_simp
      have horth_pm : inner ℂ vp vm = 0 := by
        have h1 : inner ℂ (ψ₁ - Complex.I • ψ₀) (ψ₁ + Complex.I • ψ₀) = 0 := by
          rw [inner_sub_left, inner_add_right, inner_add_right]
          have hI1 : inner ℂ ψ₁ (Complex.I • ψ₀) = 0 := by rw [inner_smul_right, horth10, mul_zero]
          have hI2 : inner ℂ (Complex.I • ψ₀) ψ₁ = 0 := by rw [inner_smul_left, horth01, mul_zero]
          have hI3 : inner ℂ (Complex.I • ψ₀) (Complex.I • ψ₀) = 1 := by
            rw [inner_smul_left, inner_smul_right, inner_self_eq_one_of_unit hψ₀_norm]
            simp [Complex.conj_I]
          rw [inner_self_eq_one_of_unit hψ₁_norm, hI1, hI2, hI3]
          ring
        simp only [vp, vm, inner_smul_left, inner_smul_right, h1, mul_zero]
      have hQ_pow : ∀ k : ℕ, Q^[k] ψ =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) •
            (Complex.exp (((2 * k + 1 : ℝ) * θ : ℂ) * Complex.I) • vp +
              Complex.exp (-(((2 * k + 1 : ℝ) * θ : ℂ) * Complex.I)) • vm) := by
        intro k
        have hrot := groverIterate_pow_rotation U s₀ P hP hψ₀_norm hψ₁_norm hP0 hP1 hψ_decomp k θ
        rw [← hψ_decomp] at hrot
        rw [hrot]
        set α : ℝ := θ + 2 * (k : ℝ) * θ
        have hαC : ((2 * (k : ℝ) + 1 : ℝ) * (θ : ℂ)) = (α : ℂ) := by
          simp only [α]; push_cast; ring
        rw [hαC]
        set ep : ℂ := Complex.exp ((α : ℂ) * Complex.I)
        set em : ℂ := Complex.exp (-((α : ℂ) * Complex.I))
        have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hcos_e : (Real.cos α : ℂ) = (1 / 2 : ℂ) * (ep + em) := by
          rw [Complex.ofReal_cos, Complex.cos]; simp only [ep, em, neg_mul]; ring
        have hsin_e : (Real.sin α : ℂ) = (1 / 2 : ℂ) * (em - ep) * Complex.I := by
          rw [Complex.ofReal_sin, Complex.sin]; simp only [ep, em]
          field_simp [Complex.I_ne_zero]
        rw [hcos_e, hsin_e]
        ext s
        simp only [vp, vm, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination
          (-Complex.I * (em - ep) * ψ₀.ofLp s - (ep + em) * ψ₁.ofLp s) * hhalf
      let wp (y : Fin M) : ℝ :=
        ‖((1 / (M : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin M, Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2
      let wm (y : Fin M) : ℝ :=
        ‖((1 / (M : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin M, Complex.exp (((2 * Real.pi * (j : ℝ) * ((1 - ω) - (y : ℝ) / M) : ℝ) : ℂ) *
            Complex.I)‖ ^ 2
      have hv_split : ∀ y : Fin M, ‖v y‖ ^ 2 = (1 / 2 : ℝ) * (wp y + wm y) := by
        intro y
        set cp : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          (((1 / (M : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin M, Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
              Complex.I))
        set cm : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) *
          (((1 / (M : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin M,
              Complex.exp (((2 * Real.pi * (j : ℝ) * ((1 - ω) - (y : ℝ) / M) : ℝ) : ℂ) *
                Complex.I))
        have hveq : v y = cp • vp + cm • vm := by
          simp only [v, hQ_pow, cp, cm, smul_add, Finset.sum_add_distrib, smul_smul, Finset.mul_sum,
            ← Finset.sum_smul]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            set e1 := Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
              Complex.I))
            set e2 := Complex.exp (((2 * (j : ℝ) + 1 : ℝ) * (θ : ℂ)) * Complex.I)
            have hexp : e1 * e2 = Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                  Complex.I) := by
              simp only [e1, e2, ← Complex.exp_add]; congr 1
              simp only [ω]; push_cast; field_simp [Real.pi_ne_zero]; ring
            calc ((1 / (M : ℝ) : ℝ) : ℂ) * (e1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * e2))
                = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / (M : ℝ) : ℝ) : ℂ) * (e1 * e2) := by ring
              _ = _ := by rw [hexp]; ring
          · congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            set e1 := Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
              Complex.I))
            set e2 := Complex.exp (-(((2 * (j : ℝ) + 1 : ℝ) * (θ : ℂ)) * Complex.I))
            have hexp : e1 * e2 = Complex.exp (-((θ : ℂ) * Complex.I)) *
                Complex.exp (((2 * Real.pi * (j : ℝ) * ((1 - ω) - (y : ℝ) / M) : ℝ) : ℂ) *
                  Complex.I) := by
              have h2pi : Complex.exp (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
                have : (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) =
                    (j : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
                rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
              simp only [e1, e2, ← Complex.exp_add]
              conv_lhs => rw [← mul_one (Complex.exp _), ← h2pi, ← Complex.exp_add]
              congr 1; simp only [ω]; push_cast; field_simp [Real.pi_ne_zero]; ring
            calc ((1 / (M : ℝ) : ℝ) : ℂ) * (e1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * e2))
                = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / (M : ℝ) : ℝ) : ℂ) * (e1 * e2) := by ring
              _ = _ := by rw [hexp]; ring
        have hi : inner ℂ (cp • vp) (cm • vm) = 0 := by
          rw [inner_smul_left, inner_smul_right, horth_pm, mul_zero, mul_zero]
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
        have hnp : ‖cp • vp‖ = ‖cp‖ := by rw [norm_smul, hvp_norm, mul_one]
        have hnm : ‖cm • vm‖ = ‖cm‖ := by rw [norm_smul, hvm_norm, mul_one]
        rw [← hveq, hnp, hnm] at hpyth
        have hcp : ‖cp‖ ^ 2 = (1 / 2 : ℝ) * wp y := by
          simp only [cp, wp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hcm : ‖cm‖ ^ 2 = (1 / 2 : ℝ) * wm y := by
          have he : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
            rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I (-θ)
          simp only [cm, wm, norm_mul, he, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hvsq : ‖v y‖ ^ 2 = ‖cp‖ ^ 2 + ‖cm‖ ^ 2 := by
          rw [sq, sq, sq]; exact hpyth
        rw [hvsq, hcp, hcm]; ring
      have hkp := qpe_kernel_good_sum_ge_two_thirds hM hω0 (by linarith)
      have hkm := qpe_kernel_good_sum_ge_two_thirds hM (by linarith : (0 : ℝ) ≤ 1 - ω)
        (by linarith : 1 - ω ≤ 1)
      have hsum_p : (2 / 3 : ℝ) ≤ ∑ y : Fin M, if accY y then wp y else 0 := by
        refine hkp.trans (Finset.sum_le_sum fun y _ ↦ ?_)
        by_cases hy : |(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨
            |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ)
        · have hacc : accY y := hgood_imp_acc y (by
            rcases hy with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h)))
          simp only [hy, hacc, ite_true]; exact le_rfl
        · simp only [hy, ite_false]; split_ifs <;> positivity
      have hsum_m : (2 / 3 : ℝ) ≤ ∑ y : Fin M, if accY y then wm y else 0 := by
        refine hkm.trans (Finset.sum_le_sum fun y _ ↦ ?_)
        by_cases hy : |(y : ℝ) / M - (1 - ω)| ≤ 1 / (M : ℝ) ∨
            |(y : ℝ) / M - (1 - ω) + 1| ≤ 1 / (M : ℝ) ∨
            |(y : ℝ) / M - (1 - ω) - 1| ≤ 1 / (M : ℝ)
        · have hacc : accY y := hgood_imp_acc y (Or.inr (Or.inr (Or.inr hy)))
          simp only [hy, hacc, ite_true]; exact le_rfl
        · simp only [hy, ite_false]; split_ifs <;> positivity
      have hcomb : ∑ y : Fin M, (if accY y then ‖v y‖ ^ 2 else 0) =
          (1 / 2 : ℝ) * ((∑ y : Fin M, if accY y then wp y else 0) +
            (∑ y : Fin M, if accY y then wm y else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : accY y <;> simp [hy, hv_split]
      linarith

/-- **Lemma 2.4 (Quantum amplitude estimation, Theorem 12 of BHMT 2002)** in general projection
form (works uniformly for all `a = ‖P (U |s₀⟩)‖² ∈ [0, 1]`, including `a = 0` and `a = 1`). -/
theorem quantum_amplitude_estimation {S : Type} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (t : ℕ) (ht : 1 ≤ t) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit S W) (est : S × OracleMode × W → ℝ),
      C.queries ≤ 32 * t * (Nat.ceil (9 * Real.log (1 / δ)) + 1) ∧
      (∀ z, 0 ≤ est z ∧ est z ≤ 1) ∧
      ∀ U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
        let a : ℝ := ‖P (U (ket s₀))‖ ^ 2
        1 - δ ≤ ((C.outputDist U).toOuterMeasure
          {z | |est z - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2}).toReal := by
  let M : ℕ := Nat.ceil (2 * Real.pi * (t : ℝ))
  have hMt : 2 * Real.pi * (t : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM : 2 ≤ M := by
    have : (2 : ℝ) < M := by
      have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
      nlinarith [Real.pi_gt_three]
    exact (Nat.cast_lt.mp this).le
  have : Nonempty S := ⟨s₀⟩
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let r : ℕ := Nat.ceil (9 * Real.log (1 / δ)) + 1
  have hr : 1 ≤ r := Nat.le_add_left 1 _
  obtain ⟨W', hF', hD', C', est', hq', hest', hboost⟩ :=
    median_boost_circuit (qaeSingleCircuit s₀ P hP M hM) (fun x ↦ qaeEstimate M x.2.2) hr
  have hM_le : M ≤ 8 * t := by
    have hlt : (M : ℝ) < 2 * Real.pi * (t : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    have h8 : (M : ℝ) < ((8 * t : ℕ) : ℝ) := by push_cast; nlinarith [Real.pi_lt_d2]
    exact (Nat.cast_lt.mp h8).le
  have hqueries : C'.queries ≤ 32 * t * r := by
    rw [hq', qaeSingleCircuit_queries]
    have h1 : 2 * (M - 1) + 1 ≤ 2 * M := by omega
    have h2 : 2 * r * (2 * (M - 1) + 1) ≤ 2 * r * (16 * t) :=
      Nat.mul_le_mul_left _ (h1.trans (by omega))
    linarith
  have h89_le : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r ≤ δ := by
    have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r = (1 - 1 / 9 : ℝ) ^ r := by norm_num
    rw [h89]
    have hr_ge : 9 * Real.log (1 / δ) ≤ (r : ℝ) := by
      have := Nat.le_ceil (9 * Real.log (1 / δ))
      push_cast [r]; linarith
    have hexp : (1 - 1 / 9 : ℝ) ^ r ≤ Real.exp (-(Real.log (1 / δ))) :=
      Real.one_sub_pow_le_exp (by norm_num) (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one] at hexp
    exact hexp
  refine ⟨W', hF', hD', C', est', hqueries, fun z ↦ ?_, fun U ↦ ?_⟩
  · rcases hest' z with ⟨x, hx⟩
    rw [hx]
    exact ⟨sq_nonneg _,
      by dsimp [qaeEstimate]; nlinarith [Real.sin_sq_le_one (Real.pi * (x.2.2 : ℝ) / M)]⟩
  · intro a
    set Δ : ℝ := Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2
    have hsingle := qaeSingleCircuit_prob_ge_two_thirds s₀ P hP t ht M hMt U
    have hsingle_fail : (((qaeSingleCircuit s₀ P hP M hM).outputDist U).toOuterMeasure
        {x : S × OracleMode × Fin M |
          ¬ (a - Δ ≤ qaeEstimate M x.2.2 ∧ qaeEstimate M x.2.2 ≤ a + Δ)}).toReal ≤ 1 / 3 := by
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        ((qaeSingleCircuit s₀ P hP M hM).outputDist U)
        {x : S × OracleMode × Fin M | |qaeEstimate M x.2.2 - a| ≤ Δ}
      have hset : {x : S × OracleMode × Fin M |
            ¬ (a - Δ ≤ qaeEstimate M x.2.2 ∧ qaeEstimate M x.2.2 ≤ a + Δ)} =
          ({x : S × OracleMode × Fin M | |qaeEstimate M x.2.2 - a| ≤ Δ})ᶜ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, abs_sub_le_iff]; constructor <;>
          intro h <;> exact fun h' ↦ h ⟨by linarith [h'.2], by linarith [h'.1]⟩
      rw [hset]; linarith
    have hfail := (hboost U (a - Δ) (a + Δ) (1 / 3) (by norm_num) hsingle_fail).trans h89_le
    have hcompl' := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (C'.outputDist U)
      {z : S × OracleMode × W' | |est' z - a| ≤ Δ}
    have hset' : {z : S × OracleMode × W' | ¬ (a - Δ ≤ est' z ∧ est' z ≤ a + Δ)} =
        ({z : S × OracleMode × W' | |est' z - a| ≤ Δ})ᶜ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, abs_sub_le_iff]; constructor <;>
        intro h <;> exact fun h' ↦ h ⟨by linarith [h'.2], by linarith [h'.1]⟩
    rw [hset'] at hfail
    linarith

/-- **Lemma 2.4 (Quantum amplitude estimation, Theorem 12 of BHMT 2002)** stated verbatim in the
decomposition form `A |0⟩ = √a |Ψ₀⟩ + √(1 - a) |Ψ₁⟩` of `arXiv:2608.00741`. -/
theorem quantum_amplitude_estimation_of_decomp {S : Type} [Fintype S] [DecidableEq S]
    (s₀ : S) (P : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S) (hP : IsOrthogonalProj P)
    (t : ℕ) (ht : 1 ≤ t) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit S W) (est : S × OracleMode × W → ℝ),
      C.queries ≤ 32 * t * (Nat.ceil (9 * Real.log (1 / δ)) + 1) ∧
      ∀ (A : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S) (a : ℝ)
        (Ψ₀ Ψ₁ : EuclideanSpace ℂ S),
        0 ≤ a → a ≤ 1 → ‖Ψ₀‖ = 1 → ‖Ψ₁‖ = 1 → P Ψ₀ = Ψ₀ → P Ψ₁ = 0 →
        A (ket s₀) = ((Real.sqrt a : ℝ) : ℂ) • Ψ₀ + ((Real.sqrt (1 - a) : ℝ) : ℂ) • Ψ₁ →
        1 - δ ≤ ((C.outputDist A).toOuterMeasure
          {z | |est z - a| ≤ Real.sqrt (a * (1 - a)) / (t : ℝ) + 1 / (t : ℝ) ^ 2}).toReal := by
  obtain ⟨W, hF, hD, C, est, hq, _, hmain⟩ :=
    quantum_amplitude_estimation s₀ P hP t ht hδ0 hδ1
  refine ⟨W, hF, hD, C, est, hq, fun A a Ψ₀ Ψ₁ ha0 _ h0 _ hP0 hP1 hA ↦ ?_⟩
  have ha_eq : ‖P (A (ket s₀))‖ ^ 2 = a := by
    rw [hA, map_add, map_smul, map_smul, hP0, hP1, smul_zero, add_zero, norm_smul, h0, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha0]
  have h := hmain A
  rwa [ha_eq] at h

end Papers.arxiv_2608_00741
