module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12135.Regularization

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Antisymmetric Supports (Appendix B)

This module formalizes Appendix B (`app:antisym`, `main.tex` lines 1259–1325): for every local
dimension `d ≥ 2`, the antisymmetric projection `P_- = (1 - F) / 2` on `ℂ^d ⊗ ℂ^d` has matching
primal and effect certificates that tensorize without loss, yielding
`W₀(P_-^{⊗ n}) = M(P_-)^n = (d / (d + 2))^n` for every `n : ℕ` and
`E_{0,PPT}^∞(ρ) = R_min(ρ)` for every state supported on `P_-`.

## Main results

* `Papers.arxiv_2608_12135.traceNorm_partialTranspose_antisymProj`:
  `‖P_-^Γ‖₁ = (d - 1)(d + 2) / 2` (`main.tex` Eq. (B.4)).
* `Papers.arxiv_2608_12135.antisym_W0_and_minRainsVal_eq`:
  `W₀(P_-) = d / (d + 2)` and `M(P_-) = d / (d + 2)`.
* `Papers.arxiv_2608_12135.antisym_bipartitePow_eq`:
  `W₀(P_-^{⊗ n}) = M(P_-)^n = (d / (d + 2))^n` for all `n : ℕ` (`main.tex` Eq. (B.7)).
* `Papers.arxiv_2608_12135.antisym_regularizedDistillable_eq_minRains`:
  `E_{0,PPT}^∞(ρ) = R_min(ρ)` for every state `ρ` with support projection `P_-`, together with
  the canonical antisymmetric Werner state `antisymState d` as an unconditional witness.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section AntisymmetricSupport

/-- Trace of the swap operator `F` on `ℂ^d ⊗ ℂ^d` equals `d`. -/
theorem trace_swapOp (d : ℕ) : (swapOp d).trace = (d : ℂ) := by
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type, swapOp_apply]
  have hrow : ∀ i : Fin d, (∑ j : Fin d, if i = j ∧ j = i then (1 : ℂ) else 0) = 1 := fun i => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  simp [hrow]

/-- Recovery of `P_- = (1 - F) / 2` from the `P_+ + P_- = 1` and `P_+ - P_- = F` identities. -/
private theorem antisymProj_eq_half_sub (d : ℕ) :
    antisymProj d = (2⁻¹ : ℂ) • (1 - swapOp d) := by
  have h1 := symProj_add_antisymProj d
  have h2 := symProj_sub_antisymProj d
  ext p q
  have hp1 := congrFun (congrFun h1 p) q
  have hp2 := congrFun (congrFun h2 p) q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hp1 hp2 ⊢
  rw [← hp1, ← hp2]
  ring

/-- Recovery of `P_+ = (1 + F) / 2` from the `P_+ + P_- = 1` and `P_+ - P_- = F` identities. -/
private theorem symProj_eq_half_add (d : ℕ) :
    symProj d = (2⁻¹ : ℂ) • (1 + swapOp d) := by
  have h1 := symProj_add_antisymProj d
  have h2 := symProj_sub_antisymProj d
  ext p q
  have hp1 := congrFun (congrFun h1 p) q
  have hp2 := congrFun (congrFun h2 p) q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hp1 hp2 ⊢
  rw [← hp1, ← hp2]
  ring

/-- Trace of the antisymmetric projection `P_-` equals `d(d - 1)/2`. -/
theorem trace_antisymProj (d : ℕ) :
    (antisymProj d).trace = ((d : ℂ) * ((d : ℂ) - 1)) / 2 := by
  rw [antisymProj_eq_half_sub, trace_smul, trace_sub, trace_one, Fintype.card_prod,
    Fintype.card_fin, trace_swapOp]
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

/-- For `d ≥ 2`, `antisymProj d` is nonzero. -/
theorem antisymProj_ne_zero {d : ℕ} (hd : 2 ≤ d) : antisymProj d ≠ 0 := by
  intro h0
  have htr := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace.re) h0
  rw [trace_antisymProj, trace_zero, Complex.zero_re] at htr
  have hre : (((d : ℂ) * ((d : ℂ) - 1)) / 2).re = ((d : ℝ) * ((d : ℝ) - 1)) / 2 := by
    have hcast : ((d : ℂ) * ((d : ℂ) - 1)) / 2 =
        ((((d : ℝ) * ((d : ℝ) - 1)) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre] at htr
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- Partial transpose of `P_-` equals `(1 - d Φ_d) / 2` (`main.tex` Eq. (B.3)). -/
theorem partialTranspose_antisymProj (d : ℕ) :
    partialTranspose (antisymProj d) =
      (2⁻¹ : ℂ) • (1 - (d : ℂ) • maxEntangledState d) := by
  rw [antisymProj_eq_half_sub, partialTranspose_smul, partialTranspose_sub, partialTranspose_one,
    partialTranspose_swapOp]

/-- Exact trace norm `‖P_-^Γ‖₁ = (d - 1)(d + 2) / 2` for `d ≥ 2` (`main.tex` Eq. (B.4)). -/
theorem traceNorm_partialTranspose_antisymProj {d : ℕ} (hd : 2 ≤ d) :
    (partialTranspose (antisymProj d)).traceNorm =
      (((d : ℝ) - 1) * ((d : ℝ) + 2)) / 2 := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let Φ := maxEntangledState d
  have hΦ : IsOrthProj Φ := isOrthProj_maxEntangledState hd1
  have h1Φ : IsOrthProj (1 - Φ) := hΦ.one_sub
  let c1 : ℝ := (2 : ℝ)⁻¹
  let c2 : ℝ := ((d : ℝ) - 1) / 2
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; linarith
  let H : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (c1 : ℂ) • (1 - Φ) + (c2 : ℂ) • Φ
  have hH_psd : H.PosSemidef :=
    (h1Φ.posSemidef.smul (Complex.zero_le_real.mpr hc1_nn)).add
      (hΦ.posSemidef.smul (Complex.zero_le_real.mpr hc2_nn))
  have hΦ_orth1 : (1 - Φ) * Φ = 0 := by rw [sub_mul, Matrix.one_mul, hΦ.mul_self, sub_self]
  have hΦ_orth2 : Φ * (1 - Φ) = 0 := by rw [mul_sub, Matrix.mul_one, hΦ.mul_self, sub_self]
  have hA_eq : partialTranspose (antisymProj d) =
      (c1 : ℂ) • (1 - Φ) - (c2 : ℂ) • Φ := by
    rw [partialTranspose_antisymProj]
    ext p q
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, c1, c2, Φ]
    push_cast
    ring
  have hAH : (partialTranspose (antisymProj d)).IsHermitian :=
    isHermitian_partialTranspose (isOrthProj_antisymProj d).isHermitian
  have hH_sq : H * H =
      (partialTranspose (antisymProj d))ᴴ * partialTranspose (antisymProj d) := by
    rw [hAH.eq, hA_eq]
    have hL : H * H = ((c1 : ℂ) * (c1 : ℂ)) • (1 - Φ) + ((c2 : ℂ) * (c2 : ℂ)) • Φ := by
      dsimp only [H]
      rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        h1Φ.mul_self, hΦ.mul_self, hΦ_orth1, hΦ_orth2]
      simp only [smul_zero, add_zero, zero_add, smul_smul]
    have hR : ((c1 : ℂ) • (1 - Φ) - (c2 : ℂ) • Φ) * ((c1 : ℂ) • (1 - Φ) - (c2 : ℂ) • Φ) =
        ((c1 : ℂ) * (c1 : ℂ)) • (1 - Φ) + ((c2 : ℂ) * (c2 : ℂ)) • Φ := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        h1Φ.mul_self, hΦ.mul_self, hΦ_orth1, hΦ_orth2]
      simp only [smul_zero, sub_zero, zero_sub, sub_neg_eq_add, smul_smul]
    rw [hL, hR]
  have hsqrt : CFC.sqrt ((partialTranspose (antisymProj d))ᴴ * partialTranspose (antisymProj d)) =
      H :=
    CFC.sqrt_unique hH_sq hH_psd.nonneg
  unfold Matrix.traceNorm
  rw [hsqrt]
  have htrΦ : Φ.trace = 1 := (isDensityMatrix_maxEntangledState hd1).trace_eq_one
  have htr1Φ : (1 - Φ).trace = ((d : ℂ) ^ 2 - 1) := by
    rw [trace_sub, trace_one, Fintype.card_prod, Fintype.card_fin, htrΦ]
    push_cast; ring
  have htrH : H.trace = (((((d : ℝ) - 1) * ((d : ℝ) + 2)) / 2 : ℝ) : ℂ) := by
    dsimp only [H, c1, c2]
    rw [trace_add, trace_smul, trace_smul, htr1Φ, htrΦ, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [htrH, Complex.ofReal_re]

/-- Feasible effect `E = P_- + ((d - 2) / (d + 2)) P_+` (`main.tex` Eq. (B.1)). -/
@[expose] noncomputable def antisymEffect (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let c : ℝ := ((d : ℝ) - 2) / ((d : ℝ) + 2)
  antisymProj d + (c : ℂ) • symProj d

/-- Primal witness `V = (2 / ((d - 1)(d + 2))) P_-` (`main.tex` Eq. (B.5)). -/
@[expose] noncomputable def antisymPrimalWitness (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let c : ℝ := 2 / (((d : ℝ) - 1) * ((d : ℝ) + 2))
  (c : ℂ) • antisymProj d

/-- For `d ≥ 2`, `antisymEffect d` is feasible for `W₀(P_-)` and satisfies
`‖(antisymEffect d)^Γ‖_∞ ≤ d / (d + 2)`. -/
theorem antisymEffect_feasible_and_norm {d : ℕ} (hd : 2 ≤ d) :
    antisymProj d ≤ antisymEffect d ∧ antisymEffect d ≤ 1 ∧
      ‖partialTranspose (antisymEffect d)‖ ≤ (d : ℝ) / ((d : ℝ) + 2) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hd2_neC : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast hd2_pos.ne'
  let c : ℝ := ((d : ℝ) - 2) / ((d : ℝ) + 2)
  have hc_nn : 0 ≤ c := div_nonneg (by linarith) hd2_pos.le
  have h1mc_nn : 0 ≤ 1 - c := by
    have : 1 - c = 4 / ((d : ℝ) + 2) := by dsimp only [c]; field_simp [hd2_pos.ne']; ring
    rw [this]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsub : antisymEffect d - antisymProj d = (c : ℂ) • symProj d := by
      unfold antisymEffect; dsimp only [c]; abel
    rw [hsub]
    exact (isOrthProj_symProj d).posSemidef.smul (Complex.zero_le_real.mpr hc_nn)
  · rw [Matrix.le_iff]
    have hsub : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - antisymEffect d =
        ((1 - c : ℝ) : ℂ) • symProj d := by
      have hsum := symProj_add_antisymProj d
      ext p q
      have hpq := congrFun (congrFun hsum p) q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, antisymEffect,
        Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul] at hpq ⊢
      rw [← hpq]
      ring
    rw [hsub]
    exact (isOrthProj_symProj d).posSemidef.smul (Complex.zero_le_real.mpr h1mc_nn)
  · -- Compute `E^Γ = (d / (d + 2)) • (1 - 2 Φ_d)` and bound its operator norm by `d / (d + 2)`.
    let Φ := maxEntangledState d
    have hΦ : IsOrthProj Φ := isOrthProj_maxEntangledState hd1
    let m : ℝ := (d : ℝ) / ((d : ℝ) + 2)
    have hm_nn : 0 ≤ m := by positivity
    have hE_eq : antisymEffect d =
        (m : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) -
          (((2 : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • swapOp d := by
      unfold antisymEffect
      rw [antisymProj_eq_half_sub, symProj_eq_half_add]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m]
      push_cast
      field_simp [hd2_neC]
      ring
    have hEpt : partialTranspose (antisymEffect d) =
        (m : ℂ) • 1 - (((2 * (d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • Φ) := by
      rw [hE_eq, partialTranspose_sub, partialTranspose_smul, partialTranspose_smul,
        partialTranspose_one, partialTranspose_swapOp, smul_smul]
      congr 1
      ext p q
      simp only [Matrix.smul_apply, smul_eq_mul, Φ]
      push_cast
      ring
    have hEptH : (partialTranspose (antisymEffect d)).IsHermitian := by
      rw [hEpt]
      have h1 : ((m : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
          Complex.conj_ofReal]
      have h2 : ((((2 * (d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • Φ)).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, hΦ.isHermitian.eq, Complex.star_def,
          Complex.conj_ofReal]
      exact h1.sub h2
    refine (l2_opNorm_le_iff_of_isHermitian hEptH hm_nn).mpr ⟨?_, ?_⟩
    · rw [Matrix.le_iff, hEpt]
      have hdiff : ((m : ℂ) • 1 - (((2 * (d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • Φ)) -
          (-(m : ℂ) • 1) = (((2 * (d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • (1 - Φ)) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, m]
        push_cast
        ring
      rw [hdiff]
      exact hΦ.one_sub.posSemidef.smul (Complex.zero_le_real.mpr (by positivity))
    · rw [Matrix.le_iff, hEpt]
      have hdiff : (m : ℂ) • 1 -
          ((m : ℂ) • 1 - (((2 * (d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • Φ)) =
          (((2 * (d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) • Φ) := by abel
      rw [hdiff]
      exact hΦ.posSemidef.smul (Complex.zero_le_real.mpr (by positivity))

/-- **Appendix B, single-copy exact values** (`main.tex` Eq. (B.6)):
for every `d ≥ 2`, `W₀(P_-) = d / (d + 2)` and `M(P_-) = d / (d + 2)`. -/
theorem antisym_W0_and_minRainsVal_eq {d : ℕ} (hd : 2 ≤ d) :
    W₀ (antisymProj d) = (d : ℝ) / ((d : ℝ) + 2) ∧
      minRainsVal (antisymProj d) = (d : ℝ) / ((d : ℝ) + 2) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hden_pos : (0 : ℝ) < ((d : ℝ) - 1) * ((d : ℝ) + 2) := mul_pos hd1_pos hd2_pos
  -- Upper bound on `W₀(P_-)` from `antisymEffect d`.
  obtain ⟨hPE, hE1, hEnorm⟩ := antisymEffect_feasible_and_norm hd
  have hW_le : W₀ (antisymProj d) ≤ (d : ℝ) / ((d : ℝ) + 2) :=
    (W0_le_of_feasible hPE hE1).trans hEnorm
  -- Lower bound on `M(P_-)` from `antisymPrimalWitness d`.
  let c : ℝ := 2 / (((d : ℝ) - 1) * ((d : ℝ) + 2))
  have hc_pos : 0 < c := div_pos two_pos hden_pos
  have hV_mem : antisymPrimalWitness d ∈ rainsSet (Fin d) (Fin d) := by
    rw [mem_rainsSet_iff]
    refine ⟨(isOrthProj_antisymProj d).posSemidef.smul (Complex.zero_le_real.mpr hc_pos.le), ?_⟩
    unfold antisymPrimalWitness
    rw [partialTranspose_smul, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, traceNorm_partialTranspose_antisymProj hd]
    have hprod : 2 / (((d : ℝ) - 1) * ((d : ℝ) + 2)) *
        ((((d : ℝ) - 1) * ((d : ℝ) + 2)) / 2) = 1 := by
      field_simp [hd1_pos.ne', hd2_pos.ne']
    exact hprod.le
  have hM_ge : (d : ℝ) / ((d : ℝ) + 2) ≤ minRainsVal (antisymProj d) := by
    have hle := le_minRainsVal_of_mem_rainsSet (P := antisymProj d) hV_mem
    have htr : (antisymProj d * antisymPrimalWitness d).trace.re = (d : ℝ) / ((d : ℝ) + 2) := by
      unfold antisymPrimalWitness
      rw [Matrix.mul_smul, (isOrthProj_antisymProj d).mul_self, trace_smul, trace_antisymProj,
        smul_eq_mul]
      have hcast : ((2 / (((d : ℝ) - 1) * ((d : ℝ) + 2)) : ℝ) : ℂ) *
          (((d : ℂ) * ((d : ℂ) - 1)) / 2) = (((d : ℝ) / ((d : ℝ) + 2) : ℝ) : ℂ) := by
        have hd1C : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1_pos.ne'
        have hd2C : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast hd2_pos.ne'
        push_cast
        field_simp [hd1C, hd2C]
      rw [hcast, Complex.ofReal_re]
    rwa [htr] at hle
  have hMW : minRainsVal (antisymProj d) ≤ W₀ (antisymProj d) :=
    minRainsVal_le_W0 (isOrthProj_antisymProj d)
  exact ⟨le_antisymm hW_le (hM_ge.trans hMW), le_antisymm (hMW.trans hW_le) hM_ge⟩

/-- **Appendix B, `n`-copy exact tensorization** (`main.tex` Eq. (B.7)):
for every `d ≥ 2` and every `n : ℕ`,
`W₀(P_-^{⊗ n}) = M(P_-)^n = (d / (d + 2))^n`. -/
theorem antisym_bipartitePow_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    W₀ (bipartitePow (antisymProj d) n) = (minRainsVal (antisymProj d)) ^ n ∧
      (minRainsVal (antisymProj d)) ^ n = ((d : ℝ) / ((d : ℝ) + 2)) ^ n := by
  obtain ⟨hW1, hM1⟩ := antisym_W0_and_minRainsVal_eq hd
  have hupper : W₀ (bipartitePow (antisymProj d) n) ≤ ((d : ℝ) / ((d : ℝ) + 2)) ^ n := by
    induction n with
    | zero => rw [W0_bipartitePow_zero, pow_zero]
    | succ k ih =>
      have hsub := W0_bipartitePow_add_le (isOrthProj_antisymProj d) k 1
      rw [W0_bipartitePow_one, hW1] at hsub
      have hd_nn : 0 ≤ (d : ℝ) / ((d : ℝ) + 2) := by positivity
      calc W₀ (bipartitePow (antisymProj d) (k + 1))
          ≤ W₀ (bipartitePow (antisymProj d) k) * ((d : ℝ) / ((d : ℝ) + 2)) := hsub
        _ ≤ ((d : ℝ) / ((d : ℝ) + 2)) ^ k * ((d : ℝ) / ((d : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_right ih hd_nn
        _ = ((d : ℝ) / ((d : ℝ) + 2)) ^ (k + 1) := (pow_succ _ k).symm
  have hlower : (minRainsVal (antisymProj d)) ^ n ≤ W₀ (bipartitePow (antisymProj d) n) := by
    rw [← minRainsVal_bipartitePow (isOrthProj_antisymProj d).posSemidef n]
    exact minRainsVal_le_W0 ((isOrthProj_antisymProj d).bipartitePow n)
  rw [hM1] at hlower ⊢
  exact ⟨le_antisymm hupper hlower, rfl⟩

/-- The normalized antisymmetric Werner state `ρ_- = (2 / (d(d - 1))) P_-`. -/
@[expose] noncomputable def antisymState (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let c : ℝ := 2 / ((d : ℝ) * ((d : ℝ) - 1))
  (c : ℂ) • antisymProj d

/-- For `d ≥ 2`, `antisymState d` is a density matrix with support projection `antisymProj d`. -/
theorem isDensityMatrix_and_supportProj_antisymState {d : ℕ} (hd : 2 ≤ d) :
    Cslib.Quantum.IsDensityMatrix (antisymState d) ∧
      supportProj (antisymState d) = antisymProj d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  let c : ℝ := 2 / ((d : ℝ) * ((d : ℝ) - 1))
  have hc_pos : 0 < c := div_pos two_pos hden_pos
  have hpsd : (antisymState d).PosSemidef :=
    (isOrthProj_antisymProj d).posSemidef.smul (Complex.zero_le_real.mpr hc_pos.le)
  have htr : (antisymState d).trace = 1 := by
    unfold antisymState
    rw [trace_smul, trace_antisymProj, smul_eq_mul]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'
    have hd1C : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (d : ℝ) - 1).ne'
    push_cast
    field_simp [hdC, hd1C]
  refine ⟨⟨hpsd, htr⟩, ?_⟩
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  change supportProj ((c : ℂ) • antisymProj d) = antisymProj d
  rw [supportProj_smul_of_ne_zero hcC, supportProj_eq_self_of_isOrthProj (isOrthProj_antisymProj d)]

/-- **Appendix B, tightness on antisymmetric supports**:
for every `d ≥ 2` and every bipartite state `ρ` with support projection `antisymProj d`,
the min-Rains bound is tight: `E_{0,PPT}^∞(ρ) = R_min(ρ) = log₂((d + 2) / d)`. -/
theorem antisym_regularizedDistillable_eq_minRains {d : ℕ} (hd : 2 ≤ d)
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : supportProj ρ = antisymProj d) :
    regularizedDistillable ρ = minRainsRelativeEntropy ρ ∧
      minRainsRelativeEntropy ρ = Real.logb 2 (((d : ℝ) + 2) / (d : ℝ)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  obtain ⟨_, hM1⟩ := antisym_W0_and_minRainsVal_eq hd
  have hRmin : minRainsRelativeEntropy ρ = Real.logb 2 (((d : ℝ) + 2) / (d : ℝ)) := by
    change -Real.logb 2 (minRainsVal (supportProj ρ)) = _
    rw [hsupp, hM1, ← Real.logb_inv, inv_div]
  have hge : -Real.logb 2 ((d : ℝ) / ((d : ℝ) + 2)) ≤ regularizedDistillable ρ :=
    neg_logb_le_regularizedDistillable_of_pow_W0_le hρ fun n _ => by
      rw [hsupp]
      have hpow := antisym_bipartitePow_eq hd n
      exact (hpow.1.trans hpow.2).le
  have hge' : minRainsRelativeEntropy ρ ≤ regularizedDistillable ρ := by
    rw [hRmin, ← inv_div ((d : ℝ)) ((d : ℝ) + 2), Real.logb_inv]
    exact hge
  exact ⟨le_antisymm (regularizedDistillable_le_minRains hρ) hge', hRmin⟩

/-- Unconditional non-degenerate witness for Appendix B on the normalized antisymmetric Werner
state `antisymState d` (`d ≥ 2`). -/
theorem antisymState_tight {d : ℕ} (hd : 2 ≤ d) :
    regularizedDistillable (antisymState d) = minRainsRelativeEntropy (antisymState d) ∧
      minRainsRelativeEntropy (antisymState d) = Real.logb 2 (((d : ℝ) + 2) / (d : ℝ)) :=
  let ⟨hρ, hsupp⟩ := isDensityMatrix_and_supportProj_antisymState hd
  antisym_regularizedDistillable_eq_minRains hd hρ hsupp

end AntisymmetricSupport

end Papers.arxiv_2608_12135
