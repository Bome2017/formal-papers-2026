module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17548.OneLocal
public import Papers.arxiv_2608_17548.ThreeLocalPolynomials
public import Papers.arxiv_2608_17548.OptimalityRemark
public import Papers.arxiv_2608_17548.MotzkinNonintegrability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Tactic

/-!
# Main Results, Nonlocal Order Parameter, and Motzkin Nonintegrability

This module assembles the main theorem (`\label{thm:main}`, `lines 262-264`), the Section VIII
nonlocal commuting order parameter corollary (`lines 1031-1037`), the Appendix C.4 nonlocality
bound for the periodic Motzkin chain (`line 1926`), and explicit intended-domain non-vacuity
witnesses for Shunsuke Sengoku and Haruki Watanabe, *Absence of nontrivial local conserved
quantities in a class of $U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`), under standard
Lean axioms.

## Main declarations

- `main_theorem_u1`, `main_theorem_u1_of_nonresonant`: Theorem 1 for all
  `N ≥ 1` and all six vanishing patterns `(i)`--`(vi)`.
- `main_theorem_frustrationFree`: Theorem 1 for the frustration-free spin-$1$
  chain (`0 < Δ`, `Δ ≠ 1`, all `N ≥ 1`): every conserved quantity of length `≤ N / 2` lies in
  `ℂ⟨1, totalSz N, frustrationFreeHamiltonian N Δ⟩`.
- `totalSx`, `ffGroundProjector`, `ffOrderParam`: total transverse magnetization $S^x$,
  ground-space orthogonal projector $P$, and commuting order parameter $P S^x P$.
- `commutator_ffOrderParam_eq_zero`, `ffOrderParam_conjTranspose`,
  `commutator_totalSz_ffOrderParam_ne_zero`, `ffOrderParam_not_mem_span_id_totalSz_H`,
  `ffOrderParam_not_mem_algebraAdjoin`, `spin1Len_ffOrderParam_gt_half`: Section VIII corollary
  establishing $\mathrm{len}(P S^x P) > N / 2$ for `2 ≤ N`, `0 < Δ`, `Δ ≠ 1`.
- `motzkinHamiltonian_conserved_len_gt_half`, `motzkinPBC_conserved_len_gt_half`,
  `motzkinPBC_ground_and_nonintegrability`: Appendix C.4 & D synthesis.
- `nonvacuity_u1_patterns`, `nonvacuity_frustrationFree`, `nonvacuity_motzkinPBC`: joint
  non-vacuity checks on `N = 6` across all six patterns, the frustration-free chain, and the
  periodic Motzkin chain.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`):
  - Section II (`\label{thm:main}`, `lines 262-264`): `main_theorem_u1`,
    `main_theorem_frustrationFree`
  - Section VIII (`lines 1031-1037`): `ffGroundProjector`, `ffOrderParam`,
    `commutator_ffOrderParam_eq_zero`, `commutator_totalSz_ffOrderParam_ne_zero`,
    `ffOrderParam_not_mem_algebraAdjoin`, `spin1Len_ffOrderParam_gt_half`
  - Appendix C.4 (`line 1926`): `motzkinHamiltonian_conserved_len_gt_half`,
    `motzkinPBC_conserved_len_gt_half`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section MainTheorem

private lemma u1_comm_eq_iff_ff {N : ℕ} [NeZero N] {Δ : ℝ} (hΔ : Δ ≠ 0)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    ⁅Q, frustrationFreeHamiltonian N Δ⁆ = 0 ↔
      ⁅Q, u1Hamiltonian N (frustrationFreeCouplings Δ)⁆ = 0 := by
  rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N hΔ]
  simp [Ring.lie_def, mul_add, add_mul]

/-- **Main Result** (`\label{thm:main}`, `lines 262-264`), general $U(1)$-symmetric chain:
for every periodic chain size `N ≥ 1`, every pattern `p` among `(i)`--`(vi)`, and couplings
`J` with `J.e0 ≠ 0`, `J.ep1 ≠ 0`, and `p.Holds J`:
1. there is no `k`-local conserved quantity for `3 ≤ k` and `2 * k ≤ N`;
2. every conserved quantity `Q` with `spin1Len N Q ≤ N / 2` is a linear combination
   `q2 • u1Hamiltonian N J + X1 + q0 • 1` with `X1` strictly `1`-local and commuting with
   `u1Hamiltonian N J`. -/
theorem main_theorem_u1 (N : ℕ) [NeZero N] {J : U1Couplings} (he0 : (J.e0 : ℂ) ≠ 0)
    (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J) :
    (∀ k : ℕ, 3 ≤ k → 2 * k ≤ N → ∀ Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      ¬ IsKLocalConserved N (u1Hamiltonian N J) k Q) ∧
    (∀ Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      spin1Len N Q ≤ N / 2 → ⁅Q, u1Hamiltonian N J⁆ = 0 →
        ∃ (q2 q0 : ℂ) (X1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ),
          X1 ∈ strictlyLocalSubmodule spin1Basis 1 ∧
            ⁅X1, u1Hamiltonian N J⁆ = 0 ∧
            Q = q2 • u1Hamiltonian N J + X1 + q0 • 1) := by
  refine ⟨fun k hk3 hkN Q ↦ no_kLocalConserved_u1Hamiltonian hk3 hkN he0 hep1 hp Q, ?_⟩
  intro Q hQlen hQcomm
  by_cases hN1 : N = 1
  · have hQ0 : opLen spin1Basis Q = 0 := by rw [← spin1Len_def]; omega
    obtain ⟨q0, hq0⟩ := (opLen_eq_zero_iff spin1Basis spin1Basis_none Q).mp hQ0
    exact ⟨0, q0, 0, Submodule.zero_mem _, zero_lie _, by simpa using hq0⟩
  · by_cases hN3 : N ≤ 3
    · have hQ1 : spin1Len N Q ≤ 1 := by omega
      obtain ⟨q0, X1, hX1_mem, hX1_comm, hQeq⟩ :=
        one_local_conserved_decomposition J hQ1 hQcomm
      exact ⟨0, q0, X1, hX1_mem, hX1_comm, by simpa using hQeq⟩
    · have hN4 : 4 ≤ N := by omega
      by_cases hQ2 : spin1Len N Q ≤ 2
      · exact two_local_conserved_decomposition hN4 he0 hep1 hp hQ2 hQcomm
      · have hk3 : 3 ≤ spin1Len N Q := by omega
        have hkN : 2 * spin1Len N Q ≤ N := by omega
        exact False.elim (no_kLocalConserved_u1Hamiltonian hk3 hkN he0 hep1 hp Q
          ((isKLocalConserved_iff ..).mpr ⟨rfl, hQcomm⟩))

/-- Non-resonant specialization of `main_theorem_u1` combining `\label{thm:main}` with Section VII
(`oneLocal_conserved_eq_smul_totalSz`): for `3 ≤ N` under the non-resonance conditions, every
conserved quantity with `spin1Len N Q ≤ N / 2` has the form
`q2 • u1Hamiltonian N J + q1 • totalSz N + q0 • 1`. -/
theorem main_theorem_u1_of_nonresonant {N : ℕ} [NeZero N] (hN : 3 ≤ N) {J : U1Couplings}
    (he0 : (J.e0 : ℂ) ≠ 0) (hep1 : J.ep1 ≠ 0) {p : VanishingPattern} (hp : p.Holds J)
    (hcE1 : (9 : ℂ) * (J.f0 : ℂ) ^ 2 - J.fp1 * J.fm1 ≠ 0)
    (hcF0 : J.ep1 ^ 2 - J.fp1 ^ 2 ≠ 0)
    (hcF1 : (J.e0 : ℂ) ^ 2 - J.fp1 * J.fm1 ≠ 0)
    (hcF2 : (4 : ℂ) * (J.e0 : ℂ) ^ 2 - J.fp2 * J.fm2 ≠ 0)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQlen : spin1Len N Q ≤ N / 2) (hQcomm : ⁅Q, u1Hamiltonian N J⁆ = 0) :
    ∃ q2 q1 q0 : ℂ, Q = q2 • u1Hamiltonian N J + q1 • totalSz N + q0 • 1 := by
  obtain ⟨q2, q0, X1, hX1_mem, hX1_comm, hQeq⟩ :=
    (main_theorem_u1 N he0 hep1 hp).2 Q hQlen hQcomm
  obtain ⟨q1, rfl⟩ :=
    oneLocal_conserved_eq_smul_totalSz hN hep1 hcE1 hcF0 hcF1 hcF2 hX1_mem hX1_comm
  exact ⟨q2, q1, q0, hQeq⟩

/-- **Main Result** (`\label{thm:main}`, `lines 262-264`), frustration-free spin-$1$ chain:
for every periodic chain size `N ≥ 1` and every anisotropy `Δ > 0` with `Δ ≠ 1`:
1. there is no `k`-local conserved quantity for `3 ≤ k` and `2 * k ≤ N`;
2. every conserved quantity `Q` with `spin1Len N Q ≤ N / 2` is a complex linear combination
   of `frustrationFreeHamiltonian N Δ`, `totalSz N`, and `1`. -/
theorem main_theorem_frustrationFree (N : ℕ) [NeZero N] {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≠ 1) :
    (∀ k : ℕ, 3 ≤ k → 2 * k ≤ N → ∀ Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      ¬ IsKLocalConserved N (frustrationFreeHamiltonian N Δ) k Q) ∧
    (∀ Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ,
      spin1Len N Q ≤ N / 2 → ⁅Q, frustrationFreeHamiltonian N Δ⁆ = 0 →
        ∃ q2 q1 q0 : ℂ,
          Q = q2 • frustrationFreeHamiltonian N Δ + q1 • totalSz N + q0 • 1) := by
  refine ⟨fun k hk3 hkN Q ↦ no_kLocalConserved_frustrationFreeHamiltonian hk3 hkN hΔ0 hΔ1 Q, ?_⟩
  intro Q hQlen hQcomm
  by_cases hN1 : N = 1
  · have hQ0 : opLen spin1Basis Q = 0 := by rw [← spin1Len_def]; omega
    obtain ⟨q0, hq0⟩ := (opLen_eq_zero_iff spin1Basis spin1Basis_none Q).mp hQ0
    exact ⟨0, 0, q0, by simpa using hq0⟩
  · have hN2 : 2 ≤ N := by have := NeZero.pos N; omega
    obtain ⟨he0R, hep1, hp1⟩ := vanishingPattern_p1_frustrationFreeCouplings hΔ0 hΔ1
    have he0 : ((frustrationFreeCouplings Δ).e0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he0R
    have hcommU : ⁅Q, u1Hamiltonian N (frustrationFreeCouplings Δ)⁆ = 0 :=
      (u1_comm_eq_iff_ff (ne_of_gt hΔ0) Q).mp hQcomm
    obtain ⟨q2, q0, X1, hX1_mem, hX1_comm, hQeq⟩ :=
      (main_theorem_u1 N he0 hep1 hp1).2 Q hQlen hcommU
    have hX1_ff : ⁅X1, frustrationFreeHamiltonian N Δ⁆ = 0 :=
      (u1_comm_eq_iff_ff (ne_of_gt hΔ0) X1).mpr hX1_comm
    obtain ⟨q1, rfl⟩ := oneLocal_conserved_frustrationFree hN2 hΔ0 hΔ1 hX1_mem hX1_ff
    let c : ℂ := (N : ℂ) * (1 + 2 * (Δ : ℂ)) ^ 2 / (9 * (Δ : ℂ))
    have hH : u1Hamiltonian N (frustrationFreeCouplings Δ) =
        frustrationFreeHamiltonian N Δ - c • 1 := by
      rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N (ne_of_gt hΔ0)]
      exact (add_sub_cancel_right _ _).symm
    refine ⟨q2, q1, q0 - q2 * c, ?_⟩
    rw [hQeq, hH, smul_sub, smul_smul, sub_smul]
    abel

end MainTheorem

section NonlocalOrderParameter

/-- Total transverse spin operator $S^x = \sum_{i=1}^N S^x_i$ (`line 1033`). -/
noncomputable def totalSx (N : ℕ) [NeZero N] : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  ∑ i : ZMod N, Matrix.subsystemLift i spinSx

theorem totalSx_def (N : ℕ) [NeZero N] :
    totalSx N = ∑ i : ZMod N, Matrix.subsystemLift i spinSx := by rfl

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

private lemma opEp1_fin3 (a b : Fin 3) :
    opEp1 a b = if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 2 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [opEp1_def]

private lemma opEm1_fin3 (a b : Fin 3) :
    opEm1 a b = if a = 1 ∧ b = 0 then 1 else if a = 2 ∧ b = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [opEm1_def]

private lemma opE0_fin3 (a b : Fin 3) :
    opE0 a b = if a = 0 ∧ b = 0 then 1 else if a = 2 ∧ b = 2 then -1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [opE0_def]

private lemma spinSz_fin3 (a b : Fin 3) :
    spinSz a b = if a = 0 ∧ b = 0 then 1 else if a = 2 ∧ b = 2 then -1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [spinSz_def]

private lemma spinSz_sq_fin3 (a b : Fin 3) :
    (spinSz ^ 2) a b = if a = b ∧ (a = 0 ∨ a = 2) then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [spinSz_def, sq, Matrix.mul_apply, Fin.sum_univ_three]

private lemma spinSx_fin3 (a b : Fin 3) :
    spinSx a b =
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then
        (1 : ℂ) / (Real.sqrt 2 : ℂ)
      else 0 := by
  fin_cases a <;> fin_cases b <;> simp [spinSx_def]

@[simp] theorem spinSx_conjTranspose : spinSxᴴ = spinSx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, spinSx_def]

@[simp] theorem totalSx_conjTranspose (N : ℕ) [NeZero N] : (totalSx N)ᴴ = totalSx N := by
  rw [totalSx_def, Matrix.conjTranspose_sum]
  simp_rw [← Matrix.subsystemLift_conjTranspose, spinSx_conjTranspose]

/-- Hermiticity of `frustrationFreeHamiltonian N Δ` for `2 ≤ N` and `Δ ≠ 0`. -/
theorem frustrationFreeHamiltonian_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ}
    (hΔ : Δ ≠ 0) : (frustrationFreeHamiltonian N Δ)ᴴ = frustrationFreeHamiltonian N Δ := by
  rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N hΔ, Matrix.conjTranspose_add,
    u1Hamiltonian_conjTranspose hN, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hre : (((N : ℂ) * (1 + 2 * (Δ : ℂ)) ^ 2) / (9 * (Δ : ℂ))) =
      (((N : ℝ) * (1 + 2 * Δ) ^ 2 / (9 * Δ) : ℝ) : ℂ) := by push_cast; rfl
  have hstar : star (((N : ℝ) * (1 + 2 * Δ) ^ 2 / (9 * Δ) : ℝ) : ℂ) =
      (((N : ℝ) * (1 + 2 * Δ) ^ 2 / (9 * Δ) : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hre, hstar]

/-- Orthogonal projector $P$ onto the ground space $\ker(H)$ of the frustration-free spin-$1$
chain (`line 1032`). -/
noncomputable def ffGroundProjector (N : ℕ) [NeZero N] (Δ : ℝ) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  Matrix.toEuclideanLin.symm
    ((LinearMap.ker (Matrix.toEuclideanLin (frustrationFreeHamiltonian N Δ)))
      |>.starProjection.toLinearMap)

/-- Ground-space projected transverse spin order parameter $P S^x P$ (`lines 1033-1035`). -/
noncomputable def ffOrderParam (N : ℕ) [NeZero N] (Δ : ℝ) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  ffGroundProjector N Δ * totalSx N * ffGroundProjector N Δ

theorem ffOrderParam_def (N : ℕ) [NeZero N] (Δ : ℝ) :
    ffOrderParam N Δ = ffGroundProjector N Δ * totalSx N * ffGroundProjector N Δ := by rfl

/-- Hermiticity $P^\dagger = P$ of the ground-space projector `ffGroundProjector N Δ`. -/
@[simp] theorem ffGroundProjector_conjTranspose (N : ℕ) [NeZero N] (Δ : ℝ) :
    (ffGroundProjector N Δ)ᴴ = ffGroundProjector N Δ := by
  refine Matrix.isSymmetric_toEuclideanLin_iff.mp ?_
  simpa [ffGroundProjector] using (LinearMap.ker
    (Matrix.toEuclideanLin (frustrationFreeHamiltonian N Δ))).starProjection_isSymmetric

/-- Idempotency $P^2 = P$ of the ground-space projector `ffGroundProjector N Δ`. -/
@[simp] theorem ffGroundProjector_mul_self (N : ℕ) [NeZero N] (Δ : ℝ) :
    ffGroundProjector N Δ * ffGroundProjector N Δ = ffGroundProjector N Δ := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same]
  change (ffGroundProjector N Δ).toEuclideanLin ∘ₗ (ffGroundProjector N Δ).toEuclideanLin =
    (ffGroundProjector N Δ).toEuclideanLin
  simp only [ffGroundProjector, LinearEquiv.apply_symm_apply]
  exact congrArg ContinuousLinearMap.toLinearMap (LinearMap.ker
    (Matrix.toEuclideanLin (frustrationFreeHamiltonian N Δ))).isIdempotentElem_starProjection

/-- Frustration-freeness property $H P = 0$ (`line 1033`). -/
@[simp] theorem frustrationFreeHamiltonian_mul_ffGroundProjector (N : ℕ) [NeZero N] (Δ : ℝ) :
    frustrationFreeHamiltonian N Δ * ffGroundProjector N Δ = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, map_zero]
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  change (frustrationFreeHamiltonian N Δ).toEuclideanLin
    ((ffGroundProjector N Δ).toEuclideanLin v) = 0
  simp only [ffGroundProjector, LinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe]
  exact LinearMap.mem_ker.mp ((LinearMap.ker
    (Matrix.toEuclideanLin (frustrationFreeHamiltonian N Δ))).starProjection_apply_mem v)

/-- Frustration-freeness property $P H = 0$ (`line 1033`) for `2 ≤ N` and `Δ ≠ 0`. -/
@[simp] theorem ffGroundProjector_mul_frustrationFreeHamiltonian {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ffGroundProjector N Δ * frustrationFreeHamiltonian N Δ = 0 := by
  have h := congrArg Matrix.conjTranspose (frustrationFreeHamiltonian_mul_ffGroundProjector N Δ)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, ffGroundProjector_conjTranspose,
    frustrationFreeHamiltonian_conjTranspose hN hΔ] at h

/-- Hermiticity $(P S^x P)^\dagger = P S^x P$ (`line 1033`). -/
@[simp] theorem ffOrderParam_conjTranspose (N : ℕ) [NeZero N] (Δ : ℝ) :
    (ffOrderParam N Δ)ᴴ = ffOrderParam N Δ := by
  simp [ffOrderParam_def, Matrix.conjTranspose_mul, mul_assoc]

/-- Commutativity $[P S^x P, H] = 0$ (`line 1033`) for `2 ≤ N` and `Δ ≠ 0`. -/
theorem commutator_ffOrderParam_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ⁅ffOrderParam N Δ, frustrationFreeHamiltonian N Δ⁆ = 0 := by
  have h1 : ffGroundProjector N Δ * totalSx N * ffGroundProjector N Δ *
      frustrationFreeHamiltonian N Δ = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
      ffGroundProjector_mul_frustrationFreeHamiltonian hN hΔ, mul_zero, mul_zero]
  have h2 : frustrationFreeHamiltonian N Δ *
      (ffGroundProjector N Δ * totalSx N * ffGroundProjector N Δ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      frustrationFreeHamiltonian_mul_ffGroundProjector, zero_mul, zero_mul]
  rw [Ring.lie_def, ffOrderParam_def, h1, h2, sub_zero]

/-- All-$|+1\rangle$ ground-state vector $|v_+\rangle$ of `frustrationFreeHamiltonian N Δ` with
$S^z = N$. -/
def ffGroundTopState (N : ℕ) [NeZero N] : (ZMod N → Fin 3) → ℂ :=
  Pi.single (fun _ ↦ (0 : Fin 3)) (1 : ℂ)

/-- Single-excitation Dicke ground state $|v_1\rangle = \sum_k |+1,\dots,0_k,\dots,+1\rangle$ of
`frustrationFreeHamiltonian N Δ` with $S^z = N - 1$. -/
def ffGroundOneZeroState (N : ℕ) [NeZero N] : (ZMod N → Fin 3) → ℂ :=
  ∑ i : ZMod N, Pi.single (Function.update (fun _ : ZMod N ↦ (0 : Fin 3)) i 1) (1 : ℂ)

private lemma ffGroundProjector_mulVec_of_ker (N : ℕ) [NeZero N] (Δ : ℝ)
    {v : (ZMod N → Fin 3) → ℂ} (hv : frustrationFreeHamiltonian N Δ *ᵥ v = 0) :
    ffGroundProjector N Δ *ᵥ v = v := by
  let u : EuclideanSpace ℂ (ZMod N → Fin 3) := WithLp.toLp 2 v
  have hu : u ∈ LinearMap.ker (Matrix.toEuclideanLin (frustrationFreeHamiltonian N Δ)) := by
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply]
    change WithLp.toLp 2 (frustrationFreeHamiltonian N Δ *ᵥ v) = 0
    rw [hv]; rfl
  have hproj := (LinearMap.ker (Matrix.toEuclideanLin
    (frustrationFreeHamiltonian N Δ))).starProjection_eq_self_iff.mpr hu
  have hlin : (ffGroundProjector N Δ).toEuclideanLin u = u := by
    simpa [ffGroundProjector] using hproj
  have hof := congrArg WithLp.ofLp hlin
  simpa [Matrix.toLpLin_apply, u] using hof

private lemma subsystemLift_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (A : Matrix (Fin 3) (Fin 3) ℂ) (c x : ι → Fin 3) :
    (Matrix.subsystemLift (α := fun _ ↦ Fin 3) i A *ᵥ Pi.single c (1 : ℂ)) x =
      if ∀ k : ι, k ≠ i → x k = c k then A (x i) (c i) else 0 := by
  rw [Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, subsystemLift_eq_piKronecker_update,
    Matrix.piKronecker_apply]
  split_ifs with h
  · rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [hki, h k hki]
    · simp
  · push Not at h; obtain ⟨k, hki, hxk⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, hxk])

private lemma bondOp_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (A B : Matrix (Fin 3) (Fin 3) ℂ) (c x : ι → Fin 3) :
    (bondOp i j A B *ᵥ Pi.single c (1 : ℂ)) x =
      if ∀ k : ι, k ≠ i → k ≠ j → x k = c k then A (x i) (c i) * B (x j) (c j) else 0 := by
  rw [Matrix.mulVec_single]
  simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, bondOp_def,
    subsystemLift_eq_piKronecker_update, Matrix.piKronecker_mul, Matrix.piKronecker_apply]
  split_ifs with h
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      mul_one, one_mul]
    rw [Finset.prod_eq_one, mul_one]
    intro k hk; rw [Finset.mem_erase, Finset.mem_erase] at hk
    simp [hk.2.1, hk.1, h k hk.2.1 hk.1]
  · push Not at h; obtain ⟨k, hki, hkj, hxk⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, hkj, hxk])

private lemma site_ne_add_one_main {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := fun h ↦ by
  have h1 : (1 : ZMod N) = 0 := by linear_combination -h
  have hle := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1))
  omega

private lemma frustrationFreeLocal_eq_ep1_em1 {N : ℕ} [NeZero N] (Δ : ℝ) (i : ZMod N) :
    frustrationFreeLocal N Δ i =
      -(bondOp i (i + 1) opEp1 opEm1 + bondOp i (i + 1) opEm1 opEp1 +
          (Δ : ℂ) • bondOp i (i + 1) spinSz spinSz) +
        ((1 : ℂ) / (Δ : ℂ)) •
          ((1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift i (spinSz ^ 2)) *
            (1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift (i + 1) (spinSz ^ 2))) := by
  rw [frustrationFreeLocal_def, bondOp_spinSx_add_spinSy]

private lemma one_sub_diag_subsystemLift_mulVec_single {N : ℕ} [NeZero N] (i j : ZMod N)
    (hij : i ≠ j) (Δ : ℝ) (c x : ZMod N → Fin 3) :
    (((1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift i (spinSz ^ 2)) *
        (1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift j (spinSz ^ 2))) *ᵥ Pi.single c (1 : ℂ)) x =
      if x = c then
        (1 - (1 - (Δ : ℂ)) * (spinSz ^ 2) (c i) (c i)) *
          (1 - (1 - (Δ : ℂ)) * (spinSz ^ 2) (c j) (c j))
      else 0 := by
  have hdiag : ∀ a b : Fin 3, (spinSz ^ 2) a b = if a = b then (spinSz ^ 2) a a else 0 := by
    intro a b; simp [spinSz_sq_fin3]; split_ifs <;> simp_all
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    smul_mul_smul_comm, ← bondOp_def]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, subsystemLift_mulVec_single, bondOp_mulVec_single hij]
  by_cases hxc : x = c
  · subst hxc
    simp only [imp_true_iff, ↓reduceIte, Pi.single_eq_same]; ring
  · have hex : ∃ k : ZMod N, x k ≠ c k := by
      by_contra h; push Not at h; exact hxc (funext h)
    have hsingle : (Pi.single c (1 : ℂ) : (ZMod N → Fin 3) → ℂ) x = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hxc 1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxc, hsingle]
    by_cases hother : ∀ k : ZMod N, k ≠ i → k ≠ j → x k = c k
    · have hxi_or_hxj : x i ≠ c i ∨ x j ≠ c j := by
        obtain ⟨k, hk⟩ := hex
        by_cases hki : k = i
        · exact Or.inl (hki ▸ hk)
        · by_cases hkj : k = j
          · exact Or.inr (hkj ▸ hk)
          · exact absurd (hother k hki hkj) hk
      have h1 : (if ∀ k : ZMod N, k ≠ i → x k = c k then (spinSz ^ 2) (x i) (c i) else 0) = 0 := by
        by_cases hxi : x i = c i
        · have hxjn : x j ≠ c j := hxi_or_hxj.elim (fun h ↦ absurd hxi h) id
          have hn : ¬ ∀ k : ZMod N, k ≠ i → x k = c k := fun h ↦ hxjn (h j hij.symm)
          simp [hn]
        · simp [hdiag (x i) (c i), hxi]
      have h2 : (if ∀ k : ZMod N, k ≠ j → x k = c k then (spinSz ^ 2) (x j) (c j) else 0) = 0 := by
        by_cases hxj : x j = c j
        · have hxin : x i ≠ c i := hxi_or_hxj.elim id (fun h ↦ absurd hxj h)
          have hn : ¬ ∀ k : ZMod N, k ≠ j → x k = c k := fun h ↦ hxin (h i hij)
          simp [hn]
        · simp [hdiag (x j) (c j), hxj]
      have h3 : (spinSz ^ 2) (x i) (c i) * (spinSz ^ 2) (x j) (c j) = 0 := by
        rcases hxi_or_hxj with hxi | hxj
        · simp [hdiag (x i) (c i), hxi]
        · simp [hdiag (x j) (c j), hxj]
      simp only [eq_true hother, ↓reduceIte, h3, mul_zero]
      rw [h1, h2]; simp
    · have hn1 : ¬ ∀ k : ZMod N, k ≠ i → x k = c k := fun h ↦
        hother fun k hki _ ↦ h k hki
      have hn2 : ¬ ∀ k : ZMod N, k ≠ j → x k = c k := fun h ↦
        hother fun k _ hkj ↦ h k hkj
      simp [eq_false hother, eq_false hn1, eq_false hn2]

private lemma frustrationFreeLocal_mulVec_single_of_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Δ : ℝ} (hΔ : Δ ≠ 0) (i : ZMod N) {c : ZMod N → Fin 3} (hc : c i = c (i + 1))
    (hc02 : c i = 0 ∨ c i = 2) :
    frustrationFreeLocal N Δ i *ᵥ Pi.single c (1 : ℂ) = 0 := by
  have hij := site_ne_add_one_main hN i
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  ext x
  rw [frustrationFreeLocal_eq_ep1_em1, Matrix.add_mulVec, Matrix.neg_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.neg_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.zero_apply, bondOp_mulVec_single hij, bondOp_mulVec_single hij,
    bondOp_mulVec_single hij, one_sub_diag_subsystemLift_mulVec_single i (i + 1) hij,
    smul_eq_mul, smul_eq_mul]
  by_cases hxc : x = c
  · rw [hxc]; simp only [↓reduceIte]
    rcases hc02 with h0 | h2
    · have hci1 : c (i + 1) = 0 := hc.symm.trans h0
      simp only [h0, hci1, opEp1_fin3, opEm1_fin3, spinSz_fin3, spinSz_sq_fin3]
      norm_num; field_simp [hΔc]; ring
    · have hci1 : c (i + 1) = 2 := hc.symm.trans h2
      simp only [h2, hci1, opEp1_fin3, opEm1_fin3, spinSz_fin3, spinSz_sq_fin3]
      norm_num; field_simp [hΔc]; ring
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hxc, mul_zero, add_zero]
    split_ifs with hother
    · rcases hc02 with h0 | h2
      · have hci1 : c (i + 1) = 0 := hc.symm.trans h0
        have hx0 : x i ≠ 0 ∨ x (i + 1) ≠ 0 := by
          by_contra hh; push Not at hh; apply hxc; funext k
          by_cases hki : k = i
          · rw [hki, hh.1, h0]
          · by_cases hkj : k = i + 1
            · rw [hkj, hh.2, hci1]
            · exact hother k hki hkj
        rcases fin3_cases (x i) with ha | ha | ha <;>
          rcases fin3_cases (x (i + 1)) with hb | hb | hb <;>
          simp_all [opEp1_fin3, opEm1_fin3, spinSz_fin3]
      · have hci1 : c (i + 1) = 2 := hc.symm.trans h2
        have hx2 : x i ≠ 2 ∨ x (i + 1) ≠ 2 := by
          by_contra hh; push Not at hh; apply hxc; funext k
          by_cases hki : k = i
          · rw [hki, hh.1, h2]
          · by_cases hkj : k = i + 1
            · rw [hkj, hh.2, hci1]
            · exact hother k hki hkj
        rcases fin3_cases (x i) with ha | ha | ha <;>
          rcases fin3_cases (x (i + 1)) with hb | hb | hb <;>
          simp_all [opEp1_fin3, opEm1_fin3, spinSz_fin3]
    · simp

private lemma frustrationFreeLocal_mulVec_pair_01 {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Δ : ℝ} (hΔ : Δ ≠ 0) (i : ZMod N) :
    frustrationFreeLocal N Δ i *ᵥ
      (Pi.single (Function.update (fun _ : ZMod N ↦ (0 : Fin 3)) i 1) (1 : ℂ) +
        Pi.single (Function.update (fun _ : ZMod N ↦ (0 : Fin 3)) (i + 1) 1) (1 : ℂ)) = 0 := by
  have hij := site_ne_add_one_main hN i
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  let c₁ : ZMod N → Fin 3 := Function.update (fun _ ↦ 0) i 1
  let c₂ : ZMod N → Fin 3 := Function.update (fun _ ↦ 0) (i + 1) 1
  have hneq12 : c₁ ≠ c₂ := fun h ↦ by have := congrFun h i; simp [c₁, c₂, hij] at this
  have hterm : ∀ (c x : ZMod N → Fin 3), c = c₁ ∨ c = c₂ →
      (frustrationFreeLocal N Δ i *ᵥ Pi.single c (1 : ℂ)) x =
        if x = c then 1 else if x = (if c = c₁ then c₂ else c₁) then -1 else 0 := by
    intro c x hcc
    rw [frustrationFreeLocal_eq_ep1_em1, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      bondOp_mulVec_single hij, bondOp_mulVec_single hij, bondOp_mulVec_single hij,
      one_sub_diag_subsystemLift_mulVec_single i (i + 1) hij, smul_eq_mul, smul_eq_mul]
    by_cases hother : ∀ k : ZMod N, k ≠ i → k ≠ i + 1 → x k = 0
    · have hother_c : ∀ k : ZMod N, k ≠ i → k ≠ i + 1 → x k = c k := fun k hki hkj ↦ by
        rcases hcc with rfl | rfl <;> simp [c₁, c₂, hki, hkj, hother k hki hkj]
      simp only [eq_true hother_c, ↓reduceIte]
      have hc1_eq : x = c₁ ↔ x i = 1 ∧ x (i + 1) = 0 := by
        constructor
        · rintro rfl; simp [c₁, hij.symm]
        · rintro ⟨ha, hb⟩; funext k
          by_cases hki : k = i
          · subst hki; simp [c₁, ha]
          · by_cases hkj : k = i + 1
            · subst hkj; simp [c₁, hki, hb]
            · simp [c₁, hki, hother k hki hkj]
      have hc2_eq : x = c₂ ↔ x i = 0 ∧ x (i + 1) = 1 := by
        constructor
        · rintro rfl; simp [c₂, hij]
        · rintro ⟨ha, hb⟩; funext k
          by_cases hki : k = i
          · subst hki; simp [c₂, hij, ha]
          · by_cases hkj : k = i + 1
            · subst hkj; simp [c₂, hb]
            · simp [c₂, hkj, hother k hki hkj]
      rcases hcc with rfl | rfl
      · by_cases hxc1 : x = c₁
        · subst hxc1
          simp [c₁, hij.symm, opEp1_fin3, opEm1_fin3, spinSz_fin3, spinSz_sq_fin3,
            inv_mul_cancel₀ hΔc]
        · simp only [eq_false hxc1, ↓reduceIte, hc2_eq, c₁, Function.update_self,
            Function.update_of_ne hij.symm]
          rcases fin3_cases (x i) with hx0 | hx0 | hx0 <;>
            rcases fin3_cases (x (i + 1)) with hx1 | hx1 | hx1
          all_goals
            first
            | exact absurd (hc1_eq.mpr ⟨hx0, hx1⟩) hxc1
            | simp [hx0, hx1, opEp1_fin3, opEm1_fin3, spinSz_fin3]
      · by_cases hxc2 : x = c₂
        · subst hxc2
          simp [c₂, hij, opEp1_fin3, opEm1_fin3, spinSz_fin3, spinSz_sq_fin3,
            inv_mul_cancel₀ hΔc]
        · simp only [hneq12.symm, eq_false hxc2, ↓reduceIte, hc1_eq, c₂, Function.update_self,
            Function.update_of_ne hij]
          rcases fin3_cases (x i) with hx0 | hx0 | hx0 <;>
            rcases fin3_cases (x (i + 1)) with hx1 | hx1 | hx1
          all_goals
            first
            | exact absurd (hc2_eq.mpr ⟨hx0, hx1⟩) hxc2
            | simp [hx0, hx1, opEp1_fin3, opEm1_fin3, spinSz_fin3]
    · push Not at hother; obtain ⟨k, hki, hkj, hxk⟩ := hother
      have hn : ¬ ∀ m : ZMod N, m ≠ i → m ≠ i + 1 → x m = c m := fun hall ↦ by
        rcases hcc with rfl | rfl <;> exact hxk (by simpa [c₁, c₂, hki, hkj] using hall k hki hkj)
      have hne' : ∀ c', c' = c₁ ∨ c' = c₂ → x ≠ c' := fun c' hc' h ↦ by
        rcases hc' with rfl | rfl <;> exact hxk (by simpa [c₁, c₂, hki, hkj] using congrFun h k)
      rcases hcc with rfl | rfl
      · simp [hn, hne' c₁ (Or.inl rfl), hne' c₂ (Or.inr rfl)]
      · simp [hn, hneq12.symm, hne' c₁ (Or.inl rfl), hne' c₂ (Or.inr rfl)]
  ext x
  rw [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, hterm c₁ x (Or.inl rfl),
    hterm c₂ x (Or.inr rfl)]
  simp only [↓reduceIte, hneq12.symm]
  by_cases h1 : x = c₁
  · subst h1; simp [hneq12]
  · by_cases h2 : x = c₂
    · subst h2; simp [hneq12.symm]
    · simp [h1, h2]

/-- Ground-state annihilation $H |v_+\rangle = 0$ (`line 1033`). -/
theorem frustrationFreeHamiltonian_mulVec_ffGroundTopState {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Δ : ℝ} (hΔ : Δ ≠ 0) :
    frustrationFreeHamiltonian N Δ *ᵥ ffGroundTopState N = 0 := by
  rw [frustrationFreeHamiltonian_def, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact frustrationFreeLocal_mulVec_single_of_eq hN hΔ i (c := fun _ ↦ 0) rfl (Or.inl rfl)

/-- Ground-state annihilation $H |v_1\rangle = 0$ (`line 1033`). -/
theorem frustrationFreeHamiltonian_mulVec_ffGroundOneZeroState {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Δ : ℝ} (hΔ : Δ ≠ 0) :
    frustrationFreeHamiltonian N Δ *ᵥ ffGroundOneZeroState N = 0 := by
  rw [frustrationFreeHamiltonian_def, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hij := site_ne_add_one_main hN i
  let g (k : ZMod N) : (ZMod N → Fin 3) → ℂ :=
    Pi.single (Function.update (fun _ : ZMod N ↦ (0 : Fin 3)) k 1) (1 : ℂ)
  have hsplit : ffGroundOneZeroState N =
      (g i + g (i + 1)) + ∑ k ∈ (Finset.univ.erase i).erase (i + 1), g k := by
    change ∑ k : ZMod N, g k = _
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
      ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ (i + 1)⟩),
      add_assoc]
  rw [hsplit, Matrix.mulVec_add, frustrationFreeLocal_mulVec_pair_01 hN hΔ i, zero_add,
    ← Matrix.mulVecLin_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Matrix.mulVecLin_apply]
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  exact frustrationFreeLocal_mulVec_single_of_eq hN hΔ i
    (by simp [Function.update_of_ne hk.2.1.symm, Function.update_of_ne hk.1.symm])
    (Or.inl (by simp [Function.update_of_ne hk.2.1.symm]))

/-- Eigenvalue equation $S^z |v_+\rangle = N |v_+\rangle$. -/
theorem totalSz_mulVec_ffGroundTopState (N : ℕ) [NeZero N] :
    totalSz N *ᵥ ffGroundTopState N = (N : ℂ) • ffGroundTopState N := by
  rw [totalSz_def, Matrix.sum_mulVec]
  have hterm : ∀ i : ZMod N,
      Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opE0 *ᵥ ffGroundTopState N =
        ffGroundTopState N := fun i ↦ by
    ext x
    rw [ffGroundTopState, subsystemLift_mulVec_single]
    by_cases hx : x = fun _ ↦ 0
    · subst hx; simp [opE0_fin3]
    · have hex : ∃ k : ZMod N, x k ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      by_cases hother : ∀ k : ZMod N, k ≠ i → x k = 0
      · have hxi : x i ≠ 0 := by
          obtain ⟨k, hk⟩ := hex
          by_cases hki : k = i
          · exact hki ▸ hk
          · exact absurd (hother k hki) hk
        rcases fin3_cases (x i) with ha | ha | ha <;> simp_all [opE0_fin3]
      · simp [hother, hx]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, ZMod.card,
    Nat.cast_smul_eq_nsmul ℂ]

/-- Eigenvalue equation $S^z |v_1\rangle = (N - 1) |v_1\rangle$. -/
theorem totalSz_mulVec_ffGroundOneZeroState (N : ℕ) [NeZero N] :
    totalSz N *ᵥ ffGroundOneZeroState N = ((N : ℂ) - 1) • ffGroundOneZeroState N := by
  have hsingle : ∀ k : ZMod N,
      totalSz N *ᵥ Pi.single (Function.update (fun _ : ZMod N ↦ (0 : Fin 3)) k 1) (1 : ℂ) =
        ((N : ℂ) - 1) •
          Pi.single (Function.update (fun _ : ZMod N ↦ (0 : Fin 3)) k 1) (1 : ℂ) := fun k ↦ by
    let ck : ZMod N → Fin 3 := Function.update (fun _ ↦ 0) k 1
    rw [totalSz_def, Matrix.sum_mulVec]
    have hsite : ∀ i : ZMod N,
        Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opE0 *ᵥ Pi.single ck (1 : ℂ) =
          if i = k then 0 else Pi.single ck (1 : ℂ) := fun i ↦ by
      ext x
      rw [subsystemLift_mulVec_single]
      by_cases hxc : x = ck
      · subst hxc; by_cases hik : i = k <;> simp [hik, ck, opE0_fin3]
      · have hsingle0 : (Pi.single ck (1 : ℂ) : (ZMod N → Fin 3) → ℂ) x = 0 :=
          Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hxc 1
        by_cases hik : i = k
        · subst hik
          by_cases hother : ∀ m : ZMod N, m ≠ i → x m = ck m
          · have hex : ∃ m : ZMod N, x m ≠ ck m := by
              by_contra h; push Not at h; exact hxc (funext h)
            have hxi : x i ≠ ck i := by
              obtain ⟨m, hm⟩ := hex
              by_cases hmi : m = i
              · exact hmi ▸ hm
              · exact absurd (hother m hmi) hm
            have hci : ck i = 1 := by simp [ck]
            rcases fin3_cases (x i) with ha | ha | ha <;> simp_all [opE0_fin3]
          · simp [hother]
        · by_cases hother : ∀ m : ZMod N, m ≠ i → x m = ck m
          · have hex : ∃ m : ZMod N, x m ≠ ck m := by
              by_contra h; push Not at h; exact hxc (funext h)
            have hxi : x i ≠ ck i := by
              obtain ⟨m, hm⟩ := hex
              by_cases hmi : m = i
              · exact hmi ▸ hm
              · exact absurd (hother m hmi) hm
            have hci : ck i = 0 := by simp [ck, hik]
            rcases fin3_cases (x i) with ha | ha | ha <;> simp_all [opE0_fin3]
          · simp [hik, hother, hsingle0]
    rw [Finset.sum_congr rfl fun i _ ↦ hsite i, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hfilt : (Finset.univ.filter fun i : ZMod N ↦ ¬ i = k) = Finset.univ.erase k := by
      ext i; simp
    rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub (NeZero.pos N), Nat.cast_one]
  rw [ffGroundOneZeroState, ← Matrix.mulVecLin_apply, map_sum]
  simp only [Matrix.mulVecLin_apply, hsingle, ← Finset.smul_sum]

/-- Action of $S^x$ on the top state: $S^x |v_+\rangle = \frac{1}{\sqrt{2}} |v_1\rangle$. -/
theorem totalSx_mulVec_ffGroundTopState (N : ℕ) [NeZero N] :
    totalSx N *ᵥ ffGroundTopState N =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • ffGroundOneZeroState N := by
  rw [totalSx_def, Matrix.sum_mulVec, ffGroundOneZeroState, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext x
  rw [ffGroundTopState, subsystemLift_mulVec_single, Pi.smul_apply, smul_eq_mul]
  let ci : ZMod N → Fin 3 := Function.update (fun _ ↦ 0) i 1
  by_cases hxi : x = ci
  · subst hxi
    have hother : ∀ k : ZMod N, k ≠ i → ci k = 0 := fun k hk ↦ by simp [ci, hk]
    simp only [eq_true hother, ↓reduceIte]
    simp [ci, spinSx_fin3]
  · rw [Pi.single_eq_of_ne hxi, mul_zero]
    split_ifs with hother
    · have hneq1 : x i ≠ 1 := fun h ↦ hxi (funext fun k ↦ by
        by_cases hki : k = i
        · simp [ci, hki, h]
        · simp [ci, hki, hother k hki])
      rcases fin3_cases (x i) with ha | ha | ha <;> simp_all [spinSx_fin3]
    · rfl

/-- Ground-space matrix element / action $(P S^x P)|v_+\rangle = \frac{1}{\sqrt{2}}|v_1\rangle$
(`line 1034`), showing `ffOrderParam N Δ ≠ 0` and $\Delta S^z = -1$. -/
theorem ffOrderParam_mulVec_ffGroundTopState {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ}
    (hΔ : Δ ≠ 0) :
    ffOrderParam N Δ *ᵥ ffGroundTopState N =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • ffGroundOneZeroState N := by
  rw [ffOrderParam_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ffGroundProjector_mulVec_of_ker N Δ (frustrationFreeHamiltonian_mulVec_ffGroundTopState hN hΔ),
    totalSx_mulVec_ffGroundTopState, Matrix.mulVec_smul,
    ffGroundProjector_mulVec_of_ker N Δ
      (frustrationFreeHamiltonian_mulVec_ffGroundOneZeroState hN hΔ)]

private lemma ffGroundOneZeroState_ne_zero (N : ℕ) [NeZero N] :
    ffGroundOneZeroState N ≠ 0 := by
  intro h0
  let c₀ : ZMod N → Fin 3 := Function.update (fun _ ↦ 0) 0 1
  have hev := congr_fun h0 c₀
  simp only [ffGroundOneZeroState, Finset.sum_apply, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single 0] at hev
  · simp [c₀] at hev
  · intro i _ hi0
    rw [Pi.single_eq_of_ne]
    intro heq
    have hi1 := congrFun heq i
    simp [c₀, hi0] at hi1
  · simp

/-- Nonvanishing of the ground-space order parameter $P S^x P \neq 0$ (`line 1034`). -/
theorem ffOrderParam_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ffOrderParam N Δ ≠ 0 := by
  intro h0
  have h := congrArg (· *ᵥ ffGroundTopState N) h0
  rw [Matrix.zero_mulVec, ffOrderParam_mulVec_ffGroundTopState hN hΔ] at h
  have hsqrt : (1 : ℂ) / (Real.sqrt 2 : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num))
  exact ffGroundOneZeroState_ne_zero N ((smul_eq_zero.mp h).resolve_left hsqrt)

/-- Non-commutation $[S^z, P S^x P] \neq 0$ (`line 1034`), witnessing that $P S^x P$ shifts
$S^z$ by $\pm 1$. -/
theorem commutator_totalSz_ffOrderParam_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ}
    (hΔ : Δ ≠ 0) :
    ⁅totalSz N, ffOrderParam N Δ⁆ ≠ 0 := by
  intro h0
  have h := congrArg (· *ᵥ ffGroundTopState N) h0
  rw [Ring.lie_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.zero_mulVec, ffOrderParam_mulVec_ffGroundTopState hN hΔ, Matrix.mulVec_smul,
    totalSz_mulVec_ffGroundOneZeroState, totalSz_mulVec_ffGroundTopState, Matrix.mulVec_smul,
    ffOrderParam_mulVec_ffGroundTopState hN hΔ, smul_smul, smul_smul, ← sub_smul] at h
  have hcoeff : ((1 : ℂ) / (Real.sqrt 2 : ℂ) * ((N : ℂ) - 1) -
      (N : ℂ) * ((1 : ℂ) / (Real.sqrt 2 : ℂ))) ≠ 0 := by
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [show (1 : ℂ) / (Real.sqrt 2 : ℂ) * ((N : ℂ) - 1) -
        (N : ℂ) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) =
        -(1 : ℂ) / (Real.sqrt 2 : ℂ) by ring]
    exact div_ne_zero (by norm_num) hsqrt
  exact ffGroundOneZeroState_ne_zero N ((smul_eq_zero.mp h).resolve_left hcoeff)

/-- `ffOrderParam N Δ` is not a linear combination of `1`, `totalSz N`, and
`frustrationFreeHamiltonian N Δ` (`line 1034`). -/
theorem ffOrderParam_not_mem_span_id_totalSz_H {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ}
    (hΔ : Δ ≠ 0) (q2 q1 q0 : ℂ) :
    ffOrderParam N Δ ≠ q2 • frustrationFreeHamiltonian N Δ + q1 • totalSz N + q0 • 1 := by
  intro heq
  apply commutator_totalSz_ffOrderParam_ne_zero hN hΔ
  rw [heq, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero]
  have hH0 : ⁅totalSz N, frustrationFreeHamiltonian N Δ⁆ = 0 := by
    rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N hΔ, lie_add,
      commutator_totalSz_u1Hamiltonian, zero_add, lie_smul, Ring.lie_def, mul_one, one_mul,
      sub_self, smul_zero]
  have h10 : ⁅totalSz N, (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)⁆ = 0 := by
    simp [Ring.lie_def]
  rw [hH0, h10, smul_zero, smul_zero, add_zero, add_zero]

/-- `ffOrderParam N Δ` does not belong to the `ℂ`-subalgebra (polynomial ring) generated by
`{totalSz N, frustrationFreeHamiltonian N Δ}` (`line 1034`). -/
theorem ffOrderParam_not_mem_algebraAdjoin {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ffOrderParam N Δ ∉
      Algebra.adjoin ℂ ({totalSz N, frustrationFreeHamiltonian N Δ} :
        Set (Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)) := by
  intro hmem
  have hcomm : ⁅totalSz N, ffOrderParam N Δ⁆ = 0 := by
    rw [Ring.lie_def, sub_eq_zero]
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · have h0 : ⁅totalSz N, frustrationFreeHamiltonian N Δ⁆ = 0 := by
          rw [frustrationFreeHamiltonian_eq_u1Hamiltonian N hΔ, lie_add,
            commutator_totalSz_u1Hamiltonian, zero_add, lie_smul, Ring.lie_def, mul_one,
            one_mul, sub_self, smul_zero]
        exact sub_eq_zero.mp (by simpa [Ring.lie_def] using h0)
    · intro r; simp [Algebra.algebraMap_eq_smul_one]
    · intro x y _ _ hx hy; rw [mul_add, add_mul, hx, hy]
    · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  exact commutator_totalSz_ffOrderParam_ne_zero hN hΔ hcomm

/-- **Section VIII Nonlocal Order-Parameter Corollary** (`line 1035`): for `2 ≤ N`, `0 < Δ`, and
`Δ ≠ 1`, the commuting Hermitian order parameter `ffOrderParam N Δ = P S^x P` satisfies
`spin1Len N (ffOrderParam N Δ) > N / 2`. -/
theorem spin1Len_ffOrderParam_gt_half {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : Δ ≠ 1) : N / 2 < spin1Len N (ffOrderParam N Δ) := by
  by_contra hle
  push Not at hle
  obtain ⟨q2, q1, q0, hlin⟩ := (main_theorem_frustrationFree N hΔ0 hΔ1).2
    (ffOrderParam N Δ) hle (commutator_ffOrderParam_eq_zero hN (ne_of_gt hΔ0))
  exact ffOrderParam_not_mem_span_id_totalSz_H hN (ne_of_gt hΔ0) q2 q1 q0 hlin

end NonlocalOrderParameter

section MotzkinSummary

/-- Appendix C.4 (`line 1926`) for `t ≠ 0`: any conserved quantity `Q` of
`motzkinHamiltonian N t` of length `3 ≤ spin1Len N Q` satisfies `N / 2 < spin1Len N Q`. -/
theorem motzkinHamiltonian_conserved_len_gt_half {N : ℕ} [NeZero N] {t : ℝ} (ht : t ≠ 0)
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ3 : 3 ≤ spin1Len N Q) (hQcomm : ⁅Q, motzkinHamiltonian N t⁆ = 0) :
    N / 2 < spin1Len N Q := by
  by_contra hle
  push Not at hle
  exact no_kLocalConserved_motzkinHamiltonian hQ3 (by omega) ht Q
    ((isKLocalConserved_iff ..).mpr ⟨rfl, hQcomm⟩)

/-- Appendix C.4 (`line 1926`) at `t = 1`: any conserved quantity `Q` of `motzkinPBC N` of
length `3 ≤ spin1Len N Q` satisfies `N / 2 < spin1Len N Q`. -/
theorem motzkinPBC_conserved_len_gt_half {N : ℕ} [NeZero N]
    {Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ}
    (hQ3 : 3 ≤ spin1Len N Q) (hQcomm : ⁅Q, motzkinPBC N⁆ = 0) :
    N / 2 < spin1Len N Q := by
  rw [motzkinPBC_def] at hQcomm
  exact motzkinHamiltonian_conserved_len_gt_half one_ne_zero hQ3 hQcomm

/-- Combined Appendix C & D result for `motzkinPBC N` (`2 ≤ N`): exact `(2N + 1)`-fold
frustration-free ground-state degeneracy together with nonexistence of `k`-local conserved
quantities for `3 ≤ k ≤ N / 2` and nonlocality `N / 2 < spin1Len N Q`. -/
theorem motzkinPBC_ground_and_nonintegrability {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (motzkinPBC N))) = 2 * N + 1 ∧
      (∀ k : ℕ, 3 ≤ k → 2 * k ≤ N → ∀ Q, ¬ IsKLocalConserved N (motzkinPBC N) k Q) ∧
      (∀ Q, 3 ≤ spin1Len N Q → ⁅Q, motzkinPBC N⁆ = 0 → N / 2 < spin1Len N Q) :=
  ⟨finrank_ker_motzkinPBC hN, fun _ hk3 hkN Q ↦ no_kLocalConserved_motzkinPBC hk3 hkN Q,
    fun _ hQ3 hQcomm ↦ motzkinPBC_conserved_len_gt_half hQ3 hQcomm⟩

end MotzkinSummary

section NonVacuity

private def u1WitnessCouplings : VanishingPattern → U1Couplings
  | .p1 => ⟨1, 1, 1, 0, 0, 0⟩
  | .p2 => ⟨1, 1, 1, 0, 1, 0⟩
  | .p3 => ⟨1, 1, 0, 1, 1, 0⟩
  | .p4 => ⟨1, 1, 1, 1, 0, 0⟩
  | .p5 => ⟨1, 1, 0, 0, 1, 0⟩
  | .p6 => ⟨1, 1, 0, 1, 0, 0⟩

private lemma basis_repr_sum_apply {ι R M β : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (s : Finset β) (f : β → M) (x : ι) :
    b.repr (∑ i ∈ s, f i) x = ∑ i ∈ s, b.repr (f i) x := by
  change (Finsupp.lapply x (R := R)) (b.repr (∑ i ∈ s, f i)) = _
  rw [map_sum, map_sum]; rfl

private lemma u1Hamiltonian_repr_twoSiteStr_ep1_em1 {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (J : U1Couplings) :
    (piKroneckerBasis spin1Basis).repr (u1Hamiltonian N J) (twoSiteStr 0 .ep1 .em1) = J.ep1 := by
  have h2 : 2 ≤ N := by omega
  have h01 : (0 : ZMod N) ≠ 1 := by simpa using site_ne_add_one_main h2 0
  rw [u1Hamiltonian_def, basis_repr_sum_apply, Finset.sum_eq_single (0 : ZMod N)]
  · rw [map_add, Finsupp.add_apply, u1H1_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hH1 : (piKroneckerBasis spin1Basis).repr
        (Matrix.subsystemLift (α := fun _ ↦ Fin 3) (0 : ZMod N) opF0)
        (twoSiteStr (0 : ZMod N) .ep1 .em1) = 0 := by
      rw [subsystemLift_eq_piKronecker_update, piKroneckerBasis_repr_piKronecker]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : ZMod N)) ?_
      rw [Function.update_of_ne h01.symm, show (1 : ZMod N) = 0 + 1 from (zero_add 1).symm,
        twoSiteStr_right h2, ← spin1Basis_none, Module.Basis.repr_self, Finsupp.single_apply]
      simp
    rw [hH1, mul_zero, add_zero, u1H2_def, basis_repr_sum_apply]
    simp_rw [← piKroneckerBasis_twoSiteStr h2 (0 : ZMod N), map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, twoSiteStr_inj h2]
    rw [Finset.sum_eq_single .ep1 (fun a _ ha ↦ by simp [ha]) (by simp)]
    simp
  · intro i _ hi0
    have hnot : ¬ ({(0 : ZMod N), 1} ⊆ ({i, i + 1} : Finset (ZMod N))) := by
      intro hsub
      have h0in : (0 : ZMod N) ∈ ({i, i + 1} : Finset (ZMod N)) := hsub (by simp)
      have h1in : (1 : ZMod N) ∈ ({i, i + 1} : Finset (ZMod N)) := hsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0in h1in
      rcases h0in with rfl | h0i1
      · exact hi0 rfl
      · rcases h1in with rfl | h1i1
        · have h20 : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -h0i1
          have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 N).mp h20)
          omega
        · exact h01 (h0i1.trans h1i1.symm)
    have hmem : u1H2 N J i + u1H1 N J i ∈ supportSubmodule spin1Basis {i, i + 1} := by
      refine Submodule.add_mem _ (supportSubmodule_mono spin1Basis (fun z hz ↦ by
        obtain ⟨r, hr, rfl⟩ := mem_periodicArc_iff.mp hz
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp)
        (strictlyLocalAtSubmodule_le_supportSubmodule spin1Basis 2 i
          (u1H2_mem_strictlyLocalAtSubmodule h2 J i))) ?_
      exact supportSubmodule_mono spin1Basis (Finset.singleton_subset_iff.mpr (by simp))
        (u1H1_mem_supportSubmodule J i)
    by_contra hnz
    have h0in : (0 : ZMod N) ∈ stringSupport (twoSiteStr (0 : ZMod N) .ep1 .em1) :=
      (mem_stringSupport_iff _ 0).mpr (by rw [twoSiteStr_left]; simp)
    have h1in : (1 : ZMod N) ∈ stringSupport (twoSiteStr (0 : ZMod N) .ep1 .em1) :=
      (mem_stringSupport_iff _ 1).mpr (by
        rw [show (1 : ZMod N) = 0 + 1 from (zero_add 1).symm, twoSiteStr_right h2]; simp)
    have hm := (mem_supportSubmodule_iff spin1Basis _ _).mp hmem _ hnz
    exact hnot (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hm (by assumption))
  · simp

/-- Joint non-vacuity check for `main_theorem_u1` and `exists_conserved_len_gt_half` on `N = 6`
across all six vanishing patterns `(i)`--`(vi)`. -/
theorem nonvacuity_u1_patterns (p : VanishingPattern) :
    ∃ J : U1Couplings, (J.e0 : ℂ) ≠ 0 ∧ J.ep1 ≠ 0 ∧ p.Holds J ∧ u1Hamiltonian 6 J ≠ 0 ∧
      (∀ k : ℕ, 3 ≤ k → 2 * k ≤ 6 → ∀ Q : Matrix (ZMod 6 → Fin 3) (ZMod 6 → Fin 3) ℂ,
        ¬ IsKLocalConserved 6 (u1Hamiltonian 6 J) k Q) ∧
      (∃ Q : Matrix (ZMod 6 → Fin 3) (ZMod 6 → Fin 3) ℂ,
        3 < spin1Len 6 Q ∧ ⁅Q, u1Hamiltonian 6 J⁆ = 0) := by
  refine ⟨u1WitnessCouplings p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases p <;> norm_num [u1WitnessCouplings]
  · cases p <;> norm_num [u1WitnessCouplings]
  · cases p <;> simp [u1WitnessCouplings]
  · intro h0
    have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteStr 0 .ep1 .em1)) h0
    rw [map_zero, Finsupp.zero_apply, u1Hamiltonian_repr_twoSiteStr_ep1_em1 (by decide)] at hr
    cases p <;> simp [u1WitnessCouplings] at hr
  · exact (main_theorem_u1 6 (p := p) (by cases p <;> norm_num [u1WitnessCouplings])
      (by cases p <;> norm_num [u1WitnessCouplings])
      (by cases p <;> simp [u1WitnessCouplings])).1
  · obtain ⟨Q, hQgt, _, hQcomm⟩ := exists_conserved_len_gt_half (N := 6) (by decide)
      (u1WitnessCouplings p)
    exact ⟨Q, hQgt, hQcomm⟩

/-- Joint non-vacuity check for the frustration-free spin-$1$ chain on `N = 6, Δ = 2`: nonvanishing
Hamiltonian, nonvanishing nonlocal commuting order parameter with `3 < spin1Len 6`, and
nonexistence of `3`-local conserved quantities. -/
theorem nonvacuity_frustrationFree :
    frustrationFreeHamiltonian 6 2 ≠ 0 ∧
      ffOrderParam 6 2 ≠ 0 ∧
      ⁅ffOrderParam 6 2, frustrationFreeHamiltonian 6 2⁆ = 0 ∧
      3 < spin1Len 6 (ffOrderParam 6 2) ∧
      (∀ Q : Matrix (ZMod 6 → Fin 3) (ZMod 6 → Fin 3) ℂ,
        ¬ IsKLocalConserved 6 (frustrationFreeHamiltonian 6 2) 3 Q) := by
  refine ⟨?_, ffOrderParam_ne_zero (N := 6) (by decide) (by norm_num),
    commutator_ffOrderParam_eq_zero (N := 6) (by decide) (by norm_num),
    spin1Len_ffOrderParam_gt_half (N := 6) (Δ := 2) (by decide) (by norm_num) (by norm_num),
    fun Q ↦ (main_theorem_frustrationFree 6 (by norm_num) (by norm_num)).1 3 le_rfl (by decide) Q⟩
  intro h0
  have hr := congrArg (fun M ↦ (piKroneckerBasis spin1Basis).repr M (twoSiteStr 0 .ep1 .em1)) h0
  rw [map_zero, Finsupp.zero_apply, frustrationFreeHamiltonian_eq_u1Hamiltonian 6 (by norm_num),
    map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    u1Hamiltonian_repr_twoSiteStr_ep1_em1 (by decide)] at hr
  have h1 : (piKroneckerBasis spin1Basis).repr (1 : Matrix (ZMod 6 → Fin 3) (ZMod 6 → Fin 3) ℂ)
      (twoSiteStr (0 : ZMod 6) .ep1 .em1) = 0 := by
    have hnone : (1 : Matrix (ZMod 6 → Fin 3) (ZMod 6 → Fin 3) ℂ) =
        piKroneckerBasis spin1Basis (fun _ ↦ none) := by simp [spin1Basis_none]
    rw [hnone, Module.Basis.repr_self, Finsupp.single_apply]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    have := congrFun h 0
    simp [twoSiteStr_left] at this
  rw [h1, mul_zero, add_zero, frustrationFreeCouplings_ep1] at hr
  norm_num at hr

/-- Joint non-vacuity check for `motzkinPBC 6`: nonvanishing Hamiltonian, exact `13`-dimensional
ground space, and absence of `3`-local conserved quantities. -/
theorem nonvacuity_motzkinPBC :
    motzkinPBC 6 ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (motzkinPBC 6))) = 13 ∧
      (∀ Q : Matrix (ZMod 6 → Fin 3) (ZMod 6 → Fin 3) ℂ,
        ¬ IsKLocalConserved 6 (motzkinPBC 6) 3 Q) := by
  refine ⟨?_, by simpa using finrank_ker_motzkinPBC (N := 6) (by decide),
    fun Q ↦ no_kLocalConserved_motzkinPBC le_rfl (by decide) Q⟩
  intro h0
  let c : ZMod 6 → Fin 3 := fun z ↦ if z = 0 then 0 else if z = 1 then 2 else 1
  have hev := congrArg (fun M ↦ M c c) h0
  simp only [Matrix.zero_apply] at hev
  rw [motzkinPBC_def, motzkinHamiltonian_def, Matrix.sum_apply] at hev
  have hnonneg : ∀ i : ZMod 6, 0 ≤ (motzkinLocal 6 1 i c c).re := fun i ↦ by
    have hij := site_ne_add_one_main (N := 6) (by decide) i
    rw [motzkinLocal_def, Matrix.add_apply, Matrix.add_apply, motzkinProjU_def, motzkinProjD_def,
      motzkinProjF_def, twoSiteProj_apply hij, twoSiteProj_apply hij, twoSiteProj_apply hij]
    simp only [imp_true_iff, ↓reduceIte, Complex.star_def, Complex.mul_conj,
      Complex.add_re, Complex.ofReal_re]
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have h0_pos : (1 : ℝ) ≤ (motzkinLocal 6 1 0 c c).re := by
    have hij : (0 : ZMod 6) ≠ (0 : ZMod 6) + 1 := by decide
    rw [motzkinLocal_def, Matrix.add_apply, Matrix.add_apply, motzkinProjU_def, motzkinProjD_def,
      motzkinProjF_def, twoSiteProj_apply hij, twoSiteProj_apply hij, twoSiteProj_apply hij]
    have hc0 : c 0 = 0 := by decide
    have hc1 : c (0 + 1) = 2 := by decide
    have hF02 : motzkinKetF 1 (c 0) (c (0 + 1)) = 1 := by
      rw [hc0, hc1, motzkinKetF_apply]; simp
    simp only [imp_true_iff, ↓reduceIte, hF02, star_one, mul_one, Complex.star_def,
      Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    have h1 := Complex.normSq_nonneg (motzkinKetU 1 (c 0) (c (0 + 1)))
    have h2 := Complex.normSq_nonneg (motzkinKetD 1 (c 0) (c (0 + 1)))
    linarith
  have hsum_re := congrArg Complex.re hev
  rw [Complex.zero_re, Complex.re_sum] at hsum_re
  have hge : (1 : ℝ) ≤ ∑ i : ZMod 6, (motzkinLocal 6 1 i c c).re := by
    calc (1 : ℝ) ≤ (motzkinLocal 6 1 0 c c).re := h0_pos
      _ ≤ (motzkinLocal 6 1 0 c c).re +
            ∑ i ∈ (Finset.univ : Finset (ZMod 6)).erase 0, (motzkinLocal 6 1 i c c).re :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hnonneg i)
      _ = ∑ i : ZMod 6, (motzkinLocal 6 1 i c c).re :=
          Finset.add_sum_erase (Finset.univ : Finset (ZMod 6))
            (fun i ↦ (motzkinLocal 6 1 i c c).re) (Finset.mem_univ (0 : ZMod 6))
  linarith

end NonVacuity

end Papers.arxiv_2608_17548

end
