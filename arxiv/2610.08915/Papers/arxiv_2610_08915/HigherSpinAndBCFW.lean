module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswini Bala, Sachin Jain, Deep Mazumdar,
   "Cosmological Correlators from Generating Potentials and Projective Geometry",
   arXiv:2610.08915 (v1), https://arxiv.org/abs/2610.08915. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2610_08915.ProjectiveTriangle

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin-s Four-Point Functions, BCFW Bridge, and Boundary Associahedron

Formalization of Sections 7–9 of *Cosmological Correlators from Generating Potentials and
Projective Geometry* (`arXiv:2610.08915v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main contents

* **Section 7 (Spin-`s` four-point function)**: Explicit iterated channel derivatives
  `channelOp_iterate_phi4_zero`, `channelOp_iterate_phi4_one`, `channelOp_iterate_phi4_two`,
  normalized spin-`s` kinematic numerators `spinSNumerator`, the odd-spin kinematic Jacobi
  identity `odd_spin_kinJacobi`, strict positivity of the even-spin sum `even_spin_sum_pos`,
  and the spin-`s` exchange correlator `fourPointSpinS`.
* **Section 8 (Connection to the BCFW bridge)**: The Grassmannian `|1,3⟩` shift `bcfwShift13`
  and skew-matrix bridge congruence `bcfwMatrixShift13`, the deformed potential `phi4Hat`, its
  smoothness and all-order derivative identification `iteratedDeriv_phi4Hat_zero`, Taylor
  expansion `phi4Hat_taylor_isLittleO` via `taylor_isLittleO`, and the cyclic `|1,4⟩` and `|1,2⟩`
  deformations.
* **Section 9 (Associahedron boundary residue and `d log` identity)**: Barycentric
  parametrization `associahedronCoord` along `Δ_U = 0`, pullback of `omega4` under
  `phiAssociahedron`, residue limit matching `associahedronForm_eq_dlog`, and the logarithmic
  differential identity `extDeriv_phi4_eq` for `phi4`.
-/

public section

noncomputable section

open scoped Matrix Topology
open Filter Set

namespace Papers.arxiv_2610_08915

/-! ### Section 7: Spin-s Four-Point Function -/

section SpinSFourPoint

private theorem delta_channelDir_self_add_two (i : Fin 3) :
    delta (i + 2) (channelDir i) = -2 := by
  fin_cases i <;> simp <;> norm_num

private theorem delta_channelDir_self_add_one (i : Fin 3) :
    delta (i + 1) (channelDir i) = 2 := by
  fin_cases i <;> simp <;> norm_num

private theorem channelOp_phi4 (i : Fin 3) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    channelOp i phi4 p =
      (2 : ℝ) / sigma p * ((delta (i + 2) p)⁻¹ - (delta (i + 1) p)⁻¹) := by
  rw [channelOp_eq_fderiv (differentiableAt_phi4 hp) i, fderiv_phi4_apply hp,
    channelDir_sigma, mul_zero, zero_sub]
  congr 1
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

private theorem channelOp_iterate_phi4 (i : Fin 3) :
    ∀ {s : ℕ}, 1 ≤ s → ∀ {p : Fin 3 → ℝ}, IsPositiveChamber p →
      ((channelOp i)^[s] phi4) p =
        (2 : ℝ) ^ (2 * s - 1) * ((s - 1).factorial : ℝ) / sigma p ^ s *
          ((delta (i + 2) p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta (i + 1) p)⁻¹ ^ s)
  | 0, hs, _, _ => (Nat.not_succ_le_zero 0 hs).elim
  | 1, _, p, hp => by
      simp only [Function.iterate_one, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, mul_one, pow_one]
      rw [channelOp_phi4 i hp]
      ring
  | k + 2, _, p, hp => by
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hev :
          (channelOp i)^[k + 1] phi4 =ᶠ[𝓝 p]
            fun q ↦
              ((2 : ℝ) ^ (2 * (k + 1) - 1) * (k.factorial : ℝ)) *
                ((sigma q)⁻¹ ^ (k + 1) *
                  ((delta (i + 2) q)⁻¹ ^ (k + 1) +
                    (-1 : ℝ) ^ (k + 1) * (delta (i + 1) q)⁻¹ ^ (k + 1))) := by
        filter_upwards [isOpen_positiveChamber.mem_nhds hp] with q hq
        have hih := channelOp_iterate_phi4 i hk1 hq
        simp only [Nat.add_sub_cancel] at hih
        rw [hih, div_eq_mul_inv, inv_pow]
        ring
      rw [Function.iterate_succ_apply', channelOp_congr_nhds hev i]
      have hdiff2 : DifferentiableAt ℝ (fun q ↦ (delta (i + 2) q)⁻¹ ^ (k + 1)) p :=
        ((differentiableAt_delta (i + 2) p).inv (hp.delta_ne_zero (i + 2))).pow (k + 1)
      have hdiff1 : DifferentiableAt ℝ (fun q ↦ (delta (i + 1) q)⁻¹ ^ (k + 1)) p :=
        ((differentiableAt_delta (i + 1) p).inv (hp.delta_ne_zero (i + 1))).pow (k + 1)
      have hdiff1c :
          DifferentiableAt ℝ (fun q ↦ (-1 : ℝ) ^ (k + 1) * (delta (i + 1) q)⁻¹ ^ (k + 1)) p :=
        hdiff1.const_mul _
      have hdiffSum :
          DifferentiableAt ℝ
            (fun q ↦
              (delta (i + 2) q)⁻¹ ^ (k + 1) +
                (-1 : ℝ) ^ (k + 1) * (delta (i + 1) q)⁻¹ ^ (k + 1)) p :=
        hdiff2.fun_add hdiff1c
      have hdiffSig : DifferentiableAt ℝ (fun q ↦ (sigma q)⁻¹ ^ (k + 1)) p :=
        ((differentiableAt_sigma p).inv hp.sigma_ne_zero).pow (k + 1)
      rw [channelOp_const_smul _ (hdiffSig.fun_mul hdiffSum) i,
        channelOp_mul_sigma_inv_pow hp.sigma_ne_zero hdiffSum i (k + 1),
        channelOp_add hdiff2 hdiff1c i,
        channelOp_const_smul _ hdiff1 i,
        channelOp_inv_delta_pow i (i + 2) (k + 1) (hp.delta_ne_zero (i + 2)),
        channelOp_inv_delta_pow i (i + 1) (k + 1) (hp.delta_ne_zero (i + 1)),
        delta_channelDir_self_add_two i, delta_channelDir_self_add_one i]
      have hpow2 : (2 : ℝ) ^ (2 * (k + 1) - 1) * (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (k + 2) - 1) := by
        rw [← pow_add]
        congr 1
      have hfac : (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hsig : (sigma p)⁻¹ ^ (k + 1) * (sigma p)⁻¹ = (sigma p ^ (k + 2))⁻¹ := by
        rw [inv_pow, ← mul_inv, ← pow_succ]
      simp only [Nat.cast_add, Nat.cast_one] at hfac ⊢
      calc
        ((2 : ℝ) ^ (2 * (k + 1) - 1) * (k.factorial : ℝ)) *
            ((sigma p)⁻¹ ^ (k + 1) *
              (-(((k : ℝ) + 1) * (2 / sigma p) * (-2)) * (delta (i + 2) p)⁻¹ ^ (k + 2) +
                (-1 : ℝ) ^ (k + 1) *
                  (-(((k : ℝ) + 1) * (2 / sigma p) * 2) * (delta (i + 1) p)⁻¹ ^ (k + 2))))
            = ((2 : ℝ) ^ (2 * (k + 1) - 1) * (2 : ℝ) ^ 2) *
                ((k.factorial : ℝ) * ((k : ℝ) + 1)) *
                ((sigma p)⁻¹ ^ (k + 1) * (sigma p)⁻¹) *
                ((delta (i + 2) p)⁻¹ ^ (k + 2) +
                  (-1 : ℝ) ^ (k + 2) * (delta (i + 1) p)⁻¹ ^ (k + 2)) := by
              rw [pow_succ (-1 : ℝ) (k + 1)]
              ring
        _ = (2 : ℝ) ^ (2 * (k + 2) - 1) * ((k + 1).factorial : ℝ) / sigma p ^ (k + 2) *
              ((delta (i + 2) p)⁻¹ ^ (k + 2) +
                (-1 : ℝ) ^ (k + 2) * (delta (i + 1) p)⁻¹ ^ (k + 2)) := by
            rw [hpow2, hfac, hsig, div_eq_mul_inv]

/-- Closed form for the `s`-th iterated `S`-channel derivative `D_S^s Φ_4` on the positive
chamber (`1 ≤ s`). -/
theorem channelOp_iterate_phi4_zero {s : ℕ} (hs : 1 ≤ s) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    ((channelOp 0)^[s] phi4) p =
      (2 : ℝ) ^ (2 * s - 1) * ((s - 1).factorial : ℝ) / sigma p ^ s *
        ((delta 2 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 1 p)⁻¹ ^ s) :=
  channelOp_iterate_phi4 0 hs hp

/-- Closed form for the `s`-th iterated `T`-channel derivative `D_T^s Φ_4` on the positive
chamber (`1 ≤ s`). -/
theorem channelOp_iterate_phi4_one {s : ℕ} (hs : 1 ≤ s) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    ((channelOp 1)^[s] phi4) p =
      (2 : ℝ) ^ (2 * s - 1) * ((s - 1).factorial : ℝ) / sigma p ^ s *
        ((delta 0 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 2 p)⁻¹ ^ s) :=
  channelOp_iterate_phi4 1 hs hp

/-- Closed form for the `s`-th iterated `U`-channel derivative `D_U^s Φ_4` on the positive
chamber (`1 ≤ s`). -/
theorem channelOp_iterate_phi4_two {s : ℕ} (hs : 1 ≤ s) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    ((channelOp 2)^[s] phi4) p =
      (2 : ℝ) ^ (2 * s - 1) * ((s - 1).factorial : ℝ) / sigma p ^ s *
        ((delta 1 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 0 p)⁻¹ ^ s) :=
  channelOp_iterate_phi4 2 hs hp

/-- Normalized spin-`s` kinematic numerator `n_i^(s) = ((s - 1)!)⁻¹ D_i^s Φ_4`. -/
def spinSNumerator (s : ℕ) (i : Fin 3) (p : Fin 3 → ℝ) : ℝ :=
  (((s - 1).factorial : ℝ))⁻¹ * ((channelOp i)^[s] phi4) p

/-- Definitional equation for `spinSNumerator`. -/
theorem spinSNumerator_def (s : ℕ) (i : Fin 3) (p : Fin 3 → ℝ) :
    spinSNumerator s i p = (((s - 1).factorial : ℝ))⁻¹ * ((channelOp i)^[s] phi4) p := by
  rw [spinSNumerator]

/-- Evaluation formula for `spinSNumerator`. -/
@[simp]
theorem spinSNumerator_apply (s : ℕ) (i : Fin 3) (p : Fin 3 → ℝ) :
    spinSNumerator s i p = (((s - 1).factorial : ℝ))⁻¹ * ((channelOp i)^[s] phi4) p :=
  spinSNumerator_def s i p

/-- Closed form of the `S`-channel spin-`s` kinematic numerator on the positive chamber. -/
theorem spinSNumerator_zero_eq {s : ℕ} (hs : 1 ≤ s) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    spinSNumerator s 0 p =
      (2 : ℝ) ^ (2 * s - 1) / sigma p ^ s *
        ((delta 2 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 1 p)⁻¹ ^ s) := by
  rw [spinSNumerator_def, channelOp_iterate_phi4_zero hs hp]
  have hfac : ((s - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (s - 1)
  field_simp

/-- Closed form of the `T`-channel spin-`s` kinematic numerator on the positive chamber. -/
theorem spinSNumerator_one_eq {s : ℕ} (hs : 1 ≤ s) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    spinSNumerator s 1 p =
      (2 : ℝ) ^ (2 * s - 1) / sigma p ^ s *
        ((delta 0 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 2 p)⁻¹ ^ s) := by
  rw [spinSNumerator_def, channelOp_iterate_phi4_one hs hp]
  have hfac : ((s - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (s - 1)
  field_simp

/-- Closed form of the `U`-channel spin-`s` kinematic numerator on the positive chamber. -/
theorem spinSNumerator_two_eq {s : ℕ} (hs : 1 ≤ s) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    spinSNumerator s 2 p =
      (2 : ℝ) ^ (2 * s - 1) / sigma p ^ s *
        ((delta 1 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 0 p)⁻¹ ^ s) := by
  rw [spinSNumerator_def, channelOp_iterate_phi4_two hs hp]
  have hfac : ((s - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (s - 1)
  field_simp

/-- Odd-spin kinematic Jacobi identity: `n_S^(2k+1) + n_T^(2k+1) + n_U^(2k+1) = 0`. -/
theorem odd_spin_kinJacobi (k : ℕ) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    spinSNumerator (2 * k + 1) 0 p + spinSNumerator (2 * k + 1) 1 p +
      spinSNumerator (2 * k + 1) 2 p = 0 := by
  have hs : 1 ≤ 2 * k + 1 := Nat.succ_le_succ (Nat.zero_le (2 * k))
  rw [spinSNumerator_zero_eq hs hp, spinSNumerator_one_eq hs hp, spinSNumerator_two_eq hs hp]
  have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow (by exact ⟨k, rfl⟩)
  rw [hneg]
  ring

/-- Closed form of the cyclic sum of even-spin (`s = 2k ≥ 2`) kinematic numerators. -/
theorem even_spin_sum_eq {k : ℕ} (hk : 1 ≤ k) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    spinSNumerator (2 * k) 0 p + spinSNumerator (2 * k) 1 p +
      spinSNumerator (2 * k) 2 p =
      (2 : ℝ) ^ (4 * k) / sigma p ^ (2 * k) *
        ((delta 0 p)⁻¹ ^ (2 * k) + (delta 1 p)⁻¹ ^ (2 * k) + (delta 2 p)⁻¹ ^ (2 * k)) := by
  have hs : 1 ≤ 2 * k := by omega
  rw [spinSNumerator_zero_eq hs hp, spinSNumerator_one_eq hs hp, spinSNumerator_two_eq hs hp]
  have hpos : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow (even_two_mul k)
  have hpow : 2 * (2 : ℝ) ^ (2 * (2 * k) - 1) = (2 : ℝ) ^ (4 * k) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpos]
  calc
    (2 : ℝ) ^ (2 * (2 * k) - 1) / sigma p ^ (2 * k) *
        ((delta 2 p)⁻¹ ^ (2 * k) + 1 * (delta 1 p)⁻¹ ^ (2 * k)) +
      (2 : ℝ) ^ (2 * (2 * k) - 1) / sigma p ^ (2 * k) *
        ((delta 0 p)⁻¹ ^ (2 * k) + 1 * (delta 2 p)⁻¹ ^ (2 * k)) +
      (2 : ℝ) ^ (2 * (2 * k) - 1) / sigma p ^ (2 * k) *
        ((delta 1 p)⁻¹ ^ (2 * k) + 1 * (delta 0 p)⁻¹ ^ (2 * k))
        = (2 * (2 : ℝ) ^ (2 * (2 * k) - 1)) / sigma p ^ (2 * k) *
            ((delta 0 p)⁻¹ ^ (2 * k) + (delta 1 p)⁻¹ ^ (2 * k) +
              (delta 2 p)⁻¹ ^ (2 * k)) := by ring
    _ = (2 : ℝ) ^ (4 * k) / sigma p ^ (2 * k) *
          ((delta 0 p)⁻¹ ^ (2 * k) + (delta 1 p)⁻¹ ^ (2 * k) +
            (delta 2 p)⁻¹ ^ (2 * k)) := by rw [hpow]

/-- Strict positivity of the even-spin (`s = 2k ≥ 2`) cyclic numerator sum on the positive
chamber, showing that no adjoint-type Jacobi identity holds for even spin. -/
theorem even_spin_sum_pos {k : ℕ} (hk : 1 ≤ k) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    0 < spinSNumerator (2 * k) 0 p + spinSNumerator (2 * k) 1 p +
      spinSNumerator (2 * k) 2 p := by
  rw [even_spin_sum_eq hk hp]
  have hσ := hp.sigma_pos
  have h0 := hp.delta_pos 0
  have h1 := hp.delta_pos 1
  have h2 := hp.delta_pos 2
  positivity

/-- BCFW exchange part of the spin-`s` four-point correlator
`F_4^(s) = H_4^(s) ∑_i n_i^(s) / S_i`. -/
def fourPointSpinS (s : ℕ) (H4_s : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  H4_s * ∑ i : Fin 3, spinSNumerator s i p / p i

/-- Definitional equation for `fourPointSpinS`. -/
theorem fourPointSpinS_def (s : ℕ) (H4_s : ℝ) (p : Fin 3 → ℝ) :
    fourPointSpinS s H4_s p = H4_s * ∑ i : Fin 3, spinSNumerator s i p / p i := by
  rw [fourPointSpinS]

/-- Evaluation formula for `fourPointSpinS`. -/
@[simp]
theorem fourPointSpinS_apply (s : ℕ) (H4_s : ℝ) (p : Fin 3 → ℝ) :
    fourPointSpinS s H4_s p = H4_s * ∑ i : Fin 3, spinSNumerator s i p / p i :=
  fourPointSpinS_def s H4_s p

/-- Explicit channel expansion of `fourPointSpinS` on the positive chamber (`1 ≤ s`). -/
theorem fourPointSpinS_eq {s : ℕ} (hs : 1 ≤ s) (H4_s : ℝ) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    fourPointSpinS s H4_s p =
      H4_s * ((2 : ℝ) ^ (2 * s - 1) / sigma p ^ s) *
        (((delta 2 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 1 p)⁻¹ ^ s) / p 0 +
          ((delta 0 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 2 p)⁻¹ ^ s) / p 1 +
          ((delta 1 p)⁻¹ ^ s + (-1 : ℝ) ^ s * (delta 0 p)⁻¹ ^ s) / p 2) := by
  rw [fourPointSpinS_def, Fin.sum_univ_three, spinSNumerator_zero_eq hs hp,
    spinSNumerator_one_eq hs hp, spinSNumerator_two_eq hs hp]
  ring

end SpinSFourPoint

/-! ### Section 8: Connection to the BCFW Bridge -/

section BCFWBridge

/-- Grassmannian `|1,3⟩` BCFW bridge shift on `(S, T, U)`: `(S - z q, T + z q, U)`. -/
def bcfwShift13 (p : Fin 3 → ℝ) (q z : ℝ) : Fin 3 → ℝ :=
  ![p 0 - z * q, p 1 + z * q, p 2]

/-- Definitional equation for `bcfwShift13`. -/
theorem bcfwShift13_def (p : Fin 3 → ℝ) (q z : ℝ) :
    bcfwShift13 p q z = ![p 0 - z * q, p 1 + z * q, p 2] := by
  rw [bcfwShift13]

/-- First component of `bcfwShift13`. -/
@[simp]
theorem bcfwShift13_zero (p : Fin 3 → ℝ) (q z : ℝ) : bcfwShift13 p q z 0 = p 0 - z * q := by
  rw [bcfwShift13_def]; rfl

/-- Second component of `bcfwShift13`. -/
@[simp]
theorem bcfwShift13_one (p : Fin 3 → ℝ) (q z : ℝ) : bcfwShift13 p q z 1 = p 1 + z * q := by
  rw [bcfwShift13_def]; rfl

/-- Third component of `bcfwShift13`. -/
@[simp]
theorem bcfwShift13_two (p : Fin 3 → ℝ) (q z : ℝ) : bcfwShift13 p q z 2 = p 2 := by
  rw [bcfwShift13_def]; rfl

/-- Relationship between `bcfwShift13` and the `U`-channel direction `channelDir 2`. -/
theorem bcfwShift13_eq_add_smul (p : Fin 3 → ℝ) (q z : ℝ) :
    bcfwShift13 p q z = p + (z * q) • channelDir 2 := by
  ext i
  fin_cases i <;> simp [sub_eq_add_neg]

/-- Skew-symmetric matrix congruence realizing the Grassmannian `|1,3⟩` BCFW bridge. -/
def bcfwMatrixShift13 (c : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, z, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  u * c * uᵀ

/-- Definitional equation for `bcfwMatrixShift13`. -/
theorem bcfwMatrixShift13_def (c : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) :
    bcfwMatrixShift13 c z =
      Matrix.of ![![1, 0, z, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] * c *
        (Matrix.of ![![1, 0, z, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])ᵀ := by
  rw [bcfwMatrixShift13]

/-- `bcfwMatrixShift13` preserves skew-symmetry. -/
theorem bcfwMatrixShift13_skew {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : cᵀ = -c) (z : ℝ) :
    (bcfwMatrixShift13 c z)ᵀ = -bcfwMatrixShift13 c z := by
  rw [bcfwMatrixShift13_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hc,
    Matrix.mul_neg, Matrix.neg_mul]

/-- Under `bcfwMatrixShift13`, `mandelstamFromSkew` undergoes `bcfwShift13` with
`q = c 1 2 * c 2 3` (i.e. `c_{23} c_{34}`). -/
theorem bcfwShift13_skew {c : Matrix (Fin 4) (Fin 4) ℝ} (hc : cᵀ = -c) (z : ℝ) :
    mandelstamFromSkew (bcfwMatrixShift13 c z) =
      bcfwShift13 (mandelstamFromSkew c) (c 1 2 * c 2 3) z := by
  have h21 : c 2 1 = -c 1 2 := by
    have h := congr_fun (congr_fun hc 1) 2
    simpa using h
  have h22 : c 2 2 = 0 := by
    have h := congr_fun (congr_fun hc 2) 2
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  rw [mandelstamFromSkew_def, bcfwShift13_def, bcfwMatrixShift13_def]
  ext i
  fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, h21, h22] <;>
    ring

/-- The `|1,3⟩` BCFW shift preserves `sigma`. -/
@[simp]
theorem sigma_bcfwShift13 (p : Fin 3 → ℝ) (q z : ℝ) :
    sigma (bcfwShift13 p q z) = sigma p := by
  simp only [sigma_def, bcfwShift13_zero, bcfwShift13_one, bcfwShift13_two]
  ring

/-- Deformed `Δ_S` under the `|1,3⟩` BCFW shift: `Δ_S + 2 q z`. -/
theorem delta_bcfwShift13_zero (p : Fin 3 → ℝ) (q z : ℝ) :
    delta 0 (bcfwShift13 p q z) = delta 0 p + 2 * q * z := by
  simp only [delta_zero, bcfwShift13_zero, bcfwShift13_one, bcfwShift13_two]
  ring

/-- Deformed `Δ_T` under the `|1,3⟩` BCFW shift: `Δ_T - 2 q z`. -/
theorem delta_bcfwShift13_one (p : Fin 3 → ℝ) (q z : ℝ) :
    delta 1 (bcfwShift13 p q z) = delta 1 p - 2 * q * z := by
  simp only [delta_one, bcfwShift13_zero, bcfwShift13_one, bcfwShift13_two]
  ring

/-- Deformed `Δ_U` under the `|1,3⟩` BCFW shift: `Δ_U`. -/
theorem delta_bcfwShift13_two (p : Fin 3 → ℝ) (q z : ℝ) :
    delta 2 (bcfwShift13 p q z) = delta 2 p := by
  simp only [delta_two, bcfwShift13_zero, bcfwShift13_one, bcfwShift13_two]
  ring

/-- BCFW-deformed generating potential `Φ̂_4(z)`. -/
def phi4Hat (p : Fin 3 → ℝ) (q z : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Real.log (sigma p ^ 3 / ((delta 0 p + 2 * q * z) * (delta 1 p - 2 * q * z) * delta 2 p))

/-- Definitional equation for `phi4Hat`. -/
theorem phi4Hat_def (p : Fin 3 → ℝ) (q z : ℝ) :
    phi4Hat p q z =
      (1 / 2 : ℝ) *
        Real.log
          (sigma p ^ 3 / ((delta 0 p + 2 * q * z) * (delta 1 p - 2 * q * z) * delta 2 p)) := by
  rw [phi4Hat]

/-- `phi4Hat p q z` equals `phi4 (bcfwShift13 p q z)`. -/
theorem phi4Hat_eq_phi4_bcfwShift13 (p : Fin 3 → ℝ) (q z : ℝ) :
    phi4Hat p q z = phi4 (bcfwShift13 p q z) := by
  rw [phi4Hat_def, phi4_def, sigma_bcfwShift13, delta_bcfwShift13_zero,
    delta_bcfwShift13_one, delta_bcfwShift13_two]

/-- At `z = 0`, `phi4Hat p q 0 = phi4 p`. -/
@[simp]
theorem phi4Hat_zero (p : Fin 3 → ℝ) (q : ℝ) : phi4Hat p q 0 = phi4 p := by
  rw [phi4Hat_def, phi4_def]
  simp

/-- Explicit positive radius around `0` on which `bcfwShift13 p q z` remains in the positive
chamber. -/
def bcfwShiftRadius (p : Fin 3 → ℝ) (q : ℝ) : ℝ :=
  min (delta 0 p) (delta 1 p) / (2 * (|q| + 1))

/-- Definitional equation for `bcfwShiftRadius`. -/
theorem bcfwShiftRadius_def (p : Fin 3 → ℝ) (q : ℝ) :
    bcfwShiftRadius p q = min (delta 0 p) (delta 1 p) / (2 * (|q| + 1)) := by
  rw [bcfwShiftRadius]

/-- Positivity of `bcfwShiftRadius` on the positive chamber. -/
theorem bcfwShiftRadius_pos {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    0 < bcfwShiftRadius p q := by
  rw [bcfwShiftRadius_def]
  have h0 := hp.delta_pos 0
  have h1 := hp.delta_pos 1
  positivity

/-- For `|z| < bcfwShiftRadius p q`, the shifted point `bcfwShift13 p q z` stays inside the
positive chamber. -/
theorem isPositiveChamber_bcfwShift13_of_bound {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    {q z : ℝ} (hz : |z| < bcfwShiftRadius p q) :
    IsPositiveChamber (bcfwShift13 p q z) := by
  have hden : 0 < 2 * (|q| + 1) := by positivity
  rw [bcfwShiftRadius_def, lt_div_iff₀ hden] at hz
  have hq : |2 * q * z| < min (delta 0 p) (delta 1 p) := by
    have hle : |2 * q * z| ≤ 2 * (|q| + 1) * |z| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg z]
    linarith
  have habs0 : |2 * q * z| < delta 0 p := lt_of_lt_of_le hq (min_le_left _ _)
  have habs1 : |2 * q * z| < delta 1 p := lt_of_lt_of_le hq (min_le_right _ _)
  have h0_lt : -(delta 0 p) < 2 * q * z := (abs_lt.mp habs0).1
  have h1_lt : 2 * q * z < delta 1 p := (abs_lt.mp habs1).2
  rw [isPositiveChamber_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [sigma_bcfwShift13]; exact hp.sigma_pos
  · fin_cases i <;> dsimp
    · rw [delta_bcfwShift13_zero]; linarith
    · rw [delta_bcfwShift13_one]; linarith
    · rw [delta_bcfwShift13_two]; exact hp.delta_pos 2

/-- `phi4Hat p q` is `C^n` on `Metric.ball 0 (bcfwShiftRadius p q)`. -/
theorem contDiffOn_phi4Hat_ball {n : WithTop ℕ∞} {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (q : ℝ) :
    ContDiffOn ℝ n (phi4Hat p q) (Metric.ball 0 (bcfwShiftRadius p q)) := by
  have hmap :
      ContDiff ℝ n (fun z : ℝ ↦ p + (z * q) • channelDir 2) :=
    contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
  have hcomp :
      ContDiffOn ℝ n (fun z ↦ phi4 (p + (z * q) • channelDir 2))
        (Metric.ball 0 (bcfwShiftRadius p q)) := by
    refine contDiffOn_phi4.comp hmap.contDiffOn fun z hz ↦ ?_
    rw [← bcfwShift13_eq_add_smul]
    exact isPositiveChamber_bcfwShift13_of_bound hp (by simpa [Real.dist_eq] using hz)
  refine hcomp.congr fun z _ ↦ ?_
  rw [phi4Hat_eq_phi4_bcfwShift13, bcfwShift13_eq_add_smul]

/-- `phi4Hat p q` is `C^n` at `0` whenever `IsPositiveChamber p`. -/
theorem contDiffAt_phi4Hat_zero {n : WithTop ℕ∞} {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (q : ℝ) :
    ContDiffAt ℝ n (phi4Hat p q) 0 :=
  (contDiffOn_phi4Hat_ball hp q).contDiffAt
    (Metric.ball_mem_nhds 0 (bcfwShiftRadius_pos hp q))

private theorem contDiffOn_channelOp {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f {p : Fin 3 → ℝ | IsPositiveChamber p})
    (i : Fin 3) :
    ContDiffOn ℝ (⊤ : WithTop ℕ∞) (channelOp i f) {p : Fin 3 → ℝ | IsPositiveChamber p} := by
  have hsig :
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) sigma {p : Fin 3 → ℝ | IsPositiveChamber p} :=
    sigmaCLM.contDiff.contDiffOn.congr fun q _ ↦ (sigmaCLM_apply q).symm
  have hσ : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p ↦ (2 : ℝ) / sigma p)
      {p : Fin 3 → ℝ | IsPositiveChamber p} :=
    contDiffOn_const.div hsig fun _ hp ↦ hp.sigma_ne_zero
  have hfd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun p ↦ fderiv ℝ f p (channelDir i))
      {p : Fin 3 → ℝ | IsPositiveChamber p} :=
    (hf.fderiv_of_isOpen isOpen_positiveChamber le_top).clm_apply contDiffOn_const
  refine (hσ.mul hfd).congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (isOpen_positiveChamber.mem_nhds hp)).differentiableAt (by simp)
  exact channelOp_eq_fderiv hdiff i

private theorem iteratedDeriv_channelDir_zero (i : Fin 3) (q : ℝ) :
    ∀ (s : ℕ) {f : (Fin 3 → ℝ) → ℝ},
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) f {r : Fin 3 → ℝ | IsPositiveChamber r} →
      ∀ {p : Fin 3 → ℝ}, IsPositiveChamber p →
        iteratedDeriv s (fun z ↦ f (p + (z * q) • channelDir i)) 0 =
          (sigma p * q / 2) ^ s * ((channelOp i)^[s] f) p
  | 0, f, _, p, _ => by
      simp [iteratedDeriv_zero]
  | s + 1, f, hf, p, hp => by
      have hmap : Continuous (fun z : ℝ ↦ p + (z * q) • channelDir i) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have hnhds : ∀ᶠ z in 𝓝 (0 : ℝ), IsPositiveChamber (p + (z * q) • channelDir i) := by
        have hopen : IsOpen {z : ℝ | IsPositiveChamber (p + (z * q) • channelDir i)} :=
          isOpen_positiveChamber.preimage hmap
        refine hopen.mem_nhds ?_
        simpa using hp
      have hderiv :
          deriv (fun z ↦ f (p + (z * q) • channelDir i)) =ᶠ[𝓝 (0 : ℝ)]
            fun z ↦ (sigma p * q / 2) * (channelOp i f) (p + (z * q) • channelDir i) := by
        filter_upwards [hnhds] with z hz
        have hdiff : DifferentiableAt ℝ f (p + (z * q) • channelDir i) :=
          (hf.contDiffAt (isOpen_positiveChamber.mem_nhds hz)).differentiableAt (by simp)
        have hline :
            HasDerivAt (fun w : ℝ ↦ p + (w * q) • channelDir i) (q • channelDir i) z := by
          have hw : HasDerivAt (fun w : ℝ ↦ w * q) q z := by
            simpa using (hasDerivAt_id z).mul_const q
          simpa using (hw.smul_const (channelDir i)).const_add p
        have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt z hline
        change HasDerivAt (fun w : ℝ ↦ f (p + (w * q) • channelDir i)) _ z at hcomp
        rw [hcomp.deriv, map_smul, smul_eq_mul, channelOp_eq_fderiv hdiff i]
        have hσz : sigma (p + (z * q) • channelDir i) = sigma p := by
          simp only [sigma_add, sigma_smul, channelDir_sigma, mul_zero, add_zero]
        have hσne := hz.sigma_ne_zero
        rw [hσz] at hσne ⊢
        field_simp
      rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq s, iteratedDeriv_const_mul_field,
        iteratedDeriv_channelDir_zero i q s (contDiffOn_channelOp hf i) hp,
        Function.iterate_succ_apply, pow_succ']
      ring

/-- All-order BCFW bridge derivative formula at `z = 0`:
`(d^s / dz^s) Φ̂_4(0) = (Σ q / 2)^s D_U^s Φ_4`. -/
theorem iteratedDeriv_phi4Hat_zero (s : ℕ) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (q : ℝ) :
    iteratedDeriv s (phi4Hat p q) 0 = (sigma p * q / 2) ^ s * ((channelOp 2)^[s] phi4) p := by
  have heq : phi4Hat p q = fun z ↦ phi4 (p + (z * q) • channelDir 2) := by
    ext z
    rw [phi4Hat_eq_phi4_bcfwShift13, bcfwShift13_eq_add_smul]
  rw [heq]
  exact iteratedDeriv_channelDir_zero 2 q s contDiffOn_phi4 hp

/-- First-order BCFW derivative specialization (`s = 1`) producing `n_U`. -/
theorem iteratedDeriv_one_phi4Hat_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    iteratedDeriv 1 (phi4Hat p q) 0 = (sigma p * q / 2) * channelOp 2 phi4 p := by
  simpa using iteratedDeriv_phi4Hat_zero 1 hp q

/-- Second-order BCFW derivative specialization (`s = 2`) producing `D_U^2 Φ_4`. -/
theorem iteratedDeriv_two_phi4Hat_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    iteratedDeriv 2 (phi4Hat p q) 0 = (sigma p * q / 2) ^ 2 * ((channelOp 2)^[2] phi4) p := by
  simpa using iteratedDeriv_phi4Hat_zero 2 hp q

/-- Explicit `s = 1` formula in terms of shifted-energy divisors. -/
theorem iteratedDeriv_one_phi4Hat_zero_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    iteratedDeriv 1 (phi4Hat p q) 0 = q * ((delta 1 p)⁻¹ - (delta 0 p)⁻¹) := by
  rw [iteratedDeriv_one_phi4Hat_zero hp q]
  change (sigma p * q / 2) * ((channelOp 2)^[1] phi4) p = _
  rw [channelOp_iterate_phi4_two le_rfl hp]
  have hσ := hp.sigma_ne_zero
  norm_num
  field_simp
  ring

/-- Explicit `s = 2` formula in terms of shifted-energy divisors. -/
theorem iteratedDeriv_two_phi4Hat_zero_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    iteratedDeriv 2 (phi4Hat p q) 0 = 2 * q ^ 2 * ((delta 1 p)⁻¹ ^ 2 + (delta 0 p)⁻¹ ^ 2) := by
  rw [iteratedDeriv_two_phi4Hat_zero hp q, channelOp_iterate_phi4_two (by decide) hp]
  have hσ := hp.sigma_ne_zero
  norm_num
  field_simp
  ring

/-- All-order Taylor expansion of `phi4Hat p q` around `z = 0` via `taylor_isLittleO`. -/
theorem phi4Hat_taylor_isLittleO (N : ℕ) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    (fun z ↦
      phi4Hat p q z -
        (phi4 p +
          ∑ s ∈ Finset.Icc 1 N,
            (s.factorial : ℝ)⁻¹ * (sigma p * q / 2) ^ s *
              ((channelOp 2)^[s] phi4) p * z ^ s)) =o[𝓝 0]
      (fun z ↦ z ^ N) := by
  set r := bcfwShiftRadius p q
  have hr : 0 < r := bcfwShiftRadius_pos hp q
  have hball : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
  have htay :=
    taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr)
      (contDiffOn_phi4Hat_ball (n := (N : WithTop ℕ∞)) hp q)
  rw [nhdsWithin_eq_nhds.mpr hball] at htay
  have heval :
      ∀ z : ℝ,
        taylorWithinEval (phi4Hat p q) N (Metric.ball 0 r) 0 z =
          phi4 p +
            ∑ s ∈ Finset.Icc 1 N,
              (s.factorial : ℝ)⁻¹ * (sigma p * q / 2) ^ s *
                ((channelOp 2)^[s] phi4) p * z ^ s := by
    intro z
    rw [taylor_within_apply, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N)]
    have h0 :
        (((0 : ℕ).factorial : ℝ)⁻¹ * (z - 0) ^ 0) •
            iteratedDerivWithin 0 (phi4Hat p q) (Metric.ball 0 r) 0 =
          phi4 p := by
      simp [iteratedDerivWithin_zero]
    have htail :
        ∑ s ∈ Finset.Ico 1 (N + 1),
            ((s.factorial : ℝ)⁻¹ * (z - 0) ^ s) •
              iteratedDerivWithin s (phi4Hat p q) (Metric.ball 0 r) 0 =
          ∑ s ∈ Finset.Icc 1 N,
            (s.factorial : ℝ)⁻¹ * (sigma p * q / 2) ^ s *
              ((channelOp 2)^[s] phi4) p * z ^ s := by
      rw [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext k; simp]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr),
        iteratedDeriv_phi4Hat_zero s hp q, sub_zero, smul_eq_mul]
      ring
    rw [h0, htail]
  simpa only [heval, sub_zero] using htay

/-- Order-2 Taylor corollary for `phi4Hat p q` around `z = 0`. -/
theorem phi4Hat_taylor_order2_isLittleO {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    (fun z ↦
      phi4Hat p q z -
        (phi4 p + z * (sigma p * q / 2) * channelOp 2 phi4 p +
          z ^ 2 / 2 * (sigma p * q / 2) ^ 2 * ((channelOp 2)^[2] phi4) p)) =o[𝓝 0]
      (fun z ↦ z ^ 2) := by
  have h := phi4Hat_taylor_isLittleO 2 hp q
  have hsum :
      ∀ z : ℝ,
        phi4 p +
            ∑ s ∈ Finset.Icc 1 2,
              (s.factorial : ℝ)⁻¹ * (sigma p * q / 2) ^ s *
                ((channelOp 2)^[s] phi4) p * z ^ s =
          phi4 p + z * (sigma p * q / 2) * channelOp 2 phi4 p +
            z ^ 2 / 2 * (sigma p * q / 2) ^ 2 * ((channelOp 2)^[2] phi4) p := by
    intro z
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
    ring
  simpa only [hsum] using h

/-- `O(z^3)` remainder form of the second-order BCFW Taylor expansion. -/
theorem phi4Hat_taylor_order2_isBigO {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (q : ℝ) :
    (fun z ↦
      phi4Hat p q z -
        (phi4 p + z * (sigma p * q / 2) * channelOp 2 phi4 p +
          z ^ 2 / 2 * (sigma p * q / 2) ^ 2 * ((channelOp 2)^[2] phi4) p)) =O[𝓝 0]
      (fun z ↦ z ^ 3) := by
  have h3 := (phi4Hat_taylor_isLittleO 3 hp q).isBigO
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hcubic :
      (fun z : ℝ ↦
        (Nat.factorial 3 : ℝ)⁻¹ * (sigma p * q / 2) ^ 3 *
          ((channelOp 2)^[3] phi4) p * z ^ 3) =O[𝓝 0]
        (fun z ↦ z ^ 3) :=
    (Asymptotics.isBigO_refl (fun z : ℝ ↦ z ^ 3) (𝓝 0)).const_mul_left _
  have hadd := h3.add hcubic
  have hid :
      ∀ z : ℝ,
        (phi4Hat p q z -
            (phi4 p +
              ∑ s ∈ Finset.Icc 1 3,
                (s.factorial : ℝ)⁻¹ * (sigma p * q / 2) ^ s *
                  ((channelOp 2)^[s] phi4) p * z ^ s)) +
          (Nat.factorial 3 : ℝ)⁻¹ * (sigma p * q / 2) ^ 3 *
            ((channelOp 2)^[3] phi4) p * z ^ 3 =
          phi4Hat p q z -
            (phi4 p + z * (sigma p * q / 2) * channelOp 2 phi4 p +
              z ^ 2 / 2 * (sigma p * q / 2) ^ 2 * ((channelOp 2)^[2] phi4) p) := by
    intro z
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [Nat.factorial]
    ring
  simpa only [hid] using hadd

/-- Cyclic `|1,4⟩` BCFW bridge shift `(S + z q, T, U - z q)`. -/
def bcfwShift14 (p : Fin 3 → ℝ) (q z : ℝ) : Fin 3 → ℝ :=
  ![p 0 + z * q, p 1, p 2 - z * q]

/-- Definitional equation for `bcfwShift14`. -/
theorem bcfwShift14_def (p : Fin 3 → ℝ) (q z : ℝ) :
    bcfwShift14 p q z = ![p 0 + z * q, p 1, p 2 - z * q] := by
  rw [bcfwShift14]

/-- Evaluation components of `bcfwShift14`. -/
@[simp]
theorem bcfwShift14_apply (p : Fin 3 → ℝ) (q z : ℝ) (i : Fin 3) :
    bcfwShift14 p q z i = ![p 0 + z * q, p 1, p 2 - z * q] i := by
  rw [bcfwShift14_def]

/-- Cyclic `|1,2⟩` BCFW bridge shift `(S, T - z q, U + z q)`. -/
def bcfwShift12 (p : Fin 3 → ℝ) (q z : ℝ) : Fin 3 → ℝ :=
  ![p 0, p 1 - z * q, p 2 + z * q]

/-- Definitional equation for `bcfwShift12`. -/
theorem bcfwShift12_def (p : Fin 3 → ℝ) (q z : ℝ) :
    bcfwShift12 p q z = ![p 0, p 1 - z * q, p 2 + z * q] := by
  rw [bcfwShift12]

/-- Evaluation components of `bcfwShift12`. -/
@[simp]
theorem bcfwShift12_apply (p : Fin 3 → ℝ) (q z : ℝ) (i : Fin 3) :
    bcfwShift12 p q z i = ![p 0, p 1 - z * q, p 2 + z * q] i := by
  rw [bcfwShift12_def]

/-- All-order `|1,4⟩` BCFW derivative formula reproducing `D_T^s Φ_4`. -/
theorem iteratedDeriv_phi4_bcfwShift14_zero (s : ℕ) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (q : ℝ) :
    iteratedDeriv s (fun z ↦ phi4 (bcfwShift14 p q z)) 0 =
      (sigma p * q / 2) ^ s * ((channelOp 1)^[s] phi4) p := by
  have heq : (fun z ↦ bcfwShift14 p q z) = fun z ↦ p + (z * q) • channelDir 1 := by
    ext z i
    fin_cases i <;> simp [sub_eq_add_neg]
  simp_rw [heq]
  exact iteratedDeriv_channelDir_zero 1 q s contDiffOn_phi4 hp

/-- All-order `|1,2⟩` BCFW derivative formula reproducing `D_S^s Φ_4`. -/
theorem iteratedDeriv_phi4_bcfwShift12_zero (s : ℕ) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (q : ℝ) :
    iteratedDeriv s (fun z ↦ phi4 (bcfwShift12 p q z)) 0 =
      (sigma p * q / 2) ^ s * ((channelOp 0)^[s] phi4) p := by
  have heq : (fun z ↦ bcfwShift12 p q z) = fun z ↦ p + (z * q) • channelDir 0 := by
    ext z i
    fin_cases i <;> simp [sub_eq_add_neg]
  simp_rw [heq]
  exact iteratedDeriv_channelDir_zero 0 q s contDiffOn_phi4 hp

end BCFWBridge

/-! ### Section 9: Boundary Associahedron Residue and `d log` Identity -/

section AssociahedronAndDLog

/-- Four-point associahedron boundary coordinate `x = S / (S + T)` along `Δ_U = 0`. -/
def associahedronCoord (S T : ℝ) : ℝ :=
  S / (S + T)

/-- Definitional equation for `associahedronCoord`. -/
theorem associahedronCoord_def (S T : ℝ) : associahedronCoord S T = S / (S + T) := by
  rw [associahedronCoord]

/-- Evaluation formula for `associahedronCoord`. -/
@[simp]
theorem associahedronCoord_apply (S T : ℝ) : associahedronCoord S T = S / (S + T) :=
  associahedronCoord_def S T

/-- Complement coordinate `1 - x = T / (S + T)` whenever `S + T ≠ 0`. -/
theorem one_sub_associahedronCoord {S T : ℝ} (hST : S + T ≠ 0) :
    1 - associahedronCoord S T = T / (S + T) := by
  rw [associahedronCoord_def]
  field_simp
  ring

/-- On the open edge `S > 0, T > 0`, `associahedronCoord S T ∈ (0, 1)`. -/
theorem associahedronCoord_mem_Ioo {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    associahedronCoord S T ∈ Ioo (0 : ℝ) 1 := by
  rw [associahedronCoord_def, mem_Ioo]
  refine ⟨div_pos hS (add_pos hS hT), ?_⟩
  rw [div_lt_one (add_pos hS hT)]
  linarith

/-- Endpoint `x = 0` corresponds to `S = 0`. -/
theorem associahedronCoord_eq_zero_iff {S T : ℝ} (hST : S + T ≠ 0) :
    associahedronCoord S T = 0 ↔ S = 0 := by
  rw [associahedronCoord_def, div_eq_zero_iff, or_iff_left hST]

/-- Endpoint `x = 1` corresponds to `T = 0`. -/
theorem associahedronCoord_eq_one_iff {S T : ℝ} (hST : S + T ≠ 0) :
    associahedronCoord S T = 1 ↔ T = 0 := by
  rw [associahedronCoord_def, div_eq_one_iff_eq hST]
  constructor <;> intro h <;> linarith

/-- Barycentric `S~` coordinate at `U = S + T` equals `1 - associahedronCoord S T`. -/
theorem barycentricFun_boundary_zero {S T : ℝ} (hST : S + T ≠ 0) :
    barycentricFun ![S, T, S + T] 0 = 1 - associahedronCoord S T := by
  rw [barycentricFun_apply, one_sub_associahedronCoord hST, sigma_def, delta_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- Barycentric `T~` coordinate at the boundary `U = S + T` equals `associahedronCoord S T`. -/
theorem barycentricFun_boundary_one {S T : ℝ} (hST : S + T ≠ 0) :
    barycentricFun ![S, T, S + T] 1 = associahedronCoord S T := by
  rw [barycentricFun_apply, associahedronCoord_def, sigma_def, delta_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- Barycentric `U~` coordinate at the boundary `U = S + T` vanishes (`Δ_U = 0`). -/
theorem barycentricFun_boundary_two (S T : ℝ) :
    barycentricFun ![S, T, S + T] 2 = 0 := by
  rw [barycentricFun_apply, delta_two]
  simp

/-- Collar chart `((1 - u) * (1 - x), (1 - u) * x)` mapping `(0, 1)^2` into `openTriangle2D`,
with `U~ = u` and boundary limit `u = 0` at `(1 - x, x)`. -/
def phiAssociahedron (xu : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - xu.2) * (1 - xu.1), (1 - xu.2) * xu.1)

/-- Definitional equation for `phiAssociahedron`. -/
theorem phiAssociahedron_def (xu : ℝ × ℝ) :
    phiAssociahedron xu = ((1 - xu.2) * (1 - xu.1), (1 - xu.2) * xu.1) := by
  rw [phiAssociahedron]

/-- Evaluation components of `phiAssociahedron`. -/
@[simp]
theorem phiAssociahedron_apply (x u : ℝ) :
    phiAssociahedron (x, u) = ((1 - u) * (1 - x), (1 - u) * x) :=
  phiAssociahedron_def (x, u)

/-- For `x, u ∈ (0, 1)`, `phiAssociahedron (x, u)` lies in `openTriangle2D`. -/
theorem phiAssociahedron_mem_openTriangle2D {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    phiAssociahedron (x, u) ∈ openTriangle2D := by
  rw [mem_openTriangle2D, phiAssociahedron_apply]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  refine ⟨mul_pos hu1 hx1, mul_pos hu1 hx0, ?_⟩
  linarith

private theorem hasFDerivAt_phiAssociahedron (x u : ℝ) :
    HasFDerivAt phiAssociahedron
      (ContinuousLinearMap.prod
        (-(1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ - (1 - x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ - x • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x, u) := by
  have ha :
      HasFDerivAt (fun xu : ℝ × ℝ ↦ 1 - xu.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (x, u) := by
    have h := (hasFDerivAt_const (1 : ℝ) (x, u)).sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hf :
        ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) =
          fun xu : ℝ × ℝ ↦ 1 - xu.2 := rfl
    have hder : 0 - ContinuousLinearMap.snd ℝ ℝ ℝ = -ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp
    rwa [hf, hder] at h
  have hb :
      HasFDerivAt (fun xu : ℝ × ℝ ↦ 1 - xu.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) (x, u) := by
    have h := (hasFDerivAt_const (1 : ℝ) (x, u)).sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hf :
        ((fun _ : ℝ × ℝ ↦ (1 : ℝ)) - ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          fun xu : ℝ × ℝ ↦ 1 - xu.1 := rfl
    have hder : 0 - ContinuousLinearMap.fst ℝ ℝ ℝ = -ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp
    rwa [hf, hder] at h
  have h1 :
      HasFDerivAt (fun xu : ℝ × ℝ ↦ (1 - xu.2) * (1 - xu.1))
        (-(1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ - (1 - x) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x, u) := by
    have hmul := ha.fun_mul hb
    have hder :
        (1 - (x, u).2) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) +
            (1 - (x, u).1) • (-ContinuousLinearMap.snd ℝ ℝ ℝ) =
          -(1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (1 - x) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp; ring
    rwa [hder] at hmul
  have h2 :
      HasFDerivAt (fun xu : ℝ × ℝ ↦ (1 - xu.2) * xu.1)
        ((1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ - x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x, u) := by
    have hmul := ha.fun_mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hf :
        (fun i : ℝ × ℝ ↦ (1 - i.2) * (ContinuousLinearMap.fst ℝ ℝ ℝ) i) =
          fun xu : ℝ × ℝ ↦ (1 - xu.2) * xu.1 := rfl
    have hder :
        (1 - (x, u).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, u) • (-ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (1 - u) • ContinuousLinearMap.fst ℝ ℝ ℝ - x • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; intro v; simp; ring
    rwa [hf, hder] at hmul
  exact (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall phiAssociahedron_def)

/-- Pullback of `omega4` along `phiAssociahedron` on `(0, 1)^2`:
`phiAssociahedron^* Ω_4 = ((1 - u)⁻¹ * (x (1 - x))⁻¹ * u⁻¹) • (dx ∧ du)`. -/
theorem pullback_omega4_phiAssociahedron {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (omega4 (phiAssociahedron (x, u))).compContinuousLinearMap
        (fderiv ℝ phiAssociahedron (x, u)) =
      ((1 - u)⁻¹ * (x * (1 - x))⁻¹ * u⁻¹) •
        ((Prod.realPlaneDx (x, u)).wedge (Prod.realPlaneDy (x, u))) := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hfd := (hasFDerivAt_phiAssociahedron x u).fderiv
  rw [hv, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.wedge_apply_one_one,
    Prod.realPlaneDx_apply, Prod.realPlaneDx_apply,
    Prod.realPlaneDy_apply, Prod.realPlaneDy_apply]
  have hcomp :
      (⇑(fderiv ℝ phiAssociahedron (x, u)) ∘ ![v 0, v 1]) =
        ![fderiv ℝ phiAssociahedron (x, u) (v 0), fderiv ℝ phiAssociahedron (x, u) (v 1)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hcomp, omega4_apply, phiAssociahedron_apply, hfd]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Matrix.cons_val_zero, smul_eq_mul]
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hden :
      (1 - u) * (1 - x) * ((1 - u) * x) * (1 - (1 - u) * (1 - x) - (1 - u) * x) =
        (1 - u) ^ 2 * x * (1 - x) * u := by ring
  have hnum :
      (-(1 - u) * (v 0).1 - (1 - x) * (v 0).2) * ((1 - u) * (v 1).1 - x * (v 1).2) -
          (-(1 - u) * (v 1).1 - (1 - x) * (v 1).2) * ((1 - u) * (v 0).1 - x * (v 0).2) =
        (1 - u) * ((v 0).1 * (v 1).2 - (v 1).1 * (v 0).2) := by ring
  rw [hden, hnum]
  field_simp

/-- Canonical 1-form `(x (1 - x))⁻¹ dx` on the four-point associahedron. -/
def associahedronForm (x : ℝ) : ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  (x * (1 - x))⁻¹ •
    ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

/-- Definitional equation for `associahedronForm`. -/
theorem associahedronForm_def (x : ℝ) :
    associahedronForm x =
      (x * (1 - x))⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ ℝ) := by
  rw [associahedronForm]

/-- Evaluation of `associahedronForm` on a 1-tuple of tangent vectors. -/
@[simp]
theorem associahedronForm_apply (x : ℝ) (v : Fin 1 → ℝ) :
    associahedronForm x v = (x * (1 - x))⁻¹ * v 0 := by
  rw [associahedronForm_def]
  simp [smul_eq_mul]

/-- Residue-contraction limit along `u = 0`: multiplying the pullback of `omega4` evaluated on
`![(v, 0), (0, 1)]` by `u` tends to `associahedronForm x ![v]` as `u → 0` in `(0, 1)`. -/
theorem tendsto_residue_pullback_omega4_phiAssociahedron {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (v : ℝ) :
    Tendsto
      (fun u : ℝ ↦
        u * ((omega4 (phiAssociahedron (x, u))).compContinuousLinearMap
          (fderiv ℝ phiAssociahedron (x, u)) ![((v, 0) : ℝ × ℝ), (0, 1)]))
      (𝓝[Ioo 0 1] 0)
      (𝓝 (associahedronForm x ![v])) := by
  have hev :
      (fun u : ℝ ↦
        u * ((omega4 (phiAssociahedron (x, u))).compContinuousLinearMap
          (fderiv ℝ phiAssociahedron (x, u)) ![((v, 0) : ℝ × ℝ), (0, 1)])) =ᶠ[𝓝[Ioo 0 1] 0]
        fun u : ℝ ↦ (1 - u)⁻¹ * (x * (1 - x))⁻¹ * v := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [pullback_omega4_phiAssociahedron hx hu]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.wedge_apply_one_one,
      Prod.realPlaneDx_apply, Prod.realPlaneDy_apply, Matrix.cons_val_zero, smul_eq_mul]
    have hu0 : u ≠ 0 := hu.1.ne'
    field_simp
    ring
  refine Tendsto.congr' hev.symm ?_
  have hlim :
      Tendsto (fun u : ℝ ↦ (1 - u)⁻¹ * (x * (1 - x))⁻¹ * v) (𝓝[Ioo 0 1] 0)
        (𝓝 ((1 - (0 : ℝ))⁻¹ * (x * (1 - x))⁻¹ * v)) := by
    have hcont :
        Tendsto (fun u : ℝ ↦ (1 - u)⁻¹ * (x * (1 - x))⁻¹ * v) (𝓝 (0 : ℝ))
          (𝓝 ((1 - (0 : ℝ))⁻¹ * (x * (1 - x))⁻¹ * v)) :=
      (((tendsto_const_nhds.sub tendsto_id).inv₀ (by norm_num)).mul_const _).mul_const _
    exact hcont.mono_left nhdsWithin_le_nhds
  simpa [associahedronForm_apply] using hlim

/-- Logarithmic derivative identity on `(0, 1)`: `dx / (x (1 - x)) = d log (x / (1 - x))`. -/
theorem associahedronForm_eq_dlog {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    associahedronForm x =
      extDeriv
        (fun y : ℝ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (Real.log (y / (1 - y))))
        x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hlog1 : HasDerivAt (fun y : ℝ ↦ Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0
  have h1sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x := by
    simpa [div_eq_mul_inv, mul_comm] using h1sub.log hx1
  have hsub := hlog1.sub hlog2
  have heq :
      (fun y : ℝ ↦ Real.log y - Real.log (1 - y)) =ᶠ[𝓝 x]
        (fun y : ℝ ↦ Real.log (y / (1 - y))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (Real.log_div hy.1.ne' (sub_pos.mpr hy.2).ne').symm
  have hderiv :
      HasDerivAt (fun y : ℝ ↦ Real.log (y / (1 - y))) (x * (1 - x))⁻¹ x := by
    have hs := hsub.congr_of_eventuallyEq heq.symm
    have hid : x⁻¹ - (1 - x)⁻¹ * (-1) = (x * (1 - x))⁻¹ := by
      field_simp
      ring
    rwa [hid] at hs
  rw [extDeriv_constOfIsEmpty, hderiv.hasFDerivAt.fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [associahedronForm_apply]
  simp [smul_eq_mul]
  ring

/-- Logarithmic 1-form `d log g = g⁻¹ df` for a real-valued function `g` on `Fin 3 → ℝ`. -/
def dlogFun3 (g : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (g p)⁻¹ •
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1) (fderiv ℝ g p)

/-- Definitional equation for `dlogFun3`. -/
theorem dlogFun3_def (g : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    dlogFun3 g p =
      (g p)⁻¹ •
        ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1) (fderiv ℝ g p) := by
  rw [dlogFun3]

/-- Evaluation of `dlogFun3` on a 1-tuple of tangent vectors. -/
@[simp]
theorem dlogFun3_apply (g : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) :
    dlogFun3 g p v = (g p)⁻¹ * fderiv ℝ g p (v 0) := by
  rw [dlogFun3_def]
  simp [smul_eq_mul]

/-- Whenever `g` is differentiable and nonzero at `p`, `dlogFun3 g p = d (log ∘ g) p`. -/
theorem dlogFun3_eq_extDeriv_log {g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    dlogFun3 g p =
      extDeriv
        (fun q : Fin 3 → ℝ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 3 → ℝ) (Fin 0) (Real.log (g q)))
        p := by
  rw [extDeriv_constOfIsEmpty, (hg.hasFDerivAt.log hg0).fderiv]
  ext v
  simp [dlogFun3_apply]

/-- Kinematic-flow `d log` expansion of `d Φ_4` on the positive chamber:
`d Φ_4 = (3 / 2) d log Σ - (1 / 2) ∑_i d log Δ_i`. -/
theorem extDeriv_phi4_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    extDeriv
        (fun q : Fin 3 → ℝ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 3 → ℝ) (Fin 0) (phi4 q))
        p =
      (3 / 2 : ℝ) • dlogFun3 sigma p - (1 / 2 : ℝ) • ∑ i : Fin 3, dlogFun3 (delta i) p := by
  rw [extDeriv_constOfIsEmpty]
  ext v
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul, dlogFun3_apply, fderiv_sigma, sigmaCLM_apply,
    fderiv_delta, deltaCLM_apply]
  change fderiv ℝ phi4 p (v 0) = _
  rw [fderiv_phi4_apply hp (v 0), Fin.sum_univ_three]
  ring

/-- Exterior-derivative version of `extDeriv_phi4_eq` using `extDeriv (log ∘ ·)`. -/
theorem extDeriv_phi4_eq_dlog {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    extDeriv
        (fun q : Fin 3 → ℝ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 3 → ℝ) (Fin 0) (phi4 q))
        p =
      (3 / 2 : ℝ) •
          extDeriv
            (fun q : Fin 3 → ℝ ↦
              ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 3 → ℝ) (Fin 0)
                (Real.log (sigma q)))
            p -
        (1 / 2 : ℝ) •
          ∑ i : Fin 3,
            extDeriv
              (fun q : Fin 3 → ℝ ↦
                ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin 3 → ℝ) (Fin 0)
                  (Real.log (delta i q)))
              p := by
  rw [extDeriv_phi4_eq hp, ← dlogFun3_eq_extDeriv_log (differentiableAt_sigma p) hp.sigma_ne_zero]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact dlogFun3_eq_extDeriv_log (differentiableAt_delta i p) (hp.delta_ne_zero i)

end AssociahedronAndDLog

end Papers.arxiv_2610_08915
